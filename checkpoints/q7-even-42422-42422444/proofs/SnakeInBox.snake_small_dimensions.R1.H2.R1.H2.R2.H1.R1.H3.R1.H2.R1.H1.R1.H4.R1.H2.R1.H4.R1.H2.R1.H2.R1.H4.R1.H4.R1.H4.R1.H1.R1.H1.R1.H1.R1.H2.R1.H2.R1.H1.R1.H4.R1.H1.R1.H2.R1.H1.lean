import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s41522 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539307) (lf 7305631313796454940698) (lf 90117)) (node (lf 102815948431523) (lf 109963645616186) (lf 102815948431523) (lf 102815948431523)) (node (lf 120410282221763) (lf 8043735284817523802176) (lf 120410282221763) (lf 120410282221763)) (node (lf 130307430383788) (lf 936845487368699952) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 95117487743109) (lf 12885426187) (lf 828755800930730020) (lf 95117487743109)) (node (lf 105564995960976) (lf 94565113970732) (lf 105564995960976) (lf 105564995960976)) (node (lf 114912724066449) (lf 1035944469642133588) (lf 114912724066449) (lf 114912724066449)) (node (lf 141303956300009) (lf 1130525565817438282) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14295474325) (lf 112157300195339) (lf 999903583229689918) (lf 14295474325)) (node (lf 106115691421873) (lf 918844280247222324) (lf 106115691421873) (lf 106115691421873)) (node (lf 120410684874907) (lf 1130500272888872972) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293455) (lf 7674728314962298044424) (lf 3293455) (lf 3293455))) (node (node (lf 10625612834976808796176) (lf 837755299711893532) (lf 1071984268622495824) (lf 10625612834976808796176)) (node (lf 8412634141899923931268) (lf 1008922871206674486) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13134604255219359170596) (lf 138004682506272) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3522881) (lf 828755799320117260) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597603) (lf 3473785) (lf 855768597501820954) (lf 1597603)) (node (lf 97318390292621) (lf 112163608428616) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082885) (lf 9150611986836148224064) (lf 114912724082885) (lf 114912724082885)) (node (lf 958515) (lf 138002266783818) (lf 958515) (lf 958515))) (node (node (lf 647185) (lf 981879282806915083) (lf 1071964474460110884) (lf 647185)) (node (lf 1396180759362289702) (lf 900814490588217388) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 14295916739) (lf 1117019159479009382) (lf 14295916739) (lf 14295916739)) (node (lf 2105581) (lf 134706148212840) (lf 2105581) (lf 2105581))) (node (node (lf 32437673631771) (lf 125351439925259) (lf 122058139484248) (lf 32437673631771)) (node (lf 9445602264933327044768) (lf 1035944469373550644) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1826911) (lf 1103472078591655956) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 1044909887320686600) (lf 3522845) (lf 3522845))) (node (node (lf 1335331) (lf 918820093004709916) (lf 1335331) (lf 1335331)) (node (lf 15503777987) (lf 1117018059967332406) (lf 15503777987) (lf 15503777987)) (node (lf 57731273252903) (lf 1130525563267301412) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457357) (lf 101164465717260) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221568645) (lf 3473791) (lf 7010528447911373914144) (lf 13221568645)) (node (lf 8707709974640019669132) (lf 136353669906516) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132620) (lf 1008916274808094792) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023603) (lf 1130525565012131902) (lf 2023603) (lf 2023603))) (node (node (lf 5435957261) (lf 112155286749195) (lf 855775194571587622) (lf 5435957261)) (node (lf 9224227824150619963546) (lf 9150593961442522431532) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1098999269653364884) (lf 1130496974085505032) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17249018049) (lf 7010456377123196321800) (lf 17249018049) (lf 17249018049))) (node (node (lf 1286173) (lf 136349911810076) (lf 8560226103384309628990) (lf 1286173)) (node (lf 14161633475) (lf 864793387331960886) (lf 14161633475) (lf 14161633475)) (node (lf 53332287299617) (lf 138001058578458) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309867) (lf 8191020978444014092300) (lf 3309867) (lf 3309867))) (node (node (lf 1351717) (lf 109962706092076) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 8412616119798322495546) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870067985174806694) (lf 1103496269055787046) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359067) (lf 6051225691885624573972) (lf 3359067) (lf 3359067)))) (node (node (node (lf 109960827576452) (lf 954848888546885643) (lf 8191210140623480274976) (lf 109960827576452)) (node (lf 12819226791) (lf 94561624293420) (lf 12819226791) (lf 12819226791)) (node (lf 16040714443) (lf 9150593979034708475980) (lf 16040714443) (lf 16040714443)) (node (lf 2023543) (lf 138004682801220) (lf 2023543) (lf 2023543))) (node (node (lf 14027202705) (lf 981886982677020730) (lf 8191291210914331230250) (lf 14027202705)) (node (lf 4228341807) (lf 918836583665713204) (lf 4228341807) (lf 4228341807)) (node (lf 1549291054346960968) (lf 137997836812296) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3383707) (lf 792708307113869320) (lf 3383707) (lf 3383707))) (node (node (lf 6936696433977169445004) (lf 837755296490635292) (lf 999906875724726340) (lf 6936696433977169445004)) (node (lf 125907571876035) (lf 105560230330422) (lf 125907571876035) (lf 125907571876035)) (node (lf 1153045214430625952) (lf 134702523744288) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3408183) (lf 7010483400919983849484) (lf 3408183) (lf 3408183))) (node (node (lf 10847144912192639614982) (lf 15301640244) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128106595131529) (lf 1116994970223198266) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835899593) (lf 1130517867088445482) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391845) (lf 828753600833699860) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 155655) (lf 3441009) (lf 738675007189975066) (lf 155655)) (node (lf 837764100167843978) (lf 126456320278586) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 981897982156300426) (lf 954868681233039424) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16040706222) (lf 138000521166896) (lf 16040706222) (lf 16040706222))) (node (node (lf 112711552868493) (lf 14227767307) (lf 765702102512386084) (lf 112711552868493)) (node (lf 3959857203) (lf 7822257251347178405932) (lf 3959857203) (lf 3959857203)) (node (lf 8265082710607389065360) (lf 1026940568922259546) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 9445854497302812360888) (lf 1103503968455868496) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1319061) (lf 1117009263874179079) (lf 936856486981271620) (lf 1319061)) (node (lf 106115691323553) (lf 109958276907060) (lf 106115691323553) (lf 106115691323553)) (node (lf 9224362949183415074970) (lf 1130512367516958732) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227925) (lf 7674737322161552801800) (lf 3227925) (lf 3227925))) (node (node (lf 10625756967207516225552) (lf 8043645193033766928412) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1630279) (lf 1117009263874179126) (lf 1630279) (lf 1630279)) (node (lf 128108474425509) (lf 1103478676735262756) (lf 128108474425509) (lf 128108474425509)) (node (lf 3227973) (lf 765688908372852748) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 7674728324857902694426) (lf 1409359877)) (node (lf 130303739125901) (lf 126457259802696) (lf 130303739125901) (lf 130303739125901)) (node (lf 121509793849541) (lf 8265060189303468556360) (lf 121509793849541) (lf 121509793849541)) (node (lf 811091) (lf 134705074077790) (lf 811091) (lf 811091))) (node (node (lf 81605370723245044590002182) (lf 102263909990452) (lf 130852890279972) (lf 81605370723245044590002182)) (node (lf 1531963) (lf 9150503889449974857772) (lf 1531963) (lf 1531963)) (node (lf 1744981) (lf 16846274677) (lf 1744981) (lf 1744981)) (node (lf 2007261) (lf 5903588682303826657288) (lf 2007261) (lf 2007261))) (node (node (lf 50031738724379) (lf 94568469331996) (lf 7674728344649111994430) (lf 50031738724379)) (node (lf 5033730115) (lf 1026940568519524404) (lf 5033730115) (lf 5033730115)) (node (lf 6376087631) (lf 1103490770289606676) (lf 6376087631) (lf 6376087631)) (node (lf 3277089) (lf 5903624713299868942348) (lf 3277089) (lf 3277089))) (node (node (lf 3422871587) (lf 981870487788011548) (lf 3422871587) (lf 3422871587)) (node (lf 44535120453701) (lf 7527136375461634375738) (lf 44535120453701) (lf 44535120453701)) (node (lf 13208400238713586335782) (lf 1130496976098770982) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3342673) (lf 7674728317161321299980) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074183301) (lf 10469212171) (lf 7231916398394055458848) (lf 11074183301)) (node (lf 3288719399) (lf 14630600794) (lf 3288719399) (lf 3288719399)) (node (lf 5436465227) (lf 9150611991234194735176) (lf 5436465227) (lf 5436465227)) (node (lf 1859795) (lf 138004682752062) (lf 1859795) (lf 1859795))) (node (node (lf 3288604689) (lf 123151745204235) (lf 1071971071664193574) (lf 3288604689)) (node (lf 12685107373) (lf 105557411676212) (lf 12685107373) (lf 12685107373)) (node (lf 14967005383) (lf 138001058430984) (lf 14967005383) (lf 14967005383)) (node (lf 3187075) (lf 828750301493461000) (lf 3187075) (lf 3187075))) (node (node (lf 18143888187405) (lf 774704904928591900) (lf 130854635110462) (lf 18143888187405)) (node (lf 46734412128323) (lf 981886979388424246) (lf 46734412128323) (lf 46734412128323)) (node (lf 1585320401054597152) (lf 1130514567479771162) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3178801) (lf 6125012663782550487052) (lf 3178801) (lf 3178801))) (node (node (lf 125905692565667) (lf 125355869110316) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333810761) (lf 8486421110491804434490) (lf 57730333810761) (lf 57730333810761)) (node (lf 57731273498697) (lf 1103509463195516966) (lf 57731273498697) (lf 57731273498697)) (node (lf 3490139) (lf 7674539170375017906196) (lf 3490139) (lf 3490139)))) (node (node (node (lf 352267) (lf 1008892084880637963) (lf 8191237162221244547104) (lf 352267)) (node (lf 1450033) (lf 1008900880973856812) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125297862) (lf 1117004865827848268) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974951) (lf 134703462678598) (lf 974951) (lf 974951))) (node (node (lf 5570256915) (lf 1116994970222804999) (lf 130854233178160) (lf 5570256915)) (node (lf 106115691405487) (lf 1026922976333217844) (lf 106115691405487) (lf 106115691405487)) (node (lf 1794139) (lf 1130531058946473992) (lf 1794139) (lf 1794139)) (node (lf 3260681) (lf 909828288926007304) (lf 3260681) (lf 3260681))) (node (node (lf 8117414155484147122316) (lf 954848888547098652) (lf 8191291226307494019142) (lf 8117414155484147122316)) (node (lf 117111747322053) (lf 1008916274136809526) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778806339) (lf 1130511269347491872) (lf 6778806339) (lf 6778806339)) (node (lf 3391803) (lf 7674566187574735667212) (lf 3391803) (lf 3391803))) (node (node (lf 15436406946) (lf 12482723894) (lf 15436406946) (lf 15436406946)) (node (lf 8560226109437932765320) (lf 8265042170506912530496) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1117020816129425608) (lf 1130531061228175402) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3539301) (lf 855785094202769428) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 548883) (lf 3359091) (lf 7010555466210603302938) (lf 548883)) (node (lf 26941055131661) (lf 112163071557696) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921925) (lf 8486484164185122619456) (lf 44535388921925) (lf 44535388921925)) (node (lf 24696914000) (lf 134706147754032) (lf 24696914000) (lf 24696914000))) (node (node (lf 112711552966797) (lf 16643981323) (lf 7305703376888051138596) (lf 112711552966797)) (node (lf 12550824099) (lf 7379562415175108132908) (lf 12550824099) (lf 12550824099)) (node (lf 1008921229187940496) (lf 1117012562409242714) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056411) (lf 138004682899536) (lf 2056411) (lf 2056411))) (node (node (lf 1515681) (lf 1026940568519524363) (lf 108863999901766) (lf 1515681)) (node (lf 106115557105825) (lf 1008918473160097844) (lf 106115557105825) (lf 106115557105825)) (node (lf 14832853197) (lf 1103496267310956556) (lf 14832853197) (lf 14832853197)) (node (lf 3195163) (lf 1071965572092706824) (lf 3195163) (lf 3195163))) (node (node (lf 15100813469) (lf 7822320292945868685340) (lf 15100813469) (lf 15100813469)) (node (lf 12027736542807803314182) (lf 119853881704502) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 128108474179749) (lf 1103489671851704356) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227975) (lf 7305703363693911605260) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483134469) (lf 3441021) (lf 1071971070858887194) (lf 2483134469)) (node (lf 103915728511117) (lf 123158993305676) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306155323589) (lf 8265096218100487585864) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023669) (lf 1130511271360757822) (lf 2023669) (lf 2023669))) (node (node (lf 1433739) (lf 119856096297012) (lf 882806693175001126) (lf 1433739)) (node (lf 1414164371814563866) (lf 9150539918246993887276) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 12544308436063486623812) (lf 1130484879457419272) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1810621) (lf 7453115184498247565320) (lf 1810621) (lf 1810621))) (node (node (lf 85232590831888008332066826) (lf 105563585773596) (lf 8560181067388035842110) (lf 85232590831888008332066826)) (node (lf 6644392003) (lf 1026943867054456884) (lf 6644392003) (lf 6644392003)) (node (lf 123710025195727) (lf 1130531059751780372) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211559) (lf 6493920523659648335884) (lf 3211559) (lf 3211559))) (node (node (lf 12013838499) (lf 9150593952646429409308) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852103) (lf 8412580091001303466042) (lf 48933703852103) (lf 48933703852103)) (node (lf 135805324288199) (lf 138001058676774) (lf 135805324288199) (lf 135805324288199)) (node (lf 3473749) (lf 7674755338759085572108) (lf 3473749) (lf 3473749)))) (node (node (node (lf 319495) (lf 85771235524636) (lf 855785095008075808) (lf 319495)) (node (lf 4228243495) (lf 15033253984) (lf 4228243495) (lf 4228243495)) (node (lf 6375989323) (lf 8265096220299510841420) (lf 6375989323) (lf 6375989323)) (node (lf 2007157) (lf 1130517868833275972) (lf 2007157) (lf 2007157))) (node (node (lf 10805715085) (lf 136347495350279) (lf 792726998811541546) (lf 10805715085)) (node (lf 12684992669) (lf 119852807667764) (lf 12684992669) (lf 12684992669)) (node (lf 1827015) (lf 1130511267736879112) (lf 1827015) (lf 1827015)) (node (lf 3260675) (lf 720650713075810312) (lf 3260675) (lf 3260675))) (node (node (lf 1279039888305586188) (lf 864776894657495068) (lf 7674737355146901635140) (lf 1279039888305586188)) (node (lf 55531042054213) (lf 102261695397942) (lf 55531042054213) (lf 55531042054213)) (node (lf 141302345490593) (lf 1130531060154433562) (lf 141302345490593) (lf 141302345490593)) (node (lf 3309873) (lf 7305604284502109274124) (lf 3309873) (lf 3309873))) (node (node (lf 1026915284114751620) (lf 442420) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912455614661) (lf 9150539925943575281722) (lf 114912455614661) (lf 114912455614661)) (node (lf 8121032805) (lf 1130500274902138922) (lf 8121032805) (lf 8121032805)) (node (lf 3277151) (lf 6493974571253223391252) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1400971) (lf 11543085067) (lf 8560181050895361425440) (lf 1400971)) (node (lf 3288702993) (lf 837764092583657516) (lf 3288702993) (lf 3288702993)) (node (lf 5436448841) (lf 981901274113589332) (lf 5436448841) (lf 5436448841)) (node (lf 2040055) (lf 1103509465343000646) (lf 2040055) (lf 2040055))) (node (node (lf 46731190509573) (lf 981890277923356683) (lf 7674728336952530599984) (lf 46731190509573)) (node (lf 12886466734) (lf 918839882200645684) (lf 12886466734) (lf 12886466734)) (node (lf 1558297154224275482) (lf 1103463281961631756) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195149) (lf 130854232850440) (lf 3195149) (lf 3195149))) (node (node (lf 6375612447) (lf 85769020948508) (lf 1044943972181147718) (lf 6375612447)) (node (lf 117111478853765) (lf 954875276826345526) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504023779) (lf 1103496268653133856) (lf 15504023779) (lf 15504023779)) (node (lf 3522875) (lf 828752500785184780) (lf 3522875) (lf 3522875))) (node (node (lf 58826892337187) (lf 14227767350) (lf 58826892337187) (lf 58826892337187)) (node (lf 1663051) (lf 9150485886046581620800) (lf 1663051) (lf 1663051)) (node (lf 199018786078794) (lf 138001058758704) (lf 199018786078794) (lf 199018786078794)) (node (lf 3457383) (lf 7674701299961603538964) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 101165405241370) (lf 1335429)) (node (lf 1351106279510458380) (lf 125357211287616) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1495239061920104516) (lf 8486511185782886891584) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 202317119488048) (lf 134703329247300) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 7527046286980976582794) (lf 94567328563244) (lf 936849888569327652) (lf 7527046286980976582794)) (node (lf 11363716796102272647188) (lf 7527172396562072010796) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 5704933395) (lf 9150621011627589025888) (lf 5704933395) (lf 5704933395)) (node (lf 2056429) (lf 16846274648) (lf 2056429) (lf 2056429))) (node (node (lf 12416360585) (lf 1117012563684425818) (lf 114361558040656) (lf 12416360585)) (node (lf 7121298999747529801888) (lf 1117004865827602484) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15101304989) (lf 134706147459084) (lf 15101304989) (lf 15101304989)) (node (lf 3391773) (lf 8191291192222633558024) (lf 3391773) (lf 3391773))) (node (node (lf 12953329809) (lf 9150485866255372320796) (lf 12953329809) (lf 12953329809)) (node (lf 13893181639) (lf 123152416636982) (lf 13893181639) (lf 13893181639)) (node (lf 9003056068993060733092) (lf 1103496268921569316) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3162443) (lf 855785093665898508) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630814725) (lf 3359103) (lf 8191093047033168429088) (lf 4630814725)) (node (lf 6936768500368374268044) (lf 123159530176596) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121509793800333) (lf 8265123239698251857992) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007219) (lf 936853183950094398) (lf 2007219) (lf 2007219))) (node (node (lf 1187857) (lf 102258474139655) (lf 101166210547750) (lf 1187857)) (node (lf 105015911211163) (lf 981879283881033772) (lf 105015911211163) (lf 105015911211163)) (node (lf 12544308436063486509076) (lf 1103472077786349576) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 25636552766) (lf 5682263782215928414216) (lf 25636552766) (lf 25636552766))) (node (node (lf 102265051635850) (lf 123155772080156) (lf 8560199081786545356862) (lf 102265051635850)) (node (lf 15235326147) (lf 125351439925300) (lf 15235326147) (lf 15235326147)) (node (lf 1843297) (lf 1130494776270176282) (lf 1843297) (lf 1843297)) (node (lf 3326247) (lf 7305577262904345001996) (lf 3326247) (lf 3326247))) (node (node (lf 15235080355) (lf 11543150636) (lf 15235080355) (lf 15235080355)) (node (lf 48933166964745) (lf 7527172404258653405242) (lf 48933166964745) (lf 48933166964745)) (node (lf 9076870068535266394278) (lf 1103490771497566246) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211609) (lf 8560226075896518934540) (lf 3211609) (lf 3211609)))) (node (node (node (lf 9740205138888510980100) (lf 837755296490422283) (lf 936849888300892192) (lf 9740205138888510980100)) (node (lf 16040468655) (lf 136354743648356) (lf 16040468655) (lf 16040468655)) (node (lf 14966989007) (lf 8486484170782192386124) (lf 14966989007) (lf 14966989007)) (node (lf 958517) (lf 1130525565414785092) (lf 958517) (lf 958517))) (node (node (lf 11879456905) (lf 864793387331960843) (lf 101166478983210) (lf 11879456905)) (node (lf 4362592315) (lf 7113982004) (lf 4362592315) (lf 4362592315)) (node (lf 53332287332425) (lf 1130514566271811592) (lf 53332287332425) (lf 53332287332425)) (node (lf 3416479) (lf 828753600028393480) (lf 3416479) (lf 3416479))) (node (node (lf 86322065875085) (lf 1008892084880834588) (lf 8560199085085080240196) (lf 86322065875085)) (node (lf 97926681079912863791333380) (lf 954868679756480566) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976714698912) (lf 1130496975696117792) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3473717) (lf 1071941383104970764) (lf 3473717) (lf 3473717))) (node (node (lf 1368103) (lf 13690830900) (lf 1368103) (lf 1368103)) (node (lf 114912455614601) (lf 9150566947541339553850) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282196222757368004680) (lf 1130511270018580522) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3440993) (lf 7674566191972782178324) (lf 3440993) (lf 3440993)))) (node (node (node (lf 42334217805837) (lf 442379) (lf 8191291205416773091360) (lf 42334217805837)) (node (lf 106114751766673) (lf 981879282806997036) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912858317001) (lf 1008922871877861460) (lf 114912858317001) (lf 114912858317001)) (node (lf 13872496543863466164312) (lf 1103496271471706186) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10182981046450943836164) (lf 105560230330379) (lf 882809992917844030) (lf 10182981046450943836164)) (node (lf 175926223028272) (lf 1026926274868150324) (lf 175926223028272) (lf 175926223028272)) (node (lf 121510733373595) (lf 1103472078054785036) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162383) (lf 855758701897170952) (lf 3162383) (lf 3162383))) (node (node (lf 1318945) (lf 7527109337371195686940) (lf 1044949469739286608) (lf 1318945)) (node (lf 125907840311429) (lf 1035940071326974006) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007331) (lf 1103503965234642976) (lf 15504007331) (lf 15504007331)) (node (lf 3408193) (lf 738667310608580620) (lf 3408193) (lf 3408193))) (node (node (lf 90067113590792198824411146) (lf 15435874358) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829979607107) (lf 8412634137495366893632) (lf 58829979607107) (lf 58829979607107)) (node (lf 1630361895557480490) (lf 1103490772168654896) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3391851) (lf 6051252716781923729434) (lf 3391851) (lf 3391851)))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 7674566195271317061658) (lf 155653)) (node (lf 102816082649251) (lf 116560715481146) (lf 102816082649251) (lf 102816082649251)) (node (lf 120410416439491) (lf 8265096213702441074752) (lf 120410416439491) (lf 120410416439491)) (node (lf 16040902862) (lf 1103496269726875696) (lf 16040902862) (lf 16040902862))) (node (node (lf 112709673787525) (lf 12886040640) (lf 7010528450110397169700) (lf 112709673787525)) (node (lf 105564995944592) (lf 1116987273641377836) (lf 105564995944592) (lf 105564995944592)) (node (lf 123709085556881) (lf 1117009263874359380) (lf 123709085556881) (lf 123709085556881)) (node (lf 136905775456441) (lf 1103509465611436106) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14295408773) (lf 1117004867103031372) (lf 130854635896894) (lf 14295408773)) (node (lf 106115691389105) (lf 954873077803057204) (lf 106115691389105) (lf 106115691389105)) (node (lf 9224371956933029675210) (lf 134702523580428) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326223) (lf 882780299661443080) (lf 3326223) (lf 3326223))) (node (node (lf 10625756950164884652048) (lf 9150422815860589019164) (lf 130856782643288) (lf 10625756950164884652048)) (node (lf 8412670170696942895236) (lf 1026937269984591926) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13134604253569890156580) (lf 1103473179177041956) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3547567) (lf 7010528436916257636364) (lf 3547567) (lf 3547567)))) (node (node (node (lf 106663500660868) (lf 3506553) (lf 8191210137324945391642) (lf 106663500660868)) (node (lf 130304007577771) (lf 116561655005256) (lf 130304007577771) (lf 130304007577771)) (node (lf 121510062301387) (lf 9150620994035402981440) (lf 121510062301387) (lf 121510062301387)) (node (lf 974947) (lf 134704134553680) (lf 974947) (lf 974947))) (node (node (lf 385031) (lf 94565113888779) (lf 7674755351953225105444) (lf 385031)) (node (lf 11437512784544503578662) (lf 9150485875051465343020) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1794259) (lf 138000521404464) (lf 1794259) (lf 1794259)) (node (lf 2105565) (lf 138004683096168) (lf 2105565) (lf 2105565))) (node (node (lf 50029859676187) (lf 136347495776263) (lf 15973417048) (lf 50029859676187)) (node (lf 9445602263833815416992) (lf 116555346772020) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 6510338139) (lf 1103473178103300116) (lf 6510338139) (lf 6510338139)) (node (lf 3178785) (lf 8560289124092278980616) (lf 3178785) (lf 3178785))) (node (node (lf 2617548835) (lf 9150503880653881835548) (lf 2617548835) (lf 2617548835)) (node (lf 15503843527) (lf 126450951569462) (lf 15503843527) (lf 15503843527)) (node (lf 56631493189671) (lf 1103509463061299236) (lf 56631493189671) (lf 56631493189671)) (node (lf 3490125) (lf 130854232883212) (lf 3490125) (lf 3490125)))) (node (node (node (lf 10000375941) (lf 3506559) (lf 7231889376796291186720) (lf 10000375941)) (node (lf 8707709976289488437388) (lf 123159932829786) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854107422429315212) (lf 9150593976835685220424) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056419) (lf 1044939575007182910) (lf 2056419) (lf 2056419))) (node (node (lf 2214731785) (lf 116553870131207) (lf 1071961176059396134) (lf 2214731785)) (node (lf 9224218816401005428890) (lf 1035922479409578028) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1098995421161226388) (lf 1103478674856214536) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17248821441) (lf 7231817306008113594376) (lf 17248821441) (lf 17248821441))) (node (node (lf 18143888236565) (lf 6862963500321660567580) (lf 1071971073274806334) (lf 18143888236565)) (node (lf 15235375299) (lf 900822184887795766) (lf 15235375299) (lf 15235375299)) (node (lf 1585320401457315920) (lf 1130507970409906202) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3375405) (lf 8559955859918876213260) (lf 3375405) (lf 3375405))) (node (node (lf 55528894341157) (lf 116559775957036) (lf 55528894341157) (lf 55528894341157)) (node (lf 57730333745221) (lf 8486403096093294919738) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908841) (lf 1130517866820010022) (lf 1908841) (lf 1908841)) (node (lf 3391835) (lf 828747003763834900) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1138699) (lf 954848892238331932) (lf 1071961175656742944) (lf 1138699)) (node (lf 16040452263) (lf 900814488306352172) (lf 16040452263) (lf 16040452263)) (node (lf 14966972615) (lf 1026932872340865100) (lf 14966972615) (lf 14966972615)) (node (lf 991351) (lf 1130514570432561222) (lf 991351) (lf 991351))) (node (node (lf 7674638256168252833928) (lf 1008908577555300359) (lf 882806693846089776) (lf 7674638256168252833928)) (node (lf 4228309039) (lf 954865381221548084) (lf 4228309039) (lf 4228309039)) (node (lf 1549304248486494280) (lf 1103503963624030216) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3178761) (lf 855785093397463048) (lf 3178761) (lf 3178761))) (node (node (lf 8117288054694580748428) (lf 864776894657511452) (lf 1044942872669519940) (lf 8117288054694580748428)) (node (lf 117111747289283) (lf 1116998268757737526) (lf 117111747289283) (lf 117111747289283)) (node (lf 1859683) (lf 138001058627616) (lf 1859683) (lf 1859683)) (node (lf 3424567) (lf 7231844329804901122060) (lf 3424567) (lf 3424567))) (node (node (lf 10847144912193109417990) (lf 15435874356) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 128107132035209) (lf 7527172407557188288576) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117020816129425608) (lf 138000118513706) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3424613) (lf 7010528441314304147476) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 155659) (lf 3457393) (lf 828753601236353050) (lf 155659)) (node (lf 837765199679471754) (lf 12483117114) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 981896882577490058) (lf 9150539929242110165056) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 131407076245678) (lf 1130525564072607792) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 95118293049477) (lf 15033171979) (lf 8560054952304818077732) (lf 95118293049477)) (node (lf 3557187619) (lf 8043618180232095678508) (lf 3557187619) (lf 3557187619)) (node (lf 941365585509941392) (lf 9150612001129799385178) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1153058410315284664) (lf 1130525566220091472) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1220745) (lf 1117009265149542484) (lf 107764488273988) (lf 1220745)) (node (lf 141300197744817) (lf 1117002666804314164) (lf 141300197744817) (lf 141300197744817)) (node (lf 9224371956382669815962) (lf 1103492968776024076) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277077) (lf 891787498916200456) (lf 3277077) (lf 3277077))) (node (node (lf 10625756967207516209168) (lf 8265006121918684200988) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 56630151028807) (lf 1008926169741606966) (lf 56630151028807) (lf 56630151028807)) (node (lf 125909316706469) (lf 134702523777060) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342661) (lf 8560054939110678544396) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483101701) (lf 3375485) (lf 8560172040397571784730) (lf 2483101701)) (node (lf 103915728511141) (lf 136352864600136) (lf 103915728511141) (lf 103915728511141)) (node (lf 130305886871749) (lf 918844282260521032) (lf 130305886871749) (lf 130305886871749)) (node (lf 811059) (lf 138003608961118) (lf 811059) (lf 811059))) (node (node (lf 1187979) (lf 105557411659787) (lf 828755801064947750) (lf 1187979)) (node (lf 34638576050203) (lf 8043735273822407524396) (lf 34638576050203) (lf 34638576050203)) (node (lf 48933972369429) (lf 1103458883646619656) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007229) (lf 6051162634893771505672) (lf 2007229) (lf 2007229))) (node (node (lf 50031738740763) (lf 10469408796) (lf 882809986475393086) (lf 50031738740763)) (node (lf 5570601027) (lf 1035947767908483124) (lf 5570601027) (lf 5570601027)) (node (lf 6376087583) (lf 1103496267847827476) (lf 6376087583) (lf 6376087583)) (node (lf 3195173) (lf 6051198665889813790732) (lf 3195173) (lf 3195173))) (node (node (lf 6644097059) (lf 9150566931048665137180) (lf 6644097059) (lf 6644097059)) (node (lf 48933166964805) (lf 7822284280641524072506) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108608643271) (lf 1103478676869480486) (lf 128108608643271) (lf 128108608643271)) (node (lf 3375445) (lf 8560172032700990390284) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221666949) (lf 10470121500) (lf 7674638256163890004000) (lf 13221666949)) (node (lf 4228259887) (lf 136354072559706) (lf 4228259887) (lf 4228259887)) (node (lf 5436465223) (lf 1035937872572366920) (lf 5436465223) (lf 5436465223)) (node (lf 1859763) (lf 1103490773510832196) (lf 1859763) (lf 1859763))) (node (node (lf 5436088337) (lf 123154631229494) (lf 828759099868315690) (lf 5436088337)) (node (lf 12685107357) (lf 109955995058228) (lf 12685107357) (lf 12685107357)) (node (lf 1827027) (lf 1103486371437723656) (lf 1827027) (lf 1827027)) (node (lf 3195139) (lf 7231844327605877866504) (lf 3195139) (lf 3195139))) (node (node (lf 1279039888305635348) (lf 9150359765465805717532) (lf 8560289153779092930622) (lf 1279039888305635348)) (node (lf 55530505150531) (lf 1008908577555300406) (lf 55530505150531) (lf 55530505150531)) (node (lf 123710025212113) (lf 1130517866014703642) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211569) (lf 6272586616372495335436) (lf 3211569) (lf 3211569))) (node (node (lf 125905692565637) (lf 126455380754476) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933703852041) (lf 9150503897146556252218) (lf 48933703852041) (lf 48933703852041)) (node (lf 8121032807) (lf 134706147672102) (lf 8121032807) (lf 8121032807)) (node (lf 3539291) (lf 693635712381304852) (lf 3539291) (lf 3539291)))) (node (node (node (lf 614411) (lf 1008892087766876188) (lf 8560172043696106668064) (lf 614411)) (node (lf 4362477615) (lf 1026915279751774252) (lf 4362477615) (lf 4362477615)) (node (lf 1712209) (lf 8265123246295321624660) (lf 1712209) (lf 1712209)) (node (lf 974903) (lf 138001997561926) (lf 974903) (lf 974903))) (node (node (lf 1220629) (lf 918839882200645643) (lf 7453340386469849055280) (lf 1220629)) (node (lf 105565935583406) (lf 1035930175722176564) (lf 105565935583406) (lf 105565935583406)) (node (lf 52232909905995) (lf 134706147426312) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293449) (lf 936849886690279432) (lf 3293449) (lf 3293449))) (node (node (lf 8117414157133615890572) (lf 981870486713974812) (lf 8560226107782356140102) (lf 8117414157133615890572)) (node (lf 125907840344261) (lf 1026930672914726966) (lf 125907840344261) (lf 125907840344261)) (node (lf 7181492323) (lf 1103490771094913056) (lf 7181492323) (lf 7181492323)) (node (lf 3440955) (lf 720652912099065868) (lf 3440955) (lf 3440955))) (node (node (lf 15436464295) (lf 12885426230) (lf 15436464295) (lf 15436464295)) (node (lf 1044945627757707400) (lf 8412616123096857378880) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136355080093896) (lf 138004682588202) (lf 136355080093896) (lf 136355080093896)) (node (lf 3359079) (lf 936849887495585812) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 548899) (lf 3391859) (lf 792718202718519322) (lf 548899)) (node (lf 24741897609229) (lf 116561118134336) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921869) (lf 981890278997311552) (lf 44535388921869) (lf 44535388921869)) (node (lf 24696913968) (lf 138004682637360) (lf 24696913968) (lf 24696913968))) (node (node (lf 6346382602072256233604) (lf 16644137080) (lf 7674638258362913259556) (lf 6346382602072256233604)) (node (lf 12483715234) (lf 8043645201829859950636) (lf 12483715234) (lf 12483715234)) (node (lf 1728595) (lf 8486529217773582450784) (lf 1728595) (lf 1728595)) (node (lf 2056379) (lf 134705073340504) (lf 2056379) (lf 2056379))) (node (node (lf 1515657) (lf 119853881704459) (lf 130855172767814) (lf 1515657)) (node (lf 106115288670369) (lf 1026932871938015284) (lf 106115288670369) (lf 106115288670369)) (node (lf 14832853149) (lf 1130517865075179532) (lf 14832853149) (lf 14832853149)) (node (lf 3244315) (lf 7674755336560062316552) (lf 3244315) (lf 3244315))) (node (node (lf 106113677893777) (lf 8043681221830785957916) (lf 106113677893777) (lf 106113677893777)) (node (lf 12027736546106405347334) (lf 1117012562409111606) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 130307497435301) (lf 1103490771363348516) (lf 130307497435301) (lf 130307497435301)) (node (lf 3260743) (lf 7674638245168773726220) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630618117) (lf 3473789) (lf 7231862355198526914592) (lf 4630618117)) (node (lf 130304007577741) (lf 125358016593996) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724033677) (lf 8412670170690432434248) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056437) (lf 891817187676307518) (lf 2056437) (lf 2056437))) (node (node (lf 1695883) (lf 123154631229492) (lf 891813892429758502) (lf 1695883)) (node (lf 1414162721943142426) (lf 8265123224305089069100) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12544308436063486623764) (lf 1130488177992351752) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 9445858999802391134396) (lf 7674476113383164837896) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 85232590957989897477251082) (lf 109961632350236) (lf 1071965575716585534) (lf 85232590957989897477251082)) (node (lf 13356277955) (lf 1035951066443415604) (lf 13356277955) (lf 13356277955)) (node (lf 15101321423) (lf 138004682407956) (lf 15101321423) (lf 15101321423)) (node (lf 3227943) (lf 828743704692031500) (lf 3227943) (lf 3227943))) (node (node (lf 15235063971) (lf 1026906484061798428) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874311) (lf 8486367067296275890234) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108608413863) (lf 1130507971215212582) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490133) (lf 909804096448970764) (lf 3490133) (lf 3490133)))) (node (node (node (lf 581639) (lf 85765531074567) (lf 882806692772347936) (lf 581639)) (node (lf 11879702699) (lf 136354475212896) (lf 11879702699) (lf 11879702699)) (node (lf 6375989319) (lf 954875278302806092) (lf 6375989319) (lf 6375989319)) (node (lf 991349) (lf 134703328460868) (lf 991349) (lf 991349))) (node (node (lf 11879456909) (lf 136347495350283) (lf 8560081977201117233194) (lf 11879456909)) (node (lf 864795044787617948) (lf 123151745204276) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 2023647) (lf 1103490769484300296) (lf 2023647) (lf 2023647)) (node (lf 3293443) (lf 8560009900915381501960) (lf 3293443) (lf 3293443))) (node (node (lf 88521223397525) (lf 900805692213329948) (lf 891820484265033796) (lf 88521223397525)) (node (lf 55531042086981) (lf 1116994970222805046) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709890896033) (lf 138004682457114) (lf 123709890896033) (lf 123709890896033)) (node (lf 3375413) (lf 7453178237092054122508) (lf 3375413) (lf 3375413))) (node (node (lf 125355399856260) (lf 12482723892) (lf 125355399856260) (lf 125355399856260)) (node (lf 128106595147973) (lf 8265123232001670463546) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258185) (lf 138001058709546) (lf 7047258185) (lf 7047258185)) (node (lf 3318163) (lf 828750302298767380) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1663115) (lf 11543863340) (lf 7674755349754201849888) (lf 1663115)) (node (lf 4362477585) (lf 864785690750533676) (lf 4362477585) (lf 4362477585)) (node (lf 6510223437) (lf 9150566961834990714964) (lf 6510223437) (lf 6510223437)) (node (lf 2023655) (lf 1130531063107223622) (lf 2023655) (lf 2023655))) (node (node (lf 46732801187861) (lf 981890281211904064) (lf 8560172052492199690288) (lf 46732801187861)) (node (lf 12819316910) (lf 954868679756480564) (lf 12819316910) (lf 12819316910)) (node (lf 1558297154224209946) (lf 1130484879725854732) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244301) (lf 7231979435594699227144) (lf 3244301) (lf 3244301))) (node (node (lf 4228112411) (lf 1116978477548355612) (lf 8191291228506517274698) (lf 4228112411)) (node (lf 125907571875973) (lf 981896874993221686) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369789635) (lf 1130517866417356832) (lf 15369789635) (lf 15369789635)) (node (lf 3309887) (lf 7010501415318493364236) (lf 3309887) (lf 3309887))) (node (node (lf 58827831877675) (lf 14630469686) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829174317131) (lf 7822338327135587500096) (lf 58829174317131) (lf 58829174317131)) (node (lf 199018786078762) (lf 1130507971886301232) (lf 199018786078762) (lf 199018786078762)) (node (lf 3211625) (lf 855765298966937620) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1597573) (lf 3408249) (lf 130854232997914) (lf 1597573)) (node (lf 1351104630041640972) (lf 126456722931776) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1495239061920104460) (lf 1008911876761583680) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 974965) (lf 138001864130628) (lf 974965) (lf 974965))) (node (node (lf 7527046286980775231620) (lf 837764092583575563) (lf 1071961175925178404) (lf 7527046286980775231620)) (node (lf 1387172460461588500) (lf 7822320301741961707564) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6107586579) (lf 1117015860944126048) (lf 6107586579) (lf 6107586579)) (node (lf 2056413) (lf 1103509466953613406) (lf 2056413) (lf 2056413))) (node (node (lf 12416458889) (lf 123152416636939) (lf 999913478834339920) (lf 12416458889)) (node (lf 9445602264933595545776) (lf 981901273039798324) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 14832804045) (lf 138004682342412) (lf 14832804045) (lf 14832804045)) (node (lf 3440925) (lf 8560226073697495678984) (lf 3440925) (lf 3440925))) (node (node (lf 15100813457) (lf 8265060165114212745244) (lf 15100813457) (lf 15100813457)) (node (lf 127007486189767) (lf 1117015860944044086) (lf 127007486189767) (lf 127007486189767)) (node (lf 9003074083391570215076) (lf 1130517866685792292) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195211) (lf 882806691430170636) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9463472261) (lf 3383707) (lf 8560027928508030550048) (lf 9463472261)) (node (lf 8707709976289488486564) (lf 125358553464916) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886822541) (lf 981894677043822664) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056439) (lf 1130517868430622782) (lf 2056439) (lf 2056439))) (node (node (lf 1140957193) (lf 102258474139659) (lf 999900283486847014) (lf 1140957193)) (node (lf 102816351084699) (lf 9150566939844758159404) (lf 102816351084699) (lf 102816351084699)) (node (lf 117112149942421) (lf 1130493675550572552) (lf 117112149942421) (lf 117112149942421)) (node (lf 210014640521278) (lf 5903624711100845686792) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 119857237680266) (lf 125354795368476) (lf 1071967774739873854) (lf 119857237680266)) (node (lf 13624729795) (lf 1117018059967332404) (lf 13624729795) (lf 13624729795)) (node (lf 53332690018385) (lf 1130496975293464602) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162411) (lf 7453151215494289850380) (lf 3162411) (lf 3162411))) (node (node (lf 12013887651) (lf 11543167020) (lf 12013887651) (lf 12013887651)) (node (lf 57729259986953) (lf 7822320309438543102010) (lf 57729259986953) (lf 57729259986953)) (node (lf 8781695141208057757862) (lf 1130512369261789222) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3227993) (lf 1044912086343942156) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1188989884648439812) (lf 864776894657298443) (lf 101165807894560) (lf 1188989884648439812)) (node (lf 11745452199) (lf 15435907174) (lf 11745452199) (lf 11745452199)) (node (lf 16040730831) (lf 981896876067078220) (lf 16040730831) (lf 16040730831)) (node (lf 2040053) (lf 1103509465208782916) (lf 2040053) (lf 2040053))) (node (node (lf 14026940553) (lf 900822189384204346) (lf 855777393594843178) (lf 14026940553)) (node (lf 4362592311) (lf 136347495350324) (lf 4362592311) (lf 4362592311)) (node (lf 66526963769429) (lf 1103496267042521096) (lf 66526963769429) (lf 66526963769429)) (node (lf 3449251) (lf 1071947979906400264) (lf 3449251) (lf 3449251))) (node (node (lf 103914386186389) (lf 1026906483658752028) (lf 936856480538820676) (lf 103914386186389)) (node (lf 97926681115941660810297348) (lf 981890277923356726) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153045214564941984) (lf 1103478676466827296) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3506485) (lf 6051252709085342334988) (lf 3506485) (lf 3506485))) (node (node (lf 56628540203047) (lf 14227767348) (lf 56628540203047) (lf 56628540203047)) (node (lf 128106595147913) (lf 9150593969139103825978) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835916005) (lf 1103490771766001706) (lf 136904835916005) (lf 136904835916005)) (node (lf 3490145) (lf 720657310145576980) (lf 3490145) (lf 3490145)))) (node (node (node (lf 80999653353768227677749252) (lf 1138742) (lf 8560226086891635212320) (lf 80999653353768227677749252)) (node (lf 864788446912544912) (lf 1008900880973873196) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085573325) (lf 9150593983432754987092) (lf 123709085573325) (lf 123709085573325)) (node (lf 1693419988264583272) (lf 1130517869235929162) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10182981059645083369476) (lf 1116998270033264704) (lf 891817192172601406) (lf 10182981059645083369476)) (node (lf 175926223028256) (lf 1035933474257109044) (lf 175926223028256) (lf 175926223028256)) (node (lf 122610245066955) (lf 1130494775330652172) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211535) (lf 8560145008904202862600) (lf 3211535) (lf 3211535))) (node (node (lf 53328528793629) (lf 7822257242551085383708) (lf 130855843070032) (lf 53328528793629)) (node (lf 125908377182341) (lf 112157300195382) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876069) (lf 1130525562998865952) (lf 1876069) (lf 1876069)) (node (lf 3440961) (lf 8191093036038052151308) (lf 3440961) (lf 3440961))) (node (node (lf 90068884532267569981440010) (lf 868406) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99739700883462732043010058) (lf 8486421113790339317824) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906676941) (lf 1130512369932877872) (lf 15906676941) (lf 15906676941)) (node (lf 3441003) (lf 6493974574551758274586) (lf 3441003) (lf 3441003)))))) (node (node (node (node (node (lf 286725) (lf 3375473) (lf 720660608680460314) (lf 286725)) (node (lf 783720904639398026) (lf 119859250413626) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8043708269824413548682) (lf 8412670166292385923136) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040902830) (lf 1130517867491098672) (lf 16040902830) (lf 16040902830))) (node (node (lf 95118293082253) (lf 13422911560) (lf 7305676355290286866468) (lf 95118293082253)) (node (lf 1466419) (lf 7084387488397454164012) (lf 1466419) (lf 1466419)) (node (lf 123709085524113) (lf 1008926170412744794) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303956185273) (lf 134706147967050) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 117108525670533) (lf 981901276328181844) (lf 891820490707484740) (lf 117108525670533)) (node (lf 106115691389089) (lf 981894675969933364) (lf 106115691389089) (lf 106115691389089)) (node (lf 9224371956933029675162) (lf 1130507969470382092) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178773) (lf 8191237149027105013768) (lf 3178773) (lf 3178773))) (node (node (lf 10625756967207516225564) (lf 7379562406379015110684) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8412670172895966150788) (lf 1035944469373550646) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13134604255219358924836) (lf 1130494776941264932) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3178821) (lf 7305676342096147333132) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1089541) (lf 3539321) (lf 8560145018799807512602) (lf 1089541)) (node (lf 95119232770189) (lf 123158724870216) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323595) (lf 1116998268758081600) (lf 130306155323595) (lf 130306155323595)) (node (lf 974931) (lf 138002669437008) (lf 974931) (lf 974931))) (node (node (lf 647199) (lf 1116987274916986924) (lf 8191291207615796346916) (lf 647199)) (node (lf 16711688377) (lf 8265060173910305767468) (lf 16711688377) (lf 16711688377)) (node (lf 1728707) (lf 138001997799494) (lf 1728707) (lf 1728707)) (node (lf 2105533) (lf 5460866824533992112136) (lf 2105533) (lf 2105533))) (node (node (lf 32437539397651) (lf 136347495776267) (lf 130857454469224) (lf 32437539397651)) (node (lf 1597507) (lf 1117009263874179124) (lf 1597507) (lf 1597507)) (node (lf 6510338127) (lf 1103478675661520916) (lf 6510338127) (lf 6510338127)) (node (lf 3211553) (lf 1071984263790657544) (lf 3211553) (lf 3211553))) (node (node (lf 2885984291) (lf 8486457122796149047324) (lf 2885984291) (lf 2885984291)) (node (lf 1035941177416278210) (lf 136347495776310) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 65427854647335) (lf 134706147655716) (lf 65427854647335) (lf 65427854647335)) (node (lf 3178833) (lf 7453340366678639755276) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11074117765) (lf 3539327) (lf 765699903489130528) (lf 11074117765)) (node (lf 1433647) (lf 125358956118106) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898083468) (lf 8486529204579442917448) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056403) (lf 1103509464806129726) (lf 2056403) (lf 2056403))) (node (node (lf 3288473609) (lf 116557561364534) (lf 7674728331454972461094) (lf 3288473609)) (node (lf 9224227823600260169882) (lf 1116987273641803820) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9003002017000365523092) (lf 1130500272620437512) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303889002688) (lf 7674539163777948139528) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 18143888236557) (lf 7379472334386467536924) (lf 999903577189843006) (lf 18143888236557)) (node (lf 8338874188302428700867) (lf 918836583665713206) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401457315872) (lf 1130511268944838682) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3457325) (lf 1071938084570038284) (lf 3457325) (lf 3457325))) (node (node (lf 10773132750418740527108) (lf 119858310889516) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 48933166948361) (lf 9150485882748046737466) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274597) (lf 134701315194918) (lf 7047274597) (lf 7047274597)) (node (lf 3440987) (lf 7010456383720266088468) (lf 3440987) (lf 3440987)))) (node (node (node (lf 106507) (lf 981870486713761803) (lf 7674728328156437577760) (lf 106507)) (node (lf 16040583343) (lf 954857684640104492) (lf 16040583343) (lf 16040583343)) (node (lf 16040714439) (lf 9150611993433217990732) (lf 16040714439) (lf 16040714439)) (node (lf 8121147495) (lf 1103496271203270726) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812111379) (lf 1026922978950807610) (lf 936849889374634032) (lf 1812111379)) (node (lf 4228309023) (lf 981886979388424244) (lf 4228309023) (lf 4228309023)) (node (lf 1549304248956297288) (lf 1130525561388253192) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3211529) (lf 882806691161735176) (lf 3211529) (lf 3211529))) (node (node (lf 8117414157133615939732) (lf 900805692213346332) (lf 8560289157077627813956) (lf 8117414157133615939732)) (node (lf 125907840311491) (lf 954873077803057206) (lf 125907840311491) (lf 125907840311491)) (node (lf 6913040483) (lf 1130507970812559392) (lf 6913040483) (lf 6913040483)) (node (lf 3522871) (lf 7305631306099873546252) (lf 3522871) (lf 3522871))) (node (node (lf 11678310562) (lf 868404) (lf 11678310562) (lf 11678310562)) (node (lf 1044949476249747652) (lf 7822320312737077985344) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136355080093924) (lf 1130525563669954602) (lf 136355080093924) (lf 136355080093924)) (node (lf 3457381) (lf 765693306419363860) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548875) (lf 3482023) (lf 7010528444612839030810) (lf 548875)) (node (lf 1417261) (lf 136351925076026) (lf 1417261) (lf 1417261)) (node (lf 981897982089117834) (lf 8265123235300205346880) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131407076245678) (lf 1103509463866605616) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 112710479093893) (lf 15436177510) (lf 828759099465662500) (lf 112710479093893)) (node (lf 3557187603) (lf 8412553061706957799468) (lf 3557187603) (lf 3557187603)) (node (lf 1008921229322190992) (lf 1035947768177016922) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1121531563521933496) (lf 1103509466014089296) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1515669) (lf 1008926169741606923) (lf 130855038550084) (lf 1515669)) (node (lf 141300197744801) (lf 954875276826345524) (lf 141300197744801) (lf 141300197744801)) (node (lf 15101305051) (lf 1130514566540247052) (lf 15101305051) (lf 15101305051)) (node (lf 3326229) (lf 8191246156226359771144) (lf 3326229) (lf 3326229))) (node (node (lf 10805813393) (lf 864776897476165660) (lf 10805813393) (lf 10805813393)) (node (lf 12027628456416746422278) (lf 1026940568519524406) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 130307766132933) (lf 1103486373316771876) (lf 130307766132933) (lf 130307766132933)) (node (lf 3162439) (lf 828759097855049740) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630585349) (lf 3391869) (lf 7674755346455666966554) (lf 4630585349)) (node (lf 97318390243469) (lf 116561923440716) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713566560397) (lf 9150503904843137646664) (lf 112713566560397) (lf 112713566560397)) (node (lf 679987) (lf 134705745166440) (lf 679987) (lf 679987))) (node (node (lf 1433745) (lf 116557561364532) (lf 828759099599880230) (lf 1433745)) (node (lf 1414164371814629418) (lf 8265096202707324796972) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 46734814781461) (lf 1130480481410842632) (lf 46734814781461) (lf 46734814781461)) (node (lf 1941725) (lf 6272523563778688778248) (lf 1941725) (lf 1941725))) (node (node (lf 50031738707987) (lf 10469425180) (lf 7674737351848366751806) (lf 50031738707987)) (node (lf 5033746499) (lf 119853881704500) (lf 5033746499) (lf 5033746499)) (node (lf 12913153249393756454942) (lf 1130517865612050452) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227941) (lf 6124985642184786214924) (lf 3227941) (lf 3227941))) (node (node (lf 11208532131) (lf 8412724189696705167388) (lf 11208532131) (lf 11208532131)) (node (lf 57729259987013) (lf 8043645209526441345082) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407277777095) (lf 1130500274633703462) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391829) (lf 7453376395475658784780) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221798021) (lf 774704900767711243) (lf 792721501253402656) (lf 13221798021)) (node (lf 3154468903) (lf 125359358771296) (lf 3154468903) (lf 3154468903)) (node (lf 6376005711) (lf 9150620998433449492552) (lf 6376005711) (lf 6376005711)) (node (lf 1728691) (lf 1130512371275055172) (lf 1728691) (lf 1728691))) (node (node (lf 5436219409) (lf 7113981963) (lf 7010555475006696325162) (lf 5436219409)) (node (lf 12953559213) (lf 112155286749236) (lf 12953559213) (lf 12953559213)) (node (lf 1728711) (lf 1130507969201946632) (lf 1728711) (lf 1728711)) (node (lf 3227907) (lf 7305631303900850290696) (lf 3227907) (lf 3227907))) (node (node (lf 1279039888305635340) (lf 85765531271196) (lf 1071978769856315454) (lf 1279039888305635340)) (node (lf 46734412161093) (lf 1026922976333217846) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345490641) (lf 137999044771866) (lf 141302345490641) (lf 141302345490641)) (node (lf 3244337) (lf 828747003226963980) (lf 3244337) (lf 3244337))) (node (node (lf 94569074278532) (lf 11543593004) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729796874249) (lf 8043735281518988918842) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274569) (lf 138004682555430) (lf 7047274569) (lf 7047274569)) (node (lf 3162463) (lf 1071941383641841684) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1155211) (lf 85769020735499) (lf 7674737335355692335136) (lf 1155211)) (node (lf 35737416605713) (lf 94565113954348) (lf 35737416605713) (lf 35737416605713)) (node (lf 5436465225) (lf 8412697198885266473044) (lf 5436465225) (lf 5436465225)) (node (lf 7986798647) (lf 1103503967784779846) (lf 7986798647) (lf 7986798647))) (node (node (lf 29139004465171) (lf 954868683447631936) (lf 855780692129726512) (lf 29139004465171)) (node (lf 12886466746) (lf 1116994970222805044) (lf 12886466746) (lf 12886466746)) (node (lf 52232909840411) (lf 138004682309640) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326217) (lf 101164197281800) (lf 3326217) (lf 3326217))) (node (node (lf 2214846491) (lf 1026906483658768412) (lf 1071971073811677254) (lf 2214846491)) (node (lf 112713432342661) (lf 109958276907062) (lf 112713432342661) (lf 112713432342661)) (node (lf 7181459523) (lf 1130512368859136032) (lf 7181459523) (lf 7181459523)) (node (lf 3473723) (lf 8560009903114404757516) (lf 3473723) (lf 3473723))) (node (node (lf 126455515504802) (lf 13422362678) (lf 126455515504802) (lf 126455515504802)) (node (lf 1044949476249747592) (lf 8486403099391829803072) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136355080077512) (lf 101166881873968) (lf 136355080077512) (lf 136355080077512)) (node (lf 3408231) (lf 101165002588180) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424627) (lf 855785094605422618) (lf 77978150488493595035746308)) (node (lf 26941055082509) (lf 119859653066816) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 9150566950839874437184) (lf 42336231399437) (lf 42336231399437)) (node (lf 24696717360) (lf 134702926594110) (lf 24696717360) (lf 24696717360))) (node (node (lf 7526974222789667537028) (lf 94567328546860) (lf 792723700276658212) (lf 7526974222789667537028)) (node (lf 1387172460461703204) (lf 864785693569187884) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6107603027) (lf 1026943867457142880) (lf 6107603027) (lf 6107603027)) (node (lf 3113076) (lf 134705744511064) (lf 3113076) (lf 3113076))) (node (node (lf 10805747849) (lf 1117012562409111559) (lf 936859785516154954) (lf 10805747849)) (node (lf 141300197695665) (lf 1035940071326974004) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101305045) (lf 1130525561656688652) (lf 15101305045) (lf 15101305045)) (node (lf 3277083) (lf 8560199052099731406856) (lf 3277083) (lf 3277083))) (node (node (lf 123705863938193) (lf 8265042150715703230492) (lf 123705863938193) (lf 123705863938193)) (node (lf 12027736546106338197510) (lf 1026943867054456886) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9003074085041039229124) (lf 1103492970386636836) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3293511) (lf 792710506137124876) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483200005) (lf 3506557) (lf 7453223284083444187168) (lf 2483200005)) (node (lf 103915460010125) (lf 136353133035596) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510062301325) (lf 954873079279550536) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007267) (lf 1130512370872401982) (lf 2007267) (lf 2007267))) (node (node (lf 1695919) (lf 136347495333899) (lf 909828290939273254) (lf 1695919)) (node (lf 105015911276715) (lf 8412697176895033917484) (lf 105015911276715) (lf 105015911276715)) (node (lf 102762974708232082422267924) (lf 1103469878763061256) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7986733119) (lf 630578720528236552) (lf 7986733119) (lf 7986733119))) (node (node (lf 85232590957989897410068490) (lf 116558702215196) (lf 7674755366246876266558) (lf 85232590957989897410068490)) (node (lf 13624713411) (lf 123152416636980) (lf 13624713411) (lf 13624713411)) (node (lf 14967070927) (lf 1130491477735243802) (lf 14967070927) (lf 14967070927)) (node (lf 3260711) (lf 7010429357724455305228) (lf 3260711) (lf 3260711))) (node (node (lf 11476983971) (lf 9150611967044938924060) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453641) (lf 864793390150582330) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407143297191) (lf 1103489671985922086) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539285) (lf 8191264172823892541452) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1188959098322862084) (lf 85765531074571) (lf 891813892027105312) (lf 1188959098322862084)) (node (lf 11879702695) (lf 126459138850916) (lf 11879702695) (lf 11879702695)) (node (lf 14027448523) (lf 9150539935839179931724) (lf 14027448523) (lf 14027448523)) (node (lf 958565) (lf 138001863344196) (lf 958565) (lf 958565))) (node (node (lf 14026940557) (lf 136348770959414) (lf 855785095679164458) (lf 14026940557)) (node (lf 1564735) (lf 125351036895284) (lf 1564735) (lf 1564735)) (node (lf 2023623) (lf 1130512367248523272) (lf 2023623) (lf 2023623)) (node (lf 3318163) (lf 6272631650169745866760) (lf 3318163) (lf 3318163))) (node (node (lf 88521223397517) (lf 954848888547082268) (lf 8560181070686570725444) (lf 88521223397517)) (node (lf 46734412128261) (lf 900825483422728246) (lf 46734412128261) (lf 46734412128261)) (node (lf 141302345375905) (lf 1103472079396962336) (lf 141302345375905) (lf 141302345375905)) (node (lf 3391797) (lf 7674539165976971395084) (lf 3391797) (lf 3391797))) (node (node (lf 1026915284114751620) (lf 12885426228) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 110514274869385) (lf 8486484160886587736122) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500738633) (lf 1130507971483648042) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342687) (lf 7010483405318030360596) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1155085) (lf 425995) (lf 909815091565248544) (lf 1155085)) (node (lf 11215908654132681342992) (lf 900814488306368556) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6510223433) (lf 8412724220483030745172) (lf 6510223433) (lf 6510223433)) (node (lf 2039929) (lf 134706147934278) (lf 2039929) (lf 2039929))) (node (node (lf 46732801122309) (lf 1008911876090232843) (lf 1071967773800349744) (lf 46732801122309)) (node (lf 1581121) (lf 981890277923356724) (lf 1581121) (lf 1581121)) (node (lf 1558295504352788506) (lf 1130488178260787212) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260685) (lf 7305766411889671651336) (lf 3260685) (lf 3260685))) (node (node (lf 6375596059) (lf 7084387479601361141788) (lf 8560226109981379395658) (lf 6375596059)) (node (lf 125908377247941) (lf 1008918473160097846) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789603) (lf 134700912541728) (lf 15369789603) (lf 15369789603)) (node (lf 3350935) (lf 7305649320498383061004) (lf 3350935) (lf 3350935))) (node (node (lf 32438747488291) (lf 15033172022) (lf 32438747488291) (lf 32438747488291)) (node (lf 58829979623499) (lf 8043699256020504772672) (lf 58829979623499) (lf 58829979623499)) (node (lf 199018785882154) (lf 1103489672657010736) (lf 199018785882154) (lf 199018785882154)) (node (lf 3228009) (lf 7674755343157132083220) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1335435) (lf 3424633) (lf 7453340374375221149722) (lf 1335435)) (node (lf 1351106279510409228) (lf 12885770304) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1495237412451287052) (lf 9150593972437638709312) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 958563) (lf 134703463465030) (lf 958563) (lf 958563))) (node (node (lf 253969) (lf 864785690750451723) (lf 7674728330355460833316) (lf 253969)) (node (lf 11437512784544503578662) (lf 8043681230626878980140) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1745107) (lf 9150621013826612281444) (lf 1745107) (lf 1745107)) (node (lf 2056381) (lf 138004683014238) (lf 2056381) (lf 2056381))) (node (node (lf 101165808386184) (lf 1117015860944044039) (lf 1044949475108126800) (lf 101165808386184)) (node (lf 9445602264933595545760) (lf 1008922871206674484) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 14832803997) (lf 1130488178797658132) (lf 14832803997) (lf 14832803997)) (node (lf 3473693) (lf 1071971069650927624) (lf 3473693) (lf 3473693))) (node (node (lf 15101075617) (lf 8412634117704157593628) (lf 15101075617) (lf 15101075617)) (node (lf 15503794375) (lf 1035953265466703926) (lf 15503794375) (lf 15503794375)) (node (lf 9003074085041038983332) (lf 134701180977188) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3375437) (lf 909828289194442764) (lf 3375437) (lf 3375437)))) (node (node (node (lf 10000343173) (lf 3408255) (lf 828753601639006240) (lf 10000343173)) (node (lf 8707655931444491223180) (lf 126458065109076) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898132676) (lf 9150566955237920948296) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023651) (lf 104461457096766) (lf 2023651) (lf 2023651))) (node (node (lf 2214731789) (lf 105557411676171) (lf 1044936279760633894) (lf 2214731789)) (node (lf 9224227824150620029098) (lf 8486511174787770613804) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 121510330671253) (lf 1103473177297993736) (lf 121510330671253) (lf 121510330671253)) (node (lf 25636356158) (lf 666607517547266056) (lf 25636356158) (lf 25636356158))) (node (node (lf 981886983818403978) (lf 126454307012636) (lf 936853182003937342) (lf 981886983818403978)) (node (lf 14161600707) (lf 126450951569460) (lf 14161600707) (lf 14161600707)) (node (lf 53332690018337) (lf 1130500273828397082) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195179) (lf 7674512144379207122956) (lf 3195179) (lf 3195179))) (node (node (lf 15235113123) (lf 102266124582956) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852101) (lf 8043681238323460374586) (lf 48933703852101) (lf 48933703852101)) (node (lf 9076843046387410583718) (lf 1103492970520854566) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3277145) (lf 130851279667212) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1188989885118226438) (lf 864776899690758172) (lf 7674701306558673305632) (lf 1188989885118226438)) (node (lf 12819226795) (lf 136354877866086) (lf 12819226795) (lf 12819226795)) (node (lf 13893198023) (lf 9150566957436944203852) (lf 13893198023) (lf 13893198023)) (node (lf 2007269) (lf 1130531062973005892) (lf 2007269) (lf 2007269))) (node (node (lf 11879587985) (lf 918836583665713163) (lf 8191210146121038413866) (lf 11879587985)) (node (lf 4362592303) (lf 864793387331960884) (lf 4362592303) (lf 4362592303)) (node (lf 66526426865737) (lf 1130517864806744072) (lf 66526426865737) (lf 66526426865737)) (node (lf 3482023) (lf 6494019600652427411464) (lf 3482023) (lf 3482023))) (node (node (lf 88521223348365) (lf 1035913683047710748) (lf 8191291225207982391364) (lf 88521223348365)) (node (lf 97926681115943860034904068) (lf 1008911876090232886) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9445746397716005126304) (lf 1130500274231050272) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3522869) (lf 6493974566855176880140) (lf 3522869) (lf 3522869))) (node (node (lf 10846928735012479320070) (lf 14630469684) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 128107132035269) (lf 9150611983537613340730) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108608659657) (lf 1130512369530224682) (lf 128108608659657) (lf 128108608659657)) (node (lf 3514795) (lf 8191075026037589147668) (lf 3514795) (lf 3514795)))) (node (node (node (lf 81000833945388945089052676) (lf 12482723851) (lf 130852621844512) (lf 81000833945388945089052676)) (node (lf 105564995961004) (lf 1026915279751790636) (lf 105564995961004) (lf 105564995961004)) (node (lf 123709085573321) (lf 1026937270387376212) (lf 123709085573321) (lf 123709085573321)) (node (lf 1693419988264583256) (lf 134703731114058) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10182981059645553156100) (lf 981896874993221643) (lf 909831590682116158) (lf 10182981059645553156100)) (node (lf 1441187619047604256) (lf 105560230330420) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 122610245066907) (lf 1130496974353940492) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244303) (lf 7305793433487435923464) (lf 3244303) (lf 3244303))) (node (node (lf 35736342732817) (lf 8043618171436002656284) (lf 8560289163674697580624) (lf 35736342732817)) (node (lf 8412670172896167502018) (lf 1117004865827602486) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 57731139018789) (lf 1103509462792863776) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473729) (lf 8560027917512914272268) (lf 3473729) (lf 3473729))) (node (node (lf 96218878664867) (lf 16643981366) (lf 96218878664867) (lf 96218878664867)) (node (lf 113813212455107) (lf 918839884214009920) (lf 113813212455107) (lf 113813212455107)) (node (lf 15906676909) (lf 1103492971191943216) (lf 15906676909) (lf 15906676909)) (node (lf 3457387) (lf 828750302701420570) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 548869) (lf 3408241) (lf 1071944682579427354) (lf 548869)) (node (lf 837765199746654346) (lf 123157785346106) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 927853687049044106) (lf 8486457142587358347328) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131407076245678) (lf 134701986283568) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 112710479126669) (lf 13690830859) (lf 7674611236765148987428) (lf 112710479126669)) (node (lf 3691421747) (lf 7379535393577343860780) (lf 3691421747) (lf 3691421747)) (node (lf 1008921229322191048) (lf 9150593986731289870426) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1153058410315284712) (lf 138004682850378) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 116558702747780) (lf 116555346771979) (lf 909834889216999492) (lf 116558702747780)) (node (lf 141300197744825) (lf 1008916274136809524) (lf 141300197744825) (lf 141300197744825)) (node (lf 9224371956933029609626) (lf 1103490769752735756) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195157) (lf 8560172030501967134728) (lf 3195157) (lf 3195157))) (node (node (lf 87046201075363972919820304) (lf 7822284264148849655836) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8412670172896167501956) (lf 116555346772022) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 128108474425541) (lf 1103475378200330276) (lf 128108474425541) (lf 128108474425541)) (node (lf 3195205) (lf 7453250294686092181516) (lf 3195205) (lf 3195205)))) (node (node (node (lf 872488965) (lf 3187075) (lf 1071961175254089754) (lf 872488965)) (node (lf 103915460059277) (lf 125357748158536) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724082829) (lf 7822338331533634011208) (lf 114912724082829) (lf 114912724082829)) (node (lf 974899) (lf 16443179096) (lf 974899) (lf 974899))) (node (node (lf 647215) (lf 9328574516) (lf 8560226089090658467876) (lf 647215)) (node (lf 16644571321) (lf 918828889097732140) (lf 16644571321) (lf 16644571321)) (node (lf 14698569923) (lf 138002668888144) (lf 14698569923) (lf 14698569923)) (node (lf 2007277) (lf 5682227753418909384712) (lf 2007277) (lf 2007277))) (node (node (lf 50029725442067) (lf 136348770959466) (lf 7305793463174249873470) (lf 50029725442067)) (node (lf 4765294659) (lf 1008926169741606964) (lf 4765294659) (lf 4765294659)) (node (lf 6510338079) (lf 134702523645972) (lf 6510338079) (lf 6510338079)) (node (lf 3244321) (lf 5682263784414951669772) (lf 3244321) (lf 3244321))) (node (node (lf 2886000675) (lf 954848890023739420) (lf 2886000675) (lf 2886000675)) (node (lf 1646665) (lf 7379562422871689527354) (lf 1646665) (lf 1646665)) (node (lf 13208400238713586335814) (lf 138004682539044) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 3244369) (lf 855760900920426508) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221601413) (lf 105562444922887) (lf 8560054950105794822176) (lf 13221601413)) (node (lf 3288719403) (lf 126458467762266) (lf 3288719403) (lf 3288719403)) (node (lf 1695823) (lf 1026930673317609544) (lf 1695823) (lf 1695823)) (node (lf 2056371) (lf 1130531062570352702) (lf 2056371) (lf 2056371))) (node (node (lf 5435957257) (lf 119856096297014) (lf 1071967773129261094) (lf 5435957257)) (node (lf 12953559227) (lf 102258474139700) (lf 12953559227) (lf 12953559227)) (node (lf 1098999269653250196) (lf 134702523547656) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3162371) (lf 8559982879317617229832) (lf 3162371) (lf 3162371))) (node (node (lf 15944730714125) (lf 8486276978811053899804) (lf 1044939574134636606) (lf 15944730714125)) (node (lf 1613893) (lf 954865381221548086) (lf 1613893) (lf 1613893)) (node (lf 1585320401457250336) (lf 1130512368456482842) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3522861) (lf 6051225687487578062860) (lf 3522861) (lf 3522861))) (node (node (lf 10773348923200854310916) (lf 123156845821996) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259970569) (lf 8043699252721969889338) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755045) (lf 1130525563401519142) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473755) (lf 7305604288900155785236) (lf 3473755) (lf 3473755)))) (node (node (node (lf 221195) (lf 981870490002604060) (lf 882793493800976416) (lf 221195)) (node (lf 8781505959783715651750) (lf 981879282806980652) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040845519) (lf 9150621000632472748108) (lf 16040845519) (lf 16040845519)) (node (lf 8121147447) (lf 1130517868967493702) (lf 8121147447) (lf 8121147447))) (node (node (lf 3422773267) (lf 102261695397899) (lf 101166881636400) (lf 3422773267)) (node (lf 96111964126363120197550110) (lf 1008908577555300404) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12691900407449987481672) (lf 1103509461182251016) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3227913) (lf 891813890416492552) (lf 3227913) (lf 3227913))) (node (node (lf 8117414157133615939724) (lf 918820090991263772) (lf 936857580050448454) (lf 8117414157133615939724)) (node (lf 125908377182403) (lf 981894675969933366) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181475939) (lf 1103489671583268896) (lf 7181475939) (lf 7181475939)) (node (lf 3359035) (lf 7453205258689818394636) (lf 3359035) (lf 3359035))) (node (node (lf 126455515504802) (lf 16643981364) (lf 126455515504802) (lf 126455515504802)) (node (lf 936859236700815496) (lf 8043681241621995257920) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 128108541542600) (lf 1103509463463952426) (lf 128108541542600) (lf 128108541542600)) (node (lf 3506533) (lf 792714904183635988) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 286739) (lf 3506545) (lf 7674611231267590848538) (lf 286739)) (node (lf 26941055131685) (lf 109964048269376) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 8412697187890150195264) (lf 1679437) (lf 1679437)) (node (lf 7047094321) (lf 130853695823920) (lf 7047094321) (lf 7047094321))) (node (node (lf 112711552835717) (lf 16643981319) (lf 7010555471708161441828) (lf 112711552835717)) (node (lf 3959873587) (lf 837764095804915756) (lf 3959873587) (lf 3959873587)) (node (lf 1008921229322158224) (lf 9150621008329054142554) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1153058410180968632) (lf 134706148016208) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1319049) (lf 1008926172627337306) (lf 936857586492899398) (lf 1319049)) (node (lf 106115557171377) (lf 981896874993221684) (lf 106115557171377) (lf 106115557171377)) (node (lf 14832853205) (lf 936825696159399948) (lf 14832853205) (lf 14832853205)) (node (lf 3162395) (lf 8560181037701221892104) (lf 3162395) (lf 3162395))) (node (node (lf 12953329821) (lf 9150449837458353291292) (lf 12953329821) (lf 12953329821)) (node (lf 98531217785703672605851654) (lf 1035947767908483126) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307766132901) (lf 1130507971080994852) (lf 130307766132901) (lf 130307766132901)) (node (lf 3211591) (lf 7010555458514021908492) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1409392645) (lf 3416479) (lf 8560226083593100328986) (lf 1409392645)) (node (lf 130304007577765) (lf 119860458373196) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886871693) (lf 8043735289215570313288) (lf 130305886871693) (lf 130305886871693)) (node (lf 13651122103079349665842) (lf 16846274744) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1695889) (lf 119852807651339) (lf 855785095410728998) (lf 1695889)) (node (lf 1414164371814629402) (lf 954857686116761644) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 48933972254741) (lf 1103463281693196296) (lf 48933972254741) (lf 48933972254741)) (node (lf 1941693) (lf 6493884492663606050824) (lf 1941693) (lf 1941693))) (node (node (lf 85231410240267290920763402) (lf 102265050841116) (lf 891817185730150462) (lf 85231410240267290920763402)) (node (lf 6644359235) (lf 1117012562409111604) (lf 6644359235) (lf 6644359235)) (node (lf 15101321435) (lf 1103509461987557396) (lf 15101321435) (lf 15101321435)) (node (lf 3162407) (lf 6272559594774731063308) (lf 3162407) (lf 3162407))) (node (node (lf 11476967587) (lf 1008892085552283676) (lf 11476967587) (lf 11476967587)) (node (lf 40136939708425) (lf 8265006138411358617658) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407277777063) (lf 134702523793446) (lf 131407277777063) (lf 131407277777063)) (node (lf 3424597) (lf 8560181039900245147660) (lf 3424597) (lf 3424597)))) (node (node (node (lf 73735) (lf 85765396856843) (lf 8560081971703559094304) (lf 73735)) (node (lf 4228243499) (lf 126458870415456) (lf 4228243499) (lf 4228243499)) (node (lf 5302214727) (lf 1117002666804592712) (lf 5302214727) (lf 5302214727)) (node (lf 9224480056518695862450) (lf 1103496271069052996) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 9731940489) (lf 9329000502) (lf 7305703380186586021930) (lf 9731940489)) (node (lf 12953559197) (lf 116553870131252) (lf 12953559197) (lf 12953559197)) (node (lf 16577716423) (lf 1103489669972656136) (lf 16577716423) (lf 16577716423)) (node (lf 3252619) (lf 7674566185375712411656) (lf 3252619) (lf 3252619))) (node (node (lf 1279038238836817932) (lf 837755296490618908) (lf 1071984267414536254) (lf 1279038238836817932)) (node (lf 55530505183301) (lf 1035930175722176566) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025113761) (lf 1130525562596212762) (lf 123710025113761) (lf 123710025113761)) (node (lf 3260721) (lf 7010456379322219577356) (lf 3260721) (lf 3260721))) (node (node (lf 125355869642914) (lf 136350985551916) (lf 125355869642914) (lf 125355869642914)) (node (lf 57730333745161) (lf 8265096210403906191418) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500755017) (lf 1103478677137915946) (lf 66527500755017) (lf 66527500755017)) (node (lf 3211615) (lf 6051252713483388846100) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1269899) (lf 1116978478823964700) (lf 891800693055733792) (lf 1269899)) (node (lf 4362477613) (lf 1116987273641361452) (lf 4362477613) (lf 4362477613)) (node (lf 53331750395977) (lf 8486484175180238897236) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130791) (lf 1130525565549002822) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801122323) (lf 981890277923356679) (lf 8191210149419573297200) (lf 46732801122323)) (node (lf 105565935583406) (lf 900825483422728244) (lf 105565935583406) (lf 105565935583406)) (node (lf 1558297154224275530) (lf 666609718516678668) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178765) (lf 999900281473581064) (lf 3178765) (lf 3178765))) (node (node (lf 4228128799) (lf 1035913683047727132) (lf 999907975236354118) (lf 4228128799)) (node (lf 125908377215173) (lf 1117002666804314166) (lf 125908377215173) (lf 125908377215173)) (node (lf 7181459491) (lf 1130514567882424352) (lf 7181459491) (lf 7181459491)) (node (lf 3506491) (lf 1071944681639903244) (lf 3506491) (lf 3506491))) (node (node (lf 1400875) (lf 13690830902) (lf 1400875) (lf 1400875)) (node (lf 1044949476249731208) (lf 900825485704495168) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 58830516477995) (lf 134702523875376) (lf 58830516477995) (lf 58830516477995)) (node (lf 3424615) (lf 7453340371076686266388) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 936849887898239002) (lf 1138821)) (node (lf 1351106279510458404) (lf 123158187999296) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 44535388872717) (lf 8412724209487914467392) (lf 44535388872717) (lf 44535388872717)) (node (lf 202317119488048) (lf 138001461477438) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 7527046280383705464964) (lf 94561624227851) (lf 8560081973902582349860) (lf 7527046280383705464964)) (node (lf 1387172460461703188) (lf 9150449846254446313516) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 5704933443) (lf 9150612004428334268512) (lf 5704933443) (lf 5704933443)) (node (lf 2105595) (lf 16443621464) (lf 2105595) (lf 2105595))) (node (node (lf 12416458901) (lf 1117012562409111563) (lf 111063023157322) (lf 12416458901)) (node (lf 141300197630113) (lf 112157300195380) (lf 141300197630113) (lf 141300197630113)) (node (lf 15101305037) (lf 1103509461450686476) (lf 15101305037) (lf 15101305037)) (node (lf 3375389) (lf 936823495189987336) (lf 3375389) (lf 3375389))) (node (node (lf 123708011454621) (lf 900805694495195164) (lf 123708011454621) (lf 123708011454621)) (node (lf 13490512067) (lf 1035951066443415606) (lf 13490512067) (lf 13490512067)) (node (lf 9003074085041039229092) (lf 1130514568150859812) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3342663) (lf 8560081960708442816524) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630683653) (lf 3539325) (lf 738678305724858400) (lf 4630683653)) (node (lf 130303739076749) (lf 119860995244116) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323533) (lf 9150539933640156676168) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007251) (lf 1130514569895690302) (lf 2007251) (lf 2007251))) (node (node (lf 113261375783050) (lf 136348770959412) (lf 936849888703545382) (lf 113261375783050)) (node (lf 105015911276699) (lf 8486484153190006341676) (lf 105015911276699) (lf 105015911276699)) (node (lf 12544308434414017740820) (lf 1130491476527284232) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 25636552798) (lf 8559919828922833928200) (lf 25636552798) (lf 25636552798))) (node (node (lf 120409073885339) (lf 119857237147676) (lf 909831584239665214) (lf 120409073885339)) (node (lf 14161584323) (lf 1117015860944044084) (lf 14161584323) (lf 14161584323)) (node (lf 123160269373646) (lf 1130493676758532122) (lf 123160269373646) (lf 123160269373646)) (node (lf 3309863) (lf 7231790286609372577804) (lf 3309863) (lf 3309863))) (node (node (lf 12013854883) (lf 1116978477548781596) (lf 12013854883) (lf 12013854883)) (node (lf 57730333745223) (lf 9150449853951027707962) (lf 57730333745223) (lf 57730333745223)) (node (lf 9076870068535266394310) (lf 1130511269750145062) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178841) (lf 1071967771384430604) (lf 3178841) (lf 3178841)))) (node (node (node (lf 9740205138888510980100) (lf 85771235541020) (lf 909828290536620064) (lf 9740205138888510980100)) (node (lf 12819243183) (lf 15301689444) (lf 12819243183) (lf 12819243183)) (node (lf 14027448519) (lf 8412697194487219961932) (lf 14027448519) (lf 14027448519)) (node (lf 958549) (lf 1103503967650562116) (lf 958549) (lf 958549))) (node (node (lf 10805715081) (lf 864793387331960839) (lf 909828291207708714) (lf 10805715081)) (node (lf 35738356244535) (lf 126450682740788) (lf 35738356244535) (lf 35738356244535)) (node (lf 135254830104774) (lf 1103492968507588616) (lf 135254830104774) (lf 135254830104774)) (node (lf 3350935) (lf 6493992579054663139336) (lf 3350935) (lf 3350935))) (node (node (lf 121506840682651) (lf 981870486713958428) (lf 7674755369545411149892) (lf 121506840682651)) (node (lf 97926090784102505085681668) (lf 918839882200645686) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153045214564942032) (lf 1130494776672829472) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3424565) (lf 693631314334793740) (lf 3424565) (lf 3424565))) (node (node (lf 125355869642884) (lf 13422362676) (lf 125355869642884) (lf 125355869642884)) (node (lf 128107132035271) (lf 981886980462428218) (lf 128107132035271) (lf 128107132035271)) (node (lf 8121032777) (lf 1103489672254357546) (lf 8121032777) (lf 8121032777)) (node (lf 3408225) (lf 7305631310497920057364) (lf 3408225) (lf 3408225)))) (node (node (node (lf 42334217707533) (lf 1138740) (lf 936836689329520672) (lf 42334217707533)) (node (lf 106114751783085) (lf 954857684640120876) (lf 106114751783085) (lf 106114751783085)) (node (lf 101553310987325458780586000) (lf 8486511196778003169364) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 66528440295513) (lf 138004682817606) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10182836931262867980292) (lf 1008911878976176192) (lf 130853695586352) (lf 10182836931262867980292)) (node (lf 35738356162593) (lf 1008911876090232884) (lf 35738356162593) (lf 35738356162593)) (node (lf 122610379350219) (lf 1130491476795719692) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326221) (lf 7674701293364533772296) (lf 3326221) (lf 3326221))) (node (node (lf 6375858207) (lf 7379535384781250838556) (lf 999913472794493008) (lf 6375858207)) (node (lf 117111747289221) (lf 1026932871938015286) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007363) (lf 137999447425056) (lf 15504007363) (lf 15504007363)) (node (lf 3375425) (lf 7674584201973245181964) (lf 3375425) (lf 3375425))) (node (node (lf 58827831894059) (lf 15301640246) (lf 58827831894059) (lf 58827831894059)) (node (lf 58829979639883) (lf 8265060184905422045248) (lf 58829979639883) (lf 58829979639883)) (node (lf 1630361895557480490) (lf 1130511270421233712) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3359083) (lf 8191291198819703324692) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1597579) (lf 3449251) (lf 7674701303260138422298) (lf 1597579)) (node (lf 97318390292645) (lf 136352327729216) (lf 97318390292645) (lf 97318390292645)) (node (lf 1495239061920055308) (lf 1026926275271098432) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 958547) (lf 134703731900490) (lf 958547) (lf 958547))) (node (node (lf 385041) (lf 954857684640038923) (lf 8560172045895129923620) (lf 385041)) (node (lf 1396180759832092722) (lf 8265042159511796252716) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 14698586323) (lf 1117018059967381604) (lf 14698586323) (lf 14698586323)) (node (lf 2105589) (lf 130857453920360) (lf 2105589) (lf 2105589))) (node (node (lf 1269787) (lf 1117015860944044043) (lf 130855843856464) (lf 1269787)) (node (lf 9445602264933595480224) (lf 1026937269984591924) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 14832738461) (lf 1130491477332590612) (lf 14832738461) (lf 14832738461)) (node (lf 3490077) (lf 999873890375893000) (lf 3490077) (lf 3490077))) (node (node (lf 1008911880453062800) (lf 8486421093999130017820) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 13893165251) (lf 125351439925302) (lf 13893165251) (lf 13893165251)) (node (lf 1892455) (lf 1103503965503078436) (lf 1892455) (lf 1892455)) (node (lf 3391821) (lf 936849886958714892) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11074084997) (lf 3441023) (lf 7674593220167616217120) (lf 11074084997)) (node (lf 8707709976289488486540) (lf 14227947604) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8117504253868195217548) (lf 8412724213885960978504) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023635) (lf 138001460691006) (lf 2023635) (lf 2023635))) (node (node (lf 3288473613) (lf 105562444922934) (lf 130854233096230) (lf 3288473613)) (node (lf 9224227824150620029082) (lf 1008900881645305900) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1098999269653364932) (lf 1130494775062216712) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17249018081) (lf 5903651732698609958920) (lf 17249018081) (lf 17249018081))) (node (node (lf 119859250946186) (lf 10469851164) (lf 8191291221909447508030) (lf 119859250946186)) (node (lf 15235342531) (lf 136347495776308) (lf 15235342531) (lf 15235342531)) (node (lf 53332689952801) (lf 134702523695130) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244331) (lf 666609716570521612) (lf 3244331) (lf 3244331))) (node (node (lf 8338730055520019054755) (lf 105564659515436) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729796874309) (lf 8265042167208377647162) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266164902) (lf 1130514568285077542) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3342681) (lf 1071984264059093004) (lf 3342681) (lf 3342681)))) (node (node (node (lf 13490004101) (lf 918820090991050763) (lf 855771896036704288) (lf 13490004101)) (node (lf 16040452267) (lf 16643981418) (lf 16040452267) (lf 16040452267)) (node (lf 14966972619) (lf 1008918473831350348) (lf 14966972619) (lf 14966972619)) (node (lf 2007253) (lf 134706147917892) (lf 2007253) (lf 2007253))) (node (node (lf 14027071633) (lf 981886979388424203) (lf 1071967773397696554) (lf 14027071633)) (node (lf 4228341815) (lf 900822184887795764) (lf 4228341815) (lf 4228341815)) (node (lf 66526963769417) (lf 134699301928968) (lf 66526963769417) (lf 66526963769417)) (node (lf 3547567) (lf 765686709349597192) (lf 3547567) (lf 3547567))) (node (node (lf 121506572181645) (lf 1116978477548339228) (lf 8560226106682844512324) (lf 121506572181645)) (node (lf 117111478853827) (lf 1026926274868150326) (lf 117111478853827) (lf 117111478853827)) (node (lf 1153045214564843680) (lf 101165808132128) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3359031) (lf 828750301761896460) (lf 3359031) (lf 3359031))) (node (node (lf 10847144907794593103878) (lf 15033172020) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912455598217) (lf 1035930175990972474) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835915977) (lf 1130514568553513002) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375461) (lf 738671708655091732) (lf 3375461) (lf 3375461)))) (node (node (node (lf 81000834017446539126980612) (lf 12483387450) (lf 828753601907441700) (lf 81000834017446539126980612)) (node (lf 97318457409680) (lf 1035922479140749356) (lf 97318457409680) (lf 97318457409680)) (node (lf 123709085556937) (lf 9150611997831264501844) (lf 123709085556937) (lf 123709085556937)) (node (lf 1693419988130267224) (lf 138002265997386) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10537312389) (lf 1008918473160097803) (lf 104465953390654) (lf 10537312389)) (node (lf 175926222913568) (lf 1116998268757737524) (lf 175926222913568) (lf 175926222913568)) (node (lf 122610245001371) (lf 1103478675124649996) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260687) (lf 7453367386077380771848) (lf 3260687) (lf 3260687))) (node (node (lf 53330676293661) (lf 8264979100320919928860) (lf 1071978771064275024) (lf 53330676293661)) (node (lf 7822338331541218279556) (lf 981901273039798326) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13134604255219359170628) (lf 1130531060557086752) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3506497) (lf 828753600296828940) (lf 3506497) (lf 3506497))) (node (node (lf 102816082665643) (lf 105565599039546) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410416455883) (lf 9150503900445091135552) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906480301) (lf 1130514568956166192) (lf 15906480301) (lf 15906480301)) (node (lf 3506539) (lf 7010483408616565243930) (lf 3506539) (lf 3506539)))))))
set_option maxRecDepth 524288 in
private def p41522 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe02958c59f072949ce3c6872283af0494236869d0d321a4c0eb92731b024a6c11d825d05e549d612b82f283af075c709830584ae26f20ebc1251b9a11b4106869d0d3209a411d825d249e354c033927503ae03246c083051c5d49d612e92a900da498c22380b683af0924028869324e20bd417641258d26049413082f2824b38bc09292751b010496954846d045a384c9588ced018a08946f58dcd034e01440eb8141252e354c022926300da02541238069041a1a4c93982ed05ea09d493687491d221b2421984270d8e1cec7308e8703f200b4194812500294a46948872ea563075c0a092971aa638bc08d81191b02050c699438b82aa4a5a0ebc38b03ae3602957c5dd03a50e2e1c58ced02f2044c94a438ba55211b41128deb137a09846e681a7045a384c12380690d260bb417a838aa55b209c397528784ae1a4c94382eea55720a438852a988da4a9412b869305de11b494392a58d3a1a64349823f048601c412e92a4a54f090c952c1af0415472e2078691240a10b42138e771cc23a44029844b064e0ea49518e9d08be14dc29c91ca8f1b209c3c652a38896014c0ba92a181521bf4367879107194a7e388929d90521bea94dc69304ae0c24177446d88da38ba94cc72303054a5e3498691027b01bc09e526ba4d605140368d1aa52b1a7434b869305da4a4e179825706454a1636486e300a90c16349830505dd11b623689bd8d260bca236c9bd250a37ac034869d0d361a4c05680b1048a098412b8dcd1c26069c10782111b4e346c022809302820bb417a83051b020e2c6768119249e05921c5c0c924e601440c087230e4e1b2436786f90e5e1b9c05481df00ba01542cf838b08da00b473b8e91238a3982948c8270dc54a3e392928d90521c1a945c40f07f54a2641d8810a50f0c0c71752858d2649de0389276a507109c20451eb80e647aa940c6d50e6d49fe35e85f124f720f493cc82f0ff126f634989bd10e61a444e2869d0d361a5c93c8d530252075c494816702ca49ec93f810d064549fe12b80d304fd49f639b80a90daa1c0293dc69305d949e63498691027d49de12e820683af49d471741cf839e00640eb52758d260c1417652738d261a440b6924d1aa549c613a80a90e9249be41386f8a4db1a4406682750e921b2437c80a90892112c932526b8282050c0a28d331a3649a60218092a4cf1a44229845124cb39dc9028e86a4c71a4c930c0ad05e5497e130925d835a079292dc1ad03cd202e30986dd8dba202a92cc6990c8618cc01f80410b35495e33186b924ab465c33c51c180824702929c0cf00c1494633488398d721b8641c86e1105720ac34a524f8d261a44926c06f027d466e331919a8923137c23a85d709211d9632f83690a3612fa36fc6df0ec948ae9158766a497197c3455249836e06e4327520f859e147c9075247810e1112922c1290295490e40c86e11072490633186ba8eab20bc3aa523f81be067a917c6950a8e48bc416523d8c4a1aea3bfc77f05f548ee8f680228db31f0c36c883d247319ac35d52378dc21ddc17d523585f60a7c3bb875f90761d7a919c54324631eb4917c82f0fad1d5e32f849d0a3a040426046db8eae0bec36d877aa45b20e4915c83b0ea548a614b91ef8d2a47bc3ab522785f61de4912c6d9105a1a5233ec6530cf9488e36092218cb619c4152868a902b205431747af903e1eba90fc7c90fba1dba90ec7ab0f8320ec3e0521b8db61d8c14f52198d260afc16082910409485e38d9215903e1d5a909c51f010e06540b3520f8326021c0b347eb859e1aca195c695105620c437086db0f821fac3f184ef0afe1604312832b007216a40d1920ea423096c102520f892a126c1ab80150f0a209c363520d8d6e184441c883b1009124633c8543103a207c3ec4487890e02bc248520b8cba165435684bea41306c40d791fea40f0afc8ff8071035e0974102455586761552902c07308ba0cec2065203a4063c5c1d98f0a8d1f1afc3475203a3ee3c6c1db8f08a4031afc2f642c38d260b2416151ff8d260b0a8fec0af0a6d47ee338868ca3f30b3435951f787920ec478745b18ce60e922d5c5ab0b62193a8fac0b3004547ce32a858523e31a543f191ef903e20c28f6c1b10366193a8f5c45f081947a63388686a3cf119c05b51e58a2e11028f1c6c10d1d4786337868ca3bf148c2a347cd904e1f328eec5170889476e54b82c9176d47661f18060a3af153c8eac459091d474e2f685e70cde1a2c34b864ea3a3036403051cf87c201828e6c3130501472e1c684770f1a209c3d251c984b2182a2aac07308ba10122a9c6970d3615822a6c5550aa61aca2a5c54d0a961aca8e3ccd909da33928dcc073066a46e28e2c45707a2470e19983a4a36f115c8db51c181b60f7c03051bf8a9e46f622c8536a377115c1ec83a4a373108422a8404a36f0f6424751b58d2a0be4416882f0ef146ce28f82d10d6546c628f86b2a35f0fd427791ad8d2a1f048d5c83b105546a61fa85f4a34f194c33d858110361f8641787e0842f085c8d2c6950e8a203441951a38a2e1aca8d0c3f509e9467e23e8485016d467632986630b7a170c8cdc67b23331ae48cbc819232b20ec41c51938b7a16dc8c8c26303c9463e32986670cf946362508022a31709bc30c5189836a096c0f6518784de085a33cc6530cf14616238847518c1) (q (ReplayFast.packedGroup 6 0xac36693131d151b3602780c7089249f4054859f0df6183441484650d964c2473741f5a77207d49dd826527c107d69dc84ed025a04a40958067009e1a4422993cd27c611ac22d9315274a38dc05d802700e61024206840f064a01f437986f1102e20a436686fb002a07d405453e389da4ee434d86910d324f740398461081210341928335088a01d49f0824504ca4a8c9d253e189da4f749efc4610c114f769878e36a79b4f349ec930f1ba94f366ef8e3704ba26f29dcc4ed0256019c34982ab279a4ee4038934304be082c0d093d91cc64f5c22b8608a7b7035412153d98d2601c412f820b00421a44230840ca7af013c7318e7b1b7e1194063844d04a218349eac59f24f94f3615584ed025204ac033804f0d22114c96b93cb08d6037c22d93d11bbe4f1c03984090176009c05b840f00fa091495d53cb88a613b4033869b0d221a646cb807308c210242068021064a0cd422293cd01a24a8c05b825f1bc1365e02786931bbe39ec038934304be031c6cb52d788a613b4033804f0d224f2c235845b27a2377c6ac93c700e610240618027081e4b5c9e9c2450c114f4622d93cf84be18229e5c45309da019c34d86910d321a4c9e5807308c210242068021064a0cd42228075279a4a8c9e3825f04154a8e03380c7076a4a8a9e6c693048a092c05b820b01a637429e5c04f0d2635bc6ef8e7b018601c49a1825f1b2f082c1da8dbf035e09446cb926f815200ac93753c99a361b5c74853a59c8238ec68284ed27494f1e6f28cfd1bc213b436b8ddea78b0aac09a53c3800e015a9e0ce9d09da49929dfd35d1bba4dec6f553bda7663922932c69124c94eee3488e351c8248142768e36a7734bf42768de4a76f103c20453b5809e02a437e88170f220ebc193838f0b3e07aa9d9c24f1bd54ec601683af00ad4ebe37387a692ef05144bb43f9849e0aac0088013026a0fe40fd53ad87764b4e02792d2a7570e341d78e60a75339dc2278e86a74f1be405453a58dae38da9d1c2f705562a129d0d37d049637529cfd2b91a764e760d3927ca58b1a44228845325894e6e1558bd2a7331a4422884531c6e481471a53979b9a094472452c7a58e3a0293ed27d03bd4e5616d81dc902720bc409862ea7271a4c9c8c2d913d14e3e0d382ab041a07e29bbc2db26ed4e36348869316b60b7c5d65383809e4e0a9c5c6e70e994e261e28e3ea70f030c9c2c04f00b94e0e0158054a703167c306537f9bd6087c6d3537d849e091c6f9537b8b6a18329bcc59f03cd4dde348869305b22d229bac2df11b14dce22880a8a53b0054054929d0d951d063e98740a6df4dbc6a9421f835e087a9b8c0b5091d4dbe1558dea8f13205c3c4536d835e08fa9b5c7750f2d4da603686930442081a9b3c2590c114aee95d80a8a6cb01141129363835e07329b0c6fb01514a7e15580a9253e04ba9afcdd1055637ca9aec0712685087e3498071043e08229add2f7030134760248d1ca6b3013c05d807b00ae4d5e37386f2a6ab01a40fc5339a67202a2996c65326594d4e12b823aa6a30b6417c534f8c4e1aea9a1c69326854d3641e8769905e1da29a5c7a926931dd437b44918cc6148c24852dd80da034c11692dca68f06742b05345903a1dea9a1c1b504b6082a9a0c25503c94cfe33d882d8d2a206c417882ca67b18ec32284d6a67702a4937d26f00ad4ce640186fea66f043499ac10906394cce34d86330c8a1302998c25926254cbe12a925ca65b198c33d52378ac214da3e1c82f0f851d9e91b8766903b207c40e47018e0202a2995c69314164cac16f89faa6574c4499247ad905e1eb2994c65905120a5a993c289055d4c969278d42a6470b7c16c8b60a64316e42de84650c114c7e0fd873f102e1ccc98ed2cd2637167c301531985120a5298bc28f05be0aba934c0d124d14c56132931388b61822383c70710521b92988d30f0249471e8e38cb2a61f09944de530d88ce1822985c45b016d4c261968014a60f033c9414d1f84ca182268ec1ad039933d668f8d1d19e6050c67a4d1d8292051468e4d1f9a3e34d40a38cf6a60b111c304530381524a7439e5301904e1cea97fc03b24a54bf63488ddf240a377297dc69108124bb4207802700f94be640b8732a5ef1c9c373c8170dcd4bd63488cd9240a3352979cdbf240a36ea978c0cd01514bbe41d8766a5db1a440399205081234242138e66a5d703240628cb6a5d320a437851ab8c5e1a548d58810a5cf1b8435d52e58ca61b8492052e3a32a1f7a970ce6709a23a2a944c62f25121f7a96fc0d525bb011404952db90521cf296cc05125994b5e0b68145015201f495dc6f9104e1bba941c06d0076024a381c69d0d36043c08581648daf115494146d58f2e02a436b87028d931cbc39b86c90daa1b8c3ca92ba8d9f1b3c96ac6fd01514b4e05486f90dfa1b2436786e30f224aee95d8058a5a3205c3c852cf80a2014c6dd52cd834e077a941c06d0d224a0a965c32d07294b266ff92051bf54b1e9028e6ea58b351c9028d48a58700fc8ec52c180f609d4378874b90521d2a95fc073257b115405b47518daa1d4295dc007071d4ae603380691a754ade06680c519b949a6036815d24d14ad602a92a9815249be93786e2a50f09840f2471590061c52236c2611379049634e86990d2611b4954806d024a075c1309287047606d410552b387a2) (ReplayFast.packedGroup 6 0x2a437e88170f221bec414873d0e2204b41fc93b327d14fbe09693ef1cb23a1a9f7d343049e019c0b9804f01521bf440b87910df620a439e8711025a0fe49d993e904b24fae9ed838ca7d3013c9f0838d072a0ee42cf860d1d314f8622c84671d214ece02793e8a68705cc09680670d221a4c9f083f100e6117c204840d081e008419a934327624f64104820d24ca1a44902844b1cc24f249d2802d26ae01fa9d8c0730d22117c20683350a6e10241f882d5023e1a7434d869725fa376422583af1bd6378436b93df237e11fc67e816704b2356418f81451ba20bdc4c253438d22117c039840d066a481416a804f27664d0c9ec939727614ece348845f00e6103419283f1009e4bf49f58791102e1bf4054824527be4eca9f6d35d065a4fae027838d0772378a9f4c3b507194f9e2688e62a7cb13446dd53e38d361a4434b84630a6e02dc07080dd0ac14f8609693691d0e4f8426893a8a7c337ac038934305aa4e5c0b98067009e02a437e88170f224f5c9eec4d11ced4f5e19693d727b70ee474c53d7809e0e329bfc6f9104e1b8c9c1937ea6d3119c9b493cd84c618229b4ce5927764da426893c71cc6377422493d11ccd4f1e227844b1bbe4f4473d53bb849609446d6536988ce05cc033804f01521bf440b87910e664da42688ddd27564ede12f9380a757013c3498dbb1bba01c412f820b0342077a9b4c467009e365c1968395071a167c1dc860d04be378a6cbcddf27a2365a72cc46726cd04b60968e591d394a1612993689cb34a140968e5927564e740ba8067277609549e393bb04aa4eda9ddd3d7049e4f349dbd267049e013c05486fd102e1e4437c88270f4a1bbc34892051cee384c9dd80730d224f24748821108aa4edc98f53cda796499c02780a90dfa205c3c886f9104e1e9434892051cee4eec74853ab825a39649e680730d2202d42068335064a0914902926702ea019c02793ab27ae02a29d5c6fd102e1e44933804f275639da9e6c12d279a4e729e5c07327954f360968e59250a05d403382ab279a4f5e05d80c727914f366e681a7049e1a44902807324ce013c05486f90df61bf44138829102e1b8c3d2873d0f2207e49e68e13274a084419a8d1b085a102a9e6c691240a39dc039926727763a449e5c45501c202da9ddc04f076a01cc3488523071a11dc192840f08154a160969285273b049472452859cb24a1405a8245273a094c9dd93c7818a031c9dc86d71c094eee09686911cb24814039840d066a499c0ba8067009e4ec605486f9104e1b8c9d2c04f1cee4ec4730539d825a37aa942ce59025a4e74942935d1bd54e7603980b9018a02ec06393c7016e115470293691a254a1609682d5272e3964933817500ce013c05486f9104e1bbc942531f804e01fa942c07300ce1a443498deb040e082c1068021035e102c6d3840f239600ac03f8d1a9cb313b40968e868d9b02bc14041f5815200ac94286f8825b019c0278691025a07d43668073240a11849ec840d1cde379419a8e59005a0ebc98f8e8b0dae345405d93df048a09641318e0b1b8e08440d381f900b21b9c39f531f80ce013c063844b0c1209141328e4102e64cea366c1f5025a019c0278e810d9a116c9ce824504b2098c132825f1c16371c7208de5018a069c0b993a507ee4c7a9d2c45b2747013c9d1539da6261b360fa8e8100ce013c74580c708921b3405a824504c6099412f8dc71c8237940d3817327451b3636686089b6f1124027832d1b6d4a8e0278db7876a0e3a366c1f51d023a2c36689bd1c811b360fa84651cde0ed419680b30892031c033804f02e61b346f2824f1b4302a437e88170f220e3c367c59f0c091b3602786932686082c6e381af04a249bc6d041f58d9a11ac0fa825f04c6096412280b5016213b40ba80670d224e9490284090dae10842068325273a4ee402786030b3e1b3c9518dba8d9f013c22986cf1b6d4ee606280bb1a0136de02787910e660e3c1d792cd1b6d4e76276817500ce013c9e392fd1bb202ec013845327394e9612f826304b2091405a804f1bbe37fc6df80c525454b4e06284530b424eb2951c1a70c06167c294927c8d9b07d41328245016a02c427686910d9a4eec71b8e3b081a0c9495146cd83ea098c12c8245016a02c4276817500ce1a4436693a5240a1034192833526364b4a9cec3af26754b4e0ba8067273a38147338e51018a114c1d792d2a73b05d4033804f018e1134951939d1b754e960278e7b1b7e031c22681a727474c6c93e46cd83ea097c27681750d9907d630481f509da11849ee41f5a62607d2686cd0d047e4de610893a28de31a7434c869300e2081c10580b7035e4f6a0fac12d03ea093c9ef84ed02ea019c0278e7b018e113405486fd102e1e4439986f10c1a167c9bc8e6326f64b346df5379889a4b5e02783b507251bc603384ed1cf6031c0ba804f089a02a437e88170f221bec414873d0e221be441387a5016602bc2328e63076a4b5c0fc86f1025e4c26008838ca5af013c0d08013034e0e3c9bc8dbe8de3050434d8699041a1bc40498099008e10f2378ce7b089a343403c852308ed07d6276817500ce07d49ec86cda5fa4f2c96b41f58d2639ec6ef844d00e24d0c1058d9703424f5a096c12d025607d4366930f1c811b36033869305563794038934304be4f641058dc71d0206840d782511b42))) (q (ReplayFast.packedGroup 6 0x205c3c88d091b7637dc6df4d099a120ed49f94d0980ce05cc02780a90df620a43cd873d0df2209c371846708c6117c0938d091cc639349cd83fa9a13019c0b9804f01521bf440b87910df620a438881271a120aac984d309026934260338173009e4dfc05447978f2e342496393fd25d94b1e348844d08924b1a9fecd0926ce4e5c0338173009e02a49fe93ff87963a629fec6fb10521c4437c88270dc605cc0938067009e4dfc15593f9826a000c02b53c3809e02a437c88270dc60164002927c9a131e5c6848e3508ca4e72684c797009e049c684844700ce05cc9cb80a9271f1bec414873d0e2205cc033926526fe0fe437d88290f361c440b98447015e02cc093806724ca4dfc1fd82ab081e104420981331cc2346c0a08047012934260b98447016a02cc033869308c211947318dbb04a202a437c86fb104e20a437787110e7a1e6c72683fb000e0fe46ee9285040e3424106807e9c9b094405780b300ce103c20884131c9a342494280471bba4e3c04b539b809e4f0a3cbc067009e112c1da879726ce4e5c9fc8e4102ea4e6a9fcc79726ce4e5c1da844b00ce013c0b9939b81521bf440b87911c7d4d2623586970d36157409386910d263a746c0937f0a7e4e6a71fc38d064a0cb473f8e868f2f1e5c7208db302ea4e7405a844b024e019c02784611c6e0cb471f86cf1b6d38fe3c787911052205c3cd86fd07f602a4209824d1a0a4a146ea47978896019c02781730f2e4e5c05486fd102e1e4437c88270dc60ed422587a5809e4fe23cbc46102e602d405983b50896019c02786930b4a02a412782511b2e36a41969285040e0e3467d820d0f2e104c9a4931e8b4b013c37d86fd1052205c3888791071a04b60b9812700ce004419681350556365a093c12d024e38fc05c80c3018a02ec06393430b4a1e9412b929b00da35cc9fac459016d4f9e39181889ca3347c9ce4e3f824e4e747288d1f1c7e04b409393e589a238d271fc1271c7e4e729a1c69127cd38fe72881271c7e39449a193e527a64fd4227812d0d2214dc093811f0d3a1a6c34c86090162099412f8e3b1be638dc6ea86d7237e1024682823f02ce359423f8145042225129face51024e4fd471fc3b91a3e38fa9fad3e51ca2019c02793f527f702a437c86fd104e205c371879127f34f0c1c653f5824e04b4348816d0c1209949f3ce3b237e35929f2ce51024e4f949e6939ca7cb3944093939d0f2b0ed4225804f0c120914132825f1baa36cc0d38737071a0c941968e7f1c6d1cde3ca87d30e6e4c6c0ef53c98d2605b41798d64a767034c4a153439ca2049c976d3672739472e34891bf253638ea73fc691081b01cc2064e51824e04b4712c467273937de1da804f12ed2a1e05486fd102e1e441da8977865a0e3239dc027065a104c03e86f3102e1e449d941fb89a235b2093c12d024e030c06380c50b4a07ec39d494384aa02da3d2c6911a2646fc67b473b8d224d9c74891bf1b0116963488d5d237e3812195cdeb250a346a0fdc127018e4f840964127825a4d0c12782ab0b4a0fc422f812703f64f3493241fb80e61a44096845f081a0cd49028e4d194a0c94204840f07e207bc2908067023e1a7434d86990d2636ec3d293671bf607ec9768e6700ea08448df823f1ada059c0a2894283f7069c016804f0782016437186e5104e20a4397873b0f0e077c0fd83590ad6171419547a587e24992093c127025a169422f93430556093c22587a5279a1b1e039869108be103419a83250a6e102415581ef05aa1a7434b86990d264d9c36386d7237e11fc11f831f12ee3954543826f174d25de34e869b023e059c3498df71a0235741d789768d8f019c0278dc31ca2069c01683af00b21b8c41386c7002a0394696810d1c491e960398691025a117c20683350a6e1024033811f0d3a1a6c3498e6123964f2474883af237e11fc6c0816712ed049e348812d0b4a117c29b853900e6103419a83250812103c9029343049e05cc033804f01521be437e8827102e1bbc3d287911cfe3934016812727ca39ac6fd92fb25da084403f52fb878211da735c0730d22103419a84090d3209549e580b701a64772093c5a500e61a44096845f081a0cd490285370812103c1929343049e019c0b9804f01521be441387a50dfa205c3c88e7f1c9a00b437d88290d961bbc29c81a7002a049c97d8e6b079611da73fc04f071a39561dc83af1ca9169609685a500ba39fc9f3537b84c64dea73fc12d2686169402e82ab08920fdc2238e7f26ce4f7273fc4d105aa1a7434886970d26399c6fd91bf1ada0c7c17b8bb480bb1a4422385370a7205cc0278389089e112c9d48e7f1cf646fc9898d6f04b237fc17b805d25ee06222d2c5a5025a4fcc9ee93cd27e94fde12a8608a7eb04b49f99343049e019c0b993e5034e4e8c9ee53d5809e4f529f9c46308ce39da73fc3b91cfd4fc605793e9816a09fa2d2c12d0b4a4fa49f7ce8727d7119c9e653e9a686093c0338173009e02a437e88170f221bec414873d0e220fe49f8826327d516969f79343049e019c0b9804f01521bf440b87330df620a439e82ab025a14849f48dbf034e07ec966856b0be216943fcc7f9105e20f435b53e9a686093c0338173009e02a437e88170f221bec414873d0e2207bc16a812d07f24ecc9f093e904ce4c6c1ca53f1a686093c0338173009e) (q (ReplayFast.packedGroup 6 0x1bec414879b0e221be441386e312ee049c3488603137a0aac1ca81350022003c23893d507f64bca4dec0e912ee180c2cf860904be019c02780a90dfa205c39993ab03ae16b41e68de892ef019c02780b508ce11949768dbb1c6a094405486fd102e1ccc3678dbb009e4b349d5479581ce019c6f98dfb02e611949e7937b1ba236b49dd8121834e4e8a074c0e9024a03a4a0180e902424d744bb412181d20484033804f272e1e54a0180a88f2b1bf440b87911bed03a60908d1f02424f3407481730f2903a61da80e700ce013c074937d27f511b6033804f01ce4df405486fd102e1e4437d88290e2207bc093935f261103a607380e908da4eec1248db288db04841da8067009e02a40eb93d904be4e0471f41d780ce36a498d93c281d3039c6f98dd127b203a2090c1212806075c9ae812108da25de9de91cc8b4b0aac9ce4395824e019c02793f8824302d43498467137a02d434982f308c2039c033804f02424df405486fd102e1e441da804f0b4a25dc71b412188c2075c9ae83b50241075e1ca9403072a075c8e581ef239b0ed4033804f01521bec41487110df2209c3718127023e0164001939d26de04d20ebc1d7272d472e34c869d01ce02d40598693072a37ac103820b035e090c0108067009e02a437c86fd104e205c371879123964f5c74351cb87121a44205842d27490e5605a869308ce0e544dec2f325d90e561ca80b5137939ae1558a04872b118405a80b3076a039c033804f0d2639ac1ca820b035e03a46d98df31b1e092493740e9876a039c033804f277603a2735c461016a039c033804f26fa4a8c054439588c204860738067009e37446ea824b01d3169405440e7872a0954073844701d24efc304939d24ce049c34886931d3a0aac73b88e127c503a6074844704aa0e24227845302424f2c9b393a882431a447458e7b1cd614da074c4470d22112c22492c724ca14dc9bd8e6b1cc5039e1ca82550242039c0b993c92536472c97640e781ce04841ca825526ba049c6548609273a37ac348869301d1342671d84571c6932a6a008ca788b6119473340e7872a095434982f301cd2f5e054939b0df5039e1ca825501ce18249ce8067009e0e549ae82550242039c30493bd0152049c348869326fe03a615588e1016e038474840e781ce048407493e11d3903a6233845b1d15039e090839526ba049c0278ca7277a4e74033804f01521bec414871102420e5412a81270d221a4c9bf82ab17ae4ed409a86b51cc203a40738ca91d2246e474385ef2355329e03386910d26118422d8e7b1c76329c9ed8de08e770aac6844121872a095409380670d221a4c8e6934902e64f2494d80dd25da02dc268806d00e6238471a8d051c6e048439d5349a6920e5412a89bca71f14fc4875349a39a0e549c79349279a4f7474e538fa39a0e549ae8067009e0ed49a4938f277a02a49ce86fd102e1e4437d88290e220e540938067009e1a4474e85371cd60e349f6801127894d261ca935d00ce013c9fb93bd01524e748e6839504aa4d74093811f0d221a4c9a480dd016e4dbc47053498a424d229fbd1cd271f4fdc1ca51cd872a095434982f327fa47340b992ed08c638d28e6d1cd273a0e549ae91cd277a019c02780a9271e4ff68e693fd280705cc9ce53fd872a4d748e693bd27f94fb637e88170f224d749f68ddea7fb0ed41ca8067009e02a437e88170f2209540f5859f072547361ca935d024e019c02786910d26119c230846525da473471a8ca51bba39bc73193db8556093c684cbd7015217bc35a86fb10521c446848134a5db05cc0ba8e40a39b019c02792ed015247349ed824f1c2d4f6e1ca935d239a374a0fbc46b0d361a5c0bc853f0aba07da976d1cd08c20ed42d28e16a39b118423380af072a09549ae8067009e4f6c97680a9239a35941278d58a7b711ac1ca935d024e019c027869b0d2e05e42ae92ed015207dc29f8e41049e37920fbc6910d262f4c64281f705c23752976c39504aa4a8e3678e3f8dfa205c3c886fb10521c446db92a3025a38da1cac69324ea0e523cbc2570d260bbc181929b1ac50e561ca92ed0f2e0e5471d845b27390e563cb8395088e38fc9b393dd0d22111c29b8127023e1a4c1c493a91d2201cc20493cb237211fc1298e5526de2ef271fce3f24ce3a7271fc44726cd0e561ca879727c205cc033804f26ce4e5c05486fd102e1e442d1c04f27ba4f6c71f4395872a4d9c6e6817300ce013c3cb839526ce4e5c05485a3071205cc033804f01521bec414879b0e7a1c4409386910d263a449bf926501c20aac0d383f907f6238409981f9081e01e40a0820d0132346a2d1c6430c76170473b86fb10521c440b9812700ce1a443498e9d19524dfc155813517aa1ad407480e70b4646aa1cac797072a4e5c9fe54019cee115c74853fd82e6019c02780a90df620a438881270d221a4c74e8ca91d224dfc22a8e87055638965eb81350bde1ad4684c0e901ce46aa1cac0b502e61e5c033804f08c2116c2328e7b1b86399c196825101521bf440b87910d9e0e523cbcd090f2e3894976539b90521e6a684cd09088e112c224936724c934263cb8d0926ce4e5c268939aa7e701c412980b6a7374d9c0338173009e02a437e88170f2237dc73b4e4d80e610226fbc04f076a38fa684c1730f2e019c027846308ce117c9cb80a90dfa) (ReplayFast.packedGroup 6 0x3522093c177249e353a073c6cf001f013c03586d51b6d000e00180b9018a031c00780e727723814036812501d3099498540e7801e000c0618796801f003c9ce86930d22049c7358003018a003c709800301760cac007c003018e031409386910d26039c22d9367001e39ac6f940e78006031c05d80c501723814689825900da02dc02ec46708ca4cf2001c05d024a017400184471a3d017600180e7024e1a7434886970d2604b402e92671c2604cc07482ab1d3a46fc18f8d8103af0bdc5d640e99c920176001805d04c64c1202ec00300ba03a49cc93e51c8103a609682ab0d26049c3488a0480bb0e540eb812d0006111c0748127023e1a7434d8691089e114c02e8e411c6e14dc9a191bf00e61b5c8dc840908fe059c6828e55028a264a02ec00308a6113c07480e7024e0aac37886c700b91bc60f7869d0d221a643498e810dae08fc68a821115150e56096800301d21a4471d83951cce481473d845125c10e560018447279a03a422784531cf61b1c74541d78006111c9e680e71be604b400181d71bf61cec22883948b4b4ddc9c641d7800603a4073844f08a637fc3638e0a825b000c0738127025a499c70981d7026511b617b938c83af1a743488697273a3a748df831f1b020bdc50a413381d23a42096c0030242375409692fd07e211449b48de4825b114c9e393b11bc9048622393ce801f38146e8825f0de1000e0018125261e000e090939d025a04840748d9700ce013c23680e700064d749d080a90df620a439e8711024e1a4434982ab11c204d4099800f01ca05040fc820d0422083c7488d331a36369c02481d6825b000c9ae8deb024303a46cb8067009e11b4073800326ba4e8405486fb10521cf43888263024204b471d845b0c1a4dec2cf85af1c6a4eb4723412d84c603a409380670d221a4c15588e1026a04cc00780e5028207e41068211041e4c4c6968d131b364f3402480af01250486131935d1bc2116c306937b0b3e16bc6ee93ad1bd1000e0748d9700ce013c090939701521be437d882710521b8c388812d273a03a46cb8067024e0aac09a80030b47013c02a412d825a03a46cb8067009e04849cb80a90df2209c37180e7024e1a442d18e3b1c6a34246d98dd5240a1bc471b80ad0b4a4714718802d271201622d2c0a90df620a43cd86430c76167c2dc927d07ae37da2d1c1211b9a04b40748d9700ce013c090939708da049c74885a300e208242cf846d00ce013c05486f9104e1b8c9328e771b76471402c8e61078a3a622d1c1211bd5082603880a90df2209c3a4869324fa06849bb8209041a09d2096c0e91b2e019c0278121272e02a437d88290e7a1c4437c88270dc611b41c48e91025a169409380670d221a4c47081350266003c072814103f234cc9d2820d0422012c68d81d781aa024a096c121273a04846e680e701d204847488d97272e04b46f586f1015a049c0748e910712019c02780a90dfa205c3c886fb10521e6c37c88270dc611b434885a3274a3a748dc92d31d0e3a8c19683dd194904b607481211b2e4e5c2368693016602d46f58977040d04860748d9701ce019c0968ca703ae4df44de8d85024236ca6c2c067009e02a437d88290e7a1c440748ca708da049c34886930556238409a8133001e05040fc820d0422083c9d18d84937b03a46cb806701ce075c9be812d194e04846e141d781d2365c0968ca703ae4f3c6ea41d7937a03a46cb812d194e11b412593cf25fa36a40eb83a700ce013c05486fb10521e6c0748ca7024e182430180ad27aa37de24580132515365e0b9816d26864bb2096c12d1b2e039c9be846d024e019c02786910d2602a437d88290e221cf46fb8db30556238409a8133001e05040fc820d0422083c6c2ccfb25be36126fbc6fd102e1ccc22d804f2639365e07481270d221a4c7358e3a825b049c033804f0d2226f422d93d127a637540b980a903ae1bec1d383af10523764388879b237204b43048d97015a32961fd8ca3881e122a4dec46d01d21a4c6e18de11c760944038825f040e05cc4bbc20d194911b60738e1308da0b5407480e71c0a116c728446d81ce384c07380e91c0a116c9e680e901ce381422d8df302e6328c0938067009e1a4434993bb01521bec414871108da37ec39d93cf09a237449af8e251c1511b60738df302e603a470293d11ba211b41dc8e0881d303a4223844b08924b1c9328d1f09a2112c2249265258e049c34886931c6a398c9ec8e6b27611cee34892c881d31cec09280e8872b134470540e98e7625dc9ae93bd00ce013c09380e9273a05cc05486fb10521e6c39e87110df2209c371839492ef1cec0748e7712ee134497649778e764e744de80710e764e5c033804f01521be441386e301d225dc9328dbb27fe01626ddc067009e02a437d88290f361c440938025000e000c01383fb0262329468d840f0282083404d49bd8e764e5c4de4ca580ce013c093937724e126f6033804f01521bec414879b0e7a1c4437c88270dc61cec0748127072b047c9328deb26de0fe41ca847107f525de0738e130e771a4c39d879584ca0bca39dc0e901ce049c033804f0d221a4c3ca897726ba4f349d0846708c211949768ca51cc639bc71a873b1bb925de074897702e64f94976497781d21e544bb8067137a36cc9e78249024237524dec067009e03a43ca824b0152)))) (q (q (ReplayFast.packedGroup 6 0x4eec033869100a2329429b8539151603540c382ab034e32a4656803b0b4a32c46bb81fb0e0632ec13681f90e7e205c39993949977116c3498bb507ea2ea4219847f1ad2180c5d383c3075635fc2d68d6c83f7113c0fd4cb18d260bdc5da83f5175211fc0304cad80061a443498cb719c20bdc5da8bad07ea2ea4219847f19a22e9c26883ab19a932a602e8a8f800633140898df08e07069c155805102e6019c05486fb10521cf40fc820d0e05061e348845b0a6e14e434b869d063e4eec3498dd11ab2378c17b80c90b4a061c5da83f517521344219847f1bba37641d58ba6830f05cc0338129030e1ca440186ff01520fdc9914a8b80a205cc033869d0d361a64349823f02ce32a415581a719622a2c6568cf7042202fc54781f907ee4c0a656ccad05561a7434d81670d260bdc4ba810b19e932b60018693196e4de46564cb185561a4c6ae8d01028a1c2a654c17300ce1a446e88cfd1ab2051405f82f7030e26344c4872907ee4ce2653c6ff0151329634b869d00ba0c7c0eb8ca509da044c7154ca58d2e1a7418f85a492ef13b42d2472f8d3a1a6c34c8693047e059c39782ab12ee2a2c2768d7b26f23452545c6910d262eb454582f7042233da4bbc6910d2635746808e0b028a13b44be472f8d22374467e8d591bca051417b84ed1311075e00186910d2633046628cb7238e0aac0eb412780ba049c3978977023636c24bbc72f1b520aac02e8dad0d3a1a6c34886970d260c7c6ab82f7175a13b44bb8dc68e5f0174093810f0e5d2f7e22492f097ab16f43014bc989da2f1e08d89bd8d3a1a5c18d85a48e5f017409393bb0d3a1a6c3488697063e1cbc4bb805102e6019c4c982ab034e2f0c37d88290e7a07e410689bc97872a1c7028d731d1603249b94a87889202a406680cb1ab926f606787038e064a0a4c9c6970d3615743488dd11ab237946f0897985ee13b429f8c0c8e5f1a5c34e805d063e1a6c34886990882059c4bb869d0d3208fc34d86910d2e1a4c2ae897905561cbc276897d178e2f4c5d68a8b00f205fc67b49798d2e1a6c2ae8dd119fa35646f28de108260bdc29f8bf6824f4eec0b98067000632fc66e8cc1198a014406684490556069c05486fb10521c4439e81f9041a08441078cad197601b4022812724d20344658809301ca0504097412785561a6c3488697024e25de233923691c313b4470472f8d2634546bd8e8b028a104c4bc41278d2e1a6c2ae80030d221a4c8e38ce519ba32dc29f8bd280bb01740018cb30226350202ec05d273a01740938796843f038422b80b6824f049c038869304a6082c10f801901b202dc1cc8060843f05cc033805d27524b3c349812700e2094c103820d250a087c99e87490e5e1e6e0898e2e8e9303849fa405d824e017412986088e5f000c66c8003197e337465d8cad04a200c420980c108d34aec03f412788d2049ca018d52824f1cbc6a18e59024d1cbe72c92ec8e17258416d897488d31d243cb810f0e161d246a984690f361e5c9ce8d53055613441c486910d2636049e088e107b21c0c397897d028a346a470ce9d0d361a5c4bb479b8f2e043c3cb939d1d0e0aac31d86430b82036434d86910d2e238429b85610f3618ec32185c10d221a4c6e68e771d323a8c1db85a117aa2f7c5e183f508fe2f22470c63b0c86170406c869b0d2e39dc74e84ed11c21e6c4bbc55d12ee3a42234c74908d21b1e087879688d31d2495c870b0f2e11a426884590d8e4e7474882ab259e111c0578dcd1b02069c06580a90df620a4388873d03f20834935812f01ca042c699446988d20e2422b8e870d2e1a6c2ae8e9d09da32a49ce89778d221a4c1558bd30a7e3602234c0af0c8618ec2e0846908d61e6c7438e9d0c76190c2e084ed19524e74470c6910d260aac5ea8dcd0b423a8a3cdc3e30bce49640304797800633b23a4c05d26cd1cee71d80cb1ac91cde0018cb701963372385c70b1bd51cbe01d91d08e17000c660810f2662378412c80031982036469d8ddf0d361a4434b8d5900ba396405b855d1bca13b49c746c78d8e093c1268db28d8f1b1c6ea46f189da38aa36ac259050104fe276812d8a7e14b202cc8030e15000e92780030d261e540964003800601649924133888e113c9bd8e3480b304fc02c813301cf11849e6405981ce04fc92793bb025a1a449028003009e11849ec8e7f066a493c6a28d3d1a8e34e469d802d075e031402c86e3104e1cbc98e440985ee060209fc133027e4f34204813f01ce493c9dd80031a92351c69c84d100064f3c69d81a700d634f406281271a9e4b149d14409a49e04fc0018d49279a0cb422780e7000634f41258d390c12097c69d81a71a9a013c1dc873707190e2e9be93a11ba104fe073924f0006119c093845b07161194223804f1a7a35246a58d47049601ac54340e781ce04ce927812d8006354a073c0030d221a4c073924d1a85039e12c86092662000c09680e7249e352a096c465016604ca073c00308c21024927812d26ba000c2338127088e4cc41c582591a76093c073412d88c202cc09f812c8813493c6a4413f81661a44349813f08111b1e1288da88813000c2338127088e4cc41c582591a7209440734395872a02da1c5c003018602ec0638d731a260e2c6a5439581a603740b5432b8f1a1b8a099c0030d221a4c09f8d46825b000c3488693027e) (q (ReplayFast.packedGroup 6 0xc65946ff8006333237ec00319d11bee2fd86b280ab4d6c02a46f980ce03940a1812e82c720343a2416182c61ac40b046f18bfe08ea2d2c24b01920bdc13a446d8e961cf21c5c0ad0c150c8629b84a30a110c663e98772860b0c84352831884130c1402e41d7904e1c3a09fc065017e0854018807a82670904093c0d3050102a60018cc880bb493c02e81331a92354c0908d47089e0cb409f812726ba4ae46a18d3502de04846a380531a76093c69e80c901521bf440b879105ee1a5c34e831f04c6075c0d692b103cd075e69e935d1a761a7434c8d370476083c4df413f8266352402e935d1aa604846a3832d089e098c6a18d3b049e000c65992b92662075c6a58d51076604fc69a811b1a8104fe029816f01963682099c13f1c2e04fc1048132827f04cc087813f0556017434886930f2e281400193eb238d09b612a827e83ef00841c241d784aa16bc302413f80ba04cc001935d1982046c6e9413380ba4d7495c81f703ae38dc9ce8263262604cc6b2816d1be603249ae838b024238d402980a90dfe200c3e88e3b279a119c09f8e4083af1a5c34e81f7063e01749ae81d71bfe35bc6ef82f705564fbc13643f9835a074a0ebc05d03ee1a5c34e831f03ae1e6c02e826326260174090826303ee1a5c34e831f03ae05cc9ae838b25724f3405980af08ce1cbc4c9846d0e7e00ec5e186fb0dfa20a440b87110e7a1e441fc860526ba0484236859f0b5e16941d380608b4b16941c78e670c1e39ca0ebd35d03ae4fac3cb41f780ba07dc3cb80d904aa1a7434b828102260c720fbc1f700ba095498645a5889e112473341f780ba4d7495c92ed0b4a38dc72084ed273a39042288d6526ba4cc40908e3b0e7638d40fb853f00a61b3e05486ff10061f4429645a580ba1b3c2d28e868d9f0174367879701b209549ae869d0d324cbc37886f9048209fa37cc0d904aa190c31d803b00c20f8c1ec85b703d51bc674e88e11bd51b3e02e85a582424cf2236c6970d36157434980531bba39bc7338d6d055614fc471412188ca4dea02ec05d0242049e6a08003023632ca02ec1211a9201746a193bb1a7a1a7434b831f1a6a049c6a98d431a724cac2d283f708d91696064816f00a201ac05486fd102e1e4436785a51a951b3e233860f0c0635442cf85ad2596351a093c05d0242350c69c93bb1a7a34d40648d4900d605bc0288d4f258a02a437c88270e460bdc0938d530b4b014422d86090c06097c2cf939e824f353c69a80c91a9614fc0c441218242049c70b82098006046c66641278242017471b8127273904b633591aa824f37cc6b28db30006333409382090b4a04b422793e4825b000c66680db04ce363c0d18467019205b4124805100ce49f49db812c8d8f097c306412d9baa03240b6824900a2019c09680a88b4b119c2d24267807e0182096c6fd102e1ccc233812c8413119c34d86910d2e48da093cd6502da019c7208451024e4f4422d8df30192014412480a90dfa205c3998dd5025b0924028931c824f35940b680671be6032402882491c82114405486ff10061f44276812d1c75048609086c7024d07ee23185c083f3085405f9270824f0484743805d0242049c54781f903f6358c0018113196d07ee9dd8dcd00a2032417b817300ce1a440fd853704121ca440186ff0152113c9ee42098a7206220fdc05100e21a4c05a93e1040e083493641f980ba04840fc86970d3a0c7c4bb8d7a83f31a5c34e831f1d3a13b4236418780e21a7434c8693254e081a093c05d02424eec0b9806704ce384c6528797024e01b406780b708b2118c9678deb05563a445ef86fb10521cf40c381a71b99061e067803b00da1a6c34c81f9041a025c21e91cf0c1e3a8a093c05d02421a5c34e831f1c261a64349823f1bd6061c65286970d3a017418f93bb0d22049c22c85370a722a2a093c05d0242384c6f581a700a24eec0b98067024e20a437d8a871d21049e15580670e7a07e41088d1a8243000c46b81210e063362090c6990d3a0174093807104be1a4c103820b035e090c46b80d1277605cc0338121016e116c2338465259e07ec104811b0de226f2104c25f000632fc8e392b70d9e082246bc1270d26097c0388207041a01749dd817300ce235c6df8dff1ade014417b80c9024249c246bc05d024e1a6434e807104be1a4c103820b035e090c0d0820d277605cc0338003024225e423380b7019e235c66249798d2e1a7418f93bb02e6019c34d86910e7e235c06780b708b611942ae92cf176a370c6ab89791b8d2ed6033817327762f0c37e88170e661b3c0ef48d7800632fc65b92eb00a20bdc938473f80061a6c34886970d2633146ae8e0b019e13b405b845b0aba381429f8c0d05b22f4a0c3cd5726f233ea093c05d0006049c66c81870e07046c71041879bbe0aac0018cd91bfe1a7434d86910d2e0c7c6b782f7030e033c01d826d08ce14dc2b080610b4b190c31d83d907c62f52136c6910d262eb434d86971d02148c2ad8bae830f377c6ff869d0d321a4c686412780ba049c0c3826d178e1a448df84ed023638aa136c691237e017400191c7022226f20fdc003198a2f247054187824e116c02e93bb02e6019c34e86910d2e1a4c18f81871b5236b46ab82ab05ee032446b8bb5175a0fdc27680a91b8e1be429b88270a724f9a0c3c6970d3a017418f812708b6) (ReplayFast.packedGroup 6 0x472e1b791c7893a130a8dfc36f098d46de143901d85b60a7a7d2c8110fee17da19bc6490b2e1654026833706fd3e4e24e84c09d470dd42cd4e9d832e0c7274cc2d5057d39ee2898e7a9d231c7c4184e8b8faa1e72743c7d70a853a061a384be9cf704dc2824e7786de482a739c575004539be29184f29cd71ecc411867c9ccf1ebc2594e6384ba0bba730c81b0cf91f663eb87d90f5a207425986250cf9396608284c49cab15d42b980229ca3136c25984b101d60d1c0b5844502f211ac2a44e49893e140a723c1371c83128c2824e3f80d601a42fa4e3b85921aca71bd34505f506560ca80b69c6b04042604e3184de0862717c0f3029d38ae3fb88109c4b20ac14492ef0565388641686789c2f1e843e34e1385120aca705c1af0409382603580651bfd3816416867c9bff11cc20d4dfb80ce01946fbc17f029937ce3e2881d0cf937c62b385f69bd7125427a4de984ba0ae41794de58f421c726f1c51f241e0b3c05b806d02cd378628885089bbf011c04a4ddd9c9a103419a91dc9bb301240e94dd5a5d21e3a6e9c0c7017603147c94dd1865a0eec6dd4dcd81be4fd26e3c14900f5370e32e81d2863300b406283c700ad0b9e12582f70e020c641734dbf8a3205aa6ddc38f1b670cac02b4dada03a3fbc0a38fa49b5300ec04a4da788b6181a6d0c5350946140a6cdc5ff088513f627e813a9b2f02bc2afc0ad0c1115662af86a30ab125de03d8d3303051a3e4bb868f033d363e06c8d858082473a6c0c4a30a1a14bc2814d7f818200cc20b807e9af7038413f433f8056015a19ec33f067a193a6bbc069049e4a7a6b9c33906fd0c4618b83110d6535be22b83a49adb127425f4cbf846632fa6b4c2d10481359624a84ee9ac748240e94d5d81c20a026acc3d30749355e22687989aa347bc14c430f861e1aca6a7d35700f909ee12c827a9a9b096413f4d4b8a361aca6a3c2ab02e604ba6a2c2570e91350e0c187290da1350624e87649a7b150423b4d39864e0e3269bc04d06fd34d60c1807d1a674ba43924d2d84ca479a68dc7090de534561e58541270a4bdc0c14d1385120ab2686c41700f9342606d91d89a0b146c2604d01804e168a67ec02103a533ee14a87550ef20be267bc541030533d68f681d299db115c2444435846e08d4359415f81aa057c21a809499d3167c2f54ce5a5de20aa670c33306fd3376010838099b30f2c9c24cd58f324a62668c4af01f1333690481cc999309943054cc5a3da0752660c327071d32fe21b8096847b119405b4239847a1abc11c4cbb86660f4c1c14cb7a3e2160a659c2a905ea0baa656c07b195a1bca658c6e7270932b637385a2995303542198096994b0ccc1c14bdf8f020bea19cc339066e193a5eac26505e12f4e3af875297931b8435b4bc790622f0e3ed8542907702fc018821510752ed61ed8266951f1e8c4184a8b892a0d34258483b80ca4b020fcc06503f111a60328468906f014493e483584924b4a007c44f001d1b2602986c89067031c97d482f80ca4d62414c65b23f5209e2e19202903f1a4c903481781ba067a40ac065263d20361e591f680b7013c02d4057809e015a2c1c6550b0504be033812e83bb01440ee407f80ca01fa098c067026104d603381348723014c1c8438f80a60e3a03dc06500f50e36029838c8727014c1c941e180a207820efc05103bd078e02881e287f701ac1fd407d80ca01f2401c47308310a6632c8298852f196414b429b8cb20a6a25ac657096912e632b84b8896f195c25b44b38cae12ca14ac659052919ee329867a8cff194c33f44b18cae12c22c2c6550b0915fe32a857e8b0319542c047fd8cb647a23fac81f10291fbe40f87ee8ec7207c3b147e3903e1f8a3cfc82f0f3d1c6641787188fbb205c3fa47bb902e1eea396c8170e591c2640b87088f33209c9d34783904e1e623c0c7830f011dc63c187708ebb1e0c3ae47478f061d1a390c7830e411f6e3ee87da8f931f743e447b38fba1eca3d1c7dd0f451c7e3ee871e8fef20343fe47f1901a1fc23d0c80d0f411f9640687e48c5f20ec31747d590761fda3bac7750fa91efe3ba87be8f531dd43d4478b8eea1e2a3e8c8030fa11ef640187bc8e53200c39446cb90521b2a3c3c8290f0d1cae414872a8d2b20dc34a4831906a1a52408c8330d291b4e41886948c5f204431740158da60052368c6d100291b2e365801480ab030c02780548df305b437c4a878cb24c624dec6712495264e03892108d1f196c34749798cb647824bbc65b23c5238e02691ce91c3036c8db48d781be475a202c0730809026e036809a812f01b404b45978cba165a203c073080d102e039840a841701c4105420580e20812103c071040d0afe34982be8d0f196c34344c18cbe1302282c6910a09141e34885068a131a4428445038d22140a04ac06d0129024e0368092813301b404c45958cba16522cec65d0b39166632e85988b3719742cd44c78cbe131a261c65f098512fe32f84be898b197c26246898cb61a22346c65b0d191a2e32d868a858b1a4c16242c18d260b0215ec693057904ee037813a827301bc09c450b8d22142a104c3f104111f4e00192f48f3700fc8e8479181b64b0a3b9c00319c91d2e0018ce08e8b000c66e473f8006336239ec00319a91cee0018cd08e67000c662472f80063302388c003197d1c3e0018cb68e07))) (q (ReplayFast.packedGroup 6 0x1de417d8179114e0434465d399202922b6329887f051e199c46248a780da01bc431c86325c921760378857117e232c094817f1ffd211e1478289114d0a8e485875b10fe02c445682a310ce211c179885c920b199c9de485d9216231c7c982df10b92256036807105563e240a38fe490bb01b442e8863033a24147f981471f4d218e9d18fd5028e3d8242ec06d00de40847e28f4f120a05240ce8ffe908f21fc3ad8867118e199c14780b100da0bac47982d711f60a7c9d182af0ed21d82151c8ad1f261d6c43f80b100da01bc43182eb0546215c45f812905b23f147a781491ffe044480a42a3912a0b7c42e81290cce0a3c039806d00c601c40378dad055e3f148068f4f0ed61dbc01781490ec61f2447d8fff054623b4423810f049a125426e8ec109e202ec02b84510a564aa242ec667051e194c42e82d7118b0a7c9128760912b199c147889510ba0b5c9de48958252435408893a890c722b47c9875b10fe218c361819d0ab6148444a88c4a437486c41f52e5a74a3ffa462c65310ae23140948927892a46b42784863915a3e4c3ad887f00da01bc9df811110c6249c91a9396924f3e4c08892e510c7215c435886309b64f0416a8926a783199c14793bca77f22b47c9875b10fe4efc42b9235025243529dfcf93277e4b9616f92e4a1ab01b403790d51f954efe329886b10c6136c99e53bd853e19f436fc6df10494eee3cd8322a5cb199c1478129055e486c3b550d5a00a05247ab48ad81620bcc45648b19046463a456c0eb121621fc86a88c7115a22c286ad2e510fe03ac86a52e5821a1d6c43f92e5025201bc16f9014a773123c22052e581d622b442850d58ca6229c774c28924512f4e29184f0921701cc03788f789461422456c2df17a51dee013805726ae20523adc87f00da01bc485875b1dd222b43bd86a30d4a23da456c75b0ca61d5c43f80b100da01bc16a82eb059e063c86c816102ce03ac28988ad118a232c86a88c6915b194c5e988ad116622c486ac49509b6399a5e9c667051e0a5c5e9829e920b241426d890e8ef71dec167818f06393ba6036806f0d5a1abc47bc167021205a23bdc6530eae01b403889270ef60b4411f90d904d23ba48da88f68ef7249c3ab90d521b223dc3bd9235918a136c46548f791da136c47b50d980da01bc86bc5190322059a86ac9270eae1ac486b877b11da136c47b81910ab6148444ac2df25c91dee333828f00da01c403782d711f643547cc829f02f21d843b181610eaa1dec07582f9052e084444a50d78d621d5c45f88c509b6232c0c8855b0a420b649724ee99dd2136c47682d711893ba647b82d71195249e038806f2032436415590fe91f7199c14782d724691d6e485887f01621d6c35282d1059e0bac47d490b80da01bc088810d02c123ee03893b711aa23ec45282d721aa07cc493475b8eae21fc036806f0eb605e40c78109022205a435193b711aa242c47d865705ae489a3adc757028201b4037816102ce03ac086810b0d46147c28993b71206246448588b7092a01cc036807126521d6c3d984b7069a0d5449383f51f3a3ba486b81f3105d4ede338868a9eab05240a18f54a76b1fd441f53b1816202ac13f53ad8dba2042733ce670da54eae8f484b0a75301b403793969c43194c71053a78ce21b0434553a59f8a05247a753a38286051479a53a1828e3daa9cfd0151f32051c7f453999f32051482853979fda40640a38fa0a72b011c04b538f947628b41a78a22a71b07cc41592ef05594e2634f8697270306ec0de864ea6ff193c0de91fea6fb1f0c3eb8544a6f701a41238700a6f3481c1688094a6ef03842464d59866635629b9c407081a1444720536f80d611443cc516184a205dc96a5069a2c214ec2a09068a2c3458429f9066a6d319a435c536781ba02da9afc25304fd4d7622b848aa6b70d448f95359892a13c29a4c5670b054d1620984111e6d4d0e329933d905a463a99cc26f23694cae30993258dba2082991c32d089e0ee46d9cdb307194c7e27287bf0dd94c7606f80d11e794c6e22583b51b660e4a98cc027082601f2987c4ed07f54c369ab807aa6131f6c4184cd1806e3342982c07104ba02da981c53909c14bf61e284af09c11c1e1e284af0e0e015a97dc25705e11c1e38380f8a5eb1de417d52f3809a16440e952f1834a084c9aa52ed84f20b342ff8089047d11b6123827508da4d52975c59b0bf617f404d526788ba499a970c5f325bf0b540f782bca5a71f2442187c70fee17c4966c6230d6d0a0e069809684fb0a0c056827ca59748543bd52c985be463c8cb86baa58f147c048816aa58b279c961c5d113c14ae695c8322a58311d490652bb833a145492c52b99a8a1582958c5650b014a9e28c855aa5471b04359529f8a2a12fa94dc6bf0ff94a662f087fca51712fc942c6490b294a0e24f8764a4fb1fdc2fa526f84ba0bc2936c49f097d49ae32b8810a4d30354246526786760e92932c721029d49662b0855b0646351418e524b8afe1f8c3fd5237a3d212e2908c2990c56160a1c3c65910210df61be801b070d482e40886dd0c31481e06a8096a407011c21691fb866a0dfa8fbc2870eba0a528f4c7b31061479e2918544a3c7143c24f84c0a3c318ac2bf51dd8ca648928ecc7ad0fc215fc31484b0a3af0b6415851d180ca01a471851cf826e05a28e6c3750989) (q (ReplayFast.packedGroup 6 0x47faa4fc5ad2839264e0da8992995b02ec65645bf88be16faa4ec9291276070c49546058ce616da301c603016a1812908c6650aca484433d549b850e46aaa4cc51f02d5525e12492b48e5b1bcc39681c6a92b055404a549382aa04eaa48c4950961465e35b91970cf9509e0d19426a91f03ac7c75309a6121522a46c4ff0275522e0e6859aa6f74d543a0937aa91305240a18f56a90f0b54a2e5485884246e4a41d1e306fd520628e84c6a8ff09bc17f547d829202f403e547b8a3a3e4aa3cc02f028e03e2a3bc7090e25346e01780bd1a3551d628d84c6a64b4c943085473842a01faa38c5710b290c3e18a830ea8df0b6c9b4546d8eba0a6aa35d46b1dce0f14882546b87720eac7725469876e0f0c77e5467876a4462a32c3cb221d518ea319153079e4552a31c3c5078e45c2a30c3af07760ee48b1545f87720ed41dd9178906f069c41b52d9849a4b62a2ed2432659516e78783ab1e0d516624e929e8413082439f5457874e17b2a2ac51b1ad918be3aa9026835706ac1e583cd22e106ae8b383cf22d506a60d581a90c5d514e2b88596a8a317b42f585710b3516fe27f85368b7716fc31e85baa003146c7c94f65875e442268dc1491a353d467a89001028e3d927a8c14902863d428e6c49d0a364732a27c6630d6d3afe2ff809108893aee16c92409d73206c754c75505293a9e7538ebb1d4a051475c4ea79d4e3aa40a38ebe9d4f05240a18ea6a89b1f842c2c1c30b09346e03e8d1b01f1512ea228ee69b77004c0028dbaa86b0b2ca1a5449805a015c1ac94478f0e1b92a22c3b507824412a21c6e30f1a0e326eacdd500f951062fe86b299f70a1c67d543f8eb20a52a1ec78706ad2f0e35d8bc3108550ee16d923928730be4a1bc78110894b1e16892c6a86b144c09b8164a8671d5414b5431858e0c7aa17c847265150b601683af105d50ae2fe859ca85315c42de47a58dd21e4c1da87a4a84f092441b46c98d92077aa12c6490c9a06faa11c2c9057d508619383ab0719029e1c780a703bd507e8fa83a4a83b11941d2438b815e0e2aa0dc42d28330cd42025417a4920792a0ac093012e46c616591b0826b13b409a5413894a0d0c327541189fe1552a07c04b07da0e02a06c51107fe3682a05d19f0aad502640887f70be1501e3fb87c6a80b079c00e80b6a423206c3f0857ea3f31a4c16386b28cf3199433c47b58d8647e225ac3510f6a12d4314862d0b061d6414b47b58f621ed43f2875d2421500e1a894018ace15fa42bc6250c4e215a9ffc5190ab94fde29193f70c5218949fec7f90be14fe609282650c094fde29192d327c5476626c85d306a247629f7c629095a160a9f6c6af0d5a059c0b28043012d4f162b893c4a3f7165c2ca804d23f54f9e03c93e590221e8420f51e1a42a1f8c8f08296a497159c92585f0a7c7148c27753e1951e200a9eec56b0be14f6e16885ff012208fa1b0c36106e6008a9ebc2db05f54f56023809a91e7196447948098fc620229e9c5cb11194f4636087fca79b15c49e5c39d0b791a263608688a79303ac14c53c78da6485414a53c58bba16529e1c66d0ad646aa9d2c28f27493e0610a8f80a783159432a91aaa77f01cc03785130a0d4ef623a8fcca75300740f253a7a61215129d2c2df27194e7e23f8560a733465435c533781d612da932c7b3096148d628f84409fa7489440d867e9f873f4c7e181451e6548861b4848ea11f0a5c3ae88250cf9418e2c087598fca1d62813c287052d406e036806f0a3a04040b448bf859e01b403788be9fff03ac0b44f8f8a2a3e4a7b9cfcf028a3caa6d6d2650d29243e109820f1f1d23ce8f78a8691ab3dcc108908e918f159c2c048bf8a32065c0b3489587ea17c2435c3f509dd217624a84b28eb701cc037850f0eb5215e2598297108f1d743da475b893e1422151c0b10eb60a8c423885705e621749d3886f00da01bc6d6901502124e6242ec2a5112a21ba42bc84705461d6c43f80b105d6215c42e88951095219e140823890bb2174433886f051e22fc3b882af02522464370886a917f01bc422886b123204a480a486b80e601bc251850b0a4248e2433c659116d217605980b101564edc35186bf121614dc0cf8609117e2174433886b0a46453242ec12910b922fe037902690bb23cc487817f20c5215e055885711aa22549db86a30d7e242c0cf885d118d2256088810d114d211e43f88bf054621fc44a86c1108d225643f82a311293f364088f618dba1842467c7f70ed922b632a880b9016204244ad221108f0b7c46a42a38eb621fc15188ad1ffe3f3442382d5117e3d8444a489990221f942bf48478ca6233c42386950ee20acc0f982df113122560948894a00f1fdc2f948bf85be0b6445f4fcd90fe1d6c4568fff016602c4304923500de401c7e6810d2035401e037806d1eb2052480381112035233e16f88cea46b21fc3ad82a3115a3ffc16a8129266e3d8444ad39f246a22529cfc2df118d48d60398d810a1e0b7c91a52e5847e02c49725337854602c4356807100da1ac411f92e581560a026e8c44f1ba1435600b900d803a074a7ffc2df10ad3b0671585f2915b1d6c456884a8dbf1b7c33d48ad915a0a8c05882f31d813f5640886dd0c293b067608f618d621a8c99b4ec1914e04446d6c06d00de4e7a456c75b01620bac4568857117e194c036806f244a) (ReplayFast.packedGroup 6 0x1e441887a30839215e26d80f310ad56fe0228094ab7b0a1cad555bb82fe489aadcc2db244d5366ad7829890af215ca6c55b783821672aa4c2db2a9156d6134823eab6703ccad8c83123de0a5c3d995af8c5a12daa8ec8310f665472ad6c0d5012956ae0e08294ab53198caa655a7823e3902ad2c0750485568e2e3867aab43419425b559f8cb23812acec33b08ba101aacdc3e500820fb275cceb926592f7e5ef8844ab330b6c5bf55978ace47c42c054098ace5022acac5712b2719cc32755918a36108422a84bf0942127c2064e3b8d2638eaac7c455091d555e05680af2aad56369948297050e2d32ac5c073231a12fcac4c33500452cf659f954f1679561e2068455088947868f086d2ab0b17442e98c4e9cb3146c1bb8e58ab070b3495155818ff61f8ca00557f8ca6195459d557d82fe0b6c71b5451a8a21672abdc253041555e63e18e86aaef03ac994557581d60a5aab9c36b1d7d55c624080b6aadf196c35f86b2aadb19243025545aa8a2cdaab5c66b05b61ae2ab4cdeb01d6047c0b44e51892a147c40687c50f861ebc3eb8e50aacf1f2442186b6aacb19cc26b55638ce61702774c6591dd155863d987e6aabf118412f9556a9a7534c30e861f0bee501c27a54d390563e943e094d2aabb46b46f5555b881a0d0c19a8594aab306f40d78596aaaf082c010840caa5b2c6ca968b229be7198c26d8df31019530ea61883eaaab136c26e8c408cf3172c33c55538c9218f426b555186d64f12aa7c5cb24ad553626d8e04a9b319f440d87550f5a5362aa5c0df091d552636d9026aa8f54e46485545a7ee2cbaaa1c4db231d55062ed85712a4d54fe0bf8150aa7b15942e28898a43b487425b54718bb651c2a9dd1e9096d54e68d6880caa6f047c16a87f5050a508aa9ad2792a67201c308553188ea1842a95c5db2a5554be33486b6aa5b4fdc58e552b83ca16eaa94c67109ad549e33785b6a2ff148c23a917e901b12549f141ab83562032a92c4951bd648742585523a32a391aa90c01b03a5547e31886b2aa3b136c25c551b84f2090a951c65b2545546614393c2a487490c33e45f98ad617e2a8bc47f0aad54562e88fd2aa270134222551189020db4222550f8bea54363fb88410d7138de71b918eaa170de4a84c1cb0b35541e90a8296aa0b194c32b8b24aa070de42225501809a090aa7fc5d129fb489440d932ca9f7136426d8998a9f3136426d8c48a9ef136426d8c4ea9eb19c432754f384a60a02a78c6551fed53be2e99402a9db05fc0a554eb836a096c10554e987ae17042f24d79835e074a6bacd750a7615046bc54e78fee4f72a6cc4b320cb18b414b4ff78ace3e926d6c65701e636b27eec6631c093a4e749853b0a8241a42578fdc9d273fdc8ae853d20c935d66ba853f1d2552fe26c84db16153fde2578ff70a7a3f62984c17f261150563499414a59319ac9644977817a25da6bbc1731aed34560638d14a42300dca5f490f8b8e48422d3c6690b4d1e9606387a491ab243c46a516180a24582a54c0c303054c6e063931a801f031c007547980da52a2a39c0e528f1518e0189472a8c35184a31413582ea04d2953c191254d34360608d0ca99b095c9b34dc7805e371a417c027105d466e329919aa8fb144ca6653d98a1e53629bcc02f28f93afe28f8ebe84db036413652b18b8a4ac2723c2db2471354e06a93789a93144c7234cbf81aa32fa40ac0bb102934ee033806b1a9201a469d93d91aa5537635f93b682bf010c0af4a8f951e537404b54e39c9a101c24f94df866a1312a6ec0190036081405a8406a9a718a427a54cd826e141aa62c13723a31414715c64d23fd384e03380691c252a3e05680af040a008420348a188ce227e12f80b6910f21d432c8a8f0d421ab443a888729a6227c032806b1c56382448d841b08d64d1a44fce2b0a42221c32c806700d6019444f94dd102220ac3d087c11c121074279891b068e0d4c48994c5120d227ea718e2b0a42221c32c806700d60194a6691d129be204441587a10f82382420e84f312360d1c1a988a1298a227aa71ce2b11f1534e43a88870cb201ac03294e31022534c715891b0d5a1a84a72c46b0aad538e4438e090f420e1aa70c19d0ab5537e45194dd8bfa2482a6dc06700d6124c24f84f51219536609b94a69c5701ac0348e2b0be9535e3e084f49c57196471554d59022534e3d0841a910f19640358069110e17ec48094d19c5617d2443c8870cb22484a67ce2b1c7d221ea6788710bfe221aa67c06900ca070c10d94cd8e8e532e32c8694a99304242ad54c78f46203aa62c49f253d530e40e932ca98309540f554bf895e03ea6d9d3fb000200346d954bd8d260b1415e9249059652ee251813aa97306b40f454b78c9616f2a5ac0c50d9136ee19383908133035404c45a5841e1692363c4610d8d1b266dd86c8a9670124083548986a64d229d0d48927424012a58c515098152b607080dd0ab132762e994ac9453174c2e685d71939209e2e58a28835706ac413545f81b20a02406c1ab1e36203479041aba8be06aaa57ca27295b175c52c4a2186a60d4451054ab8b8a174c2e88c4c988b31242e58c44995b009c65654a9819e34b2929c03b07c6494a0eec1a304a207726d4c0cf1b5107460d781d0a94f127c28254a58c9e0ce4a51c5790045495633192550d6d528617982f1058e))))) (q (q (q (ReplayFast.packedGroup 6 0x200e165818f173258c40b245838c9219341a0881f081617ec2cd442b8d26008c14894a4840b08149ec850f093e141408f865f0cb20fc45538c4b18c641941a3842b0c02161441887a31006160c6344585a7c22682215c3470a1e197c21583690b0a38842c1d5850b0516164a489b71366265c2e984750b0a1f84403918b131a561636091f898c7312c10293d90a1e127c282811f0cb20fc455f8c952c521d940e18c410ba649b41a385850fd21d748f180eb05320a1c5cc4c4b954e08149ec850f093e141432c83f1189641941a383752b3a4f84a948c689897047c287849f0cb20fc46239628954f0814287849f07e2312ca4584bf068e561432c86d30fc64f846318aa70ba21612ac2c369289a19647e9962309be2db2a45cabf192a43860e185d11ef7198c7544c4b840a4f64287849f0a0a047c32c83f1189658a4832834706de3dec9f084df1855419693682049ef73f4c41885d70e3e1e8c6158aa12c56265a625c50f093e311e1ba84be8937170c2eb85cb0b2a15c46254205a40a311c102849b1c9a102c057845508c2008400d8341066a075404b8f7a8937126c1b48347188e0814902849d2a5238865628c9f038656148f9449b8a36311c10292051c421274262849b01d60fc4a948659158a327c0e186d3105648543e0963f053138866238e20840b08141ba8eb9866a102a102d20507e2388475c8e4d081602d4223845500420d04102849baa523242102c2050cb254a424d4d778a4654ba24dc8310f4620ac3e08ac5124631a4239852327c639bc20d90e10c4a126c03b80791aee4b9a75cce21240a3ae46448c909d73146c75c84c501d6196441587c10da648541f8906527c53ae628d85fb00e61924250859b081a02bc22a8445008a024c8c682cb241205642634e2199364814644c49d2a51311e32c8eb92916595c1a3833508160da464496610da61f8c331944d1c42161426f8c46a89b17442eb8c4699132ae46448c3b0ba2137ca26867eacaf3ae4a459657240a5154726840b016a00841a08205058e12fc28e813b23fe190426b5657a40a59741a3833508160da424e95e52aca595ab2ed4551c9a102cb2e80b500420d0410284bf0d6257c2b33cc13157232245c88cfb84de070c67d548ba14a102c010801b06820d0c19a948b2ccb1ab425f566189222a828d3c3751ad939662fd864b0aea0d0cb21840d08aa396409d50a586ea515275cceb92cc13aa699691a7103618ac7544eb98cb23ae42058341066a1b4c90a8b99050e0a5c07584c29d73146c1ba8b99214a0a1c1ba85fb1d4616540e085c31d71429632484be9ef74284a948f7aa14354a464d4f7b99222b1464f8c69038642842918f7b2149598e29192e6acc3196455f8c951732597e0e195c2acbb102c19a83410a3a12fab2dc0eb1f255136a26881a8b07196436992150fc65974287849f183e596c54a81c3053218ac7408582acbb1964418871f29da596e07591e2acb31964748562998be26bcb148abe96c30a5c1438b6129da25c2b2bc4df188e243c62556278386589ab2ac1c3138d49b6287926caca72aecae78b92aca32e4c16d8c14a9af20aca6b9648ac9f148c723564d83865872b25d61919315926b0c8c8eac8f070c4e7564586ee111272cc51b00e639640118335088a05642625643a3fe0afc12e8204aa0f194ca8356418ca63812b1fc62d27c558f60e189c4a86703aca19563b85aa0b02b1cc3c907860edc8a856278da648543f182992c4e160ab11c6530da64854b119026ac6f03ac0a75635866a58ce0258380ac6303ac8135507ab3e1b4c3139506ac5f0804120562d8ce65292b14c83100f21c7c3d19628ac5701e4b14c41d029e589e1a380eb098929ae589807914d5418e831829a8eff1c7c3bf5625a7ba3262b11c0eb098158860bf93d6ac3f143c24f804d0092131274cd241023e3a62b0ec6592b85586e16d91b4ac334f7493d9368ac2f19649125615838628ea7bdc4171ef5584e0e1961185b633ea932d3dd24f654ba3f3d40124ca1f9ab07c1c3137d58361a084d6a48f147c923560ba3e25002850c1c3214154e632b8ab92a722afab04c65718be54e462d549b8ace195ca4d8a7aac03195c6f99546a3631a4c8d845f9892a195c2b5866927ba17e43fd883d0fea580435c55ef8f821f54af75607ab962c62af9c1790ab117e62b584950cae1f0c93c88131bd657cc2fc5605892a4eaa730c8131cc14fbe9f791aaac07136caf2560185aa0a1415e55ff82fe5522afec147083957ce0f795f2abf7047c16055f98386565aafbc0d1012557d631886350b6d57ce08f828523fd57c609d95ecabdf4f74595880d166557b617882c0abd707bc6f855e980324d02739c59d0b2e0de473955e7ab9a2e1a3eec7dd25a95796331959eabc7128caea55e1a87255aaaefc2cb0a220ffc09b94c50a0a193415f95db26095776325881eab6f195c34a88311fa61d743d985c3096612e431683472b6e0a629d5c6572755576e043818d02cd35466a88ba4abb30a6c14b862d0c4e12dc2be867aa5bf4b7c35c55d785aa0af2aeac673073a135aad1c6652b45574e022809aaba30a1c09655cf838657361438294ab970d4c32b88310da63fdc3d187e3083a084ca4454c58a260b2ca6255c9838651b6a368694ab8f539c40855c5858e4a8aae1d1f70d2935461438d50ab83) (q (ReplayFast.packedGroup 6 0x1bc0368168a4531964914551d84de2b12a7bd5870885539e22180d5091d537e55f9339183553660f782c0a9ab20ac3e091a0a94b18ac2f8543986ea4f8e19a8406a7b30fd45b053258cba1a4c14885750c9d4a8e1fa93f6a34f15ac9709368a2ff189416a85f309e241960f795fa8d1b176c3464fff8dc2513a7e9c3f524c9396614282949ca3180c88f4e21a8721ae26d6c3f5235208142f881ef05aa18a4160811f23412fde5fb956b16e935462ca95dd0b39328622d86031902123a637c3f529a2204441581ef0fee465415e82d5040926be2e5861092934654a9742fd879210620bdc17b07e20bf46a4894915564fdc556494982f60bf451c89af240a0b2c32c83f116c2318c60086c1124625247268021016a1184a95881129ce31ba631cb7f04de5664af049af82f60bf451c82cb0cb20fc45b08c73135e15c46318c2f0bba32044a4802100360cd40e68598990317ecaa84c6388ea175c992932c935f31bc2e594fc924719742fd91b08b0b55ac16d943885fb4f649028c89135e0bf49ec851d059605ec6318abb0b0a0fc42fd8375124616542e1932d1036208493c86dd27ba184455b8475278a2a72631c3f127ed26be0bd93d90a3a19641f888110d2a1fdc36e875d29a226bc2f8840b0ac618ac1a08335098a03ac14c81c1041e1664629c5c30c252d8641587c110221fdc2918e6f27c6047c31486250bee4b9c553c1ef2c7526be28e91a685fb4f640bd865910561f048ca86950eba20443fb851d05960fc4248828705fa0a1c2fd8375124656ac2cd449189222e2a491c6491cb1161620580210036562a248c5f5040a17c40f782d50c520b0408f84f485fb0a5c20580eb0682537a102c5f10c461ae20fcc2d502f20bf20bdc9cd040a05ec0fc85850cb2124449181c30da648543f187af256226bc079829929b20a1c1a88ba32bc62db24d7d5cd12e1248e32c89b301e61b4c90a9027173d1246102817b03f216142488922935303cca3649238cb22afc4d78c9501e657222c2c659155e31f40e186d3242a579a10dc6590da6204490a81630532086c03a8ffe83f335241028a5103f212461f8865910561f044068a4883f319646a483f1240a31c44158523232a1f0462584ef092655920bdc49102f60cd41a382050cb20fc44d4840b154e07e41f886590b0a03cca8e8922954f2afc4d795c118bd26a6248817b068e08142fd842906d62a9c629834707e2318c4d4865910621c7c5b084d929ee265c720922301e6047ca768bee96c3196441591950da61ebc1a384b901e626dc9118e20935319645b0882b01e61f0440689a898c7314c26d865917fa56dc079899698a719643498aaf186a11d4912880717fa320c8508c8097fb137c2eb8fd2954f196463c95b3135d160e333959e892305ec19a82051292577c2c18335081a1184902865d0bf646c4216836b059619641f88491154e1b04a7b95471ca23f4c2eb8c3a954f0cd4206846108420dac1f88b7b154e54e25bdcc1322fe2fba553c42d068e19641f8826f154e03ac5b0c6d310561ebc3e084b9101a136461d4aa7859652640bc8659134f48944d0c77905fd124661a9065092231c22c1c20502f60cd44a486590b0525266a4840a8b0731e4165834707e210a421695df190a1254369882b0f5e1f04ab484b682f7160c102865907e2200c553817b03f2580c491d59d0cb20fc441887a3124625244d384a32a5125264db89a10b0a1b041a69299132d248e32c9225100e20c43d1871f0da648541f8892301e625240bf902702a22a0403c8b7a92932a544a48bfc934f2b14634894988e601e420d4923929226344d0849b84de11cc30a41f9955e314c4d3847300f253520bdc2050b06200c55385110bf6126c63186590d2620c438f8b6105ea0b1c95189b701e6390408f8dad029601d40bd844508d607e42b8859b038235420fcc9230cb24894403882b232a3284a979369174a354430a852505c607e25b0caa7040a160c40185110936318c32c88310e3e20ac8ca86d3242a3884720811f16c151c608f9372a14309bc30a4e2181e62634ab5897098c717ec28886590d26320c415919518c63206ae28c0898c755ac5c34aa78b06081455348038b0608141f892051902393420580af08c2006c04981071c42200c6314e2198f22afc4d78c5f01e601e47a24c818bf62a9c902865907e2126c6408e212446551a710cc8320ca51c43014c818cb2388464095469c4332046414aa78cb231e44d786d3242a03cc8138b988b07352410283f1240a160c5538e211c9a1184631cc630cb24194b04882b2a8e4f843e086c1069a203494c8c3aa0cb1964370906498c748141f886591056465483295472a82318a832cc832a82312a710c5830596197434985fb0a3e1acc1f88e210d82320cb008c909c4348141f886c5190351c4631c659105648948ca87c1100e312ca9c880d182609bc30a861308d611d42e183e51875312e6388d7719012a9e10285830936200e9028e4d08aa19647ee94fd09b6137c2e183e51869126e32c85fb29fa3f742e5849b09b655446404583a40a0b2c32c83f118f2321455f882b0f8237ac08f858321420fc4642865910561f046f5811f0da6207490a9205154e200c356851f265a39342e1849b08aa0f92553c659244a201c369881d183609bcaf2932d0c2a55542e1846b07c9) (ReplayFast.packedGroup 6 0x2ff2416c757233900d601a8a432c0620b262cca8b182130e65458c58905b1d5c51b403582f620b4b018034985f07042cc456d8ae21662248c39d0c0906a6b1585dd073a19cc2de84d7132638aa01aca511462125432c88310f92468403383f50da6485441587d50ebe465416581410552198c248828705420a549148051035200d42b64bd38c9a135a545d2510ad64b8248fc2d529bd24761658b60905b20b432c88b1905646543318a8a905b1d5c32c8c51106220ac3e491950faa20b22b6d1af0fea46840ba856d01ca2f4a416c75718f20b2c6d642fd82f60bf43ab94bf123a20b458c8b0b164a2cbc59f849507ea247a416c2fd02f61d5c48e94bf2a0a20b44588c29a67a2b42458d505185222c499e8aca916312541a6891f29220fd43d988b115b11eb624a834d08de247ca4883f50f5a56647434c29a67a2b32416c2fd0eae52fca82882d231e2b3a48ed4bf16222c1c5698b37163a247459342fd82f60bf248fc34d08de12c420c87a10f6124761a68667123d0bf63ab82cb05fa247432c96030d2a20ac3ae87d5185230f45c98c911576317426c834d08de0a1c9d593e50c520a5410985f298531964415919510621f245fe8c2909b2540a614c80d189d2ff65be866b1517148c35b491d85961d5c17e81411239247e7359490923b196415488310f461ecc3e48a8b17363184621891f123a58246438c9b26420a1c1a6866b235e46ac1fa841d2c0205d42b7856d005e03bc5e9c12f0e2a1b42545c65910561f548ca88310f922a2c26e9555185236b461c4a8b8cb220c43d9858316ea2da45458b8a85fb196417e8bd3185e2ff46394bd38cb2449432c8bd285fb19646288c7b170230c46358c7907ea199c702883129fa1e8c1e182fc901b0fd44065503869a5812a6bcb0d1636529659183f52a594c866309609190e468464d525582ca05a40688096a33b19641658c7318f6449664193d918a9378e24a91a099330064010837e989b2f9c1a68bf4984f58ac40f859697a73f7426f8c27185e4f6461a4b3d8d2a1d7414a86271c0919fe24a8bd2861b0b2cb1585fb0b2a165c1b2920900450c1e58e9531160505ee165817b2c56147c2fd830706d6166c666808d009205a2183d63102f6483c165962b0a3e17ec4918757060e128ca068509091e10042e78ccd18ee166c186920302cd173e28f85fb011a540a183c5fb0a3e58c49dc817b059658ac4918757135e33342cd8597068e0d942f58c770ce60c340b280eb2b8a124c1838a410cae54ea183c5fb059605ecb1589af199a166cb1883650b2e17ac49189af18ee0c3417482d50ce617ec28f93b9059658ac6f19539074647fc4c9919c82f758c42fd8137135e05ec2fc859506d60d1c2cb87570596495c92f82d505d2495418389e7297e561433f8b3c860f17ecb188137135e17e40bd85950b2e0b2c92b925f05d2495416a836b068e1d5c32c8307148232644018495275613649288c4c860f17ecb188137135e17e40bd85950b2e0b2c92b925f05d24954491830705aa0dac2e786590cc6553489285cb149d449630191248b9f165c0e087570b9e495633993208b9f198c2e786b9107a20fc3aa881d052a19f414395fa935f147c2fd801b011a0de4a7b467f8cfe206c41087ad0dba52445938b05165611d44d74c998cb22e6c64c96092a32326a0bdc17b00de17e4a52836506d60d1c2e181370eae17ac33995c50926535ca5f925509621ecc411867f13cd495658d8b25163a148c92a54d780de0d9433995c509260dac1a3875729ae29049d58a5309b228aaa6bc36b0eae5794a6b84db09ba2892a6bca3909be288aa52c5fb0596166c92bd363039a0a4415e4e93973613645b748038cb24944647417b82f60dac1b2834705aa170c03787570bd619ccae28493100652fc59e84b10f561ecc8ca88230cfe328456d4b3da4ae2c92401c17b06ca58c4037836b0bd619ccae28923061a0c1c401865909260d1c28f82cb167a05ac075953a994319ac35c480382f60b541b585c30eae200c51c8a2309be290259ec159120b4bfc08e4803a4ae290214ec2870cce0a720bdc17b0bf301bc72a417bac620ba409b806f0a3e17ec2cd81cd24be0084a7b808702b202dc650817b0746558a0bdc5c30bd611e42fd851f087a16fc1f889232c620c3415c81370eae0b2c482817b2a5a3a4c5998b270bf22cd20bdc5bf07e20b5409b811f100605ec749964b0cc619ec40d88190f8649e43af8deb294a0a7c5c5490587e20b5409b8905167a495caa249058b7e0fc416a8137023e1964401817b120a592424a94d6920b19fc40d87c31bd6553c1438904aa9f553c5c74ca18bf632849ef843cac631b14491562b8c9615d4b214be597ca300ab14c6932a72193a63bc2cb2ad1173e63b8c310b9e466ab04cc87092a31eab00c4b718f552fea5f8b0b166e136459254bfac0252fc26f8b02ac032c1c26e8b1c97cb137c5f255fb89be2d92af3cb8109ba2da2af1c3ff0879577eaef947ca77301b403980ab01664ee2af0c06f2ad15776a9c82bcab9306fc10180b6ab8b197421555b780de0074b2148b39166008aad9c47308ea2c02accc5231659562e335920cab0f11cc30855858bae275aab4c2bf058201c4a9c555180de01c41605061aaa244fc2a09060aaa314f429d905caa8f417c89e853f228954e61488022aa57))) (q (ReplayFast.packedGroup 6 0x2d8429183f52a5e2fec7238b78956f30e462c91a709362ada545c33706aa085c3ab89af061a047c0378ab9157a0d94a9c865910561f542fd82cb1ce60704b0e8a8b171d2af632c9225106220f43e485230cfe54bc5c2956b180d2ae64d785fb1caa16522e7cb610cfe148c1fa8bf31c8e2dc219bc355042e0b9c3ab83370cb220c43e49225107a19bc2b88a490b9e19fc609956b1721292608f86590d2a1d7416588d3184e165c14295aa920b0b9c3378571059617ec28f89af1902165c2ca93b906ca008c92b81ad17aa16e2469c6a10d0d0cde3ab86591492489434a88310ef2201c41e875d0f92312c1658b7b120a234c08f8c13157258ac137833691a7148c4694a498eae17ec4d7830d023e2af45244b7b8cfe316c609849b15712af61b585f98bf21652524d2251062201c41e87c9189619fc6468c1318762ae4523c5cd1239173e6388c092c9e2e1a25cc91f0c9a1904284845f080e006c19a9255199a166c35084b9022e1a2a1aac2e706aa17842e182170cb24894403861108e611d45f1891d15310d5617385e1059619742fd851f12464ee43408355026e577cb1585cf199a166c1b284a32c51173e28f808d0b9e235c0b3491fa3fe49bc15f435585ce147c2f085fb27720d542ed85c3042e1d5c16589af148e047c48f864b052207342cd83652a71291e4d782e70a3e17842fd93b9059658ac666859b06ca31dca9c82cb24de47fa48fc91f0cb220ac3ea88310f922a2c33f8a46923f19644e1882b0faa48944038a8b180e2476137861286ab0b9c2ed865906aa3524290891e86ab0b9c2f08355090e176c10b8659244a20f448e860311a6241429082db16f50d56173865906aa577c29085db123f489441e88d39c0a54bc5d14355842e1d5c17385db12461a141aa85fb0cb20b2c4d788d3023e58ac666859b06ca31dc16a9225123b20f46508905972235dc5d148d38cb220c43e4867f14910d56301827d18122abc13790e8842f0b9c9118216866f0a1cae682ff052e07040bc80eb0b2e1ab40b2421791a6241432c82cb042e4894418882b107a1f243ea83371a92148435b86bd0c460b541aa433785962fdc6d68b8a835358ac0d4833684332a946d68ab2842f234c482865905ce2afc62f8c1b244a1a54369883d0e8e1ebc137891d042e35242908e471731085e55f8c1b04de1d5c63c82cb2c5619646428495123e07bc10b8219038201d42cb85990d5a0d1c99b8168923f196448f82c0923b170c2f0920b08e23102469c2e70cb22414912883d11a6577c290952f061a176c35b866b172d234e482830d135e0b9c48286590596147c2fd9225100e314c36987af0d2a1d1c41e89232c56176c666859b11a60d1c1b28495096e31dc07582d502d24da42168c19123a2af2629c757155a300c186826f18a531462e1880a861b147c2fd82cb1aa20dac1bc93b9061930364e3826f142d24161739223026e047c32c8757059624149128831105620f43e487d5181a314432c9225107a2e2c32c88310f92489441e849523422fda628cc6b1b5a3142606c65918362e6416d94de920b04dc32c82e712462344912883d120a323c5c5cc0d2ad62e2a647c659026e0b2c2fd88310f921a543a39225107a201c4d7811f00de37ac1f88c8f16ba19ac72a86b90b2e0b5492b4c8f8a3e55ac6478a7a923b09bc48e49058cb220c43e49225100e047c4698deb07e22412715c51f191f09bc72a891c920b147c2fd85c30bc21a14308846b088205640aa8904923b17ec30a861308d6170c220859700ea070410e48d39566303413785db0d0a09f430190e891a31d5c51c456f900e201493c91950d6e1af431192e085cf05ec17389e689730b2c0b393ed00da2472173c75702f65414912883d097200d20bdc17b006a3524290856f191e19641549225107a38ac702882b0faa489441e880716fa234454188d308e648bc35e86b70c2a05bc311827105ce0fcc2f84e2b974a381633586b6991f19645cd8bfd8cd62f225e9c6591ffd2476056891985e2486248bd225107a1af248ac26f08e63f52410c8070c29200e22f84068fe703ac0b2456f8ade00d22ecc52128f915be32c882b232a12e66a484ad8a42513a19bd1fb066e14221aac2c103de17ca01ac03506aa277224cc8210fe216a21aac03506aa2cfc0bd8b1907ea2cdc3ab9505123912462b8849086ab05ec01a87572a0a22c41aa4497ab522c8a1aac2cb06932cd458882fd906220ac3e491950faa36b20d4cc271aa20a441b040778ce64f2a01ac17b05fa00d40d48c5d0cb2321c3ab8c73059601dc5c98287069212ac91443498cd620ac8ca8c91278646ac64785630bba19cc1ce85bd13261ae435b82d50a422f4c15e407799220e9c5c98349092601dc2b885dd0ce60e74992919283e346443024077874e324455d82cb0cb22e4c1a48499092e18a4143882b0faa465441887b30f4624644018c8f2ca20b941718a8b27ba54bc2f9829107e614840f8836100ee12b49144077922e245425c80f50d96063c9b0906900ee107a1a4c66b050e196440886dd10621ecc48b89150af64eac25993c323560d541a480ef0ade1b2c3f984730bb218423eec7dd0bb120b61ce83ec901b0a1c91441a9905a297c24a86591056465441887c9101a1d5c41587d510621f241658c6126420fd48d7811f2c4a14840d4480d901a) (q (ReplayFast.packedGroup 6 0x7bc55ad2cd0be5245655a8c571652196448a49c58596307c5fc8c0f27b2196457c48ed87ea572a2fcc655006a04145f982cb11da27142918c271896195434a882b0e8e1d743e085f90386461c0f78e591607148c15e91ff05aa047c9738a2f8c4a13c22fcc5230bf1271601a8bf3020a23b44e286550f5a11cc51748ed91da0b2c6138a1c91db19545fa8c1315ea2a4c0e18b031022170c3f2934929121ff41a38c010d4635b2082c105006a0b2c5f9875711da2fb42918c3b16721964912883d1c8e2e7a61dc523043a2c7c32c9225107a391c5c14bed96521964912883d2ad62e32476cc0f15f2148c32c9225107a38145af421d8a46195c9128bed107a4b32082c655020a23b4291821d1876312e912883d1c8e2a0261dc8ed18730b2c613c655244a20ac41e87c10faa2cb210ec8ed0a46041432a82cb0a3e09bc9128695105620f43a3875d0f821f547238b2d0eae28fc33f811f15b2070c8c3821d03de01d46134b2d8a46159c35e917f0d6d23b65f989c5020a147c5f988ed165a070cb0e8b9091db1954a048b2103862772082cbf3142a26fc29187570596041461c8a1c820b23b40824c398caa159c5f6c523244a20ac41e87c10faa1af433f85f30adf0b5483241058a3e041457e8c09038635046b68bef068e174c8f941058caa19c428f865b0596284c6a0849d1ada3e4c08283632a7210ac2b78c3915de2fb42e295f89873174ca984b2187e209bc32a86950e8e087403a88110fca4d241a38b210f59309e16591ff02d20a149e44c1b8386086a60cd22d2b993046a868c078ace17ca5fdc62724512fce16581370a262fcc4858d49094614d428484070036246492a80ad17ef025c084816697e7144c09b865b059619c448584a31bc210045f38be397c654e25f3c69326fe590a5f1c0ff011a05a23acc759118d2e2e0e18b7ba87e231a5b9c26f23161df417c4b618ba6288a590c46b087d2c5ea0b85ba961f4764a994b0d86a2174c24a87e6960f20442b390069607196454995f9181d2af69658296957304340888164956f11e4ab84a8b9bd6501c2f84a69896e5584a004a4983864f1a523c757155d10661fa841892932db4550965f1611234e1a8960489730fd41a994912a4a1ec408f87f72bd647fa186c6552b2d0c1e32b91f129110b9e131941682f7165402681cc806b234c01a813702f61d5c1738d490972148418685c30bb617841838b2112922012469c035026e05ec32b88d305ce12e4491830d0d82176c5698af71666241616d925091a700d409b817b05ce241449186c1061a170c34285db0bc2180c46984d92245241601a84b985ce0b2c09b962b0a26352425c922305cd23be8cc867c8efb1b743be48b384de284a1a4c4a5072e0d120d4c6531fb900d60bd8349166a0d2401a81a90bc205ecacc93d102f61d5c591865715fa17e6912883d1c8e2b621a4c17b06922c9c0d485f9069200d43ab81a902f6178458d8b0f0cae11cc9e88a670f5a2bd21a4c1a902f623bc1a489af006a17ec1b585e10b2a15d42b988b2869323bc3ab817b05962c7432b834891df06a447785f986d626bc2fd8035059617842fc8d5091df05ec3ab94d70cae1254291882b235e46547028acc8f1f117c72641a9835200d2344c4551c99173e08f867e85fb4a343c741a982f61d5c17e85c30bb6173c360892329ae06a45888b35164e2c1c1fa84712bde201430841a98d12566458b8b0903522cb2344c9dd0a4623bc3448b150cd24b02477d2a31601173e17e85db0b8605ec3ab88ef15ee2c7453486570b9d23be13e860311de2bcc5328b0308ea09bc707920a91df09f430188ef160a2bd44828a6691df148c477490589b209bc87b48ef8c06234c26c9183237a11d48bd48d38cae298c57785cfa75a247217ec17b0eae488c17e851f135e17ec9dc85cf15ee2c745348b270cae0c3441592250d2a047c3e088070e8e37ac1f88e2a8b9f488c17e89af0bf6147c16593b915720d940bd87570b9e29945918b0316362bcc23a826f0a4654e42b786148b9f488c17e817b0cae173c5338b0515ea11d43d645cf8cae0c34291811f124d0bf617e817b0b9e2c423eec7c109e1173e3ab82fd02f62c3417e817b161e195c17e922302f62bc4291882b232a391c56642fda44605ec3ab82cb0b9e2cd458e8b270cae0bf22e7c5cf14ce2c6c5828af50cae11bc3d6d225100e42822e7d4a50d12173c584468989b21eb22e7c3f50cae2d8224dc641093506a61a6846f09b248cca48417b82f6488c0d4449b854a1a221aad58b14ed0cde92a8217808e05a20d4c2e70eae0b2c1aa82170a2604dc186891f0c9a1904284807311a606a210bc355042e0b9c3ab8337148e167c2b8866f120a196441587d5244a20f440386750af6173c5248e3f15160e9c24d8a9316b62fd4477866b1c0a11cc35c85270a4a184430a82e304e21f72545c82b0faa489441e880709362a4c5f38bf5189a136423a93e52756185431482110be5126eab58a7909362dca524caab18c630022e7c65910621f24912883d059629242e74a47866e0d5410b82e71516196441587d5244a20f440382cb157a2adc325829116f619a42b586b90be60b540f782c100de291c3fe86a1170b0d842ca4a4796f6121c5234b7b971e55ac6084a478c06291c5f38bf508e617348c04a47aad629e45238b66957b) (ReplayFast.packedGroup 6 0x208c8ca87db0d76151416a8179058229240b34abf8cc6194c33e8df31036206493c8813232a17bc55a4ab38eae125c0de821b0ca60a6401a8ab31163136c4588c6c956717642918663059629ec24a8c2894f72c7c2c18b828bb32e342c18b28892f086c14c80350bb22fdc3ab84968bb31d5c10d8299006a316c24bc653244a06a441e84db17063014b278c6c843700d414c81051676196424b864d050a2e8410d8c8b0a462ff210dc299006a041410d851d059604dc73d85d90a1214d441e94331659125e24b8299020a00d459d8659059606f46458523244a2044415883d0fee1f0459c44978532041401a8b3b0cb2308424b8ba10cd60b6c5fb96631915125e14c8105006a308459d865918b6322c2919225107a391c5d042998532125c59a8105193600d4a454497892e19345f18c5917a6086c14c8b81157e2ab453d8ab30cce1254a4d4b8198b22f4c14c8abf0a26125c32681370a120fc473d85210436159c14c8a7b0cce4ff255fcabf2c9a2e0262cc9df0533125c326829917c7147471a42998532086c5e984db16462e1cb268aae97a72c0c10d4a4997c62a3a14cc75717a60a6452484db21c2270a524cbd30532125c1428a490b0626ea5e9c75705322f4c625c4db13b52f4e5e98299092e0a142b386550cc627744ed84951cc12f4e3ab8d490a420a645e981370a26125c326850907e2352429082990596312c5328a6118b2550a625cc4b0531316640d881924f246546f88aa7248127164e284c098a70a14524c6551491309e32a9626965b14742628169085a538a24bc757092d2aae339864f148f15dca514497892e29445558a47092e28e44e38abf8caa070c36992150fc62afa555ca472bca086a523c9df092f0b2c14c8aab092e2cb426d8c270a46291c331865503864b9c369883105aa48543e482bf052a047c61cc62d09e130a633e881b10321f0c8ca8e9909e1125e14c8655184e1d5c24b4c2798722aaa58dc66324852aae3ab8aab037a0a6458d8b2d96060a6258dc4db146d2c0e32a8fdc95570a645818c5b0eae2c6cb018aaa963730a4b2684db16fd2c0e14c8c5b14ce2c0c3ab8b1a9607136c614479fa87e4d2214cc757043506f616595b703790876178826504c216ea10dc105006a0b2c10d8c9718fe327c32b82990c9a489441e821d0bb32e8473d85211c090a6610d8105006a325c63f8c9f05960a6410ec21d19150a6616581370a260afc8ff96430042352425185350a124c14aed84068437041410d8ac1166e070cb0e8b9a8437041462986550596309c10d8a6f158a159c2ec864d15060a6455d849518362c0a14cc105158a159c16581370a2639ec28485210a6a0fc414c88a505960b541749239016e20f490781930f3e2aa40b3835300ea10722ecc1050596176455d84950a462cb408f867f0f8a2a0c60dc2870cd61fd2596c2bf15060b54143866b276a48e22ecc105114a0b2c0dec13723fe207cb218993059604dc8ff81bd0042144c6a484a30a6a1424ae4920f080d086e6138c5304360a1432686551492041432a82cb167e2b6c2b3866b0bb22cbc24a87f516071f143fd883f165917660828b3f0ace04dc2898e7b0a12148429a83f12c0e22dc165920f016e0ba414cd4d918ad086e6138c53020a1954165821b053232442919225105620f43e0867f023e0afc5d282d524710a662b381050caa0b2c2ec81c30d2a20ac408875d0f821f9458381ef16062e4c143866b27de0a62583c655160d176608282cb15b62cbc29185d9023e19fc3e488431c091766291856723fe07bc62b421b8caa0b2c09b82bf05aa176459f8ba50386086a2ecc2cb026e47fc0f782bf05aa144c32a856718b2489460d8ff7107a189c1f885d90d753166165813723fe264cb21881f0a2656dc62c818f02ce2a3c47b4c59826e2b6c16591ff037a07bc90795c907fe3164a3e4c27820a195462f8c27152e2aec2919225107a391c5414c2798be041462986550d2a1d746138c1f05960872635c39d07c90c1e18381c3165d318e165891e98bf317c5fbc513026e0b2c3268e7b0a12242c29a8919015a2f8c203801b17ee495262fc137059647fc15f825d2b6e246262dc2cb026e247a36cc5230db219fa62cc52118ad086e28981370cd60a1c165821b25ce07bc29091d098af381493d85f298a70414626cb251562070cb0e8b88989717445f64c3b8c961812614c6551852070c59e4c27967e573c5d24c1f8caa2cbc8f79652981f2cfc6128cfb17492fd63e0935897db1954912882b2b2e201c3ea8613041e301a5ccd581180d2dd60d38b11848e4dea55fd349095e0a6a25bc847096d2a963ee875284334e644024105820a00d4526810504322afc59a81c32c3a2e6210ccc0f17da195408282cb04322c445598aa507ea5022588c51d1ada0d1c32a82cb105620448ca87c10faa1f949a481c3164e36b458842198caa20ac8ca87c10faa086432a88110da61f9490a8bf516ea522447681c3164d2dd658895cf16e92fd65fa8b1c981f488c08289c70a3e041450b8b210386277a590c655164250225fcc08d29312fd655695cf17012fce03980b697db488c5f94be38a2604dc165840117c504169118104938b03ac9144915823e05922fcc5df0ff9041601a8bf3020a17e44e2891517da4a8c52b4bed8a462c4c32c9225107a391c5bb4b399606)))) (q (q (ReplayFast.packedGroup 6 0x53fa183c655060e10fc54b8497150510fe2758567006a146425c843f0bb21e7c143849d184d1e7e3d58b6e897313ac2b38655006a14643ee8c4d0f3e070c25c84950da6306c5908b628f3f2bfc24b8ada860f1d5c18380350d7e19543cf8a95150219ac16d92e70a424a9a3cfc0350d7e14643ee86710d0e1e7c2e187b111da292424a8a6d14ca0a145304a658ace19545338b3894c3159c32a8a6114c653bc335928894931f143e487e31086500c548956b14e923b65498b9114f11ec65328a77050e2dea183c757060d10fe941843e860f00d435f812d0a3219c4343879f0b86292418387b111da1fa60e1935a860f00d435f86710d0e170c3cf8519060e070c46387e90eba0a6c2578b3494db00d435f851918c6047c27885210322156a183c655060e299e1a8960a9493170c01a86bf0a322d845b38b7b050e1eac5b24949857e4c148ff49198ce616e2476cbef157e2db2469c693006a146432f82cb0d861acc0cb8561086235b221fc51906d211fc3b284c7094210fc3508445087a05748f58558887f14642b0855702ba47ac21f48b183863aa2411c215195904b63ab812c8f632bf45368abf15b113ae5d28c2505b613aa3acc0ad05e1176653787ab161513ae6078ac4896711845f9429d8a42391a0fcc39d07d504b6581812c837b0d4c14e412d837a07e431c82850caa00d428c82cb0d2612cc30086b30d8613ac25a85d909721254b02835318d22df42b3812c8bb32c6459f8a6f11da2cba275c0350d86193428c82cb026e39ec28485310aa201cc20381671232006c056809689670a1401a85190fba12cc0cb86c3096a4e7c27588d3192113ae01a87dd0a32065c361939f185112d632a8c83171231cc2b3812d0caa4894a04883d09d63812259c0350fba18e432a851905961a4c62684b509721254b028831068e0d443d987c9096603ac0c881652932047c2788deb0a420fc42ec86a1087a11fc551894914922c322ecc5190d6610dc9ff44b9982a2aec5c9965119f512d657f8b3f14de2e0459741f9806a146416586932ade180401a86bf0c821f7434385c303f212d4911879f10462d8225ac6bf0a3229b456c8abf24462bf20fcc0350d7e190434385c30fba0b2c28c86932ade0a1425c8197116217642b0855b023e11ac21b85211b7e03ac0fc8759171612d23acc75906a907e63f389dd092a1ec40fc47e7ab162b3a25cc5670d7e190434385c3050a195428c879f16f6299c25c849518a61f9c1a88b39aba229d225cc4b914f22ce45c8ca9d29de4b8cab54a6794ce12540fc87e706a20c1a533caf514ce2afc5684b7b8b861afc5b38b7b170f070c4e14b6795e62b3c55f8a649047208c6098b9105b6599a5b0cc09155e2c8c5c3826f2c25208e24a89488eb3070c14a8b610eb11e7e28c81910bb112e60e1879f038658745b3430795962afc57741f99046298a0dec655006a06f40fc87dd180a0c1c6348c9106a647a4a484307837a07e460280350fba0b2c18384b914690c1e55d830718b930160de81f9006a320c62a87dd18e619541658c6e8fbb14bc6a441f9806a146416586930c0255ba0dec0350fba07e40de8c3f19063244602847f11a7234c6274c3f83f206f401a8c1f180a11fc614cbf7092a208c5154c1f8caa00d45588b25180a11fc61b85d32bf130165e9803497ef2f4c235847f187a53bc2e98bed8fc254ca5e9c6c316e7065c14cc5190ac107e632a80350a32316c5208299184a324424a86d3244a20acb0287af0ef21f041a383510966313c075847f16e654740fc4b73892a146408f84f11bd614841f8855902aa10fa14cc9cf18b6290401a851905322dcc5c0c49514912dce62d8c1e8533195460a8aff161a125414c847f2bf24eac1ce85c3068e0f92586cc15161a2fc259dc66b14f70b6c53d47ab8ba62fb225ac4b5092a1eaa25aca67153a58f425a4b3995262c3454847b1892a1ec259ac6552c15252632a93ab06a22522596c5190d7e2c160c885608fbb00d435f869305961464a6e956f0322158421b810d29311eae3f384b306a21eac3ee8a9c8f631f9c25983510f621eac3f287c1118e13c40e18b04957f09bc16d943b16e62ace29094e48f3f0d443cf4a7b84de3882524cb21275615f45f64993a86e1ae23f9c66f0fe522c601a81970d7e0b2c28c86932ade059c21b856090470d442e987e68fe71afc2ef86868bb31afc9cf44978dc255aa14ec351185907e616582bf03f2059214ccc25184617145f64105890611ec05b4035892e0a6401a821b192a041464b829d0c9a0a14320864b16622e5491480eb0bb231d433ec51d098117663338653244a206c33d85c30ec213742558c3f2786324c1ce85bd03b20a8214ec299006a086c0828c97053a2cc45ca851d0a8b1274b11429d892e0a6401a821b192a041464b8653059631d426e8c3f16624894408883d0fee469c6498673073a2e54329922510361d843698287265a48a42e184ab1836158c2de81d91326575c14e4497853200d410d81050352325a10dc299020a00d410d8c9f092e136c3ab8c7c892f00d414c821b020a06a464f421b8eae00d455982850436194c14c84971162176453d8523092a2afa24bc035092e2acc142821b05320b2c09b85130a8a136c58f818f0fe648a22a2c21b1566352429085131216198c33e864d0a2604dc28482cb1032) (q (ReplayFast.packedGroup 6 0x15a41a58898a59b17ec2ce52cb8cd24832811c16d02e205bc81152c18d561aa40b252bd829249a27a4c14902863d2295dc0bb00ad4ac612f820aa54f4a9c3fb85f1040a187437052a79082204430d86b8945f148c8ca87c1145e1ada944d43727ad49ee2ab80df0ab549be32b92249f8f3f1c79c4fd7803601827e5cf3f1f9605147ed4fc79fae05147e352699ebe050c7a652578a5e39327fec1471ff9495691b8a590b8a2972921ca592c8e279a91bc5d10b962952699c0bd02924de4699818a8e5b00c410a872d191d48ce9d480b68e9f1ca43a75231803e0e0290ec02700f5486e8f68dd8a43309240ef5217859e059a907c45f09fe50628fdc45f283147c6274813aa3cb4e2c13a51d9a52e1c0a8e8c32d089e0e3a6a8cd510311467622a93e2a33314542b05197851e0aba8c9c06900ce3d2a236c1a5041e11b2524c021149146463c586f6a31f00fc0e981cd231717f42ca518381b60f8c24792ff090e1154221517f8d7e158267bc0cb19ed44968309546a1d315c42ed859684b706d412d81e49a7b0ec469e50e1866a200a150c0510541434613181ea83ab01340fb81d4a19b01340ea50cb8c9214142848343100542269da86baa107117c20250818a5a04c495587cea0cb104430847f18fe22102831c17705c63fda803d36925c64ac27ffc65329f93fde066844d24e133ee2b387e50fee33ec2c04fddaa6a17c27eac04d17dd3f4e21392689f2b1afc3434f89a43e13c27c1c24929693e067c08f890cb23e0a7c4ca11143a28547e98a1a9f07489441e952f1c8e27e27c0c9e513ba27647e989e29ef319ac90d9238896348c42584ea99b9a115c26b4ea380de037c95e4e998bfe09f2368c32900721b42749c04f26753a1e92481e890e701c4036823910e539fe01480e50286030c0988c4d00ad39ae22994209cc3113c196838c9cb303940b681309c6b14f40b894a89c5711542138e25812a006c203470780521c1a707c3270756380625783569be7035422a8427012a006c2024dad9b5a1de26f8c50f294d2c3e23a8b0e9aef05bc6bb4ddd818a015a317c62f1079371e91693289b67391ca1b8b209b5b1da49934d9b81e6409a6bbc0c30302354697b80569a93146c25f4d0d8a1e140a67dcc07038207bc11d4ca986de49b2650c36f2789326e28b95168f4b112c3d247dd81221f7264ac5ff2a15324e2fd8ea2991f02fca314c8d8d7e4a9a642c0bd1b8d307e2868c1e984f17f46134c838cb255fa63ec291297931e632a93a698ef1b0c95d4c75878200b402b47358e6a1ba4002c5a3000a077a638c657246d31be13c8277016d31b6079932898d3012c1bf4c63a42e4ca262fc25926cd2af655e8b20986b555461a84df18f13176042951a98b701b40398442961b51847818b0d1e41316616580b105e25782629c57306ce1652626d2ab0dc930fe16781971b7d2c26290855a891311542444a69961229a2614c40b00b9309e2ba81c90b2d30960f991a8983f14bc7204c19893a58b2609c28917c9303e0f78d12981301bc03891fe980b1a940b54bf7a1963e048404bf391aa43347c1821521052fbe039958897d32fa48688f95042642525f4cbe9041e08547c44be99ef208448444a7185b60b645384be585b20aba5ddcb810d650c861908506972301342ca4b8b806634320bdc64b036205ea5c0d24f02cd2b6656c8bbf09ba2f3a56cc4db15b12dee2058573066a166a5b6c25d04152da673f805c96cf0d042024b09abce137c58446db8db60a525b2c6592a092d860aa815902392cfe80982f720092ce623183a4964719ac8db4b2185b20bea586c3ad1e152c265b28b6909b62dba549c02b2635234e4698a9296070b645a14afd8052015a557caaf272227aa56cc4df17750bbe05682ee95372a7c26d8a9a958b011c6544aa395462b0426c8ab0957f0a9c08e4abb88b21222557c2db05be27fa477c66311dd2a56331919695272edc16f8b6295230b6435d934d05612a0e92681689503024491a4a799dda32b47d04a6d8cb23892534ce931711299e5338bf11816136460e4a6797ca137426d8be894cb06442ac4a6185b20ab2524c293067125260298db291db2eac16f8b5891a70b6c16c8b52916330542918c1c8fd31464ab747e7831a02da3eec51f1b351ec625283448f570a241438b4a8f3f3064ab545d99c02482a2eac08502cd13ae16c89d2896b2b2416f8adc88f7530ca27435585d202da183c0350a3204b418386c3032e158423f88d3096a0d54331944d08f6137459188b1155d11ee5508b6d2c9a2c221aac0350a321b0c0cb855b0a42158423d848308d6234c45f82cb09d6175426e87e7020a0ba43d5828517160d52275c0350a321b0c0cb855b0fba14842b0847f08f6120c23588d305961e7c3d582850c7246c421b81671b7e047c07585d109d62e2c2ec47ab863e4fcc15e479f8ba2521a25ac0350a320c1c36181970ac211fc46984b52446320c5628b3f189e174c3f444b5806a146418386c3032e156c3ee85610a4211fc23d848311a60b2c911879f050a18e425a91b117ee10dc24a81671b7e28ac08f80eb06a24874278479f806a1f741658949183e047c5fb8495145613c43e287e329dd1766ac58a7489d7159c32a89dd0fce12542788a690f8a0d443fa866b159512e60e1906287fb47946ee83fd23d50c1e183843f8caa) (ReplayFast.packedGroup 6 0x39437286e91a7e1e1c94687bd16c20d6c07e84e31a063dec4174d8d8cba196c70c83dd0bd935de32e865b28ad35c610d818d0222043c663802927b238b41ca865d0cb612bca2b8d679c5a359c71180c700ae1b8c3c68d619c5a197432d8d610bd9359e70c8ea907ba4dc2699c21b0222043c663802927b238b41ca865d0cb6067c05c80d101be340c71183cb00ae1b8c37286e90f1a4a343de8d33095e530c6b0d44d1c3a112c1c9859f0bc934ce10d8111021e331c1e5947309c234fc29d813b1c5213fc2688e1f1cc238721cac21b27b2197432d8539033a06440cd8111021e38b46638029072a12bc1e284e10f6e1ef43c686e900ae028406394211c46539470e4aa383fe0af21cad3ef1c5a18e43558e1929c60e9ca269433297a0f7470e82450a5e388c225813b018e252469f891f02e60bb470a421ba7b203ac354865d0d3e196c32f8d61023a53e4257821b0a72156c15393ef05ea13441ca94e31afa396c1be840f29fa34cc68b43958d521a7c2b0855b08b24f448cf839528160964750421b84362a8ca7c4cfd86560e4a551c65b13be136c4f346df809a33f41c143958d3e1aaca03831e843753e425780eb1ac204749ec86a90cba1aac32d865f01e603d415393ef1b1a0bd436f816b258253bc10d8395258e02140458aa309a2359c19983849acf395c6b38ccf02e20152551c6310d561a7c31b84d715463644116831f1a5a397a551c2f50cba1aac32f86a7070a0df401083a703a635dc1818de8872b197432f81cf197235546d18d9101862b140238d99197615046c9818b0e521e9210dd2c10d561aa40b593ef0cb60474153865d0c6a18c434f863728fa0c7ca6c951909b62a8c6b884d704360e549d982592ac6397c2f28ac507d9086e29a821b249935c62688d70a9b31aa431886390d5618dc6378221057a493429a850308ba135aa3ec1c1050e196c15386310d561a9c31b830329b2135c6b88de99bd208ea6b8c65d2a32136c6b8947d15455466b2a8a4caa2f14847bc54efa7de196c15386a90d3e15842ad94ef01aa14cca86c52f06aa493236fcd8d1ac253e49ec80f30dbe136c32d89408dbf0a1c07980eb023a543433386df12720a7c16a94eeaa1b0a1c32d86a90d3e26c42ad94ef29b31484a6c54fd8d52197434f865b0ac24e7c21985ed1cb53636a7c8d6127b203ac08e80f329fa36344fa94ef8d3e1aac32d82a7063e4fbc354865d0c6a18e42b0855b01c214cc297874918de4fcc4a1825912320af4a77924d157252726c6c65b2a1935de65c8d551aee3632a7ec65b29fa543626d89fcaa1718ac14a54fd81d60474079865b054e0bd49f780f50d521a7ca7e855b09a2501ca718d7d19ce39c406183b92a0b015c97b818aa80f1a7c354855b0ac211649e894071a5a502c75054fd8cb61944a7e8b9aa9f353e432f89f0aa07148423d54f9a9f2196c32f8a40a9f34f64333867b29f2206aa7dd4fb0cbe270aa7fc65d0cb61792a7dc65d0cbe5852a7cc651244953be32e865b18de073c2f28da2a9cb0f5c2f654d985aa3de2a6bc0c300ad502e32e86350d561a7c32d85e528160c7c4a182592ac5502e32e86350c62196ca05826129d135869ec94d71ac212bca7183e102263862a61c65b0cbe52fc07994fb136213747444d61a986044c6b054c3a9b2530c9ec8541022638b471183e329c7197432d85eca9bf1e343db54d98d521a7c2b093d90cba196ca6c85ed29ad53669ec83e329af044c71654c38cbe28e2a5ec6a90c621a7c31b84d728fa155aa5ac32b1cc1529e0668274a94b065c2ad54338d521a7ca1980b6a8171aa434f8d2d04ca502aa51ce5b009a50daa4dc2491c2152460d192189d1330c407989949aeb0cac02d4d719aea3a246b8548b8a721232744c53d0a823a22a44c42d07094fb61f583ed27da521e2198ddea8fb0f441eb8e5a9bab030473084131ba9518e2b28898a89b38b41e98e18a87f031c63a543b8276247a754c6310c6e3aa405b4aa38cb6197ca5f865d1546070c63f94f9192d50de32e865f194950ce299940aa80f1aa434f9403a33e15829ffc6310c6e0e6426b845907d94fbe31c86ab18120a8a9ecd3d927fe13749f793d90cba196ca0180f32589500e32e85d112754fbea0180eb0d521aaca9585c30cba196c9f79254a80719742e88a26a7ff197432d92550cb64f644f380f31282224c2e1865d27de4ff664e8a2aa7df03ac35486350c621aac31b839d09ae16dc9f785bc872b1aa43558394a7df119c131923327da1f9c0b553ed81aa033c1f653e38cba196c92a53d98cba196c32f8a3b0ba229029e8c6a90d3e12140cd85609c1f00dc70742b3851207cc15949199232558c1ce85eca79719ac16f8838a7931ae497188c6a0cb41949ee4cfb84d233ea27dc34109f610326f0c1391bc13dee0e18f7aa78f17049249286a7870fd42059156a76b08041614cdd803233729d6c043013549a69348f92a75317f42cb4c478a36311a62fc46718bd2d9e2518b6685170a2c14b538b809e03141238ca690770bdc125883aa6ff1ab43578166a6f7008400e8019059657729add1e527054cf6286851902754cee35686b1047d4cde0229206a6432da419a805ca5c304347c952bd9f1e1454934c04b097d3ff616f828f055915a62338d1e86974af47fe9268838f085400980070e624ba43958c8f038e))) (q (ReplayFast.packedGroup 6 0xccc3078f4329de3d123bac6ed24ce1dd4a924d5987720f1479c8f3708ae3562677c46b19de3f32ac9c59f233a564aab0c33329dd553e2458517091d07d6027918924b63cbc7958069049e07d29b7c17126dd507e29e82f70311472607095caa377007400b801f00e6058479d8f43089e3ce42d683d7283d1cd6394859f0e693fd66db8f3a9993103420385110a091dd61d3853b089a56643d4877508ee183c2078f430aaa0f4c2748f371fea14b263acc751e6211748e44c7588ba31d479b8d592a9d31d69338ea5009e1134acc8c7519921b9c79a8ff52ac246ec7a24ff5874e14ecacc81771e6a31d437687a91fea0e74664c45d19923d12ae7c2591e893fd6acc846b1e763fd42248476ab97096498555c5a9823cb2accc0c70196566269cc3a91a7147268e48f44ab6f4e0410555af8842122aad4c0c9018a566679495351d49565e0629382ab2736ec79b558b818e3a4a8ddc6c71e5d3f5e1ec8fd72375562639c936b1b7556060708f3d08961134a928f38a5234a4402b557f99e633c4225844d1e7253a47a04cb3848e083c9ad8cb326a955360b88f29021e5534752557181b202daab0c069049e4b52aaac1111e65078e94881e2aa9f183c7a1554daa663cc4066802b00ae1b8c3c68f4508c2398479d5547805654ea181c3031e6555161898f32aa87183c798553b818e015aa9ac11b1e6554ce1d88f3eaa6357a4030552da4ba3caa27dc45f09f554ae1ea91fa906f01a441b519d88424672a92c4d11e8152661659498aa3b3c9c799551b9e6654260898ea529fb0ee479f4f27a9fa05b40b8816f1e4e3d0479a806f1e8a365c69654fd82223ca2a7dc1131e6553e61168ac4a9df0f4ca4f4fc385a202140b54b5f820204e25a6cb4d1e060ed48ad4b4d87520ebc78b434b86963f0a542c2d9140529ce5398b5f05be2ec2539c2db05b22d32538ca7114e60b7c54254e98992133c9244b5d96ba0b7c5d754d989b62bdc26d80f31315530e605898f01e62bfa7fad4c31fea105479e54c3882e104479d4e27999e51cc66b4d278216349c71343f98cba0fe2a5ecd9d01fa3482a5bc8571499528e02683848ef702ec3bd54898086041aa39c0470cba197ca39547d8096041aa39c335291107de32e865f003207daa2bc4db1499349e07e8d26a89b03f474a543781fa34a2a10ccdf281703f46575409884e5672a03c65b054e38b29e9c047286d4f160bd81ce96970b6416d8b4a864314dc19080b696070b6c58153b993aa583c50c53a18cb24f9a94fc0d923f7010403044f7877e459a214c42909ee47ea866c38300424332944c01900420e0a90fc0f32b5e48a2442c49d2b2505860b085c3243e02c400e81e5073a02cc058940682c322142eb8160a50b03cc914521fa7a605827e5d3a11f9547961b793c50d5a35b28dfc36f250a4a7a8d9c515237d3fee33188389fa3194c4d34fcf819a11b27e0d2891c8d3dce1b78d6c86431a44059807300de0c827aed5f105453d6e03680710d421a941204abd858e3022453c6552811220e2ff91b290ff487c27a487b83ca16e243bc289157921ce16d886282c30584449484b9fa23d740a38ffa8db73dcc7e0449b9eb63fe40a38fce82c3126c05885c302c221fc178807100de0b14160864123c9058624d8161109621ec44180b105520a3c16b82eb10e6070436d93b9114d1b6e44181790db621da439c0b109360aa4175888310f60b5c055828110e505869dc816090e7502c43953b981d621ec4418877050e0a5c3a98ed5a32a55aa0b0c87b110601b400f801700de05840bc8c590cd6264c43f449b854602c42e1807100de3b5424d94a09f8f05fc4d34f51a5a23982788c5fb27720dac62d4eaf8b423c42756cf511f8d3aae75694211d56083c75754218422084c76b540b80da01c45f954078c1216ea9ecc641296d4f46059807300de19c47ca86870d460c82983c14503054b06038806f05460b048f2c6a50d0d3b56038806f1da93b76038806f05920b0276ac2c705813ab67568ed5042a3b728cfc4a30a1539ce2fd8e729ef717ec2ca4ea984824fcc1214de1894e378272bc089059217fc120824304020384b2280229c531114220834707e2492a711c76506d21284a7b4e1f8592008c10095dc9bd317f41bd95089b5b09046c6c0d3012935de15d864e93270b644c98b209ae30a3407682969acf0b646d68b209a07339c6818e8c9ac308849834815a6ae2052699c3b5078234ca69fc0f3125934cea518e709a070ed4738421b86a627620f0c0c7018a380a0ccc9430b7106360d181e081fb086c9ec81111c5a35dc10d8111021e331c01493d91c5a03f471180c700ae1b8c374878d0f7a06341a384af09c214ec7148199072b13441f341998cba196c2f484d10b3e36ec70e418d843604440878cc7005203f471180c700ae1b8c3c693d91ac103f610d80fd031e4f640888e2d072a063425794c307ba38620c6c21b01fa0664088810f198e00a432e865f27de3aa40c681cf1b1653ec4ed418d848a0bd410682771bde03148f2805681fb4fbc10d8111021e331c01493d91c5a0e54699818d1ae235dc6818e23018e03f46b34d038436044408793d91c5a331c6bb8d71031a0e5432e86350c62196c75480b51b1a03f405d80c51a0637bc12c93b329d2123a07ec141043604440878cc700524f6438380570022) (q (ReplayFast.packedGroup 6 0x1f22c0c65910221a543f2875d2a1616024e2c2890d6227127c5c66b0cb248943b091b69efb1ff41534f458b5e43427a1c36b25993cfe920883d18731da43e18c39055d28865108f3f14653d0603a821117ed0e0e0108c991ce60e0a79fd38f14420d345134a2194424e3a79ece051e774b8ca0040a58d8647e2050c4e10f6e1eec3c68727071a029405081829e73114c29e838d29be138279bc0c905ee0aac2364f358afa016ca23835a9e67114429e852c9e630f1471a92f729ad3cbe67b928f19a13cb607287069e5711449874f2982ce010c0b24f27809201140b44f0b809e525a752c0ab033d2c3e2e98b0e9d3b04e447b4e919d22491273bc0432b5935660688d5780860252514c52326fa13c20f6ca2903d9353632c91b499e70d4c2bf4cf18d461112677c2d102c9336622a84271c9931d6039845f016d0c6618c8f971efa083c7c54c458d860b3c74e4c05969a0f047854a8187ea4b4c27949278ad20492404c5c50aca1844404857e86d30da4a3a489f8bfa166a446c63d0c7e39da41dd22d247120de1a383f10fb907ce0f98ffc8eeb17fc01a47358886035404947018cae249a36ac5ff15011b2613280b68d8f10b475c45a5829220ea223c2cf063d0c6618c90d30426425a18cc2150422422a126c6a3180907d60658d5683db52ac62241db81a608849af40b9885a4e52009c0ad03c9003e009800f1e5a530433981f4801f003c00980dd1e52093479c84d101c23cf479f854129f63a941e594ad0172293c1ce8a248173003c00980dd1e52038479e824d1e723cfc2a084d1295a3d040f680b929f63a94027859f18ea3cec9b781db13e909360f6878d001e004c06e80e11e7a02e4a7d8ea5076a112c73083931e8a3cec2cf86c71e5e09344a48f27023907d60f6878d001e004c0708f3d015a53ec7528cf319e253042cf9417099a3ce4ac092d683db1b8c007801301c23cf405c94fb03ea3a92009cf3f1e6207b4796824929f63a9400780b900260f2c1e78f3d1e860c6439a8d588027004c79c84d11e823cfca7d8ea51e62003c05c95250e4e1e9c18c8f3d089a14ec23b94ef0c1e4d1479b8f431e763d14a1f85ad0ee90c660098f3909a23d0479f8f31001e02e406f8f2902e214f40c482f505ee1d6479a40139e6207b4796824906321b8c3c692ad2a36111c36a81df00260e42223d4fb001e55540714319a9f63a9400780b92a364e120f6c00f015a33cc67881ed1e72133426a941683db003c05c80ad29f63a940f686e3270654b20f6cf31001e02e405694fb1d4a1e3479981112a1249740718e611e563cec9c1959303d9003ea8e800e83eb336479f400f801e3cbc03881f5016e097c7a241f5888e4c0479c400f86323cf42d284471e72003c0fa8f2d049253ec75295a9009e01a441b92d50b3e1b9ca1f8f3706661b24a0e8f448d9353ec752800f074e549218cc5a5088e3ce400781f51e5a0924a7d8ea52b52013c22b8f4519de058405b825f1e5e01a436492d5106e1b9c2cf8319238a3cda364cf45088e3ce422b8cef02c202dc1328f3509a205dc7a045a5814a111c79c94fb1d4a003cad484d11e7e3d042268f3d1e8a33bc8dd83cf01d2549479a87271e660444a0f8f28888f16940fa8f2d088e3cf436a800f049253ec75295a929fa1b222d2c44f0b4a3cea36ac5a119dd16962238f3d29f63a9495f94fd088e3cf400781f51e5a53ec7528f4519de097c2d08f2f25b21ce4956936b0dc60e440038ddc888f0e2400781f50b4a3d142238f2f00e2227a223c1f51e5a01a422594fb1d4a0ed400782492b52013ca8e93fa83eb07d41318f4483eb07d479e8cef02c202dc22d8f4483eb003c13481f52a863d0a0fac1f50b5e3d120fac4471e72003c0f381f52809111e7a285b308ca5012007cf3124b63d0c00784471e5a16cca6044479e62003c223930127e5111e79986d51e7a5664798800f263a496c7a194fb1d4a013c7978069049a4b6494095cf111a02dc2238f270e01223644685ad1e891b56a9d8f30801f496c677800e845f122caa7848f0bfe1ed2007c22f001e4fcc797400f9e724c74a7d8ea51e7a1b5479d8d4d1e5a0934a8e800e9a9b08bc12a92328dab08bc0398f450607096405b422f9e7202d41178281088e4c7492d94fb1d4a1b5479695451e52030c7a2846708c235347a08f3b25a201ac8b083031e693536a7d8ea519de11847fa8f3c8dab4fa435886ad061f096c9978240845f4c7479c94fb1d4a33cc678953b1e7a3d146a686d508c23cec6db936b0dda54d40158f2b045e0c3c799553ba4b633baa9ac3b52a7554ce01594b5a96a015a98ec59f0c063d12980c4651e89496e92d859f2b8a496c0b085a11e8a3ce4950c259047906360c6929180564a4292dcf4502c253ec75291c904b23cf405b84611e76119479c8db726d61bb41e6959929f64e147524fd781b63f5a660c46104b255c2659c44b075233022d2cf391e5a09240299599088e3d1423084671e763d04035832d2a664a840b88f292a6a3a94730936b0dda4e120fac2691e8a118479d84671e8254cc196806b00a6566422381ad036a3cac79782472a9a4a820f6c0ad24b63cac37587510dc64c046598f35022207b40b78f2883db02e405681f503da4624abf8f2f263a16947944cb3815a496c79580b903da46240d08cb31e5d5496ad48cb0a9df) (ReplayFast.packedGroup 6 0x152416482cd041a33cc097814502da25dc017802705c304340898ebc825f01d42a78067023e0bb482f8173021a3f2c7ed80e5005e044c2688ed120de013c05d882f00f60ebc37792e920ce075c8dc812f20ea113c170936099e70b44106905b028a05b44bb8025005e041c7f64c7185a20b2435886a5041a3e3c39894590272153c9f592e10216406482d8fa1028a29e260bc2df12c52c8e05d8d008257032409542ada85e2172095c2af055a04ac0d28d428c430fd4578454985921524168862094b7588c4b049c594721f9694289388a931ac42518a5b0a0a14842a482cd05920b441068b230fca305c6388cf31bc22b6c4e28b529bc314849694cf3930653f44b94c718a422f6ca7e8b9a982f476c57f86590da64854abb91e28fcb1ac425185050a920b34168820d16ca1b4c90a8c170fca476a60bc2c90a9214845b29225107a391c5a98b6505b2245a5f5d2150fc92ebeb118b409647198c32986b10946296c282852117912c7616d8ac694b70b24168813894173aec9a68c1292cf01d41348238927f4d3c5f247e5a9864ca457f47ab99ca4c5a3afc2d7232d152616882c90a92188609c8c1e8a930b24168893f059a15244e982cd05920b4449f8549125e188432c82c90d4a1ac498e86950f020b345d58bcf02fe4f5c5a346218d4a152432c862117522ebc40886dd0ffa170cac346218d4a1ac498e8549125e03ccb2c86590d2a20c4942875d0f660a1c3d5829b243e259ca7681c1068e0d4c08f90cb2b19152635286b1263a1d7c2a4895512a20b6493787610fca25322a4c5490c4249bc3b0877905b22c840bf8ad30fcb0a3c335829e8c432c7416c817f1642489c3bc87770c3618843b491950d7653bc5f2454995e22bdc579865710221f942a48aef253217e43fe8af915f6170c6794549a4de1f5c32b834d08de1364638854902924f923afd31d051219643af928510561a5491492ef0f02282c509475f8cb220ac3af8931164624b2505cb210286304a49fc6a5127e1ff2504c17f1641260632b865915e524fe16682c905a2296c358893f0bb6525409c88f707e253ec290898113ca229c4f049818b8619644c08a1d1412159c5078a0b142d282660b93bd17d526062e18659130224ec5268a2702fe11d49174981941226042b38de10ace24cc505c4751fb926064c094fd12e1282632c8a0914a205fc91382d9141528262b38a091bc3281c16c927e941319640bf9227274e48bcb0582d9077a280249fc6a50d62296ca068de10ce2128c1d2931d09ae148409c88f707e2422c5049265147e282ca84893e941328f4504893d2a1303cc774508b93ca49944f14c798cae19644ed4a5b8d621a94a7d908b07e2296c290949494b71ff42e185f925323504a84951114b6295c51f8a5118f224faa88d265114e2952845c4a30d6204e42844c79a11605fc63c550993aa27ac32c93cb13fd432e35886af2196166a598cb3112b605fc57c4c6398c6052a41dc83b265153f616b9497851e3de2566c59b07a6165a4b3cb5716e22b344b39497168953ee2979494a92f03cca4b54ef8a42569a127c251049e42aaa56cddf047152ae08689bc9b8f371c75d54a585b22c6aa4bc17f10ed525609c8e40a90f190431c86470c9a56daa25c103004548760b6921c8e63145439852338a1e48ca916c669245939fe0b68e7e9e6300b479848858cbe22126f0c4011bc14e2e034938aa88f03149c24e2b81aa38aa62ec2cf18b90c1e2bd8306825b15ec0965441879a551aa0fc0e103891cae361872aa4b71b0c92d4d39889634e2a02c0d92a6133060398cc084f7038413d53b380da4eca95dc02725753f4e22a8fd2a80311849e74e598286396262cc01f18b139262878e489ab305746ac519380ca464a95ec49d25794fee31d86430c0616f42328691240a347c02e53eb81aa521a60cc65f18314fa614895c8967b196459e539f8676583263ec1b518f92e0634e8b809837196460d538f818a374262cc01718b14e0e28b939e8107020ca88533b839e074c0d7933aa6fb03446ef536f8ca61964597534587a233b2686c49d0eae343409d530781a2525291dc0492475487605e9306a3d7084490e5151808e0cd4216838086171154ad7430186020c2c3594f0989fe47aa5a6c25f1c151b2e3658b4d07720ec41d58f008d971b2c8a883c5077a3c228a8d15107963bf2365c6cb22a54cfea25910ea65f0f8c1f08ebea65709840f552b386664aca98ed2e113794c3e01a85ff23614c062bd85e4a5c7098c92e52d7810a038a969c17f1f814b36081837109854ae62b8942927d616da622c6c30a320b3c95c8c44a51f4cac33d491581d62452940c39d0ce6127426b525b8a325292919d26d233a39228b3c5ff1c75301632e94408e6353247c7472b8a2a5382365cc0522cd0a362ef8978829703cc0a541c78a2217ec20083650885071622d848e81db068c02882150062019439881c725d21cac365813f038a0a340769228a45b15ac2d44c338caa195c6194bed97da50028fcc2190c2146ee7c7852f1b0246748dbc1090ab11fc69b487f10b51464612d81eb04c20af28b0c2ed21fd33ce2b28cf29ccf195c73350d38cce4346329933e9feb11cc90549c19386136c7fa89cf21a2177c4e050d19396170c845c657244a201c41e86110a7654ba7fac4d913853e5e01983572322)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b9a198c2c905a2160c4a7429d8d620b24168812f01d60a747c9897a853b1ac416682c905a204bc113866701d603bc2a48f93179e2f340bf829d0cf6148c35882cd05920b4409782270ca648bc3078fd0853b04bc07782c9059a0b443588227179e05fc412878127ad089e075897515ba03cc7c98baa825f0b3416880ef025e089ca6c9342844f03bc2a482cd05a204bc07582c90d623e4c6018c01130e23b429186f882fb04a451b412fa3ba0b5c147866702471d8414f40ef825e03bc09186a50d6219ac4c982d7051e05e4a8b855a824703bc16486a50d62048c097817d053a089c7c794c90a420b6c920945d107a1d542eb85d106623dccac68ae88663409c56f42278d4a1ac411383310a4253221fbc5330ab50cc6097812301de2d9416d8916853b2bb4aa4902702f21d4c2ad9195053908c63178e46844f04bc07782db02460b240be82cd05da0a9c7f4417d825e048c07780eb1f1e2d9424b412b8cd620e207acaed0462260a077c12f05a2152409180ef059227a2077c2d9044e148407a80ef1b8e25cc5c9812902fa304a077c2d901ea14e40758f8f01dd03d6568894d0df22b6a077c0ef01e61aec5c48143141503be1448b6505b225ac42a885312e625a43318ebb092a03bc07a883d107e21143fa87550ed21f0c3c0829509de2c849a883310255089e16c86a50d62156c0bc83f7044d1aee0798b7f0c4304a46b343f781d63e3c5b286b10d4a156c0bc9226844f0b6443b8ad1129a2b6c922866327321c5a091d4dd0d621a94091852105c1048ea6e86b125c20b2409782d102460b6ca4b8e47107a1d54501892f1b36274a091c12f05924e44164812f29ba15241688227021a048a113c557044e2b444a68acf0252125427887cb0f921dc4421893e844f0a2469f896916fe04a45f2817d8ede1dc43e48845247a13c2091c2c9059a0bb4097854905a21ac4352820d027a3f1435d8b4911722b1c4b081230c421d4c3bb828b05f60be40bc817d274615846f982271fde3f8c5a883f716211aee168897d0d7625324bec2c9059a0bb42a482d1027a3f1409489f292c7279c0798a408fa304a463980f3165d1bbe597924512bd1aee99487530c43465435e45ef8ba252ba097c5ef05920b34310812f050e2d02097c12f1f1e03ac91485ee8c4304bc7c780eb1dd217be16686a50d6204bc98e8aff1ffe175c2e88aef1ee62be2097c2cd142617bc35886a50ab61bbc16682c905a2152409785ef0fa21ac4352855b02f2083431086bb12c6476c57f94c3248a1c6c90a8c6c92c713745d38aef0e3f04a40798c628c430b3416482d10a9217bc3e886570d621a942ad8179193620c434a871f0f921d7449886210e1520ee6138b848c4304a40a58deb0c4227923e8c989175a542457a46bb931e13744c245ef8a920b2429082d1059a17bc4ba8b4117561c2c33587530d6f465435b45ef8bde1aec5648b5b16b203cc0948495154a4ca235dca1305be1aec57a80f310751aee09484950fa117be60b898912c625444c38659092a19ac14786bb211220f43b487c31ffa13bc2f7898c8fa33e248cb470b9682366c56e46f982523cfa118c0f317a104be35886a5025e1584164854905a20b3410682310ddf0444a6e4557958e25840798b46846b01342c88cba84631a9417686b10ac205e42ab8521027a08c4377897516822b748ed82870cce08d458d46ef9f822a545a9423182f208c46d98231294a0b644b98b9302524082118c23116c6258c564866316360a2411ad08f01d603cc7c788ec846308c408b8f8f05be4b24a618ff284630b7c87f422b982e1c2a097c2c90a920b4409e812f20320b242a482d1027a04bc11a82311eae08ac80480310a720b3410682ed20420444802816f12ee04347e5423585921524168813d025e404c29c82cd05da408480c823502222cfa11ac20d049608d40889004846b05bc377412f8d621a94097855b046a044487386a50d6204bc2ad8111021e042408f8231041a4e5c53c423585920b3417686b10d4a04bc2ad85390a920b4411a8df3044e1be4088810f222e092c0b98eed009e0314890874f80ce13b422886ce8df3451489b90db02ea13b4228852d0fa24e2c0878ef8846b1a94358812f0ab608d408890fe846b1a94358812f0ab6047c2a482d105920b3411a86f90e9e0424890939709da305c4be474f8d4a1be4358812f0ab6047c2a4820d0212043c88b91b90e9e3bb48859397285a44423a7c549240a445a37cc6a50d6204bc170c1110ab508d60888fa0825f04bc11a8fa118e2153c11a82d10d4a33cc17046ef819209d43a7818885c3522408e4235825e153c2998c710a720b4417086ef046a3daca448fda846b14e4299854f025e0b8437782c9059a0434176800f1fe6089c11a82311fca3f7c79b8fe68ddf152416882c9059a039401484d105460bb4680814301861bbc39387250dce4aac02b86f9182e3e9c89793eb075e44aa60bc2d9182d3406033906f20be05cc7b5804f05a237cc113823504624fac06a80b7048a41d48229037209a419c194844f034a031494e46ef82da050ca5442e18dde153c09782e101ca0b241668725255634040a1811305da3ad477c82271a8e3b7a377c5390a9e04bc1708d0102da050c0c180c902261bba680c1131da133ce6d4938325fd1bbe75a82311dc104be2a78c710a72) (q (ReplayFast.packedGroup 6 0x2704556417d93ea27f426d89f082a31ab43508b0482972f7c9b44123812217fca7b40f5988e192464940ef81ea0b44097894101de04bc2a480f502fa0544164812317b61ac40a5822701d61fd2113cc8702520cc45cd414b844e321a091c12f0a9203d45258123025204bc07a82c91419048e0a8812302fa05fc097854901ea0b240a5871b0e2e48543e0867f18da2f62091c123055a1ac47c980eb059203d4097817d0ebe0542156c0f5025e1524525815109de05f2091c17d02fe04bc2a480f502a20b24639862117a103d60be815105921ac4352931d055a0bec07a8123140605440be82ad05f613bc07a412382fe1c7c32c91ef01e6409c4f440f582fa0b4416480f502a224bc49e892d05120b5c26f866d0245137eb0b815085f7152416889370d4a1ac498e8549146e0ab40be817f0a920b240a88a0518da1d543bc87d905f50ab62a480ef05a20b240be815114861a94358931d140e24e451c82278252137c636417d81de0b3450b817d0a920b3450a417d859a04bc0be82271816127407a8c230d62054432c82ad184217147409462855b1ac4166812f01ea05f41138c0b1846054432c8f7317e217349de42278d4a1ac4166817d263a284a0bec495059a0b440a880f505921a940be84d9044e151c15689308a8f2ecc5d3929916822ec4143866d27810ab6094871f18da14f45fa8752844f12a409780ef0a920b44166820d23b6263c09488b126b22fac3e2417d859a0b2416881510d6205f435d82ac82fb25d4113870b108e21720a8c0f501de152416882c9059a1ac43528151263a151c5798af515f62bdc56e817d092a2b24147866d27822be494c8aef08ea1364380957926b11c062918af48a8f0b2407785490a8e27444ef89dd13a605fc09487668ddf1954912454785a224aa0becaf512a204a456e415181de1524168812f05920b34358815115da257c597812915fe2cdc0bf817d0fae151c23a847316162c646a08701164905f6576895f165e04a457f8b3702fe1c643e186ef26b203ac7c98b2482a303bc0978549165e148c59b40f5825e03bc2a4817d01ea2cdc5978523025e05f416480f515da05442a48b2f02520b3457f80ef166e05fc3e88c3925e91f4657682d915fd03d6166812f02fa083407a91db02a2152460a812901de307432c8a2f10551d7eaff8b528663409c915875e81eb03d4077812f0a9205f40a882c9141a4ca43a9875525de1de460981291412321a07ac0ef025e0b442a4817d02a20b2435880eb01e61fd40bf833101ea1f446b347f59f2631ea0bec15101de1ac43fa88451dd203ac0798f9314721ac4166815102fa1fd442284ef051248a407580f31f26284a422c2c9059a27fc07782c9140e1a943fa815102fa17e4164817f0cb2280423a8523245d1fd616487f513a520962ed87fc8feb0b34077815102fa275409489df02fe27443b3c2d70ece1d7a0bec549059a28540a880ef0a920b240be8a430cb22814add87d985ae27ca0bec6a515ca2c9c3fe8ad10bb60b5c59486552b75054616880ef12720b44495815105a204bc4a041518d4a1ac416482d10bf21ff42ed892f051224cc49d8b0f2452596c49a412f82fa0544144812f2451137e3a992ef1825054607781510592281a0a8c2c902a204bc0be950709b6280a0a8c2c902fa0b34358815109bd1be619984be89bf12745d74151893a0b24168817d0d62296c0be812f2a0e05fc0be84df02a21be41348fd082a305fc329815104d2269a0a8c4df02fe194c0a895ba8df30b24358807100da058446d82391ee607042c088e482a3127435884bf068e3e4c164817d025e0b34b2c815100ea1be43398b031ee629ccb11890f169d1be616486ab0d3a292491d944b270208e20bec12f0ca603bc2a482c9059a1ac4355869d02fa1be45738add15ca22a40bf87d915c612747c984bf068e1fd426f8adf1ee60d7c574944b121e489434a8aeb0ef21c8433982ff02a248ec9c089668feb05fc58e8e37158d1f660bf84db0fb2479a37cc0ef13be05f42a482cd0df22bd40bf88fb15a11be6166812f02fa1fd4291817f0df20b7c56446f98df205f23fac6531d2105f607782d1059a194c16486b10d3a25444a7895902fa137c26d895312aa35b47b9895b244a1d841a3849d259a2144487895d18322534142876f8cce0b5c14f417d85a215244ab80ef12b20b244a782cd02f918be8e09182853b035c133417d8c5e2542097c17d025e0b444a68331159e152456882cd01de2b24569817f053a04a426d849514510cc6358965a802f005c918417d82fa0b4416683310d7703cc498433181d61ac47c982cd142605f635d80f30d6203ac7c9876f053a152435880eb1f261aec32980f302fa0cc23b7c0ef14711da62ee94528d771aec07586b11f260b443b484db12691da607782d112711aee14e82d911dd19e62b8889e8c5f148ca5244ef82fe1882198cfc711e61a54536826903821c840f7823900ea37da14ec0eb0d623e4c1648331053a194c277951515d113be164833105a2253c0778ae7053a1ac416682270ca61b4c984881d08e611d433c8ae115be3204575433185920b4419880f3125d0cc61648a02853b1ac416482d101de03ac7c984ef140504be07782d1059204bc14e833109df136c4bf80f315cd0cc614e86b1059a0b24168812f044e03bc19880f32afa) (ReplayFast.packedGroup 6 0x6a428a85c30cea25ec4a283470a8a254c559944e8a8b15140d441f38ca61a543ae89a9132e175c2e181a90cea25ec4a281f313822a6455092a3153d265e0e095cd2b0907ce2eb85c3035219d44bd89450ca620ac977857102c215b4a29834706f60d9c34c899714f207ca4cbc99718562a749f341f383e62efc5dc92a313a526a62eb89ec930b194c4159623232a55ac57744ef8bfe13ba4b2c673093a4af4a2c836711c925162b88b428edf0edc77a47618cbe26a2389d44b1f2519de4e4893b27ce28ca159ca7d12da4f9c5bb41a996b615c40d485c32b0a175c9d481c10ca6570c4f641a98352175c51141a98566175c0d486770e26298c5778a7b15951c4e0d48b5b0566175c4a286530b8648943698761107a4854389876f050e573491481c101d615b4a2987ad8d5e06440a88ac51b7d1dbe3298a7516aa513c3d6852108d62992389c67514d2299c01a876f0e252516329894514c62bbc54d8aca928b170c3298831170a1ecc0e0856d068e487c4c2894512ca2a6e16d933892ff25fc59e433783820cda4bfc1c112fd0cde1a3856c856706a426e8b5b0b862c244f68b3f2b0a56f42b694530d421ab42fd8347059e137432986950da61d743b887af2b4203ac19b811f16e60acc54d4b7396e62b1461f42b38cea30d401a82b30e252c260d48b5b0b86561426e8653161207045c2c7010d2a47dc4b24b0989ba136c329856d28a60d1c35086ad0d2a1b4c912875d0f5e20f4ad08e89033a2c24a27497f8ada0d1c4bf4b7f89462aaa5b5c3f52b812d9e52385b896b719d42f74b599476366c49d4b51a67226e25a7c2d118092d261b28f7a968f0114024816a96870dd47bd4b2783822c9a3f5c5190d861faa3fac7f50a052cae2fe87b4962b2c549518b2a9683172c51e4b3fa42a194c36948458d5a211259bc5cb13c52c9e2cc859d0c925992574c5cb15d2293a592c5fd10752c861b0859c961f172c5878a4e963b09546bd4b01815a02d424648278bae209a0e2cd9703892b4e1bd8ad315ed254e5318b0127ce254a569c5c318a619740b085950c92190c31e8ad296374c4402e4afb86de2bea587c9e3127a215c51e4b03ab7e08fa57dc5c318a605842ca86490aea214a57bc1610b8616742cb837b1ca905ee325817b0b2d2bd6057819e94d729ac4ad4af387ea571a576c0f31ccd2b1e8f18ac724d92bae9c0823a95d3136c51e4ae79be2117c5714ae5833a4662571c50f1d392b86023816a95bf197c327869b09812b7607782408af3130425f8363289515de2bc86490aee512c260471f84761c7c11f4ad9a57a0e04a2c4ad3a4761312568c46706052b26637831e958f0d7ca254aad907a1ae2552c4a515552a76620847318552a5623993e694f354e44424a5b8a421cc2514c5170ac1282e1688a098122147c0b3428f851e25ec6248b6f178a195450589990f5630f441582df232a4bbc91c85211412465a505c757051d282608f8df0940b148c7e0497b8bde3ffa3d5c1290f5523163618197088d0a3e619828f16de4f2c5e2428f887e2dac4bd82df051e30cc462497b968625ec8694a03832e22fc622925a918b19ac4624a01847e47b438f48998caa22624e0ca9d0a1e27024e9cbbd16862b7c24f850f2c4527065318a9d093e588a4d4c49d1555269e056819e9327264c4d3841308223e6a4d3d107082e3e724c9cf9f222a10548844989a49a485a4bac2d112e904ce099823a92f725ec5e2498787ea229a4bfd3ab0c4a59024bec5ff2b051c4e56c8bc481ef1c4c38480f692f717445e049758bfe0244120496b8dba33ec309476f851e1dba4b3c3f5249525868b2915909da40aa0decc37037a31224aec2cb239d1df6a3f877d12392566a628e7b04021fd24abc06d2912008c8c6895186c635224a7c0dd29e5250e070894283173b24777853f1dd506160c5809d03092536225838c927f13a4098454d8cba17f42a64937a29e430c2d0913292670d1c936492f85a202442ff824292530b442fe87e88bab05c40c144998aca12622bfc5650b8a15fa0c9c1930ba9085e0258216924f1954a9e42e78c961904323864d0b7a0b9c61d490f84ba521a47dc47508e62ee2477c5e106de1a1c35086a325152396992802291b715d40d68596807b00f403046dbaa32277a24dc49b0db522e645c8147028a3f6245cc00f02863da2458c6a502c9126e24d814902863d1a454cb03141d17be2f793fc914311745b3458b841e3dc227bc0ef0485004e01f81ad0b16004a1d6c3ad09ed21de8b19171075245e242ec06500d63d4a3ecc2c9057901fe224841308ee4d2c03f47d784de24a2263c515098d162e2c581ad0fae1f64a5c4855895e3ce23ebc7d72971214ea2584c290a312bc01b835a8faf00fc3eb4847847e211635085608feb129c01147d9807e074c2b8918e8faf06b4957458b87c2162a3e8c9cf04de287a2c5d2e3035a52e41ea803f03a6162c30247c5823244723bcc03f03a50ab66ae80b505590b8628686bf29ba14bc1704767924e01723afd4b328fa166a3a9c4391bbd1c7e02281d285af396462682d68e17015c95d8029001d1c0632c89a88d771784414462180e2228215bc2b7027115261da8f828a8f421c7bb8211212513be32f8d4a89bf0b1c15e401380260182198c6710bc90bee1769539123d0b5e01480c30b450ab6070848e844f))) (q (ReplayFast.packedGroup 6 0x172c10e89f902fa06a42e182b306d204ba0bec5cb043a27e413885c30566087433a89f113a205f44bf43f386de5162159c21d0ba227da10ec21d04e31d5c097421d843a09c44e9812f043a17443299225107a513cab5852124b62862138c21d0cea160c962421d843a06a48f28270843b06a41388c810b8612ac32e81610ca620ac3ea821d268625941ce849103e2098c173803503ca006446d81ad0d3215b4555834709460fcc26d8a3f145a0acc51b43f39462271c5288a07184a290a138c5c30352172c2558b3704e20fca255c1a9095604bc2e18368895704bc28c81a909563dcc5a044ab966e0a1c33385c30ca6160c34a880d0eba03ac25595cd235607042b193a90b2e1eb42cc43f38cce2ba4b2043ef8d421a9411d436987e619cc1ce92b914c904060808f8e850708b414141f99166270a097c1f9166e07e449581a903f219d49628c8113ca197409786530b8627640f88c6b130a26e41a38b6b13b907e610e81a903f2174428a812f0ca6170c1f789f714ae24ec406962306d220ac41880eb0926127c51987c10f46131c522834707ea57f48d043ef8a2a46fc8d9836f0d420fbc08a856083f307e45a085cb107507e633b85710352087409786530b8607e434a86d30f021d743d795cd03821da42b693a90d421ab41a386cf0ac205e4398921f12621f5c7e84731938651fc50941f98cee194c2e1892d13e247a40fc46cf8d864d1a33bc5d114c50cde361819d2705087619b8b37035208748f292c3066f08742e581a90b860cdc1389237066f0cdc0d4821d19421ab47b981a8866f06a410e85d113ee2034075933312890ace1fa93e0843b0874159821d1896277a159d34313a1087658782b30352320410e42b3961e087409781a90b860acc143858318d607c41a389c50ca6136c49a89c3152a28b2159c6750ca627d44f7892d02fa27c42398bc715da148424995d484e30dbc15989f883f31c0419b921e825f07e40d4827106d6170c7bd85751e8617ec09786770a36265a33bc1f9035209c423f881a84e307e40d482711952172c0d4836f0b8619dc15989e507e6516458a8b328cef172c0d4836f0b860fcca2c8b8f172e2e8c9518b788567194c34a82870eba2c9c14a427183f206a42e1827107e62cda138c5cb025e07e423581a90ca6170c1f982711062204434a8583101a1e8c36e875d2b9a0acc4cf89a5128e12bc30a8215083d0ace6cd8a3c84e3170c0d481f907e60acc2e5812f08d625bc1388ba287e712444b28263262509c6331865310221b7441887b30f4620ac3ea91950a72172c2e1944f0d72185471f8177049619dc53b88c316e209c403c841b07e60fd436746778e024a1490f81c10c560d1c2f9856d041e29fa159cb01262607e40d485c309222c3a0fcc1a903f23504159436986d22032159c1f9025e17442358653105620c48ca87a30566279456a8b1314d6381420d852107ea48cc59442b383f204bc2e8846b0ca619dc28a849d28b2588c1a382b28cef07e4097846b0ca61744398880d01d6471c1a386768e630acc4998b9516ee2e7c9518b8c83f306a40fc847f1381087632985d10d2a1d745ac821c83f319d4962812f0ba202642e5846b0352170c4a9865314fa0acc5c18b7712da2e741a3807901e607e4085800e825f06a409788570b8617f48df85cb0e6207c451e883b927a15144fc47318b9617f40d481610b86278c2b8883a825f215c0d4847d025e1b0c166816114ce14543988c6f0a9e4b841914a678ba219d49628a63927628ec2a289f690af06a42e188570bfa07c457d8b0e90af06a44e08d41160219d4989885724a90da6075836893a71744a2b8a3a938319d42e892c5147652dc49d4857873a19cc2e186052bea16ec3248643282d206e6408b0e843b2e545c18ad510ae25b2097c21d035219d409792550bfa2bea097c21d0cc62cdc40d821d0cea49542fe85c3184e058409783470b2a16742b981cb004504be0d48675043a49542fe865d054e04bc2e189c11fae0f7c2ca8e1b0a96554a4e0c675043a06a42e19255184e17f4153812f015215340b085c3023a52cc590481b95d2567a10ec1a9103635040d4881b0cbe05842e1849d0ce60e7494082e708b208744e092bd28b24c8460c49c1960246f49898691162d25ee19591d0903706a41ce881b08f212044e9897a9037170c0d4881b03e30e74613857103e2259240dc1a9073a19d4153859f041a0e9c32985c3258a298c29c848508fa274c1768aaf138220c434a922521f61ecc3ae881b14ce0f7c87c8dbb0f261ef427084af2bb25632533c39d074e07e44d493ed1dc651f46c08f99027a3fa441781472029298e0d4839d0ce6170c580897b262657d42dd821d18fa07924e9c5c305ce0b240b085c3043a2a8c05b42e78c720b9a4e0caaf22c121ae24a886a935356748ce83ea932f2b4c0e649858d2205842e1839d09460b9cacd8aaa92f7194c3318aaf1071259633993cc92a70a1c914893b01e628ea4a2c65f02c2170c24e839d259a0b9c5554827905620f43ea91a6835306a441345d7960608ea2a2c287250907ce05a81e48353170c0f98b5b0ae206a46f48c2702c217f4629802283e707cc3ab81a883e715142eb81a902c207cc28a867512f6194c24e89651152261453a933916a915160d4875703e61b0c0d489a928b2194c2eb882b232a) (q (ReplayFast.packedGroup 6 0x9f49f982409893176c9d44acb80da01cc22043c9879235bc5654c458cb24a9c912882b107a4bbc35e84ed1825310624e836706f6239261dc2ed00b9305632e8c1498731964a364c358996134c8f64c33899e13248f64237808a354c99b82370a9530ae66e92f2984b1124208883298471d5c8008dde98433bd41d88ef68d9b02d43664c1984ae1f6258fc655163d305e35086850b3930562fd91a298173a9c45c83b51d5907ee23381fa980742cc22990ba9587195456144b18c4a12c2600c26f13911cd639a848697f3117c29b4bf58482253c121499b92da266a45cc8b9200622e47aa8fc897db32645f0499b984e008c0e58996932b266c4ca4beb86f651425f0c5fd0aea07242cd4b83a3da2ef23f8c6690fe1185e64f8b8327b9107e3d086dd083e085430b4bdf8ad63b025edc213219d2eee28f85fb17751bee28f86fa963f195c32c8b1e97b30584ac38613120609a42ff8bb895630c8c11f494b956203cc4a5483797da20dc7ee4bcfa75618a444c43238d421abc1914b818caa2e025e6cd050702130a5e0c56516fd247679d86b88433086448e4bbf859e063c5d44bbda702178a561cb3523e6518c4f281c315852ee6038806d047d2ece100937a976319349344baf861a2792582c5191609023628f808d2a252eb69ab92ba89031204923431da5260c721cdc5ed0bca0e6c1f34ab7816e2adcaf14bab8c76547a5d4c0ff17f12e9e0109520922b4ca448a9326971f03bc16949c5971e27125d1c4e90aa92a166d48ddf07cd254632d8a84894312844a8488d911a23ba4abc04312ad1d3e0ba874e928b146c4a2493d881e24f25b9c6c316e51526225854892670f1c4994b9f8ba227225cec265063d2e5e36194e095370b4454d47f597de1fd203fc0c100fd2b8607f8ae0971f010c5c74853893a214a5cac59b07c2165a571c10702390ace571926d066a0aca5bdcb7b00b926260cb85191311194e3298ffa8bbb04bc86844b781e612dc6cd456d8bba15b2591c5fd0485205640a8b2297271ac41214b8f8bc6355c056820a83cf357428086d4837306e472a80b103cd219e038806d015602c44334b8d960235725c2c941146a01e44e74b8398ca322c1fa8c9e888f53042234283808a0a0a189c2770626500a5c0c35328c526d664b89b502fe3082091c51f02450d3e13495a4837b0d3c0de4b7f8caa32da4cdc47508e2266a5aec04117dd16a62b285a896972d2c5ae4b798caa518a5bbcbf12b722dba5b8cc4f185a0fd461e4b6b9f9e184a5adce0b16b30bc415e4b57886218022b0c3dd0ac12d5626a83e6961b2c342ad4b45968a0b7c16d8ba8968b2d1416c8b5696932bd4aa54443888a563c2214b41816a0bc2542c4a529e90d1631f863d068921de2e2896a875b0eb4b1c8a8522be0ec48aa43ad90ee0eb48ad83b322a52a161de83ab22d5178e6d6823a83db178c0f6914e869f0d3c5a08c7e91db2a144764b43872e135a5a0c34d06a231921a7c34f06a23152589d18516252cfe35f868a967b44f477c83b5225d2cde46a90dc966719a48fc43178d460c5c90b4b29ab6e08e256cd45906662b62572c69b0d221a6402e932115c91eae3d58ba4964f0e841734b218ce6291c2e0470382da493c3814b178ac2156c0708b0d88b2122a12ac255282d2ace5598a5e95df13b478a43c9962e2bbc1e783c307923c02565cb0d28c251a45654aa5954a008a58bcaef162e0f141de8f1a962f3c1c1e5915e962b11d42388a3095df2bbc58a83bf07823c8258acf17078e45e2589cc2d08e6310a581ceb900ba4a9493195be958f2b1c58147ab993e26dc5f087ab19212bee57d8ed895472a8c14747ab8caa1eaa54ed46b15392c3e85f85a122252c267578eda96074444a338eec95f742cc1da90b695df458c8ad83cd1e052bb69a09287063d1226211848895d316448664ae7a0fe3dfc10990aa95cb11147264005818a092413a874d0dce4be4002400f8052009c0074ad3a6220c6a565d46128b52a8e99f8aa31eca3baa563cac71dd60ec47734ac78772519255fc375090d2ace51a83f514952a7654e910a954751141d48ee4954302d41794a9f822a4eea54eceed075e444254dc6910a26301254cc92f12ea094cadb447f88fe55ca54ac3472b8129fe0978ffe94fb01c403692e494f71484af94a799b524df455f4a7780e201b41204a75a5fe3b62535d1bb28b1299e97f8d8f048529961648291040204ec8ff4a6386c2227a4b3c35312cd28fe1008368946f15c44424a2d8b223afa4e9c92f129e25d20f8c5dd03e12716120957b0485270675f8bef0da9269604280b691874a0c4614959a77e25620c9c2cd0325267e05d91ea870700741c147ad874e1eb233bc0cb0ced265e4b68e7292cb17744b249858eb62b1a4bfc6c315c92576289895c911b1784446496f8d362e024b6c57316912176033885c921f0ad448749538caa1b4a4a3c04f256925160558e56927b13a49e1493380563cd2485c0c51e15230e28d8e2290af05d4840483b803a4fa240dc2691e810e0e00c83828f6705c479941f582e207d23d7c69127a11eb61e68d328e6303149ad46d188be495a33bc44b1a79172e03586d08b07554401144ab8ce24e7a248cedd1c3d0da6aa895dc85672b8c203813915cd09c60258384843b193c19c84bb18d106a61d085c082fb1a444858b7e825f) (ReplayFast.packedGroup 6 0x42c419484a91ada057c7bf8033082a0d5c3c2878b0f1a1bb473092bb216620de1ec8ed8902b1cdc3e9c6d70f2d1dce39b86d70ee61e5e22a848c8ee71dcc1ef8ed9074e1cdc36b9345216642e425490b50f2e42ec22c848c8f2f0cb479c8733207a35647bf4791a9be138a3b9c4870e6f1b5c39b90b308ae4884a2a473f842a205239bd455217210cc2108f7f216a042c76c873387721cbe196844f28864aea08ac11520791c4612c8461016d01fe106807e88ff11fc3c2470f889a42fc62f90ba8e07105c7cb46ff882611da37dd3571afd1b5e6cb90be8d933b64a1f86e30f1a34e434ec4d1216519b637493868c7f15046a844b3889242d2240d00b241e42d223fc78d1a7110f630790bc800f001ca6b434faac242fa18dc3c5079e0ee485890bd2ac242ca182c141028a523480542ab8ef6323c106821120fe2d34855422f8caa20aa104cd311a5e1aca0f3c567012238a42358836838f19b416d8e20834f31d46e686d4830f2f8461385e1193105f62dc85bd08ca4f3a08dc2d91889039e3218c95020a17f4073896d275216541b5811b25ba10cc97f87330e8a183c37e411b8d3a046c030929f015a061c11f411b8d222c6c20684610f2d039e34d86930bfa039c0be81c90b220894958811b088905f634980e7020a4a5c69d869d0d22191c321863b0c8a17f4610836b06ca299c8ec817d04860824aaf879682fb1a4ca75871100a201c4348840f0d8e0224219822100ba1cfc3a28733089203341248797293e34b439e8773065a3cac0ba8bd681cf190c64a869d0d2204142fe80e704824bac37886c71b1e0822073c69d0d3617f42c880e7047e1114998811b8f221e5a073c0e70dae017498a812481cf05f4044810525ba17f434d859118b61a74106843d01ce069c97f811b19024fe418d8304834f1a4490292cf07e2476439787330e8a1f4c95b87110f2e112c0d384610d921bfc1558173162105f6044810525ba1a742fe817d038e0c7c117830503cd08be34e810525ba17f4044820d02fa071c18f86910d36164421e920507e2039c9678305045e1cca182c69325fe32042f08a7f0c06234c9ce422fa3b21cbc37f87450e6e1f4c38882ab08962dd2073c0e700261e5a0e3c69b0b2210f40e3812483cf1c0c38741c784ca12ca0bec6d70f22017498a8796820b19741688091045e2eec11782d1141201bc0be8091028208340f3897527b6072c0e48c63138225b48e48791020a0ab41d385e1054e25ba082c17d0d2e079c9ed89750d9a0b441178a0900de072c0e489c11286041472a8c6306ca1f7404881c7239248142e0896d08fe24a42f541e7820a1a5c11782d1141201bc048865d03ce318c1b281c70fba504c15d924c83cf08bc1688a0900de079c4d78e55113e0d9401182012499079e497825305a208bc50481050d2e05f432e813703ce56da082c697045e0b44504806f0cba18fc320863d192a04144cb889f0d020dac55585ea820b08bc1688a0900de024463181c7249a08bc1688a0900de318c4b686810122071c182817d020a1b12182c63d192a190411782d1141201bc0be809112ea4f6c0e48c631382071c6ae8c19249908be2fe822f1d7e0d9428f8acb060908be0c8848102fa0d3c11744818a3e3c421a7c19102fa024428f82d10cba25b41b28573038e1f7444f84550f22120437d834f0d8925be778882f1f4512063498a83022e02a21a7c17d0bc2552c51689d2860b05f4117cc6313a505f60c7817d069e0b444cd85911d7e1f7422a851f0bfa08bc15295830d8231bc569422f812205f41a78c63038e072c0e4899b0b221f7475f84550cba17f4117848118de4b1c9ed9305021a0c12117c7dd05a2282475f84550bd631bc9ed924f045e555c15d8aa482fb266c1a7851f0cba024416885fd12ea063c5048bbf1caa166c1b5836512de008c4be8201037617ac926851f02f9266e4cd834f80e602ac05988bf0daa1f741b5848e85ff05fc3c0872105fe0d3ca9f4bb18942146c1649423176255a264fc201060d326e1fa92a6922b196441592270d2a4bbc0bc89149927195cad849158eba2452608c66b0a4648325b5c6b910821b7460893c916d647e2648c66b05be598a643c6591d8218ac914465393ee0b6c3294c7b81863352639c0c32a09308632e859b0d32193a5a3c6bf18e6156259ecb3d168e3082639c111276d31c63de84e48ccb13fc84144998cca1264ad14c6798ce31c476783b11da131c61da83b920ed319e8368ecd079641ba5a3c3cb077244b2593c4ed10ad252e8e484670ab922a6a978c668f2b252c537474b968e07320f2c8a900362934349802103ca2c9c30193fb0f2a16b402e873d17de1d2a593c01b149a1e5a3a5c73b07561d2a0f2c01b149a00840f248a980362934054869d0d2e1a4c3cb87951b2e1bfc02e84b311520964088831e94af4fec3cb41e583ca098c3cb4a4d8d264bfc03080af01b64984572401f803e2c9c552468d8cde1a32082c1ff040226bc08289c0948b176c94d4a339466295c52692a3148930066008a1898d7035c6c24c6597e20b645e24c638396072401142f985f20bfc5a5817f04550b16a9c82c4906b430477c912f228a451c41a90ec8753031c061905c86b30ea4379878925a20c9c65983590b3e4c02629c6a119e103b60d180ed24313136120824304a6517a625c6a50d42)))) (q (q (ReplayFast.packedGroup 6 0x56601e90b3217200cc36b83b102b21e9c3738299216a0e347bf92bb0e6d0e362168d5682b300f485990b90762001c29c810b1db205647bf92bb060b1ba43de830394fe139214cd0b907623d4201ec7370066001c14c90b707a25374a3e84bb0606311c01e430387a2115c36b848a85330a647bf8305082642d4039845d217e1b5cab090bd0c1e0c0c8564305a1720f2c95d86ed0f521ba439486e525d202ec01980070a7211dc2268449217642fc85a948d00e60aac80590ad243a1c3c81e4299a17200cc9f590b705323b6406383cb072a056214cc04b0dae0f54030415980664fac85b86d71aae42e40038539018e0f2c0ad4115874e0f5476c80c70d9100ce08a90b100663dfc0ae903d02b2402c0b68007028214e40858ed9005a030c0c187270dce015c0e8c3c5217104560198f7f02ba40f40ac900b02da050400386d7022a10cc1c681d1046f470476c41d1a16614e406181830e4e1ca437381d120fe0cfc112c3b92171074656284331b5e36c4a7c8225046e42b48558c03271504560198f7f02ba40f40ac900b02da05040038539216e032c0c187270dce04540858ed915f64e1a08ac6d7022a54ac76c411580663dfc0ae903d02b2402c0b680070a72050485b80cb03061c9c3738115270d056e207842d096611da08ac115216d00ce00381410a7200cc858810b1db2074481e815b216e045405d92bb09021ba485d87290ba9056e14c900b02b6074481e810b1db200cc8588007217201bc05d81410a721b5c182838d21660ee495d86e50dd24ba439481831c6a05bc85d90af08b24c146a28431a156267c856438d87a24d72182c027017636bc6d8840f086201f42a586f521761ca471a429983a240f40858ed9004e02ec03a80070a32050429c86d7023e48740b387270e4a1a9437392e9257601f41d3840f161a0a620e8c191000d054e85b8ed9022b0f2c85c4033806602ec05e81151db100ce85c80330e6e402c0038539078a4aec3748729243a227a019c14102a640f401990b307561dec2078417082a42dc85a810b1db23cc485d84ff0d1100ce0a9903d00660504003853903a2103c03e86f50e52060c0b8863e83a3054c81e806f0066050400385390dae074403e86f50e52060c0b8816f217642bc140cd2d217d074620b8415216e42d422b81410dae50440a990bb207a3cc441b848a800f001c1d38281060a42c40e8838d028219b420784271efe1dee01987370e5f4aec05d8d4e8cdb0a043e981d0871b074414086d7071a109c6ab438d8e6e0a040e88455000e19b4a5983a71efe4aec37292e90dae41fc246840f0ef6323c57393f32159074685c81d11efe19b4a44838d02160c1400383eb03a23dfc76c90b10282057481e8f310c7f134485d41d1871a42f40b0810b060a001c1f58ed9216242d41948281074e02ec20a877b289208342bd857d20fe01240e890ab042242b485f8259043d0e360858ed9216a0a0400383a707ae42cc1c690b5000e0a041eb90b3089e0c1485886d702163b64016804f00d60e9c036863f028205740ac903d2016030ca6b8f3102da1b8c85d879908b21bfe12280b68c7f010c3368106860b0a0436b830508421e5a182c00705020f4485983df1db20e9c85a83050c7e05641c64305a16a001c14083d121660f7c76c83a7060a18fe9f5838d8e5e3dfa182c6d7000e0a041ee90bd02c2042481e900b02da0f4485990b5089e0f7c76c80c321720e9c0a083052176116405b824512910c164b78e34850342dc85c89430212042c85b903d01960a0485d838d2162001c1d38ed90c7e1e947bf92bb09021bb43d48305216a112437f47a581961b5c6ab86c9881e10b485a8449072a11da31fced9216e40f414090bb071a42c400383a70282120431f8f7e8903032c01392bb0dca1ba4974872900fa4c6490e840f090118fe0a08ed9050242ec85c90b702b2402c0b68cf70e5213443d290b2850342e485b82810282042c76c8109207a05c468a42818502227a26dc3d321790a060b890b70196113485c853b071a42c400383a70dae042c76c804f09b611dc2078ddf1efe019401392bb0c7e1b8c17a828103e9136e065839599621e9a1c6d0b9216e0e5485d853b089a042481e810b1db250fc79886ed02821ea41c68832872b0d1c003810b07290e3636b840f082e355c7bf4281848a09ac14090ac807b17b42f790bc800f19b400390b9297e03ac3368007217220345344007807a001c85886d723aa42dc4b686c8807b19d436b838d007a3b621c6d0b92176001c858802d078a227c29e931f29ad001e26d90b3217225f476c899b081e26bc85b889f08960ee433b87a725a21b9c003838c935f10cc2108f7f0e6642d24cdc4db21660ee433686d718d20cd485a87331cc23dfc3c98d591bbe0564394903d0282402c71a816d217633dc55d90b692fb012c36b806092df49cc73044db8cda51f4336804b06660dfc652851f1e2219b402583330046136c1a7838289b742e436b8235217a47ec76c83cf1446289426d8829145525b636b803c8e6f042c76c466d82163b6485c8737216e0f2c4b690b30952134485d853b09c204243de866d207925b685c8737216e250c85c8737216e0ec425484e102161ef43d28ed89287150444fc1092079205653f8c608ee750fc2088329287a1b9239bc737090e1dcc40a90b5074e) (q (ReplayFast.packedGroup 6 0xef40038fe1095e420ca088325014242ca004c075216e00bc7bf90b907e209941558155207a054c00490b1085a03e42034009819614ec0b881830e4e1c24391807307e2001c7f086d719a2002400580f90dfe07d2155c265005e3dfc1f88075216e01fc85c80071fc236a421690b128ea12bc49a4265805e3dfc1f88075216e01fc85c853b089a001c7f081411b52103c21690b1006e12bc1de826508ee1e9c3c487bb06ba10fc273426580ea42dc1f8807f01960756087903c80ff3b64063807e80eb00bc7bf86d708aa109c03a81411c4901d636b802f1efe109c22a8e25005e3dfc03a90bb084e115485c8155207a101c0a9c53d000e3f841928335067642c485984af0756028203ac4ff19b100be0038fe10dae01d40a9903d029200bc00890bb03aa402c95f84ff291a120492682cb1b7e2c020eac153207a001c7f08149002242e4072816d02e61c24668839521621c948dc92ab127d05ce393826482a742e403980071fc2043c76c80bb02a642cc1dc92bb03aa402c0a38f2d02e600441c690b083ab043c76c90b902a642cc1dc92bb0dd21ef437287870dc61e341f881d52176001c7f084ff055646e485884af064e36ec27188510b8e1262155c3f1021e075418590ba82a70fc408781d521763b6485c815320160aac185c011060b0504a4642ab8a9e16fa0a9c33b0176001c7f081471e5a18fc21890b0805f0fc40ea80071fc200bc85c86d7017a05c40a4853d1a6a00440c1840f08121c9c85892d11cd642cc1ec815283ab3b6405d807e82a71174245407f80fe42d207cd0b508c242fa03fd0b900fe42dc29d8ed90796001c7f08029060a015a060ced9217242dc1e580071fc200a402b86e30f9a1e3429d844d018242cc1f685c3129a0e4c296832f02ee1fc2060c03d09b501fe85c8ed90dae115403f848d000e3f8401486d71b5e36c42078427084610842128f7f21620f1402b872f0dca05040a492e9207a067c18890ad055642fa03fc5392172001c7f08ed90052168c37186e90f9a1ef403f92fd216101fe29c91b909d2148403986d706160f44601852d217e05dc07490ae80fb001c7f0802908aa115c85a9323216500463328011009a01fc76c807d215a32b410686c880fb01fc0a9807f1db2001c7f0807d01ca402c03790b7005e1b5c3978413216a1c4485f407f8cca004402680071fc242dc01786d711c642f4030810f074e40f485c85410c1e42fc8568cc104b242d403f827e802301d436b907f00220834573821526be42b2008d0b70182001c7f0802f00f61bcc96881d5217a199407c804100fa0394805806f00221b5c030810f074e0f5481e90b9216615044bb844b071e05bc0b88b0f215e34b485d41d581f2199436b8d8481f3175476c8153105d01f633290b7000e3f8401790b90cda0cd4363807d1db21cbc95d882f081e1b94106928d01f212a437a85d5009a07541bf859107d91bd60038fe1005e42dc33290b90cda1b1c03e8ed90e5e103cace46c984224d8c85545d5841a01d436b85d526be2b9a03ec6650dae54ac03e44e5866a520c2aa407da16e199485c866d0d8e001c7f0802f00fa103c27280f90e1a1efc87090bb0a761382272d0b70cda199419a807d081e0104254837f07c242f430790bf198242b203ed0b72166112c33290b90cda1b1c06080071fc200bc36b807d0de61bdc96887090f5203e423b84a90a7642ec1c98c7509ca0f8485e860f161e096485646c7876210c4859466da172199485b80071fc200bc36b90b5082619b476c86c7074e47ea363c665000e3f8401790b7217242d4209866d1db21b5c6ea952b216519b61e5872e8ccb42dc8588665077a42e2332d0b72162001c7f090b917161bcc38480c1095e334400887028c7f01cc0038fe1005e4aec397840f0aaa199427481732015175676c907f104642b227cc42d0dae377c003947b0dae10b46ef84f90a261b1a27cc6d7000e13e4023842d066a0e140398ddf272a175436385fd000e128c2828c631caa05545ca811c8bab10b487044f9885a377ca3d920289cb480c7bf83352166001c7f0804106fe103c85c810f207a4de49a5867689770ec485c4431874e1b5c25d91fb086112ee1d383350dae12ec2aa84f909ca0c2c85b44e588d60e9c00381531f2601041bf44bb874e1b5c21091fb02a510c676c8431074e12ec21081528977499c19a86d70aaa307c6f88e41268a0dfc1be86ad216e013487484b394fe2c4a218c3a70dae42e41e590b72372108427f8c1f157505ce0038fe1028e039437186e503ae4ba409880071fc2051c36b817502e642ec857845f260a53342184481827652649264395800e3f840a180e521720e546688ed9081242c2132c16d0dae4afc85f825904ca42b418190ae88130cd402083df29090e560038fe102da33dc85b80c31c6a3cb485d90b109a246e485984e9077239fa1c6c4e923710c0e064840885fb001c7f080e508a6215c27491b92162056673582fd19a100f60b086d70c1e42b495090be806750fc9d78c24800f00f4003815928b200f485890b902163b641e2803282b300f485890b9000e14e437487bd02163b641e28302806700cc95d8158853300b4a6b4159a9123dfa01ec159216e00f485990b923823b641dc8159216e470476c803327d63dfc02592bb0dd21ef414c84a9020d0a6685c9303000d) (ReplayFast.packedGroup 6 0xce01b807500223dfc02c90b70a7e002485a803314e900de02c8075216e14fc0658009216a11440038fe1074e01f485880370652104423b87a70f12380485c407d813a42cc1d3807500223dfc02c90b70a7e05c40038fe10dae0f5476c80a1022a01f204ec3a700ea00447bf8059216e14fc0658171001242d436b832d013a42c485c894d0f264b4439487a701f233da04ec009216a0cb402c8075216e14fc0658451082211dc3d392d1129901f60a08dde80eb01f400490b500ea42c402c845102e201ac0038fe1217212bc04e8ed9013e402c05184e9026204eca408159075642cc47090b900ea42c400490b5000e3f842578059013e402c098806b08a205c403e809d1db2028c274813b249a52040ac83c3217a0b2c0bc92531b7d056602c90b90a7a30c4a6e815394fe30da098c009216a01ac03a90b100b211440b8807d013a3b640038fe1095e0ca41d383d91e7242ca051c0752162016485c80071fc212bc29e80a30f6e04c41d384e0826342e405187b7000e3f8400490b500b201d48588451095e14f419486d70f6613843e783ab273642cc1fd84571945028e00490b500b21f343d9409f81ca050c2768cd128ee396203ec07d02f2001c08e407d801242d403a90b1065201640038fe100fa0e9c1ec90b310aa42e203ec0071fc201f40728153201501f603e90ad0f3641fc051809f00ea42c402c8171001242d40038fe10dae04c4855824f034a42bc85f85cb01d2507c394806f00da14e47a48182826301f4856824500ea42c402c80071fc201c410f90b30262056485c4131800e3f840a081491ac23dfa03ec6d70496091c85790ab217e01c4074407580ea470476c8131201601bc03e90b882a701bc36b8245016e116c85f407d8186013c00490b500b211440b8806b0dae14f403e86ff18f504c676c80071fc2002485a805909da0b5a050c02929ae4bdca544075800e3f840a0814927d63dfa02cd0bb001242d402c844f0d39016685d80750142016485b40a1a17e42e403a831b1db202848e090b0814342e403a90bb07561a7203ad0bf00ea42bc0b790bb001242d403580071fc21b5c0508ed90052030c0b98130814342fc03a90af21761b5c0a9815b014205ce310824e82db1e2c386415ba176014c34e4153819602f406490b71efe42b403691c8814342ec85f846700ea42bc0b790b9001242d403580071fc21b5c96a93610f321e24974872302a63dfc036803b0142050404a840f016e096485682f7031214e42a08061216e23841ef90b31c1e42c2050c16f001242d4035936125d21e6439181531efe4b543c48cd5060633dc29c90ad216e507c92983df217a0284858415382de001c7f08149002232141818181041a42b417a827a8263013c95494d681f305040ad8dde8143002485a8329000e3f84257803710a20d5c2be840f050641fa04ec04f078a030c954829880eb05e4003811d000e3f8485c8075216212bc85d8009216a1b5c85f94791a5a3dfc03784151a3601fe072900a80eb01fc11b90bb217201d41dc869c80eb030c0038fe1005242ec36b807f08b24c1485594d70dca4ba403a8f7f029201ec4cf820d215a095c6bd40758dae01d203fd0bb0dae00447bf807580da0a0202cd0b907621a72008c0071fc20524008404582c21b5c30790ad15a242fa017c4e908190026003802f1efe016401d8075001242c421683d509c9002603f814100ea0cec22e80590012402c02290bb02ea001c7f080e5005e3dfc85c8cd10e0a075c09884e9080a109c85b8f2f03a901fe0178f7f00b200ec02290bb0012402c85c80071fc21b5c04a8427085a42dc85883bd0a7612bc27080071fc203943dc928d19a2050c0ea4075805e3dfc02c803b2172001c7f086d7216601fc04a840f084e10b485b8075216101fe02290bb217242cc0038fe10012402c072802f1efe05040ac84f92161016602290bb0012402c0178f7f21720fc436b8ed900fe42dc22a8427281242cc1dc80590282522c17e4059800e3f849f58a7f216212bc3c88e6a808b001c7f0802f1efe42e404e840f084e10b485b90b1008a3b64a1f86e50f0e383c34e4045813a00bc7bf842d2162109c85b840f2172001c7f0804500ea42ca022c09d005e3dfc0228091000e3f8485c842d216212bc01b8427216e0ef4a3a842f081e002480580e50676016483f80a119a2264438683db0f1642f42be835c814302841ed949f217d02860038fe1028640f483f90b9216212bca3a86d7217a1674347857d025e31fa02cc09d005e3dfc0228091084e42dc36b92dd176a10f48564045800e00bc7bf809d085a51d485886d71fc2002480580e5081e109c85b80450126050407c903d2172334402c86e9287e054a022c0071fc242e42578037077a00ec0228ed920fe50fc3728787251a0d745c39210813b027400d8802813b0284858845f000e3f84004900b01ca00bc7bf90b90dae02540a08cd10e0a075c07c903d1c9a13a4098809d0e0e054e0878ed881f3001c7f090b90012402c0728cd10e1205b47978173216d028601784f91efd01d623f8e0e8013002485d8305005e3dfc00490bb291a055481e84ff08be506c8588075216e42e4050840f1e120ef40038fe1095e00dc192833b06ae42cc3c487a70ced02860178f7f217201d485b8009217652340aa903d0a8213fc22f941b2162))) (q (ReplayFast.packedGroup 6 0x1a4c93a83108863320c1b585c9185a30f45798c4e885f03bc7c991c70d5a0dc453b8022884b10944e24427a7022b72212c0191779032e91480ca8847127437c4415a0363a92208c5730f61103691482891419102635186a51e4d101606783e687f72ecc01a43df827648221edc25b298208ea1ecc0ad26e10f56a9c82928127024c04a80ef0de10f0e9958446872b554415141e798ca079a1c9c5d114b90e3e0598a4703f50e3634a8b7f0eba542a1bfca87140d0dae641836a86e7320c53f8a5d16f20dae41587d50c2d0d762d994b886af374c06680bf1d650d3e40e812f0cf50ace24f876505650cbe32c8d4d11e61a5413481c10ee2303c11d432d8a46245a192cf930d4626f218dc519169d0c663508bf50499099635f826482e72af40b943158ae23122189c315062507b630181ec86231a44581411982322a7a185c04d15d10a961528a0283ab1a4c2b8865d0bfa309c0ea801f00450c161348ff485fb0bf49118a0f13da3e2c4eb41e58d22079461443039f261a8c3fe42fd945604bc7ff8a2a81cf1a5c07342f98cb21b4c6499215068e30bc14d42d78ad62252155c12910fe475a14cc8a71f9a104444c428189fa35da13dd389048109ae2bf87e1100e1f7c8ca9369101254bca3790630c2509963608b4a849f02ec986870a847b20345cd40118bc2004211bc523178d08b628a931c844b145c8b3422184b6497c11d421f8aae0a6a0fac0f31925079e6278b712c31075e4db89ab07ea268a0eacb910b2d074646981b88313218c0c489b71356268c1fa9136837343fc87d83b91dc506962b9859a81972c640658b2e83331964579418983120f3c1dc913083131dbc77d41838cba56520c0c9d11376070c4fb4175a93a1b6c0bf93b882e70d5426f415b8d6618e415e41598d5618e48ff41558592090c1f7808f02a7080401141438a3e17fc0f341318cae196456741158a0204ea07cc65d165503a616381ff05d20b02065caf313c9031e28b956e818309bc4ea40a381823ffc05140c18146174450c85d10ca5028e13e87d1039e490c153908c814316045d7409f984e0d84a15407f82c201b403893b10632229203ec0ef1645011686485a122d900f64fe93cb141900de4c98a34802300443fe86a10ce200dc46d803d0026497c1f592c106c100f62ce90e90b2e0dcc0dc40379052044c4148111021a004494d86710ffa1a8434b803707d60dcc1b583ed0cba116424680ab06c2395426591ed0b2d00de00883ed07d60dac1b987fd0d4a1a8436095532a52165c03e864d09460704903824d0276207c00883ed12ca4a6c1f5836b160246e43fe86c106e6481c126867111de0bcc55780451f01004641487fd0d4a1a8c34b86a10ce223bc360929b072e134401b8e410f5e128c2818111007a16740088360807b0fc432e81c118c647b47ea93c50e96165409c856318f201fc16a803d236a1f5cadd8a390e02277a03fc2bd03de31e401e86951f4a1d1c8c389cc806f01fc01b87fd0d822aba03fc7fd0d420e5c35286c110524a6c03f8c170b2a192c604943b013b318c01a407f8ffa0e5c35286c10ce20dcc266932506c201662c180b105e100de3fe86a50d4620a402c803680fb29f45924059a49a2ae201bc7fd0d821a841ce920509a24a6c33888ef105200dc02c8045038216747a183d1022244945218a51193628c202cc7fd0d820bb2022c6750c060e9c84d9149227652e403584512186014463c86950f0200f491382f9019205c429e824918e2329a01ec93113aa1c0450940378c060bb48a640118aea2b32004c0ad04b20662003c00700fa42ea003c07f216200dc01e83d1216e002485a800708263dfc023840f002240f4983900b00b23b6406384ed0181001e02c8ed9007a0e9c0038fe1005200dc03f90b107a242dc06380570dda1ea400490b508920f4c85e90b908ee14ec02290ba80ff00f41d380071fc2016476c802900fe1b9402d407f800e3f8485c84af00b23b6400490b5065200dc01e8029074e1dcc85b83d7217a24cc83f8011207a1b5c3c3928d06ae103c20a8f7f2b7e05040aa807f19a100f602c8ed9007a42c40e8803d216200dc00490b5000e3f8436b90b9238e12bc26a809d081e027c2088ced216d027e59f8152813b001c01e8fe1216242e42578059001242d403e90bb08a20ca476c8029002240f41ab87850f161e0c37683fb1e564aec274900b29263dfa03ec4d1006d00f601b834f007901d60728147164d00f601e90b7006e115c85e8161000e3f8402c8ed90052002485a806b0dae134405b90bb048a114403a90af02ee42fc8e490ad018a251a03ad0bd02c21b5c07490be807b42f401e803680b300440ea4037802240f408790b31db208940038fe10052002485a90b31aea3982019c2b916d9004603a80111efe00dc019804f14e900ce02c8075216e14fc0658009216a11440b8806b000e3f8403e92d526c2335496d81410286402c04e803321620ccc36b807500223dfc01990b1008e024c106806d0272008c24882a9057206849aa90aa80fb01d40088f7f00da1b5c122807d013a08f485f409d80ea42dc85984bb001242d419692d100ea253485b407d80ea00447bf80332162011c0368059216e14fc06581710a4200240038fe10dae1c9c0c181890282050c13580930ea6402c8568221045a04ec3fa94250a05) (q (ReplayFast.packedGroup 6 0xdc24e865f0af2097417688d303da19cc8f6842680eb08f44ef4017802e042415380170eae00dc03a80a9021e58d40658a7f0312057c14741899b0203bc0c441ab81de2d043ac848b260a4bec423418981d604ec48f8c83050a4894914883d15b655ac57f415f85da234c08581b8819700dc00b87570196043c0858487158d02a603a801701521d5c01b945924da032c0af8a7f0312121c4c9418993462ffc0bf8c6082bf15540858a9c8197289c21f8c43133205fc5f84075802e00dc6af80750196289c21f8b76819700dcb1a9459090e057c82c407581523d7c00b803720ae032c82c841300ea057e0af90550762416a0afd059021e414c1de905a821f0cccb1940cb806e032c82a8ad9090d032e82b80a91ebe005c82d810b0e663b2203aca27087e30b200bc037238e1d5c8f1849d01523e3c065813b09823374077801715ea057c26b95650c82247c087807516ba0472087c28f16822bd40578113021e122453f88d30bd206220afc347074629fc52e843105d1005e1538016821f0bb4605822b1679005e8e391e3283200dc24e875701523e3c065813b19ba005c0778075247e269c087936702be2f3419984d7158e190448f828e80eb00dc8e3875723c604ec077849d069604740208bcd0666135c320891f089208ac80a90ff20a2440487e8fe91f3214f422880748197478c7c7853708c647f43ab819f006e471c09d8abb093a1304214852101520d1c53f80cb022606ac4cc8b6f17e24b4c62141ab94fe319c60581ab136a26dc2e18b3481970d2c0eb8999134626c4237911481530c4c08687571cee03ac6d48037015258cc1998ac7144e10fc5b7880d161502a63ab8313021a36a40548d570eb202bc73b804301d601b401b80ef093a197ca2c84bf24da1ab409d91fd063a135c5c18023074229fc6418a5d074a0cf414280ca863b190426a82bf15450c4e3ab8da900da00dc077849d1f1e478c8e3815319ba4fac023875923fa008c09d83332aca135c32082bf051e17a40d5431181de127432f8673110a0a4c0d88aea85d32de41b542b3940208ea0afc0ef093a006c93488530d5a54020a9cc23238d01769b68242807b49545bc403780ba3504077849d0cbe1d5c966803d28b235b48e3926d0d5a0acc01b8bb902a6214c5f08a6514fe057c2f184250ce2320c198415fa676486c6d4815f16a9054e35680ef072e10445d3824302be1014542403782a60e5c01e926d006e488c53f87571126214c5f08a65062100de24e92cd1a821d5c6c6803d1ada0ba48e3926d05661a8c53f8037021a4eda01bc2a7006d0ba60a98399007a51646a0937682a7054c6a0803d238e49b41598d6d0d461274a2c92cd0eae03bc09d810d02124ddc5c680b308b20c7426b834504b9054e01e8153238d0ace344855502a7042c1f3403d86de127496687571a8203bc1748a7f007a488c64183130566054c35685150662178a0a9c0ef02a600f41ca8323172e0674361853315910c8e7c992e11a821d5c24e92cd05d20c4c1b7815314fe00f491182b319060c8c198c1ef04d62c1c3d5432381de178c35093348627054c1af849d259a124201ec15306be127496680ef064628fc3ab82b31a8200f475c8323003a0ba40a9836f093a4b3402e80ef0cbe0c4c9c092490bc61a8435692e1137a0cc4940857703f614da198c34724aa0dca01ec36f1f1e0434a6e8c8314fe00f2189ca7f0ce20c4a191c2e906be0c8c433871286470ba41af84bd085d0ba60a9835f06de127496680ef05d235e41b442e980ba0dbc24e92cd0cbe33d433886611a821d5c1598eb901de054c1ca81c106de320c2ee82e90627234c1538ab321f90ba6339867114ba0dbc1a380ef05d2145463b819d0d860c4c18f42e9978209ae5d08c97191632445ee425d804654e49da41538eae35041988153154210f20a9c35f04d60cc40a987571a8229fc12e807107be488c449425d897a0d7c1b7849d259a1d5c02e8d4101de512ca9c820114ca1d842f186a125c2042408589bd07be0ba4191825d04f217946d092bf281d0f7e3ac92fb29590976637832282a7127496687571a8203bc7c986ad14ee178c12e815305e50cc61af836f093a4b343ab805d0cbe0cc433991ed130a008c23b82a286630d7c24e92cd0eae03bc22e83311f1e478c29b80b307be2a82198c45d088e0f741b7849d259a1d5c198847715420bb44bf853688ef29940e94331888e0d7c1b7805d093a197c3ad833124751176223826b06de32242f24449a4c22a8417692751bbe4c1455843df87be008a223c36f093a4b343ab8d4101de111c7c991e30d5a04ec0e98d63035e498493a85d6888f042c1b7849d04d6197c02e921b0c8235041f689a906de127496681d3035e43541af805d1a8203bc32f8c351a1a0beca50872b160109ae135836f1a82127496692b32b3a0d7c02e80ef0cbe403422381b123da30cc0d786711a1a39248ff8c8305f625fc01e843f1465111e24e92cd004509ae1e98a7f04d63d6c3fe889284d735043ab8399087a0d7c24e92cd00460e741b78d41093a4b3407783d30eae29fc1a3820d0402178c35087fd14ba221c92a888f14b209ac4fe443da4c249d46ef930504710c46641803c80bb3504077849d0d261a6431d86430c8e1a4434d8adf1ada3ae402e8aa124c61d5c1888d571d510c463488eb900ba) (ReplayFast.packedGroup 6 0x2c00688648153011c12e40838016019c03580831bf61c5c39087c11cde532c4574083801604a447888f9001b01ac9fb400b801602340358069001a020c43680cb0151020e033806b00d2020c6fd871d0e2e1fdc97785f523ae239a041c129064500360058083001902a6046812900ce01a442c91d710b5020e03580690bea20043b8808302520a3a041c06b00d217d43fb884110021dc403391d72ad622ea006c08905c2246a005c089011a057c164808302ae02a4005891b0a1a221cab7400b811a01ac03485f510021ffc3fb87210f462104ab588c110920006006800b0002019c035806500d21074935841b070e53c40a7847106b605b407d40a982c602a408b885e82c721b44808dfb1bca382208bc06b00d237ec38e87210fee045a0abc083025223e44758129011202a417088f4810704a40358069010623e42fa87f7070e22aa041c4a302c6020c29080890a2202340af82c90bfe55bc046806b00d205a43fc85f481070224288808d02be0b242ff956f0a06055c0b1808302d321b448d8dfb0d6e1c5a0b1c0690c36188c3358ec11199055e288808d02be0b2404485ff2ade01ac0ab86b5254e21b448d817f0efe37ea0abc5110a060224046815f059217fcab7808310da246c6fd8717232a55ac466408388020224288808d02be0b242ff956f00c601ac03485f52a1e49e43ea82d5100e1244047815702c60db40418445156e11ac0ff95b50c29058e044808d02be0b242ff956f011e04a40328163088a0de458f882a82c711ac5a481c50c2a0bdc7b74157811e17fc28888c32c3e0ddc4a28442824714548cc84c729624fac8dc855b09fa217207fc6571055023644881290312023401a808d00ce01a407f889d1136475c3b687f700d601a42fa88a281ff03fc035806500d2048c46c8e310e8646543ea820511cd048e07f806700d20ac43b687f702c61dc4091806500d238c447c412380d601a408bc5f70c3a1a5207fc0ff05b64dd207fc8bd05b222ea046c1d7011a08f407f808d03ae08f408b924d2325045e04681d72abe493411e806700ca3d6207fd24d10b902360eb823d01fe055c5fc823d01fe0b4428f808d141605a40338065022e3d32046c0ff011a0ae497d93da811b2ecc11e81d701fe0b4432d930f0eea048c75f89c1011a012c18c412382ae1084255812282af1dd4035806500d248d47c381ff26263eda07fc23d00ca01ac0f6885d03ae03fc2908537062211640e884731f6103fe0f6806b00ca08f40348f870402217415d869305a2018c0ab81e705d2008c07f816b02223e72174c951073e554a0abc1ed00d6019411e8fb510ba075c0ab82e906263d9a0f6c1d70f1e07b2189c06700d601940348fb708b63ec429f890d29a6246a174c23d03cf019403580691f0e4f3c7db41d7847a0b44031806700ca01a428981d7026e257442e81671e9608040ff87e701fe100c8fa41d78eae075c0828b1f299e019c03488e714da27920ebc757047a019c032806906460ba40f38f4b1cc63d3c0eb834483cf1d5c19181e705d3019c0348a071472475c32b8ce4851f236470988aa847b0a3c048806700d601a4174806b047a23f49fb8900851f0a3c28983130662022c048806700d20c74191833d06be403c731901e86bf019c035806908e623748eb876d0fee17d4480433d81220cf4239834585b2237219ec06700d601a4816900f280240c2198cfd311ed0c8e033806911b229b4455431d92b2148418e88eb015223e218ec06b00d20c7448088c10cd60b6ca87431d9c1202a43ce952311990c4e035806911ea246c2fa87f711922104ab5428f80ce01ac034828f026e0c4c47a891b140e17d446791d6862704dc04881e68623019c47f891b15022432147c06700d601a414782e9923624342fa87ff0f9237ac468428f8122074411ec23d0152244a11ec06700d639bc3e387a11c1107b6255840a83cf07440ebc06700d601940348dff0f3a4bbc05488e723ae23e20e8c06700d601a447589010bea4fdc40088fd0ee204dc8eb88dc8313074416881d7031107460e881d7a49e34ea0e8c12910ea06241658c8d0a42019c03481d1113a226c44b866b15210746032806910fa384c3b681631c6222020dcc06500d2469471841ab82c638c20c4c8870fd1057e94b8d3a8253488c04440cba4fa1db2054c06b00ca01a46ff8e8b0be9022645a865900d601a4a68892480133e3c04491b7011200248529459006e29ac75c80cb14fe0d9c95e8f8f0eae03bc24e85151cee1534085813b021a02a4ab281ab14ba55a40e881e681530d9c85285fd0eae03bc24e865f238a13540c18b8314fa0f52044c515001203bc8529459006e29ac75c80cb180a0d9c2fe92bd0eae127432f85210a96154409d8089099e2e0c53e8022811329fc07780a9035655a44698089122e38f471c83b11c6502a653f806d1b520becab488d3167a02265e28c2d187a266462781291501002600b8a6b0bfe3e3ca2c80370012454421083fd236d002601b8757002e29ac054815f027603bc95e84a100da0bec5d88533011202dc06584ef0bfe145453f88d303da15dc339803706224804004415f802e516421991b71f1d02a606580170bfe03bc28a865f0882152c53f80a881971a4c61d40a98a2a1d5c53592bd1f1e03bca64813b0d2e02a403880b11eb902a600b84a10bfe))))) (q (q (q (ReplayFast.packedGroup 6 0x2fe1d3859f01fe3a5466f8e071cd20f7401580c51ca6015c19386e30f1a4ab474b85af1b8a029e0d180a680a709b4002865d0cb60bf419180530bda3a52029c2fd01fe197432f83311986332c669824b00a60eac667837d084210cc2078cd71956113c01880bf042a11a40b78177196a235c671433185fa03fc32e865f078a0ee47258df906fa10cc207873f1a0d0c8e65c8d9307723672136c16d04da197432d94e484db339c74a839d02b71aa4355869f0d4e0bf40ad826d009603f410441638772114c0b1431d81fe031405d8d5901fa3492135cbad191d02ee07f80c5017633fa0b6c65d0cb6180c2f28ea0827704ec667803919710566673802b01fe383412586a90cba1aac34f865f0d4e35f40b78159089e3a0ca3983350842345c13885a50411056667380ff1c1a03140b6400584d6001432e865b24aa00140ac839d0b860faa0fbc59f24a900160ac81f70d521aac34f86a7000a0f5c18e810d04110c760ac800507ae5132002c159063a00141f542218e3e073a002c1f7021a196c32e81f70bca167c0e7820d01fe1aac34f86a706463494153811105ea0c7c00282211a450c8e32d865d03ee17942cf865d039e044410680ff0d561a7c32d86a7054e0bd418f822101fa37140028e06863b07dc66f810d28150566a7182fd0636339c0ad81588637197432d85ee8627197432f833508420e120fbc1f704d63862136c65d0cbe0f44652426b809a03fc32e86ab0cbe1a9c0e78ba71b860e14219805c83ef070407f865d0cb637bc663802d03ee38b42f685e507ae0e9c2cf8e1d1bba0966371878d1b75078e12481e31bb907de32d865d03ee4b1212bca4106a628d20fbc65b025e58744fe415b879e0f1472d41599ca60f1c74a413b805a00ac6c841278b7a495207fc3110cba18d432d93ef01fe4fc4093826d2ae2096448c41278cba03fc0e783110cb6197c31b813b02b2490c21f932d147620640939195095a57520acc15b1b1504ee188865d0cb6170c2f78077163a20b2093c65d0cb60bf42f685ef09ba3a5207fc0ff022f044c69340ff8626095c093827904ee4fbc188865d0c621aac32d86510d4e18dc18d9433022e57549ff80ff04b64d0418787490b860e6c1a381f7012204ec0ac87ab166a09aa18dc12727de31ba189c12704ee4fbc32e865b0bda17bc63782fd062218d4318831284af049c13b93ef0622197431a86310cb604bc12b82fd0bda31bc189c3a30b7a181498994051a05095e188812f0c6e540caea40778cba18d432d85c300ee17ba08bc127062218d43188637022d056e08694bc824f056c18986a70d56196c188865d0c6a095c093830f17aa24620adc6cd0622196c1538e150d52197431a86ab0c661a7c3538a7f11a6056c12d93cf12310c4e32d82a70cba073c6c593b903024bec16d8e148623197432d85e50cb6197492a86031d410bbe05880b302c2181c75041d18a320742174c655092d094633486d310721bbc7e68bc90fde201c0bb85a90c2609440af41d18d26074214cc56705310ac63348b6a855756cc4ef42838ff620fc96f8c0681cf039c3618a9b0636231414180fa853f0fdc637428f82fe24aa11ec9df1a26281a118cb1505f9084e4af8ee91305020e5fb80830b163e32022c0452301075e36d81d683db09645ce41e796123c920ebc37f13bd0746165956e8373070c2c041ab87720bf2073c51701ce03e20c4c2ef15c90006000883482f30004485416d8002251a0b4c0012b15058e0008e9282bf00047fb41578002509a00ac0010029053e0009270829b23ec5034129a9720f6a091d2230bc9045e63781fb2ba903fe25183990a6a135a07dc5fd01ce2dea065c3fb004502a62f38828811b084410a908481135644203408397ee206c109908c80d70cec1a185c080d30ec417e406787560bf2032c05d0ef1018e4fe89e712821514520400d8cae1a52005cb1912be01e4537400194fe0004094888080030004438800b00ca01a4006817902fe222c03181ab0e39018e43c800b00ce019403188891c5e21d2031c0890d7e002c046806700ca14542ad852110ea018cb1b812280c7478c0758230801b09bc00589a100ce019438c814c80170234427808d0252216c32c800103722132000c00d001604a4033806b000223d448680630e361c5c3b187c109ea1894316901d1191018e00680010016020c486812911ea019c035806900c6281c16c91d705561dac312862d0ec60a7c4644063801a00040058083019628e4044806700ca24340a780eb011a018c03580fb09e6536c2908d05098619c426b8555066604ec054885c81f7003400089df0cb246b2065c90d00ce01ac0328deb0f961c8471789de8003022435f800b00ce01ac03480cb0ffe1f2407d800129a6002c035806929e22442000c00b0106022435f80cb0ffe1f2407d87a310021dc439087f7011a057c094806700d203fc47891d70002237c47e82c9182903fe06587ff0f921f54033806b09ea187c41540cb81121afc005806b00d2032c2fa80fb80ce01ac4898deb09e6296c48340cb80d601a43e080cb0bea08bc49040cb8f961dc43e080890d7e196c094806700d217f471f88f923ae239c71d851501fe241a041c00d011a01ac034886901061f1c3fb85f510d9020e04486bf00160234432806700d637ac1168860801b0234041886d011a) (q (ReplayFast.packedGroup 6 0x183c6c98da30b5a3692021c3110b3e197432d85ed074e010c2e1802d000a03fc0298cc31b1236ac0f0818d2486199c94740538b86167c0298cb91b0636942a485ad1b25014e066865d0cb6490c8cd847b049611340bb8157197a00ac0b44043805a001407f8cdb1b82380c6cc81e125225242016c0ff0cba1aac32d86a703b200b42f292552312010c0298da30476490c4e584991391014e07f865d0d561a9c0d682208087197410681cf01fe38346d1820f1bcd00b602180530086016c0168005014d02ee002865d0cb60e9c2f68d02814f19740e7859f014e16bc7468e711526368a053c65d039e167c7478da500564c6c73a405b808616cc2da8ea0805b010c016805382de339a016c043005a058c738402d80a6010c2cf800501fe1aac353802d0b5e3a3468182fd07d2016c1218da328e600ac6ee80a71d0500b6029859f000a197431a86310cb616dc2f683a701763a3c72f802d19664dac3768ddc817703fc35586a700b6090ca3980bb1b3239e4015897b1bb902ee6d28e8500563774053c32b1b6d014e07f804306463832021c0ff0086330c0028e03079a0bf42e1859f1c2216d46fc83e9079a03fc02d8d892882112c67e40438b86167c00280430c1e3a3c2da8e6507760bf41f4805300b701341fc405381fe078432e86ab0cb61a9c6cc802b1ba239e4a398d11048608545cf9242808700143078cda800b016c00280430b860fac1ce8052809717141c940058096467473e805b0096337c07f8e07000a367401583d11cd2010c9c7859f00a5012e02d83d101fe029c05f80fd00960484061831d1ab5012e00280bb0086170c02d83d127da02fc053804b018a0e9c0b0813b0056377409386e90e5250dc0a080d502ba35ac71a93f51cd904ee0a080d507a203141d381611b26049c0148d2102ba3554a2386e90e524fd471a8d9e817702fc05380050086016c1e880bb024204ec6c98cf9004e049a09dc6a701fe1aac121865f074e196c0158ddd0dca4ba40938d07042a04fc0a0947d14fe1e5469441278cba196c0fb938e8243001402180ff0cba196c6fc8d89005607dc6e840fd817e029c002804300b60f4402580c5074e03fc2078479086602ec07e8df92a66362207ec0bb01fa364c67c8027296903f60158ddd0dca4ba46478d07271e167c3068d18817f029c02d83a7000a03fc05f840f084210cc6ca8dfd04d6342a05fc04300b60f4402580c502c202fc06a947326163a1205fc0a7000a010c02d83d1009603141d380bf000a29fc35380ff0d56090c32e865b01fa490c67c40fd94fe196c5c240bf817603fc0a080bf1b2a37f4685833f26ae04fa05fc6a90cba1aac32f8335062609c407e40a7800a010c02d83d100960314354865d0d56197c05f8cd7066a51cc210831304e2029c07ec2171d4605aa062c5c30c6a18c413185b727c502fe021805b07a209b40b080bf01aa02da05fc05b07a2334c0028cb901fe330c1d380430cba196c65580a7028204fc37992d103ee4742053ccb901fe330c65582150d4e1aac121865f0cb651f453f8795195d016e18d804280a74f8c021404b8086170c32e86350c62196c09340438c6218dc021845704b1010e0ad80050cba196c0218e951b3a0f5c05f85e4808705b40ad83a700a60014021804b01fa0f7409d80c50242082405386e300b5029e07f878d255a0bbc0ac80a685df360c96c8d8682430e9c17786e30f1a4ab409083a701fe0cec053cdf91b5637d419380a686770e9c0acd49102b236ec6da40c5800a056c029816d0086012c07e83dd027603140da928685df03fca6b8ddd1ab5082606f9304818b0e9c07f86ab0d4e08ec06286e30676197432d8330818b03fc35586a704760f741d3878d024203146eb8dbb1bb504861d38d931b763642062c78d074e03fc0628df91b7637d2062c3a70cba196c0628247041e015c375875104ea0bd405140fd874e03fc7068da307d639c4062802b00ae1b8c3c691d1233a3a0a025c04302da056c1d3800501fe0f5c1e88e0d1b4604ec06280570dc64ab4a488dc902423a82021c15b074e001402583d1027605b41eb80ff1c1a031402b86eb0ea2167c02986a90c6a18e4355869f0d4e0bbc1cb80fd04120cf406a804326563724124940700460bd41aa81bf04ea083493b433d9b4603fc32e86ab0cb61a9c121833194fe490a025c16d02b60e9c00280ff0d521aac34f86a7066238346d183eb1ce2031401580fd296a0824741804b06250cc62cf94fe84db18c431b825988b2135a0b6d421021a331a0adc0050cba196c2f68ce71b463a540ad833082b303fc6fc94911b71014e0b6859f000a09b402983a702b232e46d18d9307ba04ec6c88259067703fc6ee8d8882b305640298ce707ba333c0b6826d19a603fc66183a70b3e05bc65e9589292105be2d78cea82b3014c1d3826d02da167c07f802b02b237e473880c500ae1b8c95694911b72058e2d78e7482b300ac0b6826d00a602fc1d3859f01fe18d4318816f07ba383472285bd2bea0314125815904c6015c0b180df0dc63a6c3c68c7523a23a0a0b7c02b02da09b402983a70b3e03fc1f5816f1bea031402b86e3255a52446da85af1cbd058e0bb816282df0c9c0b7802b074e167c07f805b0dc61e3495680a71b560c8e2d78e1080b70e9c02d416f864e00ac1d3859f018a015c371878d0721) (ReplayFast.packedGroup 6 0xe9e53f94c2873f29fc481439b94fe22da1ccca7f10dd0e5e53f8bb6872b29fc60e439394fe31521c8ca7f16f90e1653f8aa886ff29fc58c437994fe2ffa1bbca7f12810dce53f89a286d729fc4d8436594fe2bfa1b1ca7f16c50d7e53f8b8886b729fc529435994fe223a1abca7f15810d5653f8a9686a329fc452434f94fe2e6a1a6ca7f17950d2653f8b52868b29fc5e8434394fe23a219fca7f131d0cf653f8982867729fc506433994fe28d219bca7f14dd0cae53f89ce863729fc4af430794fe279a152ca7f143d0a7e53f89fc84af29fc4b9424794fe2902119ca7f1211087e53f8307124629620f3ca7f14bd06f64a58608831317ec1b281a4830b0ae4731415ba04a452c276913880cb4bfc3cd8064825f5734543821e8247148c51c4119815e1a4c0c4410187920bf207fc2cb1e4e3332073d19f00a502f61b1831a814f435443340a58a06014a03dcdf100a500c61a682fc804f2e949518b7c80070a940808003014a03fc0138a7f0379009e0528003020203fc1be86c3054a065c28c8539041a0b3c0a082f50bde17b48358e5d030a05b439387250dce4ba40538c3f1f5602f403d8031004e427c08c8f06814f397497f815b04663c1c84f959721e5029600186c3032e14642fe80f9020a2a6c052898901ce0214550848b0aa5000e36185190d9e11f492d80030b86029c2fe80f91536556c3b340a7854a1464367848508fa048c001812f258a283405389fc824722fc1aa829e800714643678337117e1b0c1678003068e048c2fe80f915362eac32286430c8e1a24610834918c5048e001833702020a9402fca7f04ae2962001c3a70a72050417a8003030a1c9c3739387028214e417a8003030a1c9c968925b140614643678337032e0e9c36181e700be044c19580f902460f5c2cf8efd23a21b4477f41e7874e065c3618519238246742b083d11e1e3c548e8859f0786180c0f340039406146436786c3032e000c12391c10ac23b4a123c1131d95000e3618337074e04040cb8519041a0b3c0a082f5000620bc0b680f906723d8c0ad8233045240cc824824720850ce60a0820d074e20bc28c8ae10ac20e147b68ba7046608a481d904f208e091e1238730865708348358f07105e31cc7d5802b02b6427a02fc73b1cba017c68443278a3214845cb43238322282a14fc6c3032e146414f88c4863b50d4029431b86ee008a189c5ff0a2e05b2170c2e100a50c4676184ed1dfd0c0636583e705f90ace3568b92800b001415942ef800a2e0a140c0050501007e002801e85c7001461a42df800a30ca10ec005043909d60028b2884e300142d54255800a0952136c005153109ae00287ea84c700149874259800a459a127c0050601029600280a4849700145554225800a53a2110c005278d0826002921a83ef001452441e3800a220a0f0c0051d0d077e0028d7283b300145f341a3800a10aa0c6c005236105de0028e3a82df001463e416d800a1ed20b4c0052829058e002924882bf0014a0b415d800a4e020adc00508690566002833882af00148f64149800a474a0a1c0050d6504fe002864e827730e44068180824f40e47fc84ed206904860028037093a331208bc51100a503fe00281970d86220c9278a0a81fb37b490540c58b9a0bf205fc2d9065d02ee17282e302bd029e335961705be2ab203bc47105f9014e4f980531f16277202dc35105f9014e0298a1480af00141124053a446292c331922326de0d3c369404382860c1a016c9fd143e0b6c33588390cb2279a002c117000900961de82fc800b00b400280ff0cba196c188859f004a010c6618dcf1b56078496c92ad0dc64e141d38c9d0bda3832021c65b004a0c442cf802d000a03fc32e86ab0d4e010c0e7871f0342015c0f080531b82486495686e3270a0e9c64e85ed1d19014e07f81e100b60bf430786a701fe1aac32e81cf0e3e068400c823f174e167c9c286e3255a4864029405b8cba196c1d385ed0f59015e01286a701fe1aac32e8043039e1c7c0d0823f0cb60c442cf802d000a336c65e860f2432339c67587390bda16b49b583a7014d014e1d38dc90b3e014c6da943f0dc61e34659839d1b71014e32e865f046a51cca518db91b7a02446db810726d6348c3768afc804b014c9b28005035e370c0268049004a19740e7820d062200b407f865b00b60d5c02b8cdb1956333c3078d7f082e339c67583590b5a334a02bc6a70d5211142cf865d0cbe194403b8dc11a22393c695824914420e9c02b81e3049e1bac0a487512b7209d203bc59f0c1e01dc72d8db51cbe15242d68e4a80ef167ca1f86e30dca1e349748cb31afe345c68c85ad1a0d016e07f8e03198633fc6fa86fb287d014e188802d01fe010c02980771c19014e07f80431b1200b46d581a3198600ac00281e11c06196c188859f0cba17b41d3833f0dc64ab40ef949b0b5a4c6c6fc40438cb600b4188859f000a03fc32e86ab0d4e014c02d8cdb197a183ca488ce719d61ce42f680430b5a4dac1d38243014f334c8e88cb31c4d016e188865b005a014c2cf800501fe197435586a703c2016c6e0860f1b92372c2f680430b5a0e9c1218db9067e1b8c3c68db7196636f4a398db480b70c4432d80530056167c002865d29224ab43718ddd074e327405d85ed1d1a0cf4a1f93d31cb5014e2cf802d000a32e46c18d990a92))) (q (ReplayFast.packedGroup 6 0xc28c82cb02ce02145a080c909161562064c0270a320b2c79480c90006316448f82fb0c822d0a064c4a5004e000c62c82cb21ae022c12e40bd8856014a013c2cb004e04dc05e85ff0122098c36283171772069a05ec027086604dc0748027086604dc1658c590d8a05dc05e82c1057e07fc114864d02ce1124029845f0fcd02f60138137017a0ad420d40bd85aa079c2198137059647fc32686410c9611241f8959d03be2f54b0c82610b820f22013c0bd03e602f400f83d703ce009c4c38814804f079c00f83d70ace1954165852325461d5c1c98495004e07bc62b8390804f148c16091ff05aa0a14844866b004d02f61ad811f0326098c362811f0326147c04885ff05961a4c05e820126f6093c02e40bd85ea047c0c9852300de02f4702829e817b007c1eb81e70ace148c154883d1082210c3f087c30dba1f6c737935907e21f7436a8347017a11ac9a4835f23be185462b80c908d9064e0f38523004e4a8c702883d0f861d5c9ac839281d303a40c9842b00aa014a0d3c51f026e282c0748193034e02dc1ff848483e7098c505818f0d8905c622483f129e1007e0b8801f03ce041416583070bfa0ce41fa86590da620c441592150f921f542f891a90c5218ac0f791a1052a047c0e082c126a604ca0f8c65924a1077e16595ec82e3007c62c81e705961a4c09b8433042e301429086c5088615447948167010a02dc0ff91ff0582097432686410ad2098422483f100d6077a00fc003003e04dc219821701d2064c02ac43f0641007e001830703ce041400f85210eae05c4259805507ea499424f405583e20f242b5866900a905c608281e7086e000c00f8757020a14840f3817103bf49941e4417183e20ce401592a3147100ae0188d651c2e106200fc75700060414183801f0cc200ac0f8865903ce0f242b5812300ab196440a839107260a1c24a8523102620f41e1402b8ce60f243018498803f04142518bed020a000c25184b3090e12241e4801f05ea079c2fe82cb02821a4c0c781f315c22fbc0ef8c5d28a601842e1848d07ea428c8b990731e2605c4015805483e712cc243857103ce462c2e1848d092e0fd40189157092207cc22841df83be33842c882e68947122424fc1f10791126624384b30b3e17ac0629180803f007c244c003060e19640f381050672048e1fa82d70246499200fc6a30006041416586930792122400f81f10965007e0f881cb039215c400181e7020a121c0c78aed003e462c2e18497091a00c42484497947230441af401f8b22007c69b449187ea24f48ab845108c201aa244c3c90006079c08285fd05961a4c33c876928a60d1c25985c3031e123424482690476090c18f808b056a077a246c81518220e42244c5c308321e8c407861888ff121c259834188fe445210bc433026e0b2c242805300e619241a085fd04ba318c10b859a8903088c13481ef0902184c4039617060d121609b8433089912062e1945307ae301c19c835b24f211cc41043f7823e0fda214c053100611220b6c429085e05b221bc3f506710d661eb9255086e0d64106865507920bd4128443780760f5c1e4856524aa0f5c19584b9060d10961fa81e68843148401d865917f62f2214bc3f9052d0fde6f1813687ab079c0f6c419298e184201dd48f0076488c0edc3d506ed00ee92d80eb032e146416781650a42000c61f86c3244610941fb8bd308d6035421081ed09020c7c0ed8b1d249e09ac65f843700762c5c268843d09a60fac22785c302e6192c2e092cb0791120661f8bd301aa1b0c28c819707ee0b3c0b288bf2a190eee7918aef1d8d0bf617e906d20f60eec76742fd89020ed417e8ed289033b341e69070842b3e7c8728215213111fe88d84ed202d11ee39e82fd0e8911e609c8448801730e4005438d8caa0e3223bd3e706ad11d619c832b060e4e841bb44718eb22d04247436f86de2afa237c9f90b8a27da234c0c513f111760ce855c876710ac05242fd87660bf21d7c3af05f90ed61da82fc87830f0417e43cd879a0bf21ddc3bb05f90f161e282fc876f0edc17e43bf877e0bf21e3c3c705f9116e23a82fc87970f2c17e43cf879e0bf222cc4d905f9114e274853688a313a4726440b89d2102a227c4e9249904f6274813c80a71414029444d8a0e014a224c50900a5111e285805287ff0ffc02944458a02014a201c40300a510062008052888714c4029443f8a6a014a21ec52f00a504de09b8052886b129c02944338a26014a218c50f00a510be28680528857128c02944298d22014a213c591185508b635f822c81131154044442580062dca184c30925f5108603793f481f71a4407d441d91ee14da20dc2c9123d105e361925885031a4c14042d78ad619a416b83f5092a1fec54595372c31104e9128826882319640058d0e881b4b7c2f94211901a0e42046c211011a3e141078f90811b02345ed44058ba60bf21fed0eb202213b487743e5966a079a1d6c3e5075a0bf21fcc289050e0d22108d0851eea084484843e9a5fe042c0b543e781060caa1efc37f03860e121edc46f05f9017e1eb805f1731009e53f802687af29fc52c402d94fe00b2109ca7f0425002e53f800a80c729fc03143d594fe258a1e8ca7f081901d653f807480ff29fc03f43c994fe29721e1ca7f11510ef653f8b84877329fc5ec43b194fe1f421d5ca7f11a5) (q (ReplayFast.packedGroup 6 0x472c00781cf00fe011c1eb803d0791011e7c9869b238e0dc424e839d05ce092a007c005238e0d1c8e583d7006e170c19891f2800b1274911867101fe00147c78f9306060c948e3867d20021a6c2188347008e00dc1b883d307ba0f8409093d504fa04448f88059293a05d475388b91d5a212c007931b124e300202cc5c3093647cc49d4047800a0c0c07f85e7000a0c9424e8047022655947c79001090e0c0c8e38f93084e10c433e80ff2446114c05786cd02a60acc02c4047800a3e3c800848701fe471c66e83031f261a6c2138431068e170c35886ad093a19f4911833304e22f341498041008e016456e82430576253c0c980a70caa2cd441589711daa2632053c99d135a26cc1ed81ec80b3170c13e804f0142300484a909307963b5a027d3b90db606040ba8a04800b08b402c80ef020612745f1812d01fe19c49118185014e0014ab2810d276e1a8434b86a30412069c6b68149009e2fbc8a8827a8293291c0778671093a04e414081a30942178a027c45308621072002d22301fe01640c280a70742512c1d18103148e03bc24e8be3025a19c40868109021613449db882902921a8434b9389036254e409c800502660bb403d82ad048a33241a0804f1dc6062c132404f8796013c1768aaf228a4494810913707521d3a0cacf1309da3c6204dc09b221e0f2c7734185825a03fc33885e701521a1c35192e0813701a40d58eea80b3488c13e8059021a20a202cc09b0216016204dc6a3295501662e1822d01fe073c081849d17c604b433892231ada0d1c2f3810d276e1a5c352809b09ae042421183a304e201649c4829105da04e45578cc900f60ff460691250a464fac59b8196813704349db869701fe04b424e8be30bce35b42e1822d020619c426881a7032a114c0c2824b013610b44ab829108f1069e05a815f071d061624e81090a421a5c5f18d6d068e08b407f81cf020604b43389223032a114c125818503460cd420e82bb032e02365f48eab035602320c2c697068e0bb40fb8293155e11e49c48089030a065e4e489bb1e7a27320c2c1cf030a23540ba9040830b06145f4419580de01cc20e41859d560f2c2a3412da95604343518d6d068e00dc07f9223051a20a42e18ac313c227dc7c58a1881ff12745f190a50ce203fc6b68f9324d20d9c08693b710521a8434b86a50b2204b491180ff032e35b41b3849d17c63e4c9348671021a4edc35288290b0e1a5c09f8059021242940ca93ad034e061202cc71300b20a4a0d3c01d264a0bec55788ca832b4b84a6e418581fe06540c241979ada0d9c24e8be30ce201bc3899325027106566b68367093a49a433885c302c21a1c3898e550d421a5c0ab8596830b12745f190a5111a488c0c240ff893a2f8c852888d0ce2488c35686a30d361ac428a8431137a1ff424381110b8603fc1bd83670b2212f408991f1025a026c0c281939f963a9c1e588b8830b09f449884870fae176422d8938825b29dc177802281ff1a8c4de810d238d03a60a68ee90555032616581e707ee059205fc4b3090e3e7a05ec3c917be079a05cc477102902ce05e84330a3a2d9441587c1017202cc43581e6816702f428e8b6501721ab40428433068a284c16c80b2817b14745b286950f0220ac97786ad010a147c1bf834d06f223cc14486b10d5a29849a880bf041e0e12059d2e70c4a02ca05cc519086614742918a390cae1ab40428a0710564bbc1ca82d90d62277c11e8d4d065e23cc1078356816746bc0f340a38012009c01a83f3010a079c0518b650172047c09b833907ea02ca05cc0850d5a002407f80b9004e09f41d882cb006a436405181e7054e247c3258291048e0ce41b0926b0b3215b487187f70dba170c83283c881730b2c0048085006a028c35686a1032e02e49bf8f29240e2c1205cc085001200d40f380a3023e04dc19c8327150102ceaae82468163195c22c8236810b1a4c004803504d600b2013c009006a009c0518084804f1a4c1358026810b00240588601010902c6058837f012e00241eb812d016214640e18c39071a03ac2578f93072502c60f383f5114e0f5a051c6a10012087a04bc0090655022e1a9838c810b04dc3498433010a01cc05580b101663164242826b0641021600482cb010a1924325863d03b10216219808508561122042c08501161a4c13582cb0866050c00480a300a615440b38f29017247fc0ef9539015a100404b40b985962a3c9098401260a55a2051c085011610cc00482cb0c9a10d48ff881f2c86101c1018c9f242606541eb81670172166a045c433088602f2042c0090069009e00480a2803f01b44d2400983ce021401380030116061409b811f003e0f5c5a082f125f6347c13093db08a200242b3820d05520ce41fa8a81151643d486f90c70a5614a4509823304e62dd2045c0270006002404587d903de007c1eb8b0703cd022e0428137004e000c00f83d70116125450982e906bd022e00f83d712a6007c183808505760a1409b811f07ae195490a81e70ace0a54a6a81c112ea306c1c84085804e146400f83d70596021416082bf03de0c1c14281e70ace17cc3fd9215032255d46774085804e021400185190596022c79380c9123d02160138003010a15a416a8c590596097448f82f10c82192c1308307035207c41e440c9856a4bec11c4085804e0c8c0138191004e) (ReplayFast.packedGroup 6 0x29415d92ed00a901b608b82590bfe1934164953902aa023c637824107fe016615d8448806f192c01b8189192a54e201bc64b0522298c25993a90b860c1c32c8fcc805b0c1c0f38009005a00dc1eb85670cb20b241c392250fee20f4206866b053d00de32c85fd28a619e43b485c31f9a0d1c22d84b306d60dd40fa8a38805b079c01582f5059208341e4856b0cd200b401b83d700b2170c04f80c480b317f432c861304d208ec0f780bc806f0f242b58669005a0aa4141804b0fc61fbc158922d118e184430985a700a20924a5380cd08961d340a792f905ca0772016c807100a49e48ca840c80570c1c002802b14263e2c1af402b81de002432b882b0faa489441e8307005a03cc013d229002e079a007c00f010a00dc01a800516ca1ab45cb80270a422ff41af4027801e009c0428037006a1ab402c81e70bf62e5c367852101460ce423583f5005500de0078035010a1ab402c803700da009c042865703ce17ec165882b0faa0dfc24a865729aa047c1fa8c9b154e17d2036c005048d00de002803706be003c0138085012e196401a86ad00b2079c2fd86a1106220443e486dd032205442ad846b0a4221ac850837880b310ac21e8047826e014a01bc00f004e021414380970cb217ec3568035000a2cec5098379106248a43e480eb03220322007c307001e0a7c32c86d3242a00147c583a7204d00b612b8f8b067d003e016800f03cd00b600281da801f0c1c32c9225107a20ac3ea82c7001e005e31582850c4e1032007d229060d002e290844c800b0014005800f0bde001400b81c100160f5c18681e6802f001400583d707ca0d1c00b800f000a5164a2a84b2802f005c0029455068e002c1f283d6802f005c0078487000a0c1c0059459068e3e3c075800507ae19548f04017802e146c7c980eb006d005e00b80050016003c2f640178016003c00b84311f2635b48bc810f22d606ac3e28f1a802f002c0078017174645ac8bc83ad03560cd41c080411e35005e8ba90a7000a002c1eb802d07be005c4bf848c805b0014212400b801e00140058f8f239a121c25980471f26471c356843106f60d9c016859700b2079c20591751caa0fd41cf402d80da002c8e3836706f63e4c218869b0eae011c002800f1f1e4734259848700de07248f8802d17de01c6817917d09da45d2037c06d006e002c8e3837b1f2610c43588757008e00140078f8f239a12cc24393d51f72073401e813d06ee051c817406d80da002c7c9869b0d5a011c0078005018a0f240bd8a3680db058400591c706ce318a01bc005006d01660058f930d5a2bda023c00b1f26002c0238591238d011e35685c3000a003c02c804728a101660058f8f239a0014218800f09661232023c06f0b86011c0368347000a003c0058f8f239a12cc02c89df0cb202e4905826905650166002800f001610c428e8f8f239a12cc2438059060e0acc32c830480b3104402c406f800a003c00584310a3a1ab42e18f8f239a12cc1b99451068e0f52036c005001e1ab4a28800500161ac428e869b0d461ab48e6849d06f64f549be8ddf1b1a178c183831f03de196493082b5030602f2023c005001610c428e8f8f239a471c1a3806d14f2011a036c31b06e60dac32c8059884a4f82023c00500163e3c00791cd090e12cc023851d238e016403683c90ce6310409c406d800a003c6744059801600147c7800f239a12cc24382a71f3e405c0a38fea808f1474358806f00da0e6420a88b8805b0b8c8fa8452801700b40248047001e001424e90a51ada0d1c1b3800b0392318c5f7806f02c20e7c0f3844900ee07b2005c49d000a003c023802d00921d5c8528d6d0b2616440e080eb2ba605ec02c8267149a02b405781830c160f24062800b1f7d016601680471ada16442c9849d000a003c3ab90a506ce05ec68e95d3038203ac52b8183079203140058eb71f760f2c0d58fb91ade3eba016c757008e00b46b683670206042c07a800f000a127402c806f11ca134c26a8d0d080e022423091b7096645b478e81ab22f5016600281e7008e00b46b683670206042c07a869301d6003c24e8059003a0a44992825d0306134c26a93d5079201ec205807100f201d40cc831a80f308441bf407587ea01e47d98eb103563eb2038c005066e06641c240599ada0d9c002849d0e262fbc038839f073211241fa805906a217f407785e280b30e6c32c8a94805b03d40868757005a016415186af1caa166c1a380ef021203ac007800502724eb41698075013625fa03ac36f096602fc1099017028a416202cc02d0d5e003c0028bea805b0a8c084800f000a127402c837506f60d9c011802d021a1d5c03a93ad00fe060c1e485eb018a180c1de8fbe80ff4a540f24075801e00142fe85e3184e07f42f582f303ca28da016c49d00b20dd41bd82a306ce008c3238641008e1d5c03f8005021a042403a84170059026e235847480ff17f41774075800a01641ba82a306f60d9c3ab810d004606ec9d68075016a02bc13f83e680eb001402c837506de1d5c9d6800f09661044085810d16be03aca1c807f0a42134403a809b178d01fe023849d08920014007837508fd01666b680478a3a043425e851b0862145400780050216121c18091f11746134423f403da3e24822007c005001e03ac01bc3070cb247bc813829e801f471c01b8005068e)))) (q (q (ReplayFast.packedGroup 6 0x67a05fc05905d502f602c82f08173016457c40b780b22872059c5db000502a62ef8002814f016413e40a580b2285a051c0591435027e2f0800281371a2c001409780b226fa04ac05913fd02263fe80028103164436f40118022000a036c063126900a603189688013006c088806d0012022404080950a72050403f801b1fe2417489f81131dee030c014809b203e025c22984672285026e89e84d10b7e44b49919134812f039407b8e58812b1484291831d00f24492036c0090102006c088892b00fe016404a905c80130164044808100360b5417892fb04c2044404b80750226002403685270a4a24ac02c809520963f6481f8ecf01e205e2036c05920f20a3c4ea40098006006c08986570a42134418083470012116400883ed0bbe01b433592e6812f01643ac8b41260a0bb416a80810596276c04b91ff0c9a0a140238f7913a1025e08f81370db2274204ac17f13a9023e165813705810226086801a810302044ef4085a536000a040c9d1000601fc59680750cae19ac03d92e714f6489a03fc9d105b601ee02c89d480f3016427584b480eb018c4aa40719052000a00dc00300360a34728401b8006016400d866f0d1a1a2c35086a500e24bfc0328c4d0006016400d868d00e219bc34586a10d4a019484c92ff167e25e488c827d0db6085422c8005044d019603281ce80e3000c00d897922323bac0d5910f078a4424ab0911e8037000c88c8075000a499c00d8eeb078a0f3c884911d238608d423193b70d460ecc1a0800300b24edc35286a30d42537419991f1089e2d842208c69063200d200dc07100ea006c00193b70d4202bc1d291c3034a02a2038c00300ea20a40388bb4803701d4030801b283a447a03ad10f223206ac7758067221247ec038c38b223d01bea9c82010fb101b656a880915ad018e4f88063147601640018a1300da28e435f8825147a51bc63c86e080db016450996211daa1dda035c2e10005018e02c8a1305d227c202fd4dd0005011e29085230866011a02cd2230005015606289e280a7539c243404b800607ac0af86492a4d00ee23d86fc807300e401d804b00a60f1c0ca8ec480a7455c276902880970f341df8310807700ec1e683bf1e0900ee78c83c722b900e61dd8961078201c2016c65900aa104a015c02b005a3bd41e2912e805b019c1d78ef8805744ac77981ab224d009ea5d891e802f000c0e8818d090d003e8b4917703563c62005ceed22160ebc8884003800a0c1c015833b004e000c32c86950eba002c51c836b1b360d3a005c6590d2a1d7440887f7244a20f440380390016003c0f382c7002e0ee4ad5802c80731964912883d10221fdc415852303ce002c163832d145e15bc55a4027801600e4166803b0cb248944088695107a1fdc3ae8027052d00e6005803b007100ae001802a8013150c2588bc28007014c075804b0012002c001865906b60cec02c843319220a7a02cc82b25de002c0c782cf02ca047c98b829e80a7012c00483d08097003c0f3865906560cec9d2829e8073003c1e8402b83b63ba200ac459001b016c025400b854a014c006824700560c1c32b81e70d2a1dc4912883d0016195c34a875d01e60a6c40887f70e42016416c82dd06864a140fa8d710516321c31580390be20ca42e580150e2a1d0497886271c5e04d45e440598cae20e431392848017079c19e837305b2304c08d92a70d7a047c08b83f100150036123800d067600ae015800e80ab0a14942400d80a6195c369800d24d648543b887f700aa0cfc636836480ab079c912883d05b21ae41028c9b0d7a189c1f8852117ca047c073405380a600240074053860e014c02a829f07f20eac7c5865906aa4e340f3405587560c1c32c805502560d8a02ac3ab00a60c1c16880b31229014e18383971f160d22025c405179d00de22d86da80671c7c0d683ee805b00ac00482c9005a02b405a827703fe05cc11d86f1047219343568ddf1aae1314031402d805a012c02a842f005600dc21580330892029415c8443047202dc06a86ce806700ac21786c3001200cc1618239291a38ac22e4033805610bc183820100661084029405580561a4c21780f906b21b0c0b68c6f0446110c26f83090aba06f423e845708aa17b4ab680a4809700ac349842f01f20d64189864d0c82192c0258c6f04aa110c05293df2b3a1702025c6410c9a00ac349842f01f20d64189800902be00dc15b842908924f7c03540378d860674a18402d860e0b24016803700aa012c356805e80971a4c164802b060e00b4025864b006e01bca9c86410c9a057c02c80550d5a0acc11d8081057602dc0fd844680ab00ac183802d009601b401b86930c9a0164164806f00ea0152037c3d703ce1904326827918de095402c80550d5a017c03785c312d60e1a037c64b0c8216e423293d880bf0f5c0f383c910ee0e1a02cc3d703ce0fc4453404b8096006c016864d0056002402f806f00ea02dc04a840300b208e203ac02b1b2e079c32586410c9a00241648693006e0f5c03a83ef0472034418f82b70892014c1f8959d0a42499411083c880eb19340f782bb02e1017e16486ad0d46045c15985e3012a243c06894308097006c015802d006e01bc1eb81e70c9a0024164827918de100c02a86ad0862178c0f784810096017a02ac055014901be016864d0056045c03684010892) (q (ReplayFast.packedGroup 6 0x4c9424984cb007610ac291800e809f00dc01580af0042007c1d280e101a60c0400292890b22163405382c92c5d01361e580691dcd00de00f8021020200dc0028c98806f022401b80190056309c00e80ad132e0084a9c86a503b100de00f8021009a0402015c021015e00ac9308b69003e04041a383a5000202b400280ff07060b8c0d981570c12124c215802f089e03440c8806d02b64eac1db9132805700ac0578021003e0e9402783010b1a00dc00c80ad017e2da40008005193201cc0d68ae30272041c0878143022e10e42298193031a021e892893880e7041404380a701c501660c89102809f001423580398b8631e47e64037800a042c0578021003e0e940008037015a02fc0578021003e0e942418c9900e500de5148c99060100ae2f3801f80b2007c01b802b036e06c4326803901f21a8404d86af0d5a02cc00e8019148e000405780ad0c12558c0278139010e04340b5404f8bfe1a8435786ad0b86134404d80af24f62ae4027402b803e00dc2ff80390166073c00f80370bfe02b402c8207007205cc0b680b3003a00645238001037e16cc01580e308760c02015c0ad01aa2d5c04681830055016600f803702da1abc34c801d0032291c07c8001004254e4ab4813f0132120c02c4099908a01663ba94ba806f05b400f80390166008400e8019006e01bc3004037807202cc0108019070200dc0b68072806f007c35686a10d3200e405980f9015a00dc07080d5090e49ec26482df04ea180201bc021000a00e40598019070205b400f86ad0d3200740008845099a092c0c4828501d20aac0a680eb11e6134401b83c1004a016477c4037a0d200dc51c8fc30fc9007e00f84cd007202cc0268301003e05b401580990321023612d925d011902660b6864d003a006452380af015a00846cb956304b6067c162937b0d4a1ac408a84fd24f6014a00fc0210032007452380f9015e05b45b4813f2a7200e405980052512007c039c1910055007e00280210032007452380f9015e05b45b4813f2a72055c0ae80390166170c00080ad003e06b409c81070266134402780c70ab20264039817b293a21cc0c04073963e1b4c90a80a1025e126c4ad404f800a2c7c3699215027200846648447009e049c050812f031d007e0108019003a291c07c80af02da2da409f953902ba00e40598005163e4a241428157000213440a2801f014e01cc369851f242a121c0eb80dd01c5007e05780ad003e35a2039c005163e05b405780a710561b4c977921503ae0374071807328e2014a06ec16d01aa021c0c4912507b60672039c0dd17e601cc5f440dd83060abc5448015151900e600e801901f202bc056811b0d2e00e40b1860916cd00e607c801d0032291c01c81b502f900e607c801d0032291c01c84cd0b7900e605780f90236042c2158453000a1a9435080dd29761a8c05680210032236c92e9289026600bc39a803881bb000407c801d0032291c068811b02161a94350842b089e037407080d500ba00d206ec44f01f2046c08586a50d4203e405780ad003a0064304803516ce007c18792d681a3193408d86a50d461a5c0b2816701aa021c10e83010992228401c842a800302bc2af800080fb116c0f989df014a58444fa407388b2057a000c0af004200041d280730166001406880df251201f4088814081af2c7c51082311f5243c486280ed213901f6085810f18a608c400d4073804202bc00080050b620e9406880df0232035c00e801901122d9c35086a504b6236c0b1822502da0da4944842b089e4dcc01c400180e6037c06b80d1015e02b40448609000a1a8c350830125120e0c64c88db00021102039c19b00e6037c06b8301000a4a242c880d101ba01f406f81110036116c0f98a4f014a071c4fa400f801e04f478680691e3d04f61e583b522dd01ce06f80d7060202cc026c005251100ee4ef8a3913ea12dc49c400186020cd402680730b22051c01d800501fe01c4042920302362fbc63186a502ae06c40d780a7085613ec01780b5022202f40cf810d05fa093409e8193204606340009061126e293a0d1c5fb0bcd0626064818922b644a40af8459034506260648059227a0f1477b405982be016c0c4402780b2009a0e8c05908e1013e02c804e82670164099411980b20462001c1d1000507ee522800283f301640fc41f7904a000a0f9c0591819030602c80c083e3016497d40c7818e000a0f6c3150005061e0c3800283cf016462541df968e000a0eec0591801076e02c86cc83b301645ad41c98d1a000a0e1c059055906f602c8980835b01645c741a980b229f20d3c05913a5069602c8b40834701645a5419f80b22d620cec059168906664a88002832f24a400141958d76000a0c8c059155d063e02c8b30831b0164115418b80b23df20c4c05914e506167ca800283070164538417b80b24ee20bcd17f000505d602c8d5c82e7016474c417180b231620b6c0590eb1057e02c88ec82a71fcc00141518bf2000a0a7c059123d052602c88b2828f55040014145991a000a0a0d3b7000504d602c8bd4825b25e4001412180b2205a08dc6870005043e342800282171afc00141098d06000a081c681000503fe338800281f319bc00140f780b227aa07ac059131503c602c8a1881df016450940e780b22842072c05915e1033602c89308193016417640c380b2) (ReplayFast.packedGroup 6 0x3e35188b080174c4c2dd40079a7e2742000c1410d421a94000825b000e04a40e4803303b64ecc18740078002096c0a086a30d4201c402f8005014e001c007801708b2004c00c800b0106271a00cc5b30bce07a4017801880174bfc005804d0041004e009835d0616007a00bc00100e23d14891400f800a270c002805f1472001c05380710b86116c0a480fc800f050434b800101fe00ec0f0842b00be07a4995816f032a001458f86d3242a075c29181eb016a114c0c891008003017c0388001007606540038051001e0f8c00d8005163e050435286a1002e170c00e81b9004a0944051402585d226ec408896b13f500762e189df13c601ec03f84730cd20864add89d913724cbc495400f8002065401d800f0146013c52a400f800a00040ca8b1f00e2170c007801781e200564f08f8b13ed003e2b292251f9a2de43f6846b068e169c1c48300800300740a086a30d42017c00080170056006c007802500e2170c02f8005163e482c0f981f9002a0772007c02b00360504350805f004e002c22b848f2a96035400784f703a6012408e402780be00ac00d81410d461a84012c1c9005e002e00f800a802f000400e81410d4a1a8c34b86a100e2017c00292ff0c5e006c6298025035213dc02e823f00ca099c01f829d0b1202b4105802303320aec0b3875f0696005a012c1410d4201c4351805f0c5e001401281cf007e00640e6402580be050435080710d4618bc97f8c530b860014012859f0392035a012c05f02821a8403886a30c5e006c30180248003050435286a30d2e1a8402f800500e203fc01392ff0c5e47ec6358041003602ac00083e917de008c22081590556005c142928500c5009e0028071007201c4013803707960134ab08ef0806f4444ab09122803b01c40a0805f000a076c02981c3003600dc015801d01020724944837d014e050435286a300b2069c57089c080b3017c002812128fa047201bc1db006d014e0ca826900e2170c45680f10b0a27da027c2e913f100be8e2802e807702a4096403781b21e6c97f81e6805f115c9338052804b448c012910c805700ac01283cb1dc900ae88583c11dd9009e03483b51dd90086562801a803f007c77383c52209007e03381ab1dc9007600e8eed07820ed488591c32221007601283cb00d23b948e18ee68033008400f80271672077c00f8021004e2ce400c801d005654e40dd81b10c9a0e9405a80bd01fe499c58d81db00020644017803b006e4494088845b003500de51c8657006d00ee1368186806f281c4ef869511e61dc411e9327023e111c1fe820f138d00be03081070272030c0498193010d00ae00f802701fe499c58d8575099a04fa013c001003201842ba801d01f202cc0fb81fb184e1a8435288db0b2e55645b381c1036204d415e819100fa450477b83cf2279007e013801f01f202cca144027800200640308301193217ec46d80b3003f006400f9289193215ec20780370056009c49180890b2200bc51480572bee029c01d402f804e006400f9289193217ec01b800100420074017806f02d2029c015840f0af600ee0d086031f7a43dc39690a8805f006401b801f2512326401389230002018400e8e55034a4cac0618ae3009e062a013c0210032007401b95390002007c9448c990bf61a94085803b2322009a015c019006e000400f928900c200ac017932b00b21a940858027834a008400c801d2a72395407f9325107602740134059803e4a24015803700020064030802f2656069400e8e550112013e2c8883a805700dc00f9289193217ec16a803b124600ac07782db005100ee000801900c20084352810b06d20fec0619559021e2b8a015c459003e4a2401b8c9912460d1c07f8141264a124c00c8021003a54e4088802b007500de000801900c203240c8802f806e00bc1e580691de900de77b912d035644f2017cef9076a44ba00fc001003201841804001815a000400780cf01b6046400f8005005e008400c801d2a7203fc089809b0d4a0934013815d033d00be000800f01b6008400c801d2a7200ac083816d07f500ae0bc86b1267a053a00fc00f0226050400f8005001e033c06c80db0d421a94085810f00ba006c01581c9163e1a543ae845b03ad00ae00f810f015a02fc057860b00b1007e0388113001d005e22d8994801f001401b801f0bce00dc2e1802b015e008400f83a50002007400c8e55001e0c0423580d5009e005c2cd86ad0346121c93d8521005e4dfc08f813701fe239424984f11ec21f1a017c00f0032007472a80170b361ab400f802b006e02bc01083a50602013c0d1848724f61abc0b6802100320da4ab480ff0501005e00f802b006e003c0578021074a0c04027858f002e00bc0b680210032007401581af058a47c4035403d8cae196403a402f803e02bc0078021074a0c0401b858f0056013c00b8487007a014c07f802e807b1ac401e8116805f02bc010802f003200ac0d7801d264a11140b682c4809f2f8400c801d1caa02bc35086a30d4a042c081859b00a6482499280350229003e00c801d006e013c0158001004232642c8858d001e120c039810f02aa00d45714073803200ac64c800f0906098c083846b006e0d1c000811d02124c942158493007602c4036400f806e32641a3804f005602bc010801f074a000400c80e300e610e40bc8ae30212))) (q (q (ReplayFast.packedGroup 5 0x7040108007001e2e9c01189f513f227c4334801e804700140e0866b0f3e03bc00f80a4801f001400081c100220214003801500420b2430194b90bfa309c0e581a9020a003c2b98b25231608c42438ce123020114234879f0145001e002806d0cb21a540038c388043001400a80850022196400081c1006a1a5461c806d000f1d74ae68006803f0b240108137023e148cab3867e803700541648022802b004432c800103821a54479875d2b9a27a2008c01f000a31e400280150a720094008845b001207141ec8fcd00360152012c07f0049005603f8005163e0052011c5fd03520752010d209001e1024044400f82e2008a005c92f034e25d45d4825302ea327c4e040018002003c32a800b002b04ac4e8400b8002003c0148655080a002c2bd86ef1f1620f423786bd02a614844fa832d0041003e0078005000231e4095800518f20004009d25113f1003e00780330029003e00281bd0002002e09580f6800300a4000800f005e002c015400f800200cc017400b80220312000c001005201fc00280ef080a17140c880f701460a1c00c815102a64a1405280cd045e20343e080eb001e173c18e400185aa00a40b082db002615ec23780f9030a10140c881510d4a0e7400082e7105a002c1f582bd1602096c12f836d164100cea2986a10111004e16d802900fe06440178033002211a4009857103da00d400382f8805302140144033800a03bc16d89f0805f03c416d89f6805727e416d80a2805300ac014802f041a19ac14386590da61d8c1508f8b244a20f47e6880b179202ec35c4029800a00a40198b1f025600aa014c00500662c7c015802900f20b6c05c89e500860a64072403393be00bc015866b005207b49d486030c923a7c41c8bc9008e01e2017c02b0cd600a40178035019201e47218838805f196401580291f1600d404b80b7274a0252015c02b005e029c0c0909703ba16044e8402f800a04c4014880b04d224bc017402b800a04c4014802b020a00be4fa88110dba561c4f7402b81ee00140988017802e202a014c02913be27d40158f8b01e900ae0028a390a8a277a014c005007a00ac014802f01e6203407980890d4a1a84019801108b63f32019c0f70d2a0bfc09d402f805603347c5892c805300140778f8b005100ae002803d005609a406089e51f9a116c4dc802f00222782017cb0703de0fbc044402b800a00f44054027974e17fc96380911752376406581f100b900960028c7916a201ea010c42b2ba9007e04289de8003044c000401d821e000200dc0f9184e15c443d401982220002005c00b01f2046c34b93130095005e13789ba8027170c23480f90309) (ReplayFast.packedGroup 4 0x334077801d0b860b540c88693016e00544b38353011e07bc5cc4003800a03dc14380ef003a170c04f80b30bfa028c00782d5032203ec0bb80b7250a033400a8003024610ca007c0050cd603bc35c883d0eaa366c066810501ce01dc599400b800a31e40008f8b0016004400789f70166004a007c00513e231e42e188390c4619a400788988023001463c82f718a1002e00280011f1631e42e1800b13f219a40a5877d03224e4c4dd801113ee027c7e68bc908d6116c29081df13e9004600282c913e200742e18b8113de078c496802d13f5002e0028001000e3e2c4f88c790382170c05480b313ee060402d81f5125a0b449138191001627ec14c89ee800f001c00b879f000a001c00b82db0002170c4ed801b13c2401c008401b800a31e4003801705b60004059925113c5005e03d961d000f001400380010b86005c0fc8c791015005e00380010cae170c00b80f6802b03340f180e6801f003c4fc4007800e2742008d1f313c6003e054805a800f00042e180070b0227da003c00f000e0004059809f020a065c301812503c9003e0028001013e31e42e18007020a08c47e64001800207040088007002200040e0961d002a021401a8005002227c400a82cb02e2003c00c80850002070400d802713ee022c4f7400f800a005404280110002)) (q (ReplayFast.packedGroup 3 0xb5c035400d800a19a463c883880130014000800300f631e4059800c800f0014000800313b6277c00389e1013e02cc22d845900120f640e8807f1b4e4522003c0010006003c00882690032001a008c00518f23142007c00513b601ec63c8459015200364f1890513a1001e00280010006002c4dc89db000e07042e1800f20fa180c054800c801f00144ed807b02fe24ac5e7892f0435002e002800300f631e4060961b13a1000e0028c79000e000400e85c3001603bc07b82870cd6000c0bd8097013e4a1406688390322248c073803100ee107c9354003800a03dc335828701de001c0e08001000603c49428839000a) (ReplayFast.packedGroup 1 0xa000c4ed800913c2000400589b9000e0034054805b0b86274403f866b123a2792006c005003a276c63c89e3001a01e402b89e513b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41522 : (runProg 6 (evenMask 217) (s41522,get4 s41522 0) p41522).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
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
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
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
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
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
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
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
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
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
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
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
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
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
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h54 h55 h56 h63 h64 h75 h76 h84 h90 h107 h108 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u73 := (R u107 (R u76 (R u75 Z523 75) 76) 107)
  have u79 := (R u107 (R u76 (R u75 Z526 75) 76) 107)
  have u91 := (R u107 (R u76 (R u75 Z529 75) 76) 107)
  have u12 := (R u76 Z546 76)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s41522 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3809,Z7300,(R u1 Z4 1)⟩,⟨Z1054,(R (R Z5103 u20 20) u84 84),Z1054,Z1054⟩,⟨Z1902,Z5609,Z1902,Z1902⟩,⟨(R (R Z2821 u117 117) u120 120),Z6513,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨Z285,(R (R Z4139 u20 20) u84 84),(R Z7502 u28 28),Z285⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5218 u91 91) u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2069,(R Z5779 u117 117),Z2069,Z2069⟩,⟨Z3102,Z6664,Z3102,Z3102⟩⟩,⟨⟨(R u76 Z479 76),(R Z4539 u117 117),(R Z7738 u28 28),(R u76 Z479 76)⟩,⟨Z1634,(R Z5352 u90 90),Z1634,Z1634⟩,⟨Z2339,Z6060,Z2339,Z2339⟩,⟨Z3388,Z6858,Z3388,Z3388⟩⟩,⟨⟨(R Z779 u12 12),(R Z4975 u117 117),(R Z7848 u55 55),(R Z779 u12 12)⟩,⟨Z1761,(R Z5466 u91 91),Z1761,Z1761⟩,⟨(R Z2582 u54 54),(R Z6348 u55 55),(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3619,(R Z6972 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3862,(R Z7366 u108 108),(R u65 Z33 65)⟩,⟨Z1105,(R (R Z5127 u20 20) u84 84),Z1105,Z1105⟩,⟨Z1951,Z5641,Z1951,Z1951⟩,⟨(R u57 Z2937 57),(R Z6548 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4223,(R Z7545 u55 55),(R u7 Z306 7)⟩,⟨(R (R Z1365 u11 11) u28 28),(R Z5254 u117 117),(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨(R u121 Z2117 121),(R Z5864 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3201 126),(R Z6710 u55 55),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z602,(R Z4679 u117 117),(R (R Z7763 u28 28) u108 108),Z602⟩,⟨Z1657,(R Z5377 u90 90),Z1657,Z1657⟩,⟨Z2401,Z6114,Z2401,Z2401⟩,⟨Z3458,(R Z6879 u108 108),Z3458,Z3458⟩⟩,⟨⟨Z811,(R Z5008 u117 117),Z811,Z811⟩,⟨(R u107 Z1805 107),(R Z5497 u91 91),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2623,Z6392,Z2623,Z2623⟩,⟨Z3675,(R (R Z6997 u28 28) u108 108),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3884,Z7425,(R u65 Z65 65)⟩,⟨Z1127,(R (R Z5155 u20 20) u84 84),Z1127,Z1127⟩,⟨Z1974,(R Z5689 u117 117),Z1974,Z1974⟩,⟨(R u121 Z2957 121),Z6592,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4327 u91 91),(R Z7601 u108 108),(R u7 Z338 7)⟩,⟨Z1497,Z5296,Z1497,Z1497⟩,⟨(R Z2185 u108 108),Z5984,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3303 126),Z6770,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z652,(R (R Z4919 u20 20) u84 84),Z7789,Z652⟩,⟨(R u65 Z1703 65),(R Z5418 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2472,(R Z6256 u28 28),Z2472,Z2472⟩,⟨Z3524,Z6898,Z3524,Z3524⟩⟩,⟨⟨Z864,(R (R Z5061 u20 20) u84 84),Z864,Z864⟩,⟨Z1831,Z5526,Z1831,Z1831⟩,⟨Z2665,Z6430,Z2665,Z2665⟩,⟨Z3733,Z7054,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4083,Z7458,(R (R Z190 u67 67) u84 84)⟩,⟨(R u71 Z1172 71),(R (R Z5193 u90 90) u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2019 71),Z5736,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3018,(R Z6628 u55 55),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z370 71),Z4392,Z7679,(R u71 Z370 71)⟩,⟨(R u63 Z1568 63),(R Z5329 u90 90),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z6016 u108 108),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3341,(R Z6835 u108 108),Z3341,Z3341⟩⟩,⟨⟨Z699,(R Z4952 u91 91),(R Z7812 u108 108),Z699⟩,⟨Z1741,(R (R Z5439 u91 91) u117 117),Z1741,Z1741⟩,⟨(R Z2506 u108 108),(R Z6310 u28 28),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3574,Z6937,Z3574,Z3574⟩⟩,⟨⟨(R Z941 u20 20),(R (R (R Z5082 u20 20) u84 84) u90 90),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1860,(R Z5582 u117 117),Z1860,Z1860⟩,⟨Z2706,Z6476,Z2706,Z2706⟩,⟨Z3776,(R Z7097 u28 28),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3828,(R Z7316 u108 108),(R u1 Z9 1)⟩,⟨(R Z1074 u117 117),(R (R Z5110 u20 20) u84 84),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1921 u117 117),(R Z5613 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6520 u108 108),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z289,(R (R Z4151 u20 20) u84 84),(R Z7508 u108 108),Z289⟩,⟨(R u57 Z1242 57),Z5225,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2078,(R Z5824 u117 117),Z2078,Z2078⟩,⟨Z3119,Z6678,Z3119,Z3119⟩⟩,⟨⟨(R u76 (R u75 Z573 75) 76),Z4581,(R Z7743 u28 28),(R u76 (R u75 Z573 75) 76)⟩,⟨Z1640,(R (R Z5359 u90 90) u117 117),Z1640,Z1640⟩,⟨Z2346,Z6076,Z2346,Z2346⟩,⟨Z3415,Z6864,Z3415,Z3415⟩⟩,⟨⟨(R Z783 u12 12),Z4983,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1765,(R Z5471 u91 91),Z1765,Z1765⟩,⟨Z2590,Z6358,Z2590,Z2590⟩,⟨Z3635,(R Z6978 u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,Z7372,(R u1 Z37 1)⟩,⟨Z1112,(R (R Z5133 u20 20) u84 84),Z1112,Z1112⟩,⟨Z1955,Z5656,Z1955,Z1955⟩,⟨(R u57 Z2945 57),(R Z6558 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4260 u90 90),(R (R Z7563 u55 55) u108 108),(R u7 Z317 7)⟩,⟨Z1447,Z5266,Z1447,Z1447⟩,⟨Z2136,(R Z5950 u55 55),Z2136,Z2136⟩,⟨(R u126 Z3205 126),Z6716,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z609,(R (R Z4904 u20 20) u84 84),Z7771,Z609⟩,⟨(R u1 Z1666 1),(R Z5391 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u63 Z2415 63),Z6142,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3472,Z6886,Z3472,Z3472⟩⟩,⟨⟨(R u1 Z825 1),(R Z5032 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1819,Z5510,Z1819,Z1819⟩,⟨(R Z2635 u55 55),Z6404,(R Z2635 u55 55),(R Z2635 u55 55)⟩,⟨Z3696,Z7011,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4051 u20 20) u84 84),Z7436,(R u65 Z69 65)⟩,⟨(R u7 Z1135 7),(R (R (R Z5168 u20 20) u84 84) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1981 7),Z5696,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2961 121),(R Z6600 u55 55),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4343 u91 91),(R Z7626 u55 55),(R u7 Z342 7)⟩,⟨(R u126 Z1535 126),(R (R Z5314 u90 90) u91 91),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u107 Z2226 107),(R Z5992 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3318,(R Z6783 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z663,(R Z4933 u117 117),(R (R Z7793 u55 55) u108 108),Z663⟩,⟨Z1717,(R Z5423 u91 91),Z1717,Z1717⟩,⟨(R (R Z2480 u46 46) u64 64),Z6272,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3545,Z6919,Z3545,Z3545⟩⟩,⟨⟨Z897,(R (R Z5067 u20 20) u84 84),Z897,Z897⟩,⟨Z1835,Z5537,Z1835,Z1835⟩,⟨Z2669,Z6442,Z2669,Z2669⟩,⟨Z3739,Z7063,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4095,Z7465,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1182,(R Z5201 u90 90),Z1182,Z1182⟩,⟨Z2024,(R Z5748 u117 117),Z2024,Z2024⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6638 u108 108),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u1 Z405 1),Z4413,(R (R Z7696 u28 28) u55 55),(R u1 Z405 1)⟩,⟨Z1581,(R Z5334 u90 90),Z1581,Z1581⟩,⟨Z2295,Z6024,Z2295,Z2295⟩,⟨Z3355,(R Z6842 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z703,(R Z4956 u91 91),Z7824,Z703⟩,⟨Z1749,(R Z5447 u91 91),Z1749,Z1749⟩,⟨(R u57 Z2515 57),Z6320,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3591,Z6941,Z3591,Z3591⟩⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z5088 u20 20) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨Z1867,Z5591,Z1867,Z1867⟩,⟨(R Z2716 u84 84),Z6488,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3783,(R Z7128 u28 28),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3833,Z7344,(R u1 Z16 1)⟩,⟨Z1079,(R (R Z5116 u20 20) u84 84),Z1079,Z1079⟩,⟨Z1925,Z5627,Z1925,Z1925⟩,⟨(R (R u56 (R (R Z2899 u54 54) u55 55) 56) u64 64),(R Z6530 u55 55),(R (R u56 (R (R Z2899 u54 54) u55 55) 56) u64 64),(R (R u56 (R (R Z2899 u54 54) u55 55) 56) u64 64)⟩⟩,⟨⟨Z293,(R (R Z4183 u20 20) u84 84),Z7515,Z293⟩,⟨(R u121 Z1279 121),Z5235,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2082 u120 120),(R Z5833 u117 117),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6688 u55 55),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 (R u75 Z578 75) 76),Z4627,(R (R Z7750 u28 28) u108 108),(R u76 (R u75 Z578 75) 76)⟩,⟨Z1646,(R Z5366 u90 90),Z1646,Z1646⟩,⟨(R u126 Z2382 126),Z6082,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3443,(R Z6868 u55 55),Z3443,Z3443⟩⟩,⟨⟨(R u76 Z797 76),Z4992,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1789 u43 43),(R (R Z5484 u91 91) u117 117),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2602,Z6370,Z2602,Z2602⟩,⟨Z3645,Z6985,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3876,(R Z7391 u55 55),(R u1 Z41 1)⟩,⟨Z1116,(R (R Z5141 u20 20) u84 84),Z1116,Z1116⟩,⟨Z1962,Z5665,Z1962,Z1962⟩,⟨(R u121 Z2949 121),Z6572,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4284 u90 90),(R Z7589 u28 28),(R u71 Z325 71)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5275,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2157 u46 46),Z5960,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u126 Z3209 126),Z6725,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z621,(R (R Z4908 u20 20) u84 84),Z7780,Z621⟩,⟨(R u1 Z1678 1),(R Z5397 u90 90),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2429,Z6164,Z2429,Z2429⟩,⟨Z3500,Z6890,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z845 65),Z5040,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1823,Z5515,Z1823,Z1823⟩,⟨Z2647,(R Z6412 u28 28),Z2647,Z2647⟩,⟨Z3712,Z7022,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4060 u90 90),(R Z7444 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1992 7),Z5710,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2965,Z6612,Z2965,Z2965⟩⟩,⟨⟨(R u71 Z362 71),(R Z4361 u91 91),(R Z7639 u108 108),(R u71 Z362 71)⟩,⟨(R u126 Z1546 126),(R (R Z5319 u90 90) u91 91),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u107 (R u75 Z2233 75) 107),Z6000,(R u107 (R u75 Z2233 75) 107),(R u107 (R u75 Z2233 75) 107)⟩,⟨Z3323,(R Z6789 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4939 u90 90),Z7798,(R (R Z678 u30 30) u46 46)⟩,⟨Z1726,(R (R Z5427 u91 91) u117 117),Z1726,Z1726⟩,⟨Z2490,Z6288,Z2490,Z2490⟩,⟨Z3550,Z6925,Z3550,Z3550⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1845,Z5549,Z1845,Z1845⟩,⟨(R u56 Z2677 56),Z6452,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3754,Z7071,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4123 u20 20) u84 84),Z7472,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u56 Z1198 56),(R Z5208 u91 91),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u56 Z2042 56),(R Z5764 u117 117),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6646,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z458,Z4439,Z7707,Z458⟩,⟨(R (R (R Z1604 u79 79) u91 91) u127 127),(R Z5341 u90 90),(R (R (R Z1604 u79 79) u91 91) u127 127),(R (R (R Z1604 u79 79) u91 91) u127 127)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6030,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3373,(R (R Z6847 u28 28) u55 55),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4962 u91 91) u117 117),(R Z7828 u108 108),(R u7 Z714 7)⟩,⟨Z1753,(R Z5454 u91 91),Z1753,Z1753⟩,⟨(R u121 Z2535 121),Z6330,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3596,(R Z6949 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z1030,(R (R (R Z5092 u20 20) u84 84) u91 91),Z1030,Z1030⟩,⟨Z1871,Z5596,Z1871,Z1871⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),(R Z6496 u28 28),(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩,⟨Z3789,Z7140,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,(R (R Z7358 u28 28) u108 108),(R u65 Z22 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5121 u20 20) u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5633,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),(R Z6538 u28 28),(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩⟩,⟨⟨Z297,(R Z4196 u91 91),(R Z7526 u28 28),Z297⟩,⟨(R Z1312 u28 28),Z5247,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u57 Z2093 57),Z5845,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3197 126),(R (R Z6700 u55 55) u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z586 76),Z4644,(R (R Z7759 u28 28) u108 108),(R u76 Z586 76)⟩,⟨Z1653,(R Z5371 u90 90),Z1653,Z1653⟩,⟨(R u126 Z2390 126),(R Z6098 u55 55),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3452,Z6875,Z3452,Z3452⟩⟩,⟨⟨(R u76 Z801 76),Z5000,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u107 Z1796 107),(R (R Z5490 u91 91) u117 117),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2610,Z6382,Z2610,Z2610⟩,⟨Z3661,(R Z6992 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,Z7408,(R u1 Z45 1)⟩,⟨Z1123,(R (R Z5150 u20 20) u84 84),Z1123,Z1123⟩,⟨Z1968,Z5680,Z1968,Z1968⟩,⟨(R u121 Z2953 121),Z6581,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z334,(R Z4313 u91 91),(R (R Z7593 u28 28) u108 108),Z334⟩,⟨Z1487,(R Z5288 u117 117),Z1487,Z1487⟩,⟨(R Z2162 u46 46),Z5974,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),Z6732,(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z646 u73 73) u79 79),(R (R Z4914 u20 20) u84 84),Z7785,(R (R Z646 u73 73) u79 79)⟩,⟨(R u65 Z1695 65),(R (R Z5404 u90 90) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2454,Z6244,Z2454,Z2454⟩,⟨Z3506,Z6894,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1827,Z5521,Z1827,Z1827⟩,⟨Z2661,Z6422,Z2661,Z2661⟩,⟨Z3726,Z7029,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4067,(R Z7448 u28 28),(R Z164 u20 20)⟩,⟨(R u71 Z1165 71),(R (R Z5181 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2012 71),Z5727,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6620,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z366 71),Z4371,(R (R Z7648 u28 28) u108 108),(R u71 Z366 71)⟩,⟨(R u63 Z1557 63),(R (R (R Z5323 u90 90) u91 91) u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2253,Z6008,Z2253,Z2253⟩,⟨Z3331,(R Z6808 u28 28),Z3331,Z3331⟩⟩,⟨⟨Z683,(R Z4945 u90 90),Z7806,Z683⟩,⟨Z1735,(R Z5433 u91 91),Z1735,Z1735⟩,⟨(R Z2502 u108 108),Z6304,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3568,(R Z6931 u55 55),Z3568,Z3568⟩⟩,⟨⟨Z917,(R (R (R Z5077 u20 20) u84 84) u90 90),Z917,Z917⟩,⟨Z1851,Z5564,Z1851,Z1851⟩,⟨(R Z2690 u20 20),Z6464,(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3760,Z7077,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z267,(R (R (R Z4131 u20 20) u84 84) u91 91),Z7480,Z267⟩,⟨Z1222,(R Z5214 u91 91),Z1222,Z1222⟩,⟨Z2057,(R Z5770 u117 117),Z2057,Z2057⟩,⟨(R Z3092 u64 64),Z6654,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4455 u117 117),(R Z7733 u28 28),(R Z462 u12 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5346 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2330,Z6046,Z2330,Z2330⟩,⟨Z3382,(R Z6852 u108 108),Z3382,Z3382⟩⟩,⟨⟨Z758,Z4968,(R Z7844 u108 108),Z758⟩,⟨Z1757,(R Z5459 u91 91),Z1757,Z1757⟩,⟨(R u121 Z2548 121),Z6338,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3615,(R Z6955 u108 108),Z3615,Z3615⟩⟩,⟨⟨Z1044,(R (R (R Z5097 u20 20) u84 84) u91 91),Z1044,Z1044⟩,⟨Z1888,Z5602,Z1888,Z1888⟩,⟨(R (R Z2745 u55 55) u61 61),Z6506,(R (R Z2745 u55 55) u61 61),(R (R Z2745 u55 55) u61 61)⟩,⟨Z3803,Z7293,Z3803,Z3803⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,Z7302,(R u1 Z5 1)⟩,⟨Z1060,(R (R Z5105 u20 20) u84 84),Z1060,Z1060⟩,⟨Z1908,Z5610,Z1908,Z1908⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6514,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z286,(R (R Z4140 u20 20) u84 84),Z7503,Z286⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5220 u91 91),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2071,(R Z5784 u117 117),Z2071,Z2071⟩,⟨Z3106,Z6666,Z3106,Z3106⟩⟩,⟨⟨(R u76 Z481 76),Z4548,(R (R Z7740 u28 28) u55 55),(R u76 Z481 76)⟩,⟨Z1637,(R Z5353 u90 90),Z1637,Z1637⟩,⟨Z2342,(R Z6062 u28 28),Z2342,Z2342⟩,⟨Z3390,(R Z6859 u108 108),Z3390,Z3390⟩⟩,⟨⟨(R Z780 u12 12),Z4977,(R (R Z7850 u55 55) u108 108),(R Z780 u12 12)⟩,⟨Z1762,(R Z5467 u91 91),Z1762,Z1762⟩,⟨(R Z2585 u54 54),Z6350,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3620,Z6973,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),Z3863,Z7367,(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨Z1106,(R (R Z5128 u20 20) u84 84),Z1106,Z1106⟩,⟨Z1952,Z5645,Z1952,Z1952⟩,⟨(R u57 Z2939 57),(R Z6550 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4239 u117 117),Z7552,(R u7 Z312 7)⟩,⟨(R Z1367 u11 11),Z5256,(R Z1367 u11 11),(R Z1367 u11 11)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5910,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3202 126),(R Z6712 u55 55),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z603,(R Z4713 u117 117),(R (R (R Z7765 u28 28) u55 55) u108 108),Z603⟩,⟨Z1658,(R (R Z5378 u90 90) u117 117),Z1658,Z1658⟩,⟨(R u63 Z2404 63),Z6118,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3469,Z6881,Z3469,Z3469⟩⟩,⟨⟨(R u1 Z814 1),Z5010,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u107 Z1808 107),(R (R Z5499 u91 91) u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2629,Z6394,Z2629,Z2629⟩,⟨Z3677,(R (R Z7000 u28 28) u55 55),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3885,Z7426,(R u65 Z66 65)⟩,⟨Z1128,(R (R Z5165 u20 20) u84 84),Z1128,Z1128⟩,⟨Z1975,Z5691,Z1975,Z1975⟩,⟨(R u121 Z2958 121),Z6593,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4329 u91 91),(R Z7604 u55 55),(R u7 Z339 7)⟩,⟨Z1498,(R Z5303 u117 117),Z1498,Z1498⟩,⟨(R Z2186 u108 108),Z5986,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3306 126),Z6771,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z653,Z4923,(R Z7790 u55 55),Z653⟩,⟨(R u65 Z1704 65),(R Z5419 u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6260,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3527,Z6899,Z3527,Z3527⟩⟩,⟨⟨Z882,(R (R Z5063 u20 20) u84 84),Z882,Z882⟩,⟨Z1832,Z5527,Z1832,Z1832⟩,⟨Z2666,Z6432,Z2666,Z2666⟩,⟨Z3735,(R Z7058 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z194,Z4084,(R Z7460 u55 55),Z194⟩,⟨(R u71 Z1174 71),(R Z5196 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2021 71),(R Z5739 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6632,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z386,Z4393,(R Z7689 u28 28),Z386⟩,⟨(R u63 Z1571 63),(R Z5330 u90 90),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R Z2266 u12 12) u43 43),Z6018,(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨Z3351,(R Z6839 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z700,(R Z4953 u91 91),(R Z7813 u108 108),Z700⟩,⟨Z1743,(R Z5441 u91 91),Z1743,Z1743⟩,⟨Z2507,(R Z6312 u28 28),Z2507,Z2507⟩,⟨Z3575,Z6938,Z3575,Z3575⟩⟩,⟨⟨(R Z942 u20 20),(R (R (R Z5083 u20 20) u84 84) u90 90),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1863,Z5587,Z1863,Z1863⟩,⟨(R Z2713 u120 120),(R Z6480 u108 108),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3778,Z7109,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3829,(R Z7322 u28 28),(R u1 Z12 1)⟩,⟨(R Z1075 u117 117),(R (R (R Z5111 u20 20) u84 84) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1922 u117 117),Z5615,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6524,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z290,(R (R Z4163 u20 20) u84 84),Z7510,Z290⟩,⟨(R u57 Z1244 57),Z5227,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2079 u120 120),Z5826,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z3120 u108 108),Z6680,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u76 (R u75 Z574 75) 76),Z4584,(R (R Z7744 u28 28) u108 108),(R u76 (R u75 Z574 75) 76)⟩,⟨Z1641,(R Z5361 u90 90),Z1641,Z1641⟩,⟨Z2347,Z6078,Z2347,Z2347⟩,⟨Z3417,(R Z6865 u108 108),Z3417,Z3417⟩⟩,⟨⟨(R Z784 u12 12),Z4984,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1771,(R Z5481 u91 91),Z1771,Z1771⟩,⟨Z2596,(R Z6362 u28 28),Z2596,Z2596⟩,⟨Z3641,Z6980,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3873,Z7375,(R u1 Z38 1)⟩,⟨Z1113,(R (R Z5136 u20 20) u84 84),Z1113,Z1113⟩,⟨Z1956,(R Z5659 u117 117),Z1956,Z1956⟩,⟨(R u57 Z2946 57),(R Z6560 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4263 u90 90),(R Z7568 u28 28),(R u71 Z318 71)⟩,⟨Z1461,Z5269,Z1461,Z1461⟩,⟨Z2140,Z5954,Z2140,Z2140⟩,⟨(R u126 Z3206 126),Z6717,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z615,(R (R (R Z4905 u20 20) u84 84) u90 90),(R Z7772 u108 108),Z615⟩,⟨(R u1 Z1668 1),(R Z5392 u90 90),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u63 Z2417 63),Z6150,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3489,Z6887,Z3489,Z3489⟩⟩,⟨⟨(R u1 Z827 1),Z5034,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1820,Z5511,Z1820,Z1820⟩,⟨Z2642,Z6406,Z2642,Z2642⟩,⟨Z3707,Z7014,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4052 u20 20) u84 84),Z7439,(R u65 Z70 65)⟩,⟨(R u7 Z1137 7),(R (R Z5170 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1984 7),(R Z5698 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2962 121),Z6602,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4344 u91 91),(R Z7633 u28 28),(R u7 Z343 7)⟩,⟨(R u126 Z1536 126),(R (R Z5315 u90 90) u91 91),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u107 (R u75 Z2228 75) 107),Z5994,(R u107 (R u75 Z2228 75) 107),(R u107 (R u75 Z2228 75) 107)⟩,⟨Z3319,Z6785,Z3319,Z3319⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4935,Z7794,(R (R Z675 u30 30) u46 46)⟩,⟨Z1718,(R Z5424 u91 91),Z1718,Z1718⟩,⟨Z2482,Z6276,Z2482,Z2482⟩,⟨Z3546,Z6920,Z3546,Z3546⟩⟩,⟨⟨Z909,(R (R Z5068 u20 20) u84 84),Z909,Z909⟩,⟨Z1836,Z5540,Z1836,Z1836⟩,⟨(R u56 Z2671 56),(R Z6446 u55 55),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3741,(R Z7064 u108 108),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4096,Z7466,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u56 Z1191 56),(R Z5202 u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2030,Z5761,Z2030,Z2030⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6640 u108 108),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z440,Z4427,Z7699,Z440⟩,⟨(R (R Z1600 u79 79) u91 91),(R Z5335 u90 90),(R (R Z1600 u79 79) u91 91),(R (R Z1600 u79 79) u91 91)⟩,⟨Z2306,(R Z6026 u55 55),Z2306,Z2306⟩,⟨Z3357,(R Z6843 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z704,(R Z4958 u91 91),Z7825,Z704⟩,⟨Z1750,(R Z5448 u91 91),Z1750,Z1750⟩,⟨(R u57 Z2518 57),Z6322,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3593,(R Z6942 u108 108),Z3593,Z3593⟩⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z5089 u20 20) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R Z1868 u108 108),Z5592,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6492 u55 55),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3784,(R Z7132 u28 28),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3835,(R Z7349 u108 108),(R u1 Z17 1)⟩,⟨Z1082,(R (R Z5117 u20 20) u84 84),Z1082,Z1082⟩,⟨Z1928,(R Z5628 u117 117),Z1928,Z1928⟩,⟨(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64),(R Z6532 u55 55),(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64),(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64)⟩⟩,⟨⟨Z294,(R (R Z4184 u20 20) u84 84),Z7517,Z294⟩,⟨(R (R (R Z1282 u73 73) u90 90) u91 91),Z5239,(R (R (R Z1282 u73 73) u90 90) u91 91),(R (R (R Z1282 u73 73) u90 90) u91 91)⟩,⟨Z2083,Z5838,Z2083,Z2083⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6690 u108 108),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u76 (R u75 Z580 75) 76),(R Z4635 u117 117),(R (R Z7753 u28 28) u55 55),(R u76 (R u75 Z580 75) 76)⟩,⟨Z1649,(R Z5367 u90 90),Z1649,Z1649⟩,⟨(R u126 Z2384 126),Z6084,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3445,Z6869,Z3445,Z3445⟩⟩,⟨⟨Z798,Z4994,Z798,Z798⟩,⟨(R Z1790 u43 43),(R Z5486 u91 91),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2605,Z6374,Z2605,Z2605⟩,⟨Z3647,Z6987,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3877,Z7403,(R u1 Z42 1)⟩,⟨Z1118,(R (R Z5142 u20 20) u84 84),Z1118,Z1118⟩,⟨Z1963,Z5666,Z1963,Z1963⟩,⟨(R u121 Z2950 121),Z6573,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4288 u90 90),(R Z7590 u28 28),(R u71 Z326 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5285,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2159 u46 46),Z5968,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u126 Z3210 126),Z6726,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z623,(R (R Z4909 u20 20) u84 84),(R Z7781 u55 55),Z623⟩,⟨(R u65 Z1689 65),(R Z5398 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u107 Z2432 107),(R Z6168 u55 55),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3501,(R Z6891 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z847 65),(R Z5043 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1824,Z5516,Z1824,Z1824⟩,⟨Z2649,Z6416,Z2649,Z2649⟩,⟨Z3713,(R Z7023 u108 108),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4061 u91 91),(R Z7445 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z5176 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1995 7),(R Z5713 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6614 u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4363 u91 91),Z7641,(R u71 Z363 71)⟩,⟨(R Z1547 u90 90),(R (R Z5320 u90 90) u91 91),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u107 (R u75 Z2234 75) 107),Z6002,(R u107 (R u75 Z2234 75) 107),(R u107 (R u75 Z2234 75) 107)⟩,⟨Z3325,Z6791,Z3325,Z3325⟩⟩,⟨⟨Z679,(R Z4940 u90 90),(R Z7799 u108 108),Z679⟩,⟨Z1729,(R Z5429 u91 91),Z1729,Z1729⟩,⟨Z2495,(R Z6292 u55 55),Z2495,Z2495⟩,⟨Z3563,Z6926,Z3563,Z3563⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5074 u20 20) u84 84) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1847,Z5559,Z1847,Z1847⟩,⟨(R u56 Z2678 56),(R Z6456 u28 28),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3756,(R Z7072 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4124 u20 20) u84 84),Z7474,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u56 Z1202 56),(R Z5209 u91 91),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u56 Z2044 56),Z5766,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6648,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z459,Z4440,Z7710,Z459⟩,⟨(R (R (R Z1605 u79 79) u91 91) u127 127),(R Z5342 u90 90),(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R (R Z1605 u79 79) u91 91) u127 127)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6032,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3375,Z6848,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z719 7),(R Z4964 u91 91),Z7834,(R u7 Z719 7)⟩,⟨Z1754,(R Z5456 u91 91),Z1754,Z1754⟩,⟨(R u121 Z2541 121),Z6332,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3611,Z6950,Z3611,Z3611⟩⟩,⟨⟨Z1032,(R (R (R Z5094 u20 20) u84 84) u91 91),Z1032,Z1032⟩,⟨Z1874,Z5598,Z1874,Z1874⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),Z6500,(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩,⟨Z3794,(R Z7141 u108 108),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3859,(R (R Z7361 u28 28) u55 55),(R u65 Z23 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5122 u20 20) u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5634 u117 117),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2933 57),(R Z6540 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z298,Z4199,(R Z7538 u55 55),Z298⟩,⟨(R (R Z1314 u28 28) u30 30),Z5248,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u57 Z2102 57),(R Z5848 u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3198 126),Z6702,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4659 u117 117),(R Z7760 u28 28),(R u76 Z589 76)⟩,⟨Z1654,(R Z5374 u90 90),Z1654,Z1654⟩,⟨(R u126 Z2391 126),(R Z6100 u55 55),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3454,Z6876,Z3454,Z3454⟩⟩,⟨⟨(R u76 Z802 76),Z5005,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1797,(R Z5492 u91 91),Z1797,Z1797⟩,⟨Z2611,Z6384,Z2611,Z2611⟩,⟨Z3663,(R Z6993 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,Z7409,(R u65 Z62 65)⟩,⟨Z1124,(R (R Z5151 u20 20) u84 84),Z1124,Z1124⟩,⟨Z1969,(R Z5683 u117 117),Z1969,Z1969⟩,⟨(R u121 Z2954 121),Z6584,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4315 u91 91),(R Z7594 u28 28),(R u7 Z335 7)⟩,⟨Z1490,Z5290,Z1490,Z1490⟩,⟨Z2171,Z5976,Z2171,Z2171⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6733,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z647 u73 73) u79 79),(R (R Z4915 u20 20) u84 84),(R Z7786 u55 55),(R (R Z647 u73 73) u79 79)⟩,⟨(R u65 Z1698 65),(R Z5406 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2459,Z6248,Z2459,Z2459⟩,⟨Z3517,Z6895,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5058 u20 20) u84 84) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1828,Z5522,Z1828,Z1828⟩,⟨Z2662,Z6424,Z2662,Z2662⟩,⟨Z3727,(R Z7032 u108 108),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4071,(R (R Z7449 u28 28) u108 108),(R (R Z165 u12 12) u20 20)⟩,⟨(R u71 Z1167 71),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2013 71),(R Z5728 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6622,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4376,(R Z7656 u108 108),(R u71 Z367 71)⟩,⟨(R u63 Z1560 63),(R (R Z5325 u90 90) u91 91),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2254,Z6010,Z2254,Z2254⟩,⟨Z3333,(R Z6817 u55 55),Z3333,Z3333⟩⟩,⟨⟨Z684,(R Z4946 u90 90),(R Z7808 u108 108),Z684⟩,⟨Z1736,(R Z5435 u91 91),Z1736,Z1736⟩,⟨(R Z2503 u108 108),Z6306,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3569,Z6932,Z3569,Z3569⟩⟩,⟨⟨Z935,(R (R (R Z5078 u20 20) u84 84) u90 90),Z935,Z935⟩,⟨Z1854,Z5570,Z1854,Z1854⟩,⟨Z2694,Z6466,Z2694,Z2694⟩,⟨Z3762,(R Z7078 u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z268,(R (R (R Z4132 u20 20) u84 84) u91 91),Z7481,Z268⟩,⟨(R Z1229 u84 84),(R Z5215 u91 91),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2058,Z5772,Z2058,Z2058⟩,⟨(R (R Z3093 u28 28) u64 64),Z6656,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z464 u12 12),Z4464,(R Z7734 u28 28),(R Z464 u12 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5347 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2332,Z6052,Z2332,Z2332⟩,⟨Z3384,Z6854,Z3384,Z3384⟩⟩,⟨⟨Z762,Z4969,(R (R Z7845 u55 55) u108 108),Z762⟩,⟨Z1758,(R (R Z5460 u91 91) u117 117),Z1758,Z1758⟩,⟨Z2560,Z6340,Z2560,Z2560⟩,⟨Z3616,Z6956,Z3616,Z3616⟩⟩,⟨⟨Z1049,(R (R (R (R Z5098 u20 20) u84 84) u91 91) u117 117),Z1049,Z1049⟩,⟨Z1893,Z5603,Z1893,Z1893⟩,⟨(R u126 Z2815 126),Z6508,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3805,Z7296,Z3805,Z3805⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3826,(R Z7303 u108 108),(R u1 Z6 1)⟩,⟨(R Z1072 u117 117),(R (R Z5107 u20 20) u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1919,Z5611,Z1919,Z1919⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6516,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z287,(R (R Z4144 u20 20) u84 84),Z7505,Z287⟩,⟨Z1235,Z5222,Z1235,Z1235⟩,⟨Z2074,(R Z5819 u117 117),Z2074,Z2074⟩,⟨Z3115,(R Z6670 u55 55),Z3115,Z3115⟩⟩,⟨⟨Z484,Z4560,(R Z7741 u28 28),Z484⟩,⟨Z1638,(R Z5355 u90 90),Z1638,Z1638⟩,⟨Z2344,Z6068,Z2344,Z2344⟩,⟨Z3412,Z6860,Z3412,Z3412⟩⟩,⟨⟨(R Z781 u12 12),Z4979,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1763,(R Z5468 u91 91),Z1763,Z1763⟩,⟨(R Z2586 u54 54),Z6352,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3632,Z6975,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z35,Z3864,Z7368,Z35⟩,⟨Z1108,(R (R Z5131 u20 20) u84 84),Z1108,Z1108⟩,⟨Z1953,(R Z5648 u117 117),Z1953,Z1953⟩,⟨(R u57 Z2940 57),(R Z6552 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4248,Z7558,(R u7 Z315 7)⟩,⟨(R u76 Z1439 76),Z5261,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5926,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3203 126),Z6713,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z605,(R Z4715 u117 117),(R (R Z7768 u28 28) u55 55),Z605⟩,⟨Z1659,(R Z5380 u90 90),Z1659,Z1659⟩,⟨(R u63 Z2409 63),Z6126,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3470,(R Z6883 u55 55),Z3470,Z3470⟩⟩,⟨⟨(R u1 Z817 1),Z5016,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1814 u67 67),(R (R Z5504 u91 91) u117 117),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2633,(R Z6398 u55 55),Z2633,Z2633⟩,⟨Z3689,Z7003,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3886,(R Z7430 u108 108),(R u65 Z67 65)⟩,⟨Z1129,(R (R Z5166 u20 20) u84 84),Z1129,Z1129⟩,⟨Z1976,Z5693,Z1976,Z1976⟩,⟨(R u121 Z2959 121),Z6594,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4332 u91 91),Z7607,(R u7 Z340 7)⟩,⟨Z1499,(R Z5308 u117 117),Z1499,Z1499⟩,⟨Z2187,Z5988,Z2187,Z2187⟩,⟨(R (R Z3315 u120 120) u127 127),Z6774,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z654,Z4925,(R Z7791 u108 108),Z654⟩,⟨Z1706,(R Z5420 u91 91),Z1706,Z1706⟩,⟨(R (R Z2477 u46 46) u64 64),Z6264,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3531,(R Z6900 u55 55),Z3531,Z3531⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z5065 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1833,Z5530,Z1833,Z1833⟩,⟨(R u56 Z2667 56),(R Z6434 u108 108),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3737,Z7059,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4091,Z7463,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5198 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2022 71),Z5741,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3020 57),Z6634,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4400,(R Z7692 u28 28),(R u1 Z392 1)⟩,⟨(R u63 Z1572 63),(R Z5332 u90 90),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R (R Z2267 u12 12) u43 43),Z6020,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3352,(R Z6840 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z701,(R Z4954 u91 91),Z7815,Z701⟩,⟨Z1744,(R Z5444 u91 91),Z1744,Z1744⟩,⟨(R u57 Z2509 57),Z6316,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3579,Z6939,Z3579,Z3579⟩⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R Z1865 u108 108),Z5588,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6484,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3780,(R Z7114 u108 108),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3830,Z7334,(R u1 Z14 1)⟩,⟨Z1076,(R (R Z5113 u20 20) u84 84),Z1076,Z1076⟩,⟨(R Z1923 u117 117),Z5625,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6526,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z291,(R (R Z4172 u20 20) u84 84),(R Z7512 u28 28),Z291⟩,⟨(R u57 Z1245 57),Z5229,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2080 u120 120),(R Z5828 u117 117),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z3121 u108 108),Z6682,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u76 (R u75 Z575 75) 76),Z4623,(R (R Z7747 u28 28) u55 55),(R u76 (R u75 Z575 75) 76)⟩,⟨Z1642,(R Z5363 u90 90),Z1642,Z1642⟩,⟨(R u126 Z2377 126),Z6080,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3420,Z6866,Z3420,Z3420⟩⟩,⟨⟨(R u76 Z795 76),(R Z4987 u117 117),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1787 u43 43),(R Z5482 u91 91),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2598,Z6366,Z2598,Z2598⟩,⟨Z3642,(R Z6982 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3874,Z7383,(R u1 Z39 1)⟩,⟨Z1114,(R (R Z5138 u20 20) u84 84),Z1114,Z1114⟩,⟨Z1957,Z5661,Z1957,Z1957⟩,⟨(R u57 Z2947 57),(R Z6562 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4276 u90 90),(R Z7578 u28 28),(R u71 Z321 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5270,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2145,Z5956,Z2145,Z2145⟩,⟨(R u126 Z3207 126),Z6719,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z618,(R (R (R Z4906 u20 20) u84 84) u91 91),Z7777,Z618⟩,⟨(R u1 Z1672 1),(R (R Z5393 u90 90) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2423 u43 43),Z6152,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3491,Z6888,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z840 65),Z5036,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1821,Z5513,Z1821,Z1821⟩,⟨Z2645,Z6408,Z2645,Z2645⟩,⟨Z3708,Z7016,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4055,(R Z7440 u108 108),(R u65 Z71 65)⟩,⟨(R u7 Z1141 7),(R (R Z5172 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1986 7),Z5700,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2963 121),Z6604,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4355 u91 91) u117 117),Z7634,(R u7 Z344 7)⟩,⟨(R u126 Z1541 126),(R (R Z5316 u90 90) u91 91),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u107 (R u75 Z2230 75) 107),Z5996,(R u107 (R u75 Z2230 75) 107),(R u107 (R u75 Z2230 75) 107)⟩,⟨Z3321,Z6786,Z3321,Z3321⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4937 u90 90) u91 91),(R Z7795 u55 55),(R (R Z676 u30 30) u46 46)⟩,⟨Z1723,(R Z5425 u91 91),Z1723,Z1723⟩,⟨Z2488,(R Z6280 u108 108),Z2488,Z2488⟩,⟨Z3547,(R Z6922 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5069 u20 20) u84 84) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1837,Z5543,Z1837,Z1837⟩,⟨(R u56 Z2672 56),(R Z6448 u55 55),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3750,(R Z7067 u55 55),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4107 u117 117),Z7469,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1196,(R (R Z5204 u90 90) u117 117),Z1196,Z1196⟩,⟨(R u56 Z2036 56),Z5762,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u57 Z3033 57),Z6642,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z446,Z4432,(R Z7701 u108 108),Z446⟩,⟨(R (R (R Z1602 u79 79) u91 91) u127 127),(R Z5338 u90 90),(R (R (R Z1602 u79 79) u91 91) u127 127),(R (R (R Z1602 u79 79) u91 91) u127 127)⟩,⟨Z2310,(R Z6028 u55 55),Z2310,Z2310⟩,⟨Z3359,(R (R Z6844 u28 28) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z707 7),(R Z4960 u91 91),(R Z7826 u55 55),(R u7 Z707 7)⟩,⟨Z1751,(R (R Z5450 u91 91) u117 117),Z1751,Z1751⟩,⟨(R u57 Z2524 57),Z6324,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3594,Z6944,Z3594,Z3594⟩⟩,⟨⟨(R (R Z969 u67 67) u91 91),(R (R (R Z5090 u20 20) u84 84) u91 91),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R Z1869 u108 108),Z5593,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6493 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3786,(R (R Z7133 u28 28) u108 108),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3837,(R Z7353 u28 28),(R u1 Z18 1)⟩,⟨Z1088,(R (R Z5119 u20 20) u84 84),Z1088,Z1088⟩,⟨Z1931,Z5630,Z1931,Z1931⟩,⟨(R (R u56 (R (R Z2902 u54 54) u55 55) 56) u64 64),(R Z6534 u28 28),(R (R u56 (R (R Z2902 u54 54) u55 55) 56) u64 64),(R (R u56 (R (R Z2902 u54 54) u55 55) 56) u64 64)⟩⟩,⟨⟨Z295,(R Z4192 u90 90),(R Z7518 u108 108),Z295⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5243 u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u57 Z2089 57),(R Z5839 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z6694 u108 108),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u76 Z583 76),Z4641,(R Z7754 u28 28),(R u76 Z583 76)⟩,⟨Z1650,(R Z5368 u90 90),Z1650,Z1650⟩,⟨(R u126 Z2386 126),Z6092,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3446,Z6872,Z3446,Z3446⟩⟩,⟨⟨Z799,Z4995,Z799,Z799⟩,⟨(R Z1791 u43 43),(R Z5488 u91 91),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2607,Z6378,Z2607,Z2607⟩,⟨Z3649,(R Z6988 u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3878,Z7405,(R u1 Z43 1)⟩,⟨Z1119,(R (R Z5146 u20 20) u84 84),Z1119,Z1119⟩,⟨Z1965,(R Z5668 u117 117),Z1965,Z1965⟩,⟨(R u121 Z2951 121),Z6576,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4307 u90 90),(R Z7591 u28 28),(R u71 Z332 71)⟩,⟨Z1484,Z5286,Z1484,Z1484⟩,⟨Z2160,Z5970,Z2160,Z2160⟩,⟨(R u63 Z3230 63),(R Z6727 u108 108),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z625,(R (R Z4911 u20 20) u84 84),Z7782,Z625⟩,⟨(R u65 Z1692 65),(R (R Z5399 u90 90) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u107 Z2438 107),Z6236,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3503,Z6892,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z849 65),Z5045,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1825,(R Z5517 u117 117),Z1825,Z1825⟩,⟨Z2658,Z6418,Z2658,Z2658⟩,⟨Z3715,Z7024,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4063 u91 91),(R Z7446 u28 28),(R (R Z162 u12 12) u20 20)⟩,⟨(R u71 Z1161 71),(R (R Z5178 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2007 71),Z5715,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6616 u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4364 u91 91),(R Z7643 u28 28),(R u71 Z364 71)⟩,⟨Z1553,(R (R Z5321 u90 90) u91 91),Z1553,Z1553⟩,⟨(R u107 (R u75 Z2235 75) 107),Z6004,(R u107 (R u75 Z2235 75) 107),(R u107 (R u75 Z2235 75) 107)⟩,⟨Z3326,Z6794,Z3326,Z3326⟩⟩,⟨⟨Z680,(R Z4942 u90 90),Z7801,Z680⟩,⟨Z1730,(R Z5431 u91 91),Z1730,Z1730⟩,⟨Z2500,Z6294,Z2500,Z2500⟩,⟨Z3564,Z6927,Z3564,Z3564⟩⟩,⟨⟨(R Z915 u90 90),(R (R (R Z5075 u20 20) u84 84) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1848,Z5561,Z1848,Z1848⟩,⟨Z2680,Z6460,Z2680,Z2680⟩,⟨Z3757,Z7073,Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z247,(R (R (R Z4127 u20 20) u84 84) u90 90),(R Z7475 u108 108),Z247⟩,⟨(R Z1203 u20 20),(R Z5210 u91 91),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u56 Z2047 56),Z5768,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3071,(R Z6650 u55 55),Z3071,Z3071⟩⟩,⟨⟨Z460,Z4443,(R Z7722 u55 55),Z460⟩,⟨Z1606,(R Z5344 u90 90),Z1606,Z1606⟩,⟨(R (R Z2320 u46 46) u61 61),Z6040,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3376,Z6849,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z720 7),Z4966,Z7835,(R u7 Z720 7)⟩,⟨Z1755,(R Z5457 u91 91),Z1755,Z1755⟩,⟨(R u121 Z2542 121),(R Z6334 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3613,Z6952,Z3613,Z3613⟩⟩,⟨⟨Z1034,(R (R (R Z5095 u20 20) u84 84) u91 91),Z1034,Z1034⟩,⟨Z1879,Z5600,Z1879,Z1879⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),Z6502,(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩,⟨Z3795,Z7158,Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3860,Z7364,(R u65 Z29 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z5123 u20 20) u84 84) u117 117),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5636,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2935 57),(R Z6542 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4203,Z7541,(R u7 Z304 7)⟩,⟨(R Z1363 u28 28),Z5250,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5855,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3199 126),(R Z6708 u55 55),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z4665,(R Z7761 u28 28),(R (R u76 Z598 76) u108 108)⟩,⟨Z1655,(R Z5375 u90 90),Z1655,Z1655⟩,⟨(R u126 Z2393 126),Z6108,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3455,(R Z6877 u55 55),Z3455,Z3455⟩⟩,⟨⟨(R u76 Z803 76),Z5006,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u107 Z1799 107),(R Z5494 u91 91),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2612,(R Z6386 u108 108),Z2612,Z2612⟩,⟨Z3671,(R Z6995 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R Z7413 u28 28),(R u65 Z63 65)⟩,⟨Z1125,(R (R Z5152 u20 20) u84 84),Z1125,Z1125⟩,⟨Z1971,Z5685,Z1971,Z1971⟩,⟨(R u121 Z2955 121),(R Z6585 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4319 u91 91),(R Z7595 u28 28),(R u7 Z336 7)⟩,⟨Z1495,Z5293,Z1495,Z1495⟩,⟨Z2180,Z5978,Z2180,Z2180⟩,⟨(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R Z6744 u108 108),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z649 u79 79),(R (R Z4916 u20 20) u84 84),(R Z7787 u108 108),(R Z649 u79 79)⟩,⟨(R u65 Z1700 65),(R (R Z5408 u90 90) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2461,Z6252,Z2461,Z2461⟩,⟨Z3519,Z6896,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5059 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1829,Z5524,Z1829,Z1829⟩,⟨Z2663,Z6426,Z2663,Z2663⟩,⟨Z3729,(R (R Z7033 u55 55) u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4072,Z7456,(R (R Z166 u12 12) u20 20)⟩,⟨(R u71 Z1169 71),(R (R Z5185 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2016 71),Z5730,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6624,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4379,Z7657,(R u71 Z368 71)⟩,⟨(R u63 Z1562 63),(R Z5327 u90 90),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2256,Z6012,Z2256,Z2256⟩,⟨Z3335,Z6818,Z3335,Z3335⟩⟩,⟨⟨Z689,(R Z4947 u90 90),Z7809,Z689⟩,⟨Z1738,(R Z5436 u91 91),Z1738,Z1738⟩,⟨Z2504,Z6308,Z2504,Z2504⟩,⟨Z3570,Z6935,Z3570,Z3570⟩⟩,⟨⟨(R Z938 u20 20),(R (R (R Z5080 u20 20) u84 84) u90 90),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1856,Z5575,Z1856,Z1856⟩,⟨Z2695,Z6468,Z2695,Z2695⟩,⟨Z3763,Z7079,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z269,(R (R Z4135 u20 20) u84 84),(R (R Z7485 u55 55) u108 108),Z269⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5216 u91 91),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2061,(R Z5775 u117 117),Z2061,Z2061⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6658 u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z466 u12 12),Z4523,(R Z7735 u28 28),(R Z466 u12 12)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5348 u90 90) u117 117),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2334,Z6056,Z2334,Z2334⟩,⟨Z3385,Z6856,Z3385,Z3385⟩⟩,⟨⟨Z772,Z4971,Z7846,Z772⟩,⟨Z1759,(R Z5462 u91 91),Z1759,Z1759⟩,⟨Z2576,Z6342,Z2576,Z2576⟩,⟨Z3617,Z6957,Z3617,Z3617⟩⟩,⟨⟨Z1050,(R (R (R Z5100 u20 20) u84 84) u91 91),Z1050,Z1050⟩,⟨Z1898,(R Z5604 u117 117),Z1898,Z1898⟩,⟨(R u126 Z2816 126),Z6510,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3806,(R Z7297 u28 28),Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3827,(R Z7306 u55 55),(R u1 Z7 1)⟩,⟨(R Z1073 u117 117),(R (R Z5108 u20 20) u84 84),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z1920 u117 117),Z5612,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6518 u108 108),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z288,(R (R Z4147 u20 20) u84 84),Z7507,Z288⟩,⟨(R u57 Z1239 57),Z5223,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2077 u120 120),Z5821,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R Z3118 u108 108),(R Z6672 u55 55),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R (R Z491 u73 73) u90 90),(R Z4575 u117 117),(R Z7742 u28 28),(R (R Z491 u73 73) u90 90)⟩,⟨Z1639,(R Z5356 u90 90),Z1639,Z1639⟩,⟨Z2345,Z6074,Z2345,Z2345⟩,⟨Z3413,Z6861,Z3413,Z3413⟩⟩,⟨⟨Z782,Z4981,Z782,Z782⟩,⟨Z1764,(R (R Z5469 u91 91) u117 117),Z1764,Z1764⟩,⟨Z2589,Z6354,Z2589,Z2589⟩,⟨Z3633,Z6976,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,(R Z7369 u55 55),(R u1 Z36 1)⟩,⟨Z1110,(R (R Z5132 u20 20) u84 84),Z1110,Z1110⟩,⟨Z1954,Z5653,Z1954,Z1954⟩,⟨(R u57 Z2941 57),(R (R Z6554 u28 28) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4256 u90 90) u91 91),Z7559,(R u7 Z316 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5264 u117 117),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u121 Z2126 121),Z5934,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3204 126),Z6715,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z606,(R Z4716 u117 117),Z7769,Z606⟩,⟨(R u1 Z1663 1),(R Z5390 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u63 Z2411 63),(R Z6130 u28 28),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3471,Z6885,Z3471,Z3471⟩⟩,⟨⟨(R u1 Z823 1),(R Z5017 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1818,Z5509,Z1818,Z1818⟩,⟨(R Z2634 u55 55),(R Z6400 u55 55),(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨Z3691,(R Z7005 u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3922,Z7432,(R u65 Z68 65)⟩,⟨(R u7 Z1132 7),(R (R Z5167 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1977,(R Z5694 u117 117),Z1977,Z1977⟩,⟨(R u121 Z2960 121),Z6596,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4340 u91 91),(R Z7622 u55 55),(R u7 Z341 7)⟩,⟨(R u126 Z1530 126),(R (R Z5313 u90 90) u91 91),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2188 u108 108),(R Z5990 u28 28),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3317,Z6777,Z3317,Z3317⟩⟩,⟨⟨Z657,Z4932,(R Z7792 u108 108),Z657⟩,⟨Z1712,(R Z5421 u91 91),Z1712,Z1712⟩,⟨(R (R Z2478 u46 46) u64 64),Z6268,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3534,Z6918,Z3534,Z3534⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z5066 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1834,Z5534,Z1834,Z1834⟩,⟨Z2668,Z6440,Z2668,Z2668⟩,⟨Z3738,Z7061,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4092,(R Z7464 u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1177,(R Z5200 u90 90),Z1177,Z1177⟩,⟨(R u71 Z2023 71),Z5745,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3022 57),Z6636,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4407 u117 117),(R (R Z7693 u28 28) u108 108),(R u1 Z404 1)⟩,⟨Z1574,(R Z5333 u90 90),Z1574,Z1574⟩,⟨(R Z2268 u12 12),Z6022,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3353,(R Z6841 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z702,(R Z4955 u91 91),(R Z7823 u108 108),Z702⟩,⟨Z1746,(R Z5446 u91 91),Z1746,Z1746⟩,⟨(R u57 Z2512 57),Z6318,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3589,Z6940,Z3589,Z3589⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R (R Z5086 u20 20) u84 84) u90 90),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R Z1866 u108 108),Z5590,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6486,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3782,(R Z7124 u108 108),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3831,Z7338,(R u1 Z15 1)⟩,⟨Z1077,(R (R Z5115 u20 20) u84 84),Z1077,Z1077⟩,⟨Z1924,Z5626,Z1924,Z1924⟩,⟨(R u56 Z2897 56),(R Z6529 u55 55),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z292,(R (R Z4181 u20 20) u84 84),Z7513,Z292⟩,⟨(R u57 Z1248 57),(R Z5231 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2081 u120 120),Z5830,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R Z3123 u108 108),(R Z6686 u55 55),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u76 (R u75 Z577 75) 76),Z4624,(R Z7749 u28 28),(R u76 (R u75 Z577 75) 76)⟩,⟨Z1643,(R Z5365 u90 90),Z1643,Z1643⟩,⟨(R u126 Z2380 126),Z6081,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3441,Z6867,Z3441,Z3441⟩⟩,⟨⟨(R u76 Z796 76),Z4989,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1788,(R Z5483 u91 91),Z1788,Z1788⟩,⟨Z2599,Z6368,Z2599,Z2599⟩,⟨Z3644,Z6983,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,Z7390,(R u1 Z40 1)⟩,⟨Z1115,(R (R Z5140 u20 20) u84 84),Z1115,Z1115⟩,⟨Z1960,Z5664,Z1960,Z1960⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z6568 u28 28) u55 55),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4283 u90 90),(R Z7588 u28 28),(R u71 Z322 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5273 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2151,Z5958,Z2151,Z2151⟩,⟨(R u126 Z3208 126),Z6720,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z620,(R (R Z4907 u20 20) u84 84),(R Z7778 u108 108),Z620⟩,⟨(R u1 Z1675 1),(R Z5395 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u107 Z2428 107),Z6162,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3498,Z6889,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z843 65),(R Z5038 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1822,Z5514,Z1822,Z1822⟩,⟨Z2646,(R Z6410 u28 28),Z2646,Z2646⟩,⟨Z3710,Z7020,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4059 u90 90),Z7442,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5173 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1990 7),(R Z5703 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2964 121),Z6610,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4356 u91 91) u117 117),Z7636,(R u71 Z361 71)⟩,⟨(R u126 Z1542 126),(R (R Z5317 u90 90) u91 91),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u107 Z2232 107),Z5998,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3322,Z6788,Z3322,Z3322⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4938 u90 90),(R Z7796 u55 55),(R (R Z677 u30 30) u46 46)⟩,⟨Z1724,(R Z5426 u91 91),Z1724,Z1724⟩,⟨Z2489,Z6284,Z2489,Z2489⟩,⟨Z3548,Z6923,Z3548,Z3548⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5071 u20 20) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1838,Z5544,Z1838,Z1838⟩,⟨Z2674,Z6450,Z2674,Z2674⟩,⟨Z3752,Z7068,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4116,(R Z7470 u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u56 Z1197 56),(R Z5206 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2041,Z5763,Z2041,Z2041⟩,⟨(R u121 Z3046 121),Z6644,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z450,Z4437,Z7702,Z450⟩,⟨(R (R Z1603 u79 79) u127 127),(R Z5340 u90 90),(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6029,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3372,(R Z6845 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z713 7),(R Z4961 u91 91),(R Z7827 u108 108),(R u7 Z713 7)⟩,⟨Z1752,(R Z5452 u91 91),Z1752,Z1752⟩,⟨(R u57 Z2525 57),Z6328,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3595,(R Z6945 u55 55),Z3595,Z3595⟩⟩,⟨⟨Z1023,(R (R (R Z5091 u20 20) u84 84) u91 91),Z1023,Z1023⟩,⟨(R Z1870 u108 108),(R Z5594 u117 117),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2738,(R Z6494 u28 28),Z2738,Z2738⟩,⟨Z3787,Z7139,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R Z7357 u28 28),(R u65 Z20 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5120 u20 20) u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1937,Z5632,Z1937,Z1937⟩,⟨(R (R u56 (R Z2903 u55 55) 56) u64 64),(R Z6536 u28 28),(R (R u56 (R Z2903 u55 55) 56) u64 64),(R (R u56 (R Z2903 u55 55) 56) u64 64)⟩⟩,⟨⟨Z296,(R Z4195 u91 91),Z7520,Z296⟩,⟨(R (R Z1311 u28 28) u30 30),Z5245,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u57 Z2091 57),Z5841,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3195 126),(R (R Z6698 u55 55) u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u76 Z584 76),Z4643,(R (R Z7755 u28 28) u108 108),(R u76 Z584 76)⟩,⟨Z1652,(R (R Z5369 u90 90) u117 117),Z1652,Z1652⟩,⟨(R u126 Z2388 126),Z6094,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3451,(R Z6874 u108 108),Z3451,Z3451⟩⟩,⟨⟨Z800,(R Z4998 u117 117),Z800,Z800⟩,⟨(R u107 Z1793 107),(R Z5489 u91 91),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2608,Z6380,Z2608,Z2608⟩,⟨Z3651,Z6990,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R Z7407 u108 108),(R u1 Z44 1)⟩,⟨Z1121,(R (R Z5149 u20 20) u84 84),Z1121,Z1121⟩,⟨Z1966,Z5670,Z1966,Z1966⟩,⟨(R u121 Z2952 121),Z6580,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),(R Z4308 u90 90),(R Z7592 u28 28),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨Z1485,Z5287,Z1485,Z1485⟩,⟨(R Z2161 u46 46),Z5972,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),Z6729,(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64)⟩⟩,⟨⟨Z635,(R (R Z4913 u20 20) u84 84),(R Z7783 u108 108),Z635⟩,⟨(R u65 Z1694 65),(R Z5401 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2451 u79 79) u127 127),Z6240,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3505,Z6893,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z851 65),(R Z5052 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1826,Z5519,Z1826,Z1826⟩,⟨Z2660,Z6420,Z2660,Z2660⟩,⟨Z3725,(R Z7026 u55 55),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4064 u91 91),(R Z7447 u28 28),(R Z163 u12 12)⟩,⟨(R u71 Z1163 71),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2010 71),Z5726,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6618,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z365 71),Z4369,(R Z7646 u28 28),(R u71 Z365 71)⟩,⟨Z1554,(R (R Z5322 u90 90) u91 91),Z1554,Z1554⟩,⟨(R (R u107 Z2236 107) u108 108),Z6006,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3328,Z6795,Z3328,Z3328⟩⟩,⟨⟨Z682,(R Z4944 u90 90),Z7803,Z682⟩,⟨Z1734,(R Z5432 u91 91),Z1734,Z1734⟩,⟨(R Z2501 u108 108),Z6300,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3566,(R Z6928 u108 108),Z3566,Z3566⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5076 u20 20) u84 84) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1850,(R Z5562 u117 117),Z1850,Z1850⟩,⟨(R u56 Z2683 56),Z6462,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3759,Z7075,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z263,(R (R (R Z4128 u20 20) u84 84) u90 90),(R Z7479 u108 108),Z263⟩,⟨Z1210,(R Z5212 u91 91),Z1210,Z1210⟩,⟨Z2052,Z5769,Z2052,Z2052⟩,⟨Z3079,(R Z6652 u55 55),Z3079,Z3079⟩⟩,⟨⟨(R Z461 u12 12),Z4444,(R (R Z7729 u55 55) u108 108),(R Z461 u12 12)⟩,⟨Z1614,(R Z5345 u90 90),Z1614,Z1614⟩,⟨Z2323,Z6044,Z2323,Z2323⟩,⟨Z3380,Z6851,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z725 7),Z4967,(R Z7843 u108 108),(R u7 Z725 7)⟩,⟨Z1756,(R Z5458 u91 91),Z1756,Z1756⟩,⟨(R u121 Z2547 121),(R Z6336 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3614,Z6954,Z3614,Z3614⟩⟩,⟨⟨Z1038,(R (R (R Z5096 u20 20) u84 84) u91 91),Z1038,Z1038⟩,⟨Z1885,Z5601,Z1885,Z1885⟩,⟨(R (R Z2744 u54 54) u61 61),Z6504,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3801,Z7164,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3861,Z7365,(R u65 Z30 65)⟩,⟨Z1103,(R (R Z5125 u20 20) u84 84),Z1103,Z1103⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5639 u117 117),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z2936 57),(R Z6546 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4215,Z7544,(R u7 Z305 7)⟩,⟨(R (R Z1364 u11 11) u28 28),Z5251,(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨(R u121 Z2115 121),(R Z5858 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3200 126),(R Z6709 u55 55),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z599,Z4667,(R (R Z7762 u28 28) u55 55),Z599⟩,⟨Z1656,(R Z5376 u90 90),Z1656,Z1656⟩,⟨(R u126 Z2394 126),Z6112,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3456,(R Z6878 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R Z808 u79 79),Z5007,(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R u107 Z1802 107),(R (R Z5495 u91 91) u117 117),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2613,Z6390,Z2613,Z2613⟩,⟨Z3672,(R Z6996 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,Z7418,(R u65 Z64 65)⟩,⟨Z1126,(R (R (R Z5153 u20 20) u84 84) u117 117),Z1126,Z1126⟩,⟨Z1972,Z5687,Z1972,Z1972⟩,⟨(R u121 Z2956 121),(R Z6588 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4320 u91 91),(R (R Z7596 u28 28) u55 55),(R u7 Z337 7)⟩,⟨Z1496,(R Z5294 u117 117),Z1496,Z1496⟩,⟨(R Z2183 u108 108),Z5980,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3302 126),Z6764,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z651 u73 73) u79 79),(R (R (R Z4917 u20 20) u84 84) u117 117),Z7788,(R (R Z651 u73 73) u79 79)⟩,⟨(R u65 Z1701 65),(R (R Z5413 u90 90) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2463,(R Z6254 u28 28),Z2463,Z2463⟩,⟨Z3521,(R Z6897 u108 108),Z3521,Z3521⟩⟩,⟨⟨Z859,(R (R Z5060 u20 20) u84 84),Z859,Z859⟩,⟨Z1830,Z5525,Z1830,Z1830⟩,⟨Z2664,Z6428,Z2664,Z2664⟩,⟨Z3732,(R Z7036 u55 55),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4079,(R Z7457 u108 108),(R u76 Z182 76)⟩,⟨(R u71 Z1171 71),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2018 71),(R Z5734 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6626 u55 55),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z369 71),Z4391,(R Z7677 u55 55),(R u71 Z369 71)⟩,⟨(R u63 Z1566 63),(R Z5328 u90 90),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2259,(R Z6014 u108 108),Z2259,Z2259⟩,⟨Z3339,(R Z6825 u108 108),Z3339,Z3339⟩⟩,⟨⟨Z696,(R Z4950 u90 90),Z7810,Z696⟩,⟨Z1740,(R Z5437 u91 91),Z1740,Z1740⟩,⟨(R Z2505 u108 108),(R Z6309 u28 28),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3572,(R Z6936 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R Z940 u20 20),(R (R (R Z5081 u20 20) u84 84) u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1857,(R Z5577 u117 117),Z1857,Z1857⟩,⟨Z2700,Z6472,Z2700,Z2700⟩,⟨Z3775,(R Z7091 u108 108),Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z270,(R (R Z4136 u20 20) u84 84),(R Z7491 u28 28),Z270⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5217 u91 91),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2067,Z5777,Z2067,Z2067⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6660 u108 108),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z477 76),Z4527,(R (R Z7737 u28 28) u108 108),(R u76 Z477 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5350 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2336,Z6058,Z2336,Z2336⟩,⟨Z3386,Z6857,Z3386,Z3386⟩⟩,⟨⟨Z774,Z4972,(R Z7847 u55 55),Z774⟩,⟨Z1760,(R Z5465 u91 91),Z1760,Z1760⟩,⟨(R Z2581 u54 54),Z6344,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3618,(R Z6961 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z1051,(R (R Z5102 u20 20) u84 84),Z1051,Z1051⟩,⟨Z1899,Z5606,Z1899,Z1899⟩,⟨(R u126 Z2818 126),Z6512,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3808,Z7298,Z3808,Z3808⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41522 ok41522)
