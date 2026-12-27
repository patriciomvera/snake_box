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
private def s17744 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 5903624713299868942348) (lf 286725) (lf 286725)) (lf 12685107357) (lf 1859747) (lf 1671244)) (node (node (lf 5435957261) (lf 1044942872669519940) (lf 5435957261) (lf 5435957261)) (lf 8412670172896167502018) (lf 25233924184) (lf 1130488177992351752)) (node (lf 121506840682637) (lf 1679437) (lf 3178785) (lf 1103489671583268896)) (node (lf 95669055742114) (lf 1827027) (lf 3342687) (lf 134703329247300))) (node (node (node (lf 2483134469) (lf 8560027917512914272268) (lf 2483134469) (lf 2483134469)) (lf 175926223028272) (lf 15235342503) (lf 9150485875051465343020)) (node (lf 14027202705) (lf 1630403) (lf 2105533) (lf 1130514566271811592)) (node (lf 10625756967207516225564) (lf 130305886822541) (lf 3326251) (lf 1103489671851704356)) (node (lf 130304007577765) (lf 122610245066907) (lf 3375485) (lf 1130525565012131902))) (node (node (node (lf 1188989885118226436) (lf 1044936279357980704) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 9445602263833815416992) (lf 892973) (lf 136351925076026)) (node (lf 1319049) (lf 48933166948361) (lf 3252619) (lf 1130500272888872972)) (node (lf 6644129827) (lf 6510223437) (lf 3408193) (lf 1130514568285077542)) (node (lf 855780697969082534) (lf 1826911) (lf 7084387479601361141788) (lf 1130525565549002822))) (node (node (node (lf 112711552835717) (lf 999900283486847014) (lf 112711552835717) (lf 112711552835717)) (lf 55531042054213) (lf 2007267) (lf 136353133035596)) (node (lf 12483526811) (lf 936859236700815496) (lf 3260685) (lf 137998642118676)) (node (lf 94569074278532) (lf 14698586323) (lf 3342667) (lf 134702523875376)) (node (lf 2539558) (lf 141302345490641) (lf 123156845821996) (lf 8560009900915381501960)))) (node (node (node (node (lf 548899) (lf 6493920523659648335884) (lf 548899) (lf 548899)) (lf 1564735) (lf 128108474425541) (lf 1736788)) (node (lf 3288604689) (lf 8412670172895966150788) (lf 136905574121656) (lf 1130493675550572552)) (node (lf 8117414155484147122316) (lf 44535388872717) (lf 3326241) (lf 1103496268653133856)) (node (lf 1417261) (lf 53332287332425) (lf 3285391) (lf 138002266783818))) (node (node (node (lf 9463472261) (lf 8560081960708442816524) (lf 9463472261) (lf 9463472261)) (lf 106115691389089) (lf 15168225446) (lf 123156845821996)) (node (lf 1946329107) (lf 48933166964805) (lf 1941725) (lf 1103503963624030216)) (node (lf 12953329821) (lf 8707854109071898132620) (lf 3375413) (lf 1103496268921569316)) (node (lf 6936768500368374268044) (lf 9224371956933029675162) (lf 3473789) (lf 1103496271069052996))) (node (node (node (lf 13490004101) (lf 828759099465662500) (lf 13490004101) (lf 13490004101)) (lf 5033746499) (lf 15906676941) (lf 8265096218100487585864)) (node (lf 12416458901) (lf 57729796874249) (lf 3514795) (lf 1130512367516958732)) (node (lf 15235063971) (lf 123709085573321) (lf 3195205) (lf 1103509463195516966)) (node (lf 106114751783085) (lf 15101321435) (lf 7822320292945868685340) (lf 1130525565817438282))) (node (node (node (lf 918828891648401540) (lf 1044936280431722544) (lf 918828891648401540) (lf 918828891648401540)) (lf 97926681115941660810297348) (lf 2056403) (lf 9150611997831264501844)) (node (lf 1286173) (lf 50032947060803) (lf 3244303) (lf 1130491477735243802)) (node (lf 125355869642884) (lf 1744981) (lf 3260753) (lf 1130511270421233712)) (node (lf 34638576050203) (lf 141302345375905) (lf 136351925076026) (lf 7453367386077380771848)))) (node (node (node (node (lf 1597603) (lf 7305577262904345001996) (lf 1597603) (lf 1597603)) (lf 516127) (lf 9003074085041039229124) (lf 1835104)) (node (lf 10805715085) (lf 179225227747394) (lf 3113068) (lf 1130500272620437512)) (node (lf 6375612447) (lf 114912724082829) (lf 3211559) (lf 1130525562998865952)) (node (lf 26941055082509) (lf 1549291054346960968) (lf 3375481) (lf 134705074077790))) (node (node (node (lf 10000375941) (lf 828753600833699860) (lf 10000375941) (lf 10000375941)) (lf 106115557171377) (lf 8121032777) (lf 8043645209526441345082)) (node (lf 10537312389) (lf 44535120453641) (lf 778303) (lf 1103463281961631756)) (node (lf 12953329809) (lf 14027448519) (lf 3359031) (lf 134702523793446)) (node (lf 8707709974640019669132) (lf 14832853197) (lf 3383707) (lf 1103509465208782916))) (node (node (node (lf 9887652997286160605188) (lf 828755801064947750) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 15235326147) (lf 892977) (lf 123158724870216)) (node (lf 1269787) (lf 110514274869385) (lf 3211529) (lf 1103509461450686476)) (node (lf 12013887651) (lf 1008921229322191048) (lf 3211591) (lf 1103489672254357546)) (node (lf 97318457409680) (lf 1843297) (lf 119857237147676) (lf 1103509466014089296))) (node (node (node (lf 1433745) (lf 1044946176573243466) (lf 1433745) (lf 1433745)) (lf 125908377182403) (lf 1728691) (lf 136354072559706)) (node (lf 18143888187405) (lf 181425458995266) (lf 3178773) (lf 1103509462390210586)) (node (lf 11678310562) (lf 117112149942421) (lf 3211609) (lf 1130514568956166192)) (node (lf 105015911211163) (lf 9445746397716005126304) (lf 112163608428616) (lf 7674737322161552801800)))) (node (node (node (node (lf 1409359877) (lf 8191020978444014092300) (lf 1409359877) (lf 1409359877)) (lf 12886466734) (lf 9003074085041038983332) (lf 2031736)) (node (lf 11879456905) (lf 13490512067) (lf 2056381) (lf 1130507969201946632)) (node (lf 1318945) (lf 130306155323589) (lf 3162411) (lf 1130496975964553252)) (node (lf 130304007577771) (lf 1794139) (lf 3506553) (lf 1130512370872401982))) (node (node (node (lf 13221666949) (lf 8560027928508030550048) (lf 13221666949) (lf 13221666949)) (lf 9445602264933595545776) (lf 136355080077512) (lf 8265042167208377647162)) (node (lf 116558702747780) (lf 48933703852101) (lf 17248821441) (lf 1130493675819008012)) (node (lf 1335331) (lf 14966972615) (lf 3359035) (lf 1130511269750145062)) (node (lf 12819243183) (lf 15101304989) (lf 123155772080156) (lf 1130517868967493702))) (node (node (node (lf 95118293082253) (lf 891813892429758502) (lf 95118293082253) (lf 95118293082253)) (lf 1613893) (lf 7315726385) (lf 9150539935839179931724)) (node (lf 10404224882845128286226) (lf 128107132035269) (lf 3326217) (lf 1103473178103300116)) (node (lf 6778363941) (lf 1008921229322158224) (lf 3342663) (lf 1130517867088445482)) (node (lf 2523172) (lf 53332287299617) (lf 105564659515436) (lf 1130531064717836382))) (node (node (node (lf 1187857) (lf 7674737355146901635140) (lf 1187857) (lf 1187857)) (lf 125907571875973) (lf 2007253) (lf 1103458883646619656)) (node (lf 86322065875085) (lf 113263389532354) (lf 3326229) (lf 1130500274231050272)) (node (lf 163831125205026) (lf 1098995421161226388) (lf 3162463) (lf 1130525564072607792)) (node (lf 9224227824150619963546) (lf 1876195) (lf 1638472) (lf 936823495189987336))))) (node (node (node (node (node (lf 548869) (lf 6051198665889813790732) (lf 548869) (lf 548869)) (lf 12953559213) (lf 1876069) (lf 136353133035596)) (node (node (lf 2214731785) (lf 936857580050448454) (lf 2214731785) (lf 2214731785)) (lf 7822338331541218279556) (lf 206716307046488) (lf 1103469878763061256)) (node (lf 121506572181645) (lf 44535388921925) (lf 3211553) (lf 1103490771094913056)) (node (lf 102266259734699) (lf 1728711) (lf 3440993) (lf 134703463465030))) (node (node (node (lf 4630618117) (lf 828753600296828940) (lf 4630618117) (lf 4630618117)) (lf 175926223028256) (lf 15571108038) (lf 112161729380396)) (node (lf 7674638256168252833928) (lf 1695943) (lf 2007277) (lf 1103496267042521096)) (node (lf 10625756967207516225552) (lf 8707854109071898132676) (lf 3178801) (lf 1103490771363348516)) (node (lf 130304007577741) (lf 122610245001371) (lf 3391869) (lf 1130531062570352702))) (node (node (node (lf 145140366778372) (lf 8560172043696106668064) (lf 145140366778372) (lf 145140366778372)) (lf 1597507) (lf 7315693645) (lf 125357211287616)) (node (lf 1515681) (lf 57729259970569) (lf 3318163) (lf 134702523580428)) (node (lf 11208532131) (lf 6510223433) (lf 3522881) (lf 1103496269055787046)) (node (lf 1450033) (lf 6510338139) (lf 8412553052910864777244) (lf 1103509465343000646))) (node (node (node (lf 112711552966797) (lf 1044936279760633894) (lf 112711552966797) (lf 112711552966797)) (lf 55531042086981) (lf 2007251) (lf 119860995244116)) (node (lf 14631010459) (lf 1044945627757707400) (lf 3326221) (lf 1130525562193559572)) (node (lf 125355869642914) (lf 14295916739) (lf 3178833) (lf 138001058758704)) (node (lf 16711688377) (lf 123710025113761) (lf 1409068) (lf 828753600028393480)))) (node (node (node (node (lf 1161964990027153412) (lf 828743704692031500) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 532543) (lf 125909316706469) (lf 136353669906516)) (node (lf 5436088337) (lf 8412670172896167501956) (lf 1153058410180968632) (lf 1130494775062216712)) (node (lf 8117414157133615890572) (lf 114912724082885) (lf 3195173) (lf 1130517866417356832)) (node (lf 26941055131685) (lf 66526963769429) (lf 3482023) (lf 134704134553680))) (node (node (node (lf 10000343173) (lf 936849886958714892) (lf 10000343173) (lf 10000343173)) (lf 141300197744825) (lf 1908841) (lf 9150593961442522431532)) (node (lf 5704491029) (lf 57729259987013) (lf 1941693) (lf 1130525561388253192)) (node (lf 15100813469) (lf 8707854107422429315212) (lf 3391797) (lf 134701180977188)) (node (lf 8707709976289488486564) (lf 9224362949183415074970) (lf 3506557) (lf 138001863344196))) (node (node (node (lf 109960827576452) (lf 8560081973902582349860) (lf 109960827576452) (lf 109960827576452)) (lf 13356277955) (lf 15906676909) (lf 8412670170690432434248)) (node (lf 12416360585) (lf 57730333745161) (lf 3547567) (lf 1103496267310956556)) (node (lf 11476983971) (lf 123709085556937) (lf 3227973) (lf 1103478677137915946)) (node (lf 106114751766673) (lf 15101321423) (lf 8265042150715703230492) (lf 1103509465611436106))) (node (node (node (lf 918828892453707908) (lf 8560172052492199690288) (lf 918828892453707908) (lf 918828892453707908)) (lf 97926681115943860034904068) (lf 2056371) (lf 136353669906516)) (node (lf 18143888236565) (lf 1486237360156401730) (lf 3260687) (lf 134702523695130)) (node (lf 1368103) (lf 48933972254741) (lf 3342673) (lf 1103490772168654896)) (node (lf 172627486793770) (lf 1153045214564942032) (lf 125357211287616) (lf 7674728314962298044424)))) (node (node (node (node (lf 13020446852) (lf 7453151215494289850380) (lf 13020446852) (lf 13020446852)) (lf 106115691405487) (lf 9003074085041039229092) (lf 136354475212896)) (node (lf 11879456909) (lf 179225227747394) (lf 2105595) (lf 134702523547656)) (node (lf 4228112411) (lf 112713566560397) (lf 3227943) (lf 1103509462792863776)) (node (lf 59926403915789) (lf 1549304248486494280) (lf 3408249) (lf 138003608961118))) (node (node (node (lf 11074117765) (lf 1044936278552674324) (lf 11074117765) (lf 11074117765)) (lf 106115288670369) (lf 16712016101) (lf 105565599039546)) (node (lf 14295474325) (lf 57730333745223) (lf 25636356158) (lf 1130484879725854732)) (node (lf 15100813457) (lf 14966989007) (lf 3408183) (lf 138001058676774)) (node (lf 8707709976289488437388) (lf 14832853149) (lf 3408255) (lf 1130531062973005892))) (node (node (node (lf 9887797112474236461060) (lf 828759099599880230) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 13624729795) (lf 860241) (lf 9150593976835685220424)) (node (lf 50029725442067) (lf 128107132035271) (lf 3227913) (lf 1130488178797658132)) (node (lf 15235113123) (lf 8265082710607389065360) (lf 3227975) (lf 1103490771766001706)) (node (lf 105564995960976) (lf 53332690018385) (lf 9150593952646429409308) (lf 134705073340504))) (node (node (node (lf 1695889) (lf 1044949475108126800) (lf 1695889) (lf 1695889)) (lf 117111747322053) (lf 1126034062429536434) (lf 125359358771296)) (node (lf 88521223397525) (lf 120410416455883) (lf 3195157) (lf 1103472079396962336)) (node (lf 1342104577746755618) (lf 121510330671253) (lf 3227993) (lf 1103496269726875696)) (node (lf 102816351084699) (lf 1153045214564843680) (lf 116561655005256) (lf 891787498916200456)))) (node (node (node (node (lf 2483101701) (lf 8559955859918876213260) (lf 2483101701) (lf 2483101701)) (lf 12819316910) (lf 15638225095) (lf 7084387488397454164012)) (node (lf 14026940553) (lf 13893181639) (lf 2105589) (lf 1103489669972656136)) (node (lf 35736342749213) (lf 114912724033677) (lf 3195179) (lf 1103478676735262756)) (node (lf 95119232770189) (lf 52232909840411) (lf 3539321) (lf 1130514569895690302))) (node (node (node (lf 13221798021) (lf 828753601639006240) (lf 13221798021) (lf 13221798021)) (lf 9445602264933595545760) (lf 1941613) (lf 8265096210403906191418)) (node (lf 1319061) (lf 57729796874309) (lf 141303889002688) (lf 1130494775330652172)) (node (lf 2617548835) (lf 999913480378728646) (lf 3391803) (lf 1103490771497566246)) (node (lf 11745452199) (lf 14832804045) (lf 1277980) (lf 134703462678598))) (node (node (node (lf 112710479126669) (lf 909828290939273254) (lf 112710479126669) (lf 112710479126669)) (lf 55530505150531) (lf 7047094321) (lf 9150593979034708475980)) (node (lf 10404368998033204142098) (lf 114912455598217) (lf 3178765) (lf 1103478675661520916)) (node (lf 10773348923200854310916) (lf 1008921229187940496) (lf 3162443) (lf 138000118513706)) (node (lf 2523156) (lf 1585320401457315920) (lf 112161729380396) (lf 5460866824533992112136))) (node (node (node (lf 1140957193) (lf 891820484265033796) (lf 1140957193) (lf 1140957193)) (lf 125908377247941) (lf 2039929) (lf 1130480481410842632)) (node (lf 103914386186389) (lf 119860593524939) (lf 3162395) (lf 134702523744288)) (node (lf 102815948431523) (lf 9003002017000365523092) (lf 3211615) (lf 1103509463866605616)) (node (lf 9224218816401005428890) (lf 15369789635) (lf 136352864600136) (lf 8560226073697495678984))))) (node (node (node (node (node (lf 286739) (lf 6124985642184786214924) (lf 286739) (lf 286739)) (lf 12953559197) (lf 57731139018789) (lf 123159530176596)) (node (node (lf 3288473609) (lf 1044949469739286608) (lf 3288473609) (lf 3288473609)) (lf 8412634141899923931268) (lf 140754200461544) (lf 1130491476527284232)) (node (lf 8117414157133615939732) (lf 44535388921869) (lf 3244321) (lf 1130512368859136032)) (node (lf 102266125508770) (lf 1827015) (lf 3514795) (lf 138001998348358))) (node (node (node (lf 4630683653) (lf 8560054939110678544396) (lf 4630683653) (lf 4630683653)) (lf 106115691421857) (lf 15571108006) (lf 116559775957036)) (node (lf 1812111379) (lf 1646665) (lf 2007261) (lf 1130517864806744072)) (node (lf 10625756967207516209168) (lf 8117504253868195217548) (lf 3244337) (lf 1130512369127571492)) (node (lf 103915460010125) (lf 120410684874907) (lf 3416479) (lf 1103490773510832196))) (node (node (node (lf 145140366835721) (lf 828753601907441700) (lf 145140366835721) (lf 145140366835721)) (lf 4765294659) (lf 7315693613) (lf 8265060189303468556360)) (node (lf 1515657) (lf 57730333810761) (lf 3350935) (lf 1130507969470382092)) (node (lf 11476967587) (lf 12396644407632368042000) (lf 3547567) (lf 134701315194918)) (node (lf 4362477613) (lf 6376087583) (lf 102265050841116) (lf 1103496271471706186))) (node (node (node (lf 774704907479523460) (lf 8560081977201117233194) (lf 774704907479523460) (lf 774704907479523460)) (lf 97926090784102505085681668) (lf 2007219) (lf 123159530176596)) (node (lf 119859250954395) (lf 1044949476249747592) (lf 3162383) (lf 1103509461987557396)) (node (lf 125355399856260) (lf 1794259) (lf 3211601) (lf 1130507971886301232)) (node (lf 16644571321) (lf 141302345490593) (lf 136350985551916) (lf 1044936277747367944)))) (node (node (node (node (lf 1335429) (lf 7010429357724455305228) (lf 1335429) (lf 1335429)) (lf 516155) (lf 128108474179749) (lf 1785946)) (node (lf 5436219409) (lf 1630279) (lf 2056411) (lf 1130496974085505032)) (node (lf 2214846491) (lf 121510062301387) (lf 3227941) (lf 134700912541728)) (node (lf 26941055131661) (lf 66526426865737) (lf 3359091) (lf 138002669437008))) (node (node (node (lf 11074084997) (lf 1044936278015803404) (lf 11074084997) (lf 11074084997)) (lf 106115691323553) (lf 8121032805) (lf 125355869110316)) (node (lf 5704425477) (lf 40136939708425) (lf 1810621) (lf 1103509461182251016)) (node (lf 106113677893777) (lf 8707854109071898083468) (lf 3424565) (lf 1103509463061299236)) (node (lf 8707655931444491223180) (lf 15101305051) (lf 3539325) (lf 1103503967650562116))) (node (node (node (lf 1155085) (lf 1044936279626416164) (lf 1155085) (lf 1155085)) (lf 13624713411) (lf 15906480301) (lf 116561655005256)) (node (lf 12416458889) (lf 114912455614661) (lf 3383707) (lf 1130517865075179532)) (node (lf 12013854883) (lf 114912724066449) (lf 3342661) (lf 1130500274902138922)) (node (lf 864788446912544912) (lf 14967070927) (lf 9150485866255372320796) (lf 1103503968455868496))) (node (node (node (lf 253969) (lf 1044942878038360132) (lf 253969) (lf 253969)) (lf 125907571876035) (lf 1859795) (lf 123159932829786)) (node (lf 18143888236557) (lf 181424519471170) (lf 3293455) (lf 138001058578458)) (node (lf 19730325538) (lf 1531272257522516036) (lf 3490133) (lf 1130512369932877872)) (node (lf 172627486793754) (lf 1013431976714698912) (lf 1572928) (lf 882780299661443080)))) (node (node (node (node (lf 1089541) (lf 7674512144379207122956) (lf 1089541) (lf 1089541)) (lf 12886466746) (lf 9003056068993060733092) (lf 1867876)) (node (lf 14026940557) (lf 21878079559) (lf 2056429) (lf 138001058430984)) (node (lf 6375596059) (lf 130305886871693) (lf 3260711) (lf 1103473179177041956)) (node (lf 97318390292645) (lf 1549304248956297288) (lf 3424633) (lf 134705745166440))) (node (node (node (lf 13221601413) (lf 828753601236353050) (lf 13221601413) (lf 13221601413)) (lf 141300197695665) (lf 15638241481) (lf 9150449853951027707962)) (node (lf 14295408773) (lf 48933166964745) (lf 17249018081) (lf 1130488178260787212)) (node (lf 15101075617) (lf 13893198023) (lf 3424567) (lf 1130507971215212582)) (node (lf 11879702699) (lf 15101305045) (lf 3441023) (lf 1130514570432561222))) (node (node (node (lf 9887797121270329483268) (lf 855785095410728998) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 15235375299) (lf 860209) (lf 125357748158536)) (node (lf 50031738724379) (lf 114912455614601) (lf 3260681) (lf 1130491477332590612)) (node (lf 8338730055520019054755) (lf 941365585509941392) (lf 3260743) (lf 1130512369530224682)) (node (lf 105564995944592) (lf 53332690018337) (lf 125354795368476) (lf 134705744511064))) (node (node (node (lf 1695919) (lf 127555697705048) (lf 1695919) (lf 1695919)) (lf 125907840344261) (lf 2040053) (lf 9150612004428334268512)) (node (lf 88521223397517) (lf 120410282221763) (lf 3227925) (lf 1130496975696117792)) (node (lf 163830185680930) (lf 1098999269653364932) (lf 3277145) (lf 1130517867491098672)) (node (lf 9224227824150620029098) (lf 1153045214430625952) (lf 123158724870216) (lf 8560181037701221892104)))) (node (node (node (node (lf 4630585349) (lf 7231844329804901122060) (lf 4630585349) (lf 4630585349)) (lf 1581121) (lf 15638225063) (lf 102266124582956)) (node (lf 11879587985) (lf 13893181639) (lf 2105581) (lf 1130511267736879112)) (node (lf 10625612834976808796176) (lf 121510062301325) (lf 3244331) (lf 134702523777060)) (node (lf 103915728511141) (lf 50033349713947) (lf 3187075) (lf 1130517868430622782))) (node (node (node (lf 145136608681988) (lf 7231916398394055458848) (lf 145136608681988) (lf 145136608681988)) (lf 9445602264933595480224) (lf 893029) (lf 8412670162993851039802)) (node (lf 1220745) (lf 44535120437257) (lf 3187075) (lf 1130496974353940492)) (node (lf 2885984291) (lf 1712209) (lf 3522875) (lf 1130512369261789222)) (node (lf 12819226795) (lf 14832803997) (lf 136349911810076) (lf 138001997561926))) (node (node (node (lf 95118293049477) (lf 936849888703545382) (lf 95118293049477) (lf 95118293049477)) (lf 46734412161093) (lf 24831082578) (lf 125358016593996)) (node (lf 10404369013426501148690) (lf 128106595131529) (lf 3195149) (lf 134702523645972)) (node (lf 125905692565667) (lf 1728595) (lf 3195211) (lf 1130525563669954602)) (node (lf 20804255782) (lf 1585320401457315872) (lf 116559775957036) (lf 7674476113383164837896))) (node (node (node (lf 2214731789) (lf 936856480538820676) (lf 2214731789) (lf 2214731789)) (lf 125907840311429) (lf 206716307046488) (lf 1103463281693196296)) (node (lf 88521223348365) (lf 119860459299010) (lf 3195163) (lf 138001058627616)) (node (lf 102816082649251) (lf 1098999269653250196) (lf 3277151) (lf 134702926594110)) (node (lf 12953559227) (lf 15369789603) (lf 116561923440716) (lf 1044909887320686600))))) (node (node (node (node (node (lf 548883) (lf 6272559594774731063308) (lf 548883) (lf 548883)) (lf 12684992669) (lf 13134568226422340206660) (lf 125358553464916)) (node (lf 5435957257) (lf 8412670170696942895236) (lf 140754200461496) (lf 1103472077786349576)) (node (lf 8117414157133615939724) (lf 42336231399437) (lf 3277089) (lf 1130514567882424352)) (node (lf 102266259726498) (lf 14899888326) (lf 3457381) (lf 134703731900490))) (node (node (node (lf 4630814725) (lf 7674638245168773726220) (lf 4630814725) (lf 4630814725)) (lf 106115691389105) (lf 127558517047462) (lf 9150539918246993887276)) (node (lf 1220629) (lf 44535120453701) (lf 2007229) (lf 134699301928968)) (node (lf 10805813393) (lf 8707800064226900869260) (lf 3309873) (lf 1130514568150859812)) (node (lf 130303739076749) (lf 9224371956933029675210) (lf 3441021) (lf 1130512371275055172))) (node (node (node (lf 9731907717) (lf 8560054952304818077732) (lf 9731907717) (lf 9731907717)) (lf 5033730115) (lf 7315497005) (lf 9150503904843137646664)) (node (lf 10805747849) (lf 48933703852041) (lf 3449251) (lf 1103490769752735756)) (node (lf 12013838499) (lf 114912858317001) (lf 3178821) (lf 1130525563401519142)) (node (lf 1369129474381414416) (lf 1576312652513886238) (lf 105563585773596) (lf 138002265997386))) (node (node (node (lf 918820095555379332) (lf 1044936280029069354) (lf 918820095555379332) (lf 918820095555379332)) (lf 97926681079912863791333380) (lf 2056419) (lf 125358553464916)) (node (lf 14631256219) (lf 1663051) (lf 3211535) (lf 1130531059751780372)) (node (lf 1026915284114751620) (lf 1728707) (lf 3244369) (lf 1103489672657010736)) (node (lf 1531963) (lf 123709890896033) (lf 1523770) (lf 7305793433487435923464)))) (node (node (node (node (lf 1597573) (lf 7231790286609372577804) (lf 1597573) (lf 1597573)) (lf 4228341791) (lf 130307497435301) (lf 125359358771296)) (node (lf 9731940489) (lf 179225227747394) (lf 2056379) (lf 1103478674856214536)) (node (lf 4228128799) (lf 130306155323595) (lf 3162407) (lf 1103503965234642976)) (node (lf 24741897609229) (lf 66526963769417) (lf 3252619) (lf 16443179096))) (node (node (node (lf 13221568645) (lf 8560172032700990390284) (lf 13221568645) (lf 13221568645)) (lf 141300197744801) (lf 7047258185) (lf 136350985551916)) (node (lf 10182981046450943836164) (lf 48933703852103) (lf 9445858999802391134396) (lf 1130531058946473992)) (node (lf 123708011454621) (lf 14027448523) (lf 3522869) (lf 1103478676869480486)) (node (lf 8707709976289488486540) (lf 14832853205) (lf 3359103) (lf 1130525565414785092))) (node (node (node (lf 42334217805837) (lf 8560172045895129923620) (lf 42334217805837) (lf 42334217805837)) (lf 14161584323) (lf 893033) (lf 9150539933640156676168)) (node (lf 101165808386184) (lf 128106595147973) (lf 3178761) (lf 1130525561656688652)) (node (lf 15235080355) (lf 123709085524113) (lf 3162439) (lf 1130507971483648042)) (node (lf 105564995961004) (lf 123160269373646) (lf 9150539909450900865052) (lf 1130525566220091472))) (node (node (node (lf 18119639056) (lf 1044943977549987910) (lf 18119639056) (lf 18119639056)) (lf 125907840311491) (lf 1859763) (lf 125358956118106)) (node (lf 15944730714125) (lf 181425459003467) (lf 3326223) (lf 1130525562596212762)) (node (lf 11745419427) (lf 1531270608053633044) (lf 3178841) (lf 1103492971191943216)) (node (lf 105015911276699) (lf 1153045214564941984) (lf 136352327729216) (lf 8560172030501967134728)))) (node (node (node (node (lf 872488965) (lf 666609716570521612) (lf 872488965) (lf 872488965)) (lf 105565935583406) (lf 9003074083391570215076) (lf 136354743648356)) (node (lf 10805715081) (lf 21878071362) (lf 2056413) (lf 1103486371437723656)) (node (lf 6375858207) (lf 121510062301381) (lf 3309863) (lf 1103475378200330276)) (node (lf 97318390292621) (lf 12691900407449987481672) (lf 3449251) (lf 1103490773108179006))) (node (node (node (lf 11074183301) (lf 7231862355198526914592) (lf 11074183301) (lf 11074183301)) (lf 7121298999747529801888) (lf 136904835899593) (lf 7822320309438543102010)) (node (lf 117108525670533) (lf 57729259986953) (lf 17249018049) (lf 1130491476795719692)) (node (lf 1008911880453062800) (lf 14966972619) (lf 3522871) (lf 1103489671985922086)) (node (lf 11879702695) (lf 15101305037) (lf 116558702215196) (lf 1103496271203270726))) (node (node (node (lf 9887797121271134789636) (lf 882806693175001126) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 8338874188302428700867) (lf 663601) (lf 9150611991234194735176)) (node (lf 50031738740763) (lf 128106595147913) (lf 3293449) (lf 1103472078591655956)) (node (lf 1351717) (lf 1008921229322190992) (lf 3293511) (lf 1130514568553513002)) (node (lf 12550824099) (lf 53332689952801) (lf 136349911810076) (lf 1103509466953613406))) (node (node (node (lf 13825851536) (lf 1044957171689521246) (lf 13825851536) (lf 13825851536)) (lf 125908377215173) (lf 2007269) (lf 136354743648356)) (node (lf 103914654638235) (lf 981897982156300482) (lf 3277077) (lf 1103478676466827296)) (node (lf 163831125213227) (lf 1098999269653364884) (lf 3342681) (lf 134701986283568)) (node (lf 9224227824150620029082) (lf 6778806339) (lf 125357748158536) (lf 8560199052099731406856)))) (node (node (node (node (lf 1409392645) (lf 8560009903114404757516) (lf 1409392645) (lf 1409392645)) (lf 35738356162593) (lf 15637995687) (lf 8265042159511796252716)) (node (lf 14027071633) (lf 1646791) (lf 2105565) (lf 1103490769484300296)) (node (lf 10625756950164884652048) (lf 130306155323533) (lf 3309867) (lf 1103486373316771876)) (node (lf 97318390243469) (lf 121510733373595) (lf 3219847) (lf 138001460691006))) (node (node (node (lf 1188989885118226436) (lf 8560081971703559094304) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 9445602264933327044768) (lf 893005) (lf 119859250413626)) (node (lf 1515669) (lf 57730333745221) (lf 3195139) (lf 1103478675124649996)) (node (lf 2886000675) (lf 5436448841) (lf 3350935) (lf 1103492970520854566)) (node (lf 12819226791) (lf 14832738461) (lf 94568469331996) (lf 1103503967784779846))) (node (node (node (lf 112710479093893) (lf 101166210547750) (lf 112710479093893) (lf 112710479093893)) (lf 55530505183301) (lf 2056437) (lf 9150611993433217990732)) (node (lf 120409073885339) (lf 128107132035209) (lf 3244301) (lf 1103496267847827476)) (node (lf 125905692565637) (lf 1745107) (lf 3293515) (lf 1103509463463952426)) (node (lf 2539582) (lf 123710025212113) (lf 119858310889516) (lf 7231844327605877866504))) (node (node (node (lf 3288473613) (lf 8560226106682844512324) (lf 3288473613) (lf 3288473613)) (lf 125908377182341) (lf 25233924200) (lf 1103466580228128776)) (node (lf 103914654638221) (lf 119860593516738) (lf 3244315) (lf 1130507970812559392)) (node (lf 837765199746654370) (lf 14967005383) (lf 3318163) (lf 138001461477438)) (node (lf 12685107373) (lf 1859779) (lf 125358016593996) (lf 5682263784414951669772))))))
set_option maxRecDepth 524288 in
private def p17744 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4544c4c06f09d2163c2a9896e930f1c6439e49819306261424688b9091e260410bc799042e089c3c24985891e086c3ce4983865e028403b4981856212341e1828f068a090c18082fc91f3123c258898111d223e43a7498192e212344bfc8b912fb119c214497392e6143c3ba496780f2021403d808712ce01dc1978775129e1b324bbc01700a925c61cd811512fa25fc3ab84b10f3606fc4b8897692ff25f41cd81bd09621e6a4bec39b091e12c44bdc21b0f3525c6041808512e21c1a4bcc07303a525de38c874092c702144b1497584920ac4148492392461ce24b9c08500f61b0239cc5530a260a4415689130e7125c647387708c37063430d496f85620a524b6c18b0bc5237e0de88de92d71b3c28787ce92bf1e843ce86c50736257a4b3c75d0d7a1d641cd850f0ead13be3a784b10eb90e76277806e828307a41ce896702ee05e40a082ec92d312343cc87a111720e6c3cd445d86020bea223c4d30acd05060a0844708b9259e0f48965801205e24b1c2b71239258624785e692bf143c3cd461b843e07a430d490d921a1f224aec4b10e9d234e469816c92b71234247820d0c612566269852492af020c0224955803600f2470c06f11c2048a2bfc20b0c65147e2bf851e928b05144a2495380ea0d622a5c58f0a9525460a281ae8ab314fc2ac494f891e065c0c14927924e01ba4a6c0330336252e0a281609293139c03749478e9a07a43b24945891e06540c249438b1a04724a0c07b00a200fc49fc4d309bd23a624788e88a77169429d493d813a074a49dc1b703a50d0e1e18342925f024c0cf892e927304d41fa48e9829606ec0c348cf836e05c244dc47f0ddf12442c985a50b45165e03788cf007d1326264856c87bb06dc2d0435b86b60f722cac5970b2913b6276806e8dd31ba406186ee8dd3123c2f3820d0dd11bbe1ed86ec8dd31bbc2d985a50a761ba2377c48d0c1a125c24984b307820f0c1f786108dd3123c0f685e68dab08340f644f389e6167c26846d391361a021e2c0d7078a1bba35ac6d50da61acc07586b48da703c407686d28dab1b5437480ef0d6d222e0ba806f11d2146a28cc59d0a3112f625e888b0d7924ce014853691bb12343ab88b90ea91c6603784e90983130428989128dc7123417d89350602005c02946e18b1e144a25ec191031a1c62114c48f0452085410d821d00ea12f406289328b1b1414269c58f09a512f61ed84bd018a02fc34089370da623742c644bd818a02fc49b84bd099e140437086850b1a1b52370c48d023a048c07583d10dc20f3c1ea86e2926f139403745b1811a01ba0a7c1d9029e07b229cc5b10a7124d624688b905f61b2418887b89267022404286849117062c35c458d803200f226ec59f09b9117622e849111161632498c7b9070a1f3a497c03300c924b609f8913125705d428889298b3e146a493c4e50b3a136a492c02900c9244624c84970182155e05e81048a2f126424b802900560422287c32f122113162ac806f098a13ba261c50f0a2e12f426184cf0aae246a491c4c1124313a4037491f88ae1d6248ec06f09ca13a425e84c1099e154c48dc905008124662c78552922f145c2bf8556922b1c441148792922704fc0b64911891a235a487c249052d243645c87c0921700b4454478d88ae1e32484c32f00ed241e22b86a48a4f130c293490580060a42481c06f119f233c2674901837e05c247fc1bf11bd23f62478227042923ee0dc88de91f306fc10d48f7886a059247ac59d0a1d23ce2cf84fc91df126424a848f035e06cc0de88ee91e306cc477c145030d23b62ce854e91d713042a9828e91d3167c27348e7891e06e4116821691cb140408f48e380de2386467850081cb123c24680e491bf123c10d48dd8b3a133a46dc50311b3167c2794169891e05a246bc31105f52356261851691a7145c03784c309d905a60de818282c7058c00681688453123c114821491a3071c0378523119f167427248cd80e2086a44cc1bf0b43050c0b84599805e226229bc08f009514a62d0849087b7123c24680e686870e3c1a1843107b5132e2658536829f14a429c414d829a053c239412d840a0efc09644c9899216622d7c05b065913362c884cd0b5e12ca465c5930a57169429548c98292004a298c5b10a61231e23c835f077a02cc1bb45298b6214a2459c1db0a5b1244459852c8a6b12dc23a81e3090d131e263853503bd07e624781f703f2075c0c0412d825a016c08348c5840a12ba461c1bd02fd23060dd81808b070eec224827b06450f6e23e83db06b716542cb858286a30d44039835a917f051c0a281fa917b07dc0fd8145117706f40c0489d84a6227245cc33504a60bfa245c4b5091507ee24781fa916f080c25748b5883611ca459c5970b4d05260a3814908e522c635588af866e0bfa456c4b7091515e62ce857891570edc19648a985be012a453c3e3114b0ccc1ac48a38132012a450c2dd0095227e04e823303a5227619a82f687d3124c24b83f487cf0fa41f384ae87c30f841ef84ae91371a841cd86aa912b093444a48938662224a44cc09b05b6012a44bc3e306660f3a44ac30b065e0bda449c2d506b1224624882210b4616942a0488f877e081c257488d877e12ba445c5b10b4122262348463089a0edc257488786920d3c03b465b8b6216ba1b1c36300250cfe19f83430cb5) (ReplayFast.packedGroup 6 0xb54277466d87ae19b2385c0d3091a119c247869903d218fc3698557870a10a2260c0d30d1a03043ab80d30d1a026424c8497091a1bd438584c100de01f404586bd0eb200a4277895d0eba0f3c1a5855700cd13be01488a2898313a42c78553098213ba385c6f50eae1c2c037808b0eb20ccc277470b89d2163c2a9895d0eba1c2c19982490eb20a44157875a89ef162427b479b803a01023ccc21f0239034e06986e88f0b23b42674631843e18c23bcc20b12b51d56246890c8d73044c08686b90e091d06180835481a71234069860c808301042a7c4cf0b3a153c14747278f3a0cc43cc4725813a01da178c24905e11c2e3ae83390ea91c1608981150f411aee19c84288bcf15442aec59f0ab90f160da8076842f0ac448d40d3878a034c10b80790106021404386b90d7606e4473870b04530ccc03b4217842e179c24683c507821c9c3928931112e0e14382876d021a08a43c2472591f61c9a10bc33d0bce0f1410b87270e820e143924741891a0f3c24b849311ce0fd2393c5e7078a034c1c287988bcf0f1406985e705d223fc3cf86b9056a043448e46b9891a1e7444b86fe8bcf179c069872705d1179e24683c5042e0f3c069848f05d2179c0db86b90e821de4037895f12f51de6247810d04361bfa35cc217078a12341e782e9067a125c24986b90d991d1e04986cc8e83123444b88e70f391b8e24682fe8a47163c2a98294842f0f1419c85230dc6085c392c4570ed9085e03a848f01a60f1419c82170a47034c1e283390666119c291879d11fe10a2291c0d30e4a148c393c8ff08ae1d92392c0d3078a0cdc392879b11fa1e22392c7270e4a01cc03a89750aa207442cf81890a3605da39ec06f09d2163c2a989748e730924147472781a60f1419b8075091e035c03784e90b1e154c4ba897a8e4b034c29188e911fe1d3a38cc91f0e99148e1e2833912f9034e1e2848d01a6020c04385230e32225c1c287048e330f0449846e386660ce43dc4523878a034c0418087010a1aec03c852305d21b360db80768d77123437c88970ee9148e069808700f602141e283330eea1b343ec8759098b07a44b041418a3615740a042e9851a25f2069c48d078a131419b83cf07a20bfc126824305f60c0445c82e9022601bc27284e90b3a163c26d85630aa6148c3d3801d01a61aec2f3876d0d9224d40c680548d930af41a245e7891a0bfc12682fb092a06dc4c18077012622aa069c4c5091a0f1419b82ff049a22e41e782fb0602090c174811300de13942ce856309d2163c2a985230f4e0074273859f097e136c1e8813f0016034c37187bd058e0d12291c28f056a0ab43d5451d843e18ca289c0450b1a048a262c2e902260f1403784e70b3e146c2ae84c502821b22262c2e9022601bc274858f0aa6139c2cf855d0a3607a40a08513098a0a3a289c2b50f8d131628d896488bb01d40e842e982260f14174848d066e0bfc12180111172123c22e8187036a01bc274858f0aa60a5c291445d891a0cdc17f824305ce2374262851285d3044c1e2806f09d2163c2a982e911d21d5c22e88e90492144e14782b50eb50ba608983c50a3a0ba428985e68d930e143da45e7878a044c2f346bb870a1cf22f3c06f070a148e272859d0a46133c247876d0bce06240c2814512aa1c922f3c48d038e087c22b8705112e1ee2289c11300de13a42c785130aa625c43a0816d00120a5a174c06f078a123c0da89450fb2060c0c381890272179c35d82e90f691aee24b848d09260ce41e7807701421ae604e83f485d3139c2cf84bf09ca167426d87250d92006c17445e780de139c2cf84bf09ca167426d86b90036234c3a086bb0492179a35cc4e70b3e12fc272859d09b61c9c35c8249002e179e39c80508a3b044c03784e90b1e154c3ab84c1921e11761c28754878b11741e2851d0e8e13043d085e7021a24522f3c7190bcd1306260874780f6021c4b5451d88ba0f143ae851d11be1e84260c1130981147622e875d078a02144b381b50ef11306260848d117224743e044c1891a22e43e082ad05621ebc44a87ce878b11741e28083010a01ec38887790d9e239c3d087d90eba07a426081b7113e1e4a260c0850ef201ec36787d90eba1d1c09f8179098214723ecc1b5129d0f1622e87c90fb21e841e285e791fe1d1a1e2c45d11be1d74068848f0e320f142f347d988ba044c03784e70b3e146c2ae87d911d205043ae47d988ba044c03784e70b3e146c3a387d90eba07a409f81788fb311743a3811300de23e43bc845708aa1f3c3ec892300e201d44b987c105a60d54180806f09ce167c2ae82ed0012234a4b9c11312e301bc4afc4e90b1e154c4874923891e061c09c88d291f3139c2cf84bf09ca167426d845d091e06d44a78183030e1b3c0c48139002e0ba64bb805105d21ce6069800a88bb1ce4258845d00f6021c47f895e88bb23e44b8873909620454246806f09ca167426d892311fe1d9422b879d08ba257a491c11512e21ce4258806f09d2163c2a984e50b3a158c0db898088bb0634197845d12ed1ce64b887390962248c042807b010e257c0dc8972924725c447c8739091a01d417f824d048622e408a8923130d1ce64b884b10e72020c042807b010e257c4b9898311ce1c2a39cc8f9096212344b888b9022a01bc274858f130e262c4c28895065e0bfc12187389317)) (q (ReplayFast.packedGroup 6 0x6960d381a5095d040e04a8103063a019a294c5390a510a1600882848d170b1c02246898ab62392342c36b015d1a0645f81608b5b03a405c40d983ce0362255c4d3007d0c7e1228290835b0c7c03441a9835a12ac0d445ab84960b3c14345a380a2168c26f45a589a601122d1c4d30079167e04a831b00d1150e1258286844712442a1822284a3094412784728b3b0b5c0c1458f922e0a422c5c0870d91162624788bc8b0f123445845858b4a168a2b9c58f0ae514362c7850c89eb163c27a455b8b3a24da2a2c59d0ab5150e2a285428a7b151429e452f8a8a14ba2b6c5850ad916062c585868a7f14fc2c045778a7e15da2b5c53f0ad5153629f854c8aeb16242ba45078b12141a005c59f001515262cf85488a17167c28544918b5a12422d4c5ab0921168e2d184908b4f16a424844bf8b4e1242005c4bf001513ee04184fa89d70434275448b88ea122a33dc475115918fe01d88a08c67026c4494631813e229a209c477082507de24781f6890b11d4242437788f20dda1d4c48d07510eae24683aa874f12341d3441188ee104220cc4770831105623b8414882f11dc20b437d88f20df21bcc47906f10dd623c837486f711e41bd448988ea1222243c475090d07d624781f489cb0b9c272461b805a228a2e8c09b1215171e06986aa8b8b034c35245c181a61a822dfc0d30d3916c606986908aff034c346457d81a61a2a2b0c0d30d11154e06986848a3b034c33d451b81a61a0228bc0d30d5d144e22484ae89f7250c01e44eb814a03ac06c44e987b20b1c28944e7889a06aa11fc089043e071a11bc23f094208da272c8fb01b9131629f85608983167427d43f180fe064401080508383024c0e9418581a61a5206ec3db0dd203743bf80dd07e2061206ec185018203740c280d30d221234274863e81bb061406e80c1038112f60db81d0838302740db81c103a50ba600882888383034c1198694830b037447480d3093212540c282e90d321d940e0809b0982012c015802d0052145c0d584bd0d6a16fa260c76501a61a6416f84c083830ba40c281c085d3124c24c8185047a037426284e501360ba40f484e70d7a03740c28493093208f426284e505d207a427384ea89fb050c0b244eb8136119c02582df08450ba6474874d0dea087c258875d06660224089848d05d1139606e818511d2124c24c823d09ca1c62273c48f005600a428b86b50b89131647480d30a3a1a420c2c18501ba034c2628698830b03740c284c5813206dc24c849303a6031411d418581a623a4262868c80df01bc27585890afa0f1a06ec6e901ba06143bf83f181a6033434c418581ba0fc437f810d09fa1dfc3b286ff01121cd403784e70b3e146c06986990382026c2a981850e9d154e06986990932125c09f81750312063436285d1124913f63b284c188aa1e8a0c2c09b0932125424782df1216012c0068029036606120e0c76508ae1e720c1c02d009503761f8848d01ba060c44b81c10f1a0fc406e848d0306225c26044e9912e08e20e0c1c10ec5139624781e90afd13060e080cd0473034c483418381ba060c06986b68307060c06e80d30da6186c35541c181a60334348418389260fc424c823901ba033431f40dd87e2044c24680dd0ee21c1c10f8089038212c40c187c883831dc4383821f0926126411e848f0eae07a431940dd87e203742e081c109821bf406980c50d090ba61e788e305d11306044821f022612340c1c06f09ca1674280818305d20f3a0c1c48f00ea060c0c488d085d30f4409141c187e20ba431f81c10926126411e86d30e21070604780290226022403784e90b1e154c2498499047a1b4c26086bd0381130648787c085d3124c24c823d092e041c17484b10e210ba610f86d30b8e1b3a0e0c493093208f436984570f9d050624c8495091e23c40c140dd892612641f8823d0226070436086310a3a1304047807706660ce448f81e905d216c4273859f09fa146c0bc800502820372260c49309320fc411e84c085d30ba43dc45c781da171a28ec0d3091e1a3434281e90a391b0624789470afd1ade35b86a08d7b0b5402546b7819a1e2230dc0cd0f2517060698691018a1d8a260c499092e125424781af020e1af40f484c10b821adc0c6861c8b83186c0f48499092e041c247821f0b8202f435a461b81a6123c342861b0cf513060f4848f0df21b0407684c08d7b1d3435e86f501da087c2e346ed89d601ba318c49309320fc411e86310dda0e6c06287928ddb124c24c823d0ef11b4e1cd87788c63034c246848f0d1a1a4434286d303d218c22e8c0cb02090fc61f880d30d02031437643f1891e0fc40da818701a6174434c809900ee25f4146875b0e4e114c3d145d1891e0fc40da818303121f644a2811312fa1d5438285d08eb70264006875985ae012a2e8c0d30ba21a823aac0a10e170cc403b470587e2123c0da818712fa003404c80770536012a336c0a1045118fe06984b10d55174606986a50d1219ec01083050aaf0204277c92700a90fc623383f10dd2155c38244c1841617021f8c4c10dd21c2c06084c10dd225f41c2828d0e16123431f86ff12d20fc416a891109de174407686c487e31e8437f8497091a124c1f8866d0f3918fe1c2828d0dd218fc25887548c7f07a41c2828d091a123c31f839b02821c442cf84e700de01f404586cf1262) (ReplayFast.packedGroup 6 0xdb4241434380b607c41378251081a037c4638013120e107c1a149d181f224cc067434384ea0d0c302405b8ef2273c10980df077e112420b8161113200444d2805b00ee0a8c21449cf897615b24e6c46f07fa22ea4e5c201139505f64d881f482ab05540be807684a311dc12849cb83ee26c60eb8012934b2694195488d849a0be2335c477091e075c1fe84728cc710cc244464d882226c420c456d88ee112444643438c9a15b41a186628adb15b433549c9888218ba128c48f0026075c12849c784f60dd24e2c24d05f9270e21f84410c4518b6220843d0c59270613d8930937f029c3c449bd82b217824ddc1590a5926e60ac85e4917707ec45d81f686b70d6c24049b782b2181a110c20b044117660ac85d88b5f0efc2d7488d891e22324dac461084526ce00688ce936311bc2c445a78b4e12024d7c29f070d166e1c5859a935b00cc03342238416088a0ecc15703b126ae129833505f126a62d3847e8ddf123c377499f80e201cc4cf49a7849a004a465c8cb0905269617f832f0659268e10184b69247248c20c4999887a26624d0c34d00ed12d623a84b5095d267e0c3801105fd19461c5838d0ca1267604f83588adb10cc1fc842286df15b41b7499b801e059225bc475096d2666216847c8b3702ac2cd499784fa26560af8416932709f41964991885a226a2e6c389071617324c7c3890716195a4c6c1b503a51c3e16984288e1b1c341e983d90e1d1f4e21e86768e1b1c341eb87d28957021c25546d380fa1b4a34ac0870d2913a604384e8927b01f449e4217810e085a4c5c083023d1cf6043873c928b02944a24235804208d2348c0810d21261e05088a0930b06e43924711803e1c424a0c0171281253e00f894e923f0efc48f44bd813212f24c1c20b09651dc61d98770835b02540d6475981321d624bbc07b12ed161e0698586890f12d424341038062040a485c0411215260601b80b88cbb10fc21e865c92fb11043124973876a0dda1f6c0a1013a0fb2217c42f12e525ee2fb89738862185a2f8c26304c217c22d1c0170b4514de01482df0a6d1bd604786f492d70d841d4425188e60944200c401002523060a588c08b4701ec2d143cf866e0f3a4b4c50b0a21259e1df810a92cb133c01e450d89be14340ad496181ea038a49ec01f1279257e1d180e28d3301f434c495d861622543cfc79f0505256e1de837c81ff03fc257494f81e201f40294947877a1e224a2c01f01de02ba4a1c4f509fd24f6078869c926f11b41bd44c987760df211ac19100a908c611a823086db13241b64927924e11fa3d1c35f0f45139627285c0926b0a9421c493187761ada493c5930a56076a492c3f90825248e21c83f9082d0f3e1d183ce923f1134031832c923709241754041801200040204267803a00fc13389178a921342393c72700a5245622584ae8dff091437f49118a9209923d5c2070f5524360068170842f13542aa82169217130c0b6490788da11c40aa48fd848a0aa414748fb827605b2255c3450956159a47cc31311e3093417b43a18742039a474c14d02e12236100888c84ab0d9c12a84728dd30e8c44e42f387620bcc37448e7910e0faa0fec48f03fa12ba45bc4b9116d238e1fc88e28b53104c208803b0b5109e6103844d00c606ba136c26d04f2004a213c29f084d2396433882d031a21a2471c4350821237e1a583f486530efc19448dd81aa1b52139c27306b1166e0ed852f0b3612022dac3b50f1114b629681d88b4f164c29581d88b030e2c3ae44078b4e160420344cb899611fa263c4c70b69132e265859a91a3186c12048c3802e00fc49f8976917b15b41b648b1895a0902456c03500d117f630385fd04be17ca455c49b0926054e0a8815308e522a6239815303f5229e049819700d1228e0da81d091430cc41aa489f872a15dc26c48938dfa0a52413c017060a014a3ecc39b05d51f3e49f80508d0b009434247c9837a01da3e3c3d107211f06160836b072113ce160836b09e600fa3dec1b9043113ce27980ae8f7300ec206816480d7105c224844b00d51ed609e818b02e91ebe0f888c283ab024c03441cf83aa01c40e747ab877e018c08547a784821a941fa44b7896e12ba3d1c3b506e90a2e0de821885030a04007828a8f4300d418985a9849a0a0a2b6c56d0b511e7e1d7836106ed1e761b0837a8f270d7c1bc478d8416077a127c46d0826104401d824f05051e261af83768eff09ec20b423b825e08ea3bcc3fd07f6004a3b8c0df0ec70d941d446ef83fe12ba23ec6ef08f906060a281808ebb1bbc240475b837a07c410d4757812201da3a7c12d00ed1d361d883aa8d33047434c80508e6b00d4033472789ba154238cc08700f602144134229813e08a2388c0f100a11c1e23b81648e0b0ee408546ff803a0ab402046fd8f0a00fa37ac02900cd1ba61e68365074d0fce226832a87db0fcc24f83ec8da7014434c811e8cf719ec24581368d9f026401788a08d930d941d683c9074d1b16040802306120152360c0a103a11af600d803e8d6f0d7c1ba41ad834606b2116c1b9013a08b40e646b58142074a118c231095d1abe49f80528d5706e449e46a5837219b2350c3d906891a7608f80530d3313742814695858e0f64022858d023d1a4618480528d1b026c4544541802e00f2110c1d90a561504110453987b2047a0d3c33106a5))) (q (q (ReplayFast.packedGroup 6 0x1c4c356801913af020c01f46fb88c2129c24d86fb047a1b3421446fb88c206fc38745cd86da276437d836b13be0b7406287808b9711d423c80ab0b9a174c1c685ca8df7275c06286fa93af276c4eb836d07b203143ca878b05be277e23b847508712776476856e93b7129424d83f506da11dc23a89db087227624edc36d05be2766062879493af11e430243eb894a126c2318387131e0faa3c2c7850e71275609783ee91cf129424d88e700ed274e3d8803b13951f3626e894e8b97192405585ca8e1b1e1402147098e1a1f3438449d187a20d5a3e6c3d507b21f324e7c3130511273618d8734931f0b3416987b08e4f020439c83050e4d19d63ca82cf0f0118ee043863a8203118c080807682b311d423c847707120564334898f0ce9272e23b84790a85239e1e588e6910f129424d888707e9271e231829b070e0ccc172436d938e272c1c689cd08560db24e6c477085a17da4e5c475085611dc1b689c9885e17ea1b6c46106d9271e23b847508f2181c216860a8267129424d834f02660fd2371c0250dc5270e2128429053e10e24ddc429137305344804285801a0a124d2c44b082526861dd89c68ddb0214376462992b22552311c0290c51142e183818f0c45101e2c0824d01b90fde2da83b500720dd20f5c20d03d5096e0c880090006144426e850b046a056c21e83f704b6101a1dec44908310dee1de837a820b129c2528104933301ec01f439d821e022c1ce499787920bea4c9c9b90c2d143601081910a1a08d24c3c01700a1260e102810692fb054c0bf496b866e0e8c478495992b2071a28dc9c311350396072851a920f13542ba839091c70cbc44648c1876a0fd2271c54d09c522fe016816502c2112c2084539811614e245ec3f90866104a45dc14b037605c2350c2af0d4122a6126835c82cf00ec17481668eff0cdc17b4771878e036c479857a8ebb00ec4d34601887e1802263c4c7096504061148331070d03fe08080fe8e9f11340e7448b89160d62312c019014a03ac04180db0c4a00fa3a6c0a5021a036a388c3d50222262a279c067001e0be2117c01909e508961178225095d1b8e12282a90d230dac1324681875e25aa08ec10f023919de042803e8cdf020c48e46658276163a08ec083023a163401f435b87160d6a13bc27711c50ffe03183fe8ca311344cb464d88921dfa11ac07f0469190e16989868c2701f438845df875a177a193c44b0c250c9619384a90649163e2c7816c8c770af400e803e8a2b145426a8639807a00040b646378396072403b46358156076a317c039050518ae1c78664899b13342414629811e01a2312c8f309a11886102812f0e09184e1fe815d0825177e1e487628b672134416818f10cd05a62d881690a3916a62c484ae82d305a42f1818d0afd167e01186908b130f6c0834485890a18e41c6863a890b0e2c24242fd85fa0fec1268416837b06f40c345818dc603722b6c0f501f2033a200c20b080114be00c803e890b0e3c31b4445806a167a1c4c6210c560e24313441586660d4a200c20d0c69042607381088653018c19443ff877e0fca109c21300ed0f0e0ac89a884c706442d1421980e20862127c263049d0eae1318660868f05642ee42f3897204bc14cc3b907e9093e130864680b7093c02d867303f3093c0fc805b0cee0a641c588c70ccd0a6614c805b0c5a1d72145c47307fe1002127c61105320bcc1c5828b049d0bce4cc829983f2016c33b81f90c5e07e44dd84450c5d07e60fc805b0c1e07e4314828b82b21114296405f80be259a0fcc53503f109f6068810483f309f402d862d03f2190c33783c3051509f613e83c30bda016c316828b8b0a16cc4c1427d83f2177c02d862d137507e610080df076609f43b88365079a0eac17c800f03f20bcc03880690176041a13ec3b301be11d410083650e9a0bd4145827d13610a2e24788a9117509f6058805f0211095e1a389a0849f231c312422b86ce0a6412b41d9865e0bea096c8d90aa1016e02d88c70402093c0ec83b301be04b413e822a83b3093c02d83f90516270c248852f04fa0764209428b87f211241288413082209bc0098143084909f624e848483ef07ec14581f6849f10cc02d422b939a08ac127412d88920804326827d025907e610c81f886bb0cdc17c424f8b52093c1d5426d87f20db2115c22b0c9a075c136405b80b618621a1c29f05c9016e02d835d068618421b7c3f908290db614f842286bb231c304434393861602179c10502120244034422b939a1624209412d840227342248411082609bc45f801280b7080402d89cd077e11240968275082e1a0402f8037021104b64e7805b025a08044e683bf089215b4463822b06ca0bcc1d5835905ea0d0c34089cb082e08bc3d0810686870efc224805f132508ae224820100b627341288681082e273c13782511396084c10089cd0e9e26c415181fb118210a202dc44901be094402d8779082608041158899084909461df8449001e017c13e89a480b7016c3bc8343085609bc128835d04ea0964463836d1392182c45e8613071217ea1b6c26f04a209d4463836d0ca20dba1b6c35d04b20db44be875c86df18141c785f28687112410084170457252c0b081d703e9016e02d826f139e09d4128856d045e08ac215834306ba09641df8201120e27244e8810b014e0dba483c65106db) (ReplayFast.packedGroup 6 0x1f6a15bc6f30fb61b341518811056e243440a832f1026092420e855909b20f74401801b00852436066890d07ba200a486c6f30fb60adc00d88928eab1bcc3ed8075137a273c40887551219273e15b890a937b1bcc3ff4953836a254a4ddc2c1102d26264c785a492cb1d6c4b2490f86aa0edc1ac48c3846620023ffc7db0106230c400473d883e2042355c8ed083e243c408451581ce1ffa20ec2b705210e86088855a85e3141c28a428d8596205a0c3c1b5030d089e14681170222203440082270d550a360668988841f06dc0e88189083a0a3435986b1066e204c4ba8551125215744de880705e21cf40bb81e7041e035c40687ff074226ea4dec337102625d42ac84d9056203340ca86bd100526e6403813902e90336043808b019926de153831e830f0654360415382a6061a4d9c30b06a926562678044931f022404280cd900203343ed4967810a25524b2c31f101d2566258881892a706540e8400191a6156c0008964920f01dc0dc8906852b0adc3868294928b021c2cb4937848e0bb249ac567123223f2486c4531029241e22a880891c704f40b648c38186202a113c2271015223e039804a910f115c40a42338466202a3ebc087007d0336066880a8f5b243402547919366012a2d0c5a110051e3e16882148f17115440d47878562242a3adc30b11c51d1e10089668e3f1bf4405470f90161c2606287db0e030ad440b46fd8e020434088810f0ffe206440683810d661ac437e89b910091bf61c2875b100e204406287db102e0ad4384829500061bf2384c13f0b1d1c0606188008de7031440546eb833e111236ec6dd0fda0ac443e46dd854e0ab43fc45cd817a17343c744fd88ee13f236bc72b00ba1b5a361c0fd0c9519f601d82888ceb01ec461464b806202e22e9c03508ee11e42e945d9807202e22e9c24d139d0ba623b8479001a0ba22e6c05d0db9172e35385bd80ba19f22b6c311135513ee23a81e50f29131e01a89ca863b025418e841487d7101432543c38bb217aa1b6c099042b00bc02541ff889a223a0fcc9190e7107de076811e83c3112420841df877609ec49b864c82fb04a405987aa82b307fc009817b02f904ce225827f1329040635681010fa1049e49f8976820b0ac415e89d30f85040615887c2815b021c042877280bb01741b680c30f2a077c02e80c301821a4c00c80ad0f16021c01f84cf09aa23b42ba810106d60e441e981050f2104761c282e0820b0e1418f87828203017406180c10d260064056878b010e00fc26788ed06da0472056c05d020a04a41b680c30f2a02b4080836b0b960b643c0410180ba041409880c301821a4c00c84770202049c0b187d70e39049e10e818903921d840428959007d041602e80c301821a4c00c836d0f2a02b4082812702b2077c0f0878b010e07dc09941e180ba030c060836d0f2a1a4c0ef8159024e02b4230810100ea07840fb807b010a1b0c3b087470e1e0d620fbc0e900ba030c060869300320db4117803f000e029426884d50dd615242ba856d04d20e4c36183c31281078623b84750f020b6421c41df88ee11d449a415980ba049c06180c10d2600641b68795015a11dc23a836b126a04ce3ca81330f16021c01f84cf11da04763ca847708ea047421c41338f02040416c8952820b017406180c10d2600641b680ad026e01e4048809f0d861e2c163803f099e134426a88ed11b215d4082836b0b96047633a82950f05041602e80c301821a4c163894507221bac1e980e30f220e8c1c287870e721e0a056c05d06da11dc23a83d1026a04ac06180c10f2a1a4c00c80ad06d60b041c8856f0aea23b426a803f010e23f43c586fb0f0502b63ca8465094e1e044ef82a50cea0fac16c878307921e2c0718087123a1bac0fb8113042a1df202ec13306d6029c2e680cf06da129423b84a708ea11e405580ad03ca08740ef810b020a07840ac81f90f56017408e8385098e092c14444c78f5a1c0434d811109f5047623b811d0e421c0434d87a502ca020c0a182b512161cda08ec21d08ee129c23c84a305120a0400882a502ca047411385bc83f311dc23c81630d0e1bcc39687210106111401a87290b560f6439181250a0e085a0acc105094e12940858475019e079423b84610936118c263823d0ba6132c0ac838703f21d1c21441f9879a07e40734159870a05622e9c4a508ca129c2318637032e07d407383cd074e0cd41c344c782ae11d40f284a70946118c11384c7070e05642dec75b0355056623b84cb07161c244c78158899726f430741e188ea0794252849b07ea0fbc0f0809507960f2410980e683bf1734099836d0156077c1c584750b79077e05580a7019e174c26585b903be08240f045d388ea129424d85d307de0784263c3c1098d078624d84a708ea079411e84a508ee11841fa83ef01420f2c36689c2823b1a1c379811d0e3d05ae01f858d024904ce099847508f2182a099c36d0266118423f85910a6207840b584288faf1f5c23c85dc8faf11dc23c89b6826704cc1b68479070a181423b84750e121f5c37d87128faf1c2423b847507aa1f5c37dc2d30871131e10484c68267126c25283ef07a211dc23a8385026610e42e6836d0e261ab43e1801901060ad4483803e8267029c2e68475019e079424d84a507de0e141fa833307a20db41528133110e0e442ba84d50df6)) (q (ReplayFast.packedGroup 6 0xa1c4e5835f080e0534009440791fe101a143c28705060de6224892482cb00b40a180090816050c2f28164816b02d41bc426986d6009413445e5805a17920b2c02d02ca0fe445f45e5828623da205c2dd081507162f281c50bdd102e0a182d1005a059420584228d6326042ec84168d5700cc0b24001807e17f400c80008d1707bc070450b90e220b4433886d0a16213230fc38d0716187a212c14d08490026004804a8ccb025c0c145318a621e321e5c3cb07dd113e22a844f1121190e216897a8c7b09c405a45ab807610342d5454180f61502294c5290da9189603f84ee87930f2431245c38c7a18d42e1462581c21d8a05ac0b5002507de08681f68bff04343124293803a0a4a25bc4b9096d0f7e04c8790863b0f7c18e416991de05a22fec017133117de075874c846703f411945f181e6038a1fbc35f07ed075e04a89cc82ab075c0aa4589893216222f3c3b711bd168604887348b1f0b340d34515806e23220fbc07d03ed13b60c6898689c70cbc4d944cd874622ba155c2ab063d06860d086dd056a0abc15487ea8343068426682c105721fc2266c879058e1f9a0d0c1a110f5070e25c83b9040a1e9c0e1427d814e09f2261c3f90c9912de1dc89d4896b113437742f5888212fa12dc477122906860d0888281530ec422482f504de0caa005c13b0042144412d84dd00160fc411a843f015222ca22ec111021e13321f6c85103d2215219dc02304ca138c02943298b0a14cc3c642f185e217fc2fe82f104ba17da178c5f10bf907f625c81fc85df0f5415bc28f13ba0e42156c4050086245c134429787aa0f1a149c2c10e2216344eb428d8a72236c342423b814a08ba119c091046300c4033420f865e235a051c0a3105220840c58824838712e4102823a83431b7415e87f2833b11341aa41798896105a0adc44d0651048e18989c481af022449040cd840a08f2051c0a310ca063c42540a38322063442340418116156a004c07102e100060008009013a20040208811070a028440a881707b21bcc3ed82c707da0a7c2fa4041808223b4000800901422054379896f0fb5010626780010012028440a80790de601043ed4009902e028c40286f30fb6000403c80cd058e20541788008819b1bcc3ed8809131214144438009801220441c28819102e20240008079013e200408883d50246087410f8219101900260518805019a133c47688f50e1e05b40048292819b1bcc3ed800100f21c3c02240a3800201c435986b1014620441c188e88147000403c80710de61f6c05184cf12aa1682051c0010de623b440580c30e12028c39c896510250106345881680030104443815b102606744088331038600040d087c9100e0334402813f12261444494855d02f2079c1aa830105de0e6406b85148003010406688050de61f6c4c780008343068440641c3833a204402082d30f1506861c281171031056e0d0880d033a056c40841a1833a204419886f30fb6010406688050f92241c403881b0462244c40788f5003a133c4dd8676833b033440280410de61f6c4c787011215061e1978230819b01044438041019a0a944c786f30fb6115440d82d305b2204440782450f3505be00d803f099e14643da40cd80821e2c39e80cd037601040b7880703861bcc3ed85f9055a203c3dc8803035225b2066c0cd102a2424409819d030e20420cec0cd0e1620520c3c6f30fb61c04020898f030e206c37987db0d5626520c3c041131e1bcc3ed871f12c5033622b804190120a3440d8041019a107c402415b870a2562066c15b102a0334405819d030e200c09d86fd11a50676405815b102a0334403891311aa1bf4276418792a620220adc809051a206c0208331083e20140ad83c5100e04fc1698359121e190c0e7874f031224ac0e786b311c6200c0ce880b096a07920adc28d1036010419882d30d621acc0e983c5100e243c3218301027e07440dc815b101a0c3c18c8813101e091c176855f0a3e08340bc4041851a206c40880410342061c1078355121e08cc18086f30fb6056c18783191026203c15682ed0bce0a42119c249048a204c118880e841f0b6440782450de61f6c16c880f003a0a94148855909b20ada0e9c355121e0d6422688b6830f083c146881b0342010440886f30fb6074c4098231101e0ab4408828d103601040d081d3102608c44078245030d08c616c89b283a72044124870f0522154449481d3039e06d40c48807044f04fc0ba41878b1e199409f8803030e201a107c93b1009068640a80410d9a201410788108083204403a804103a606844028227041e2052113c6f30fb608cc400808300ea19b41978819102604444b8420f8de61f6c06687868343117425684a9033322ec1ee81b082b71acc35881988083204437987db02b620540208813066e089c40c41998462202a020c8110de61f6c0ad88150562033402084c302da2014146881b05ce083c19d415b851a01d440d86f30fb61acc35a832f03a2204c101815b003a006c407880305b210340d084b70871056e0c486b5033220140ad8803030e24b4403415b91f625a40ad419984920a5c2a88929119e22ec4dc415b8492062435988fb02761994288815b054a24a4201843902ea268c0cc8806883b0ac43eb42b793ae230a146c6f30fb60adc4028755078a201c3ff891311ea133c02286f3051a) (q (ReplayFast.packedGroup 6 0x26942088275015224bc18d89330b62171422d851681531264054804b06da01c40a081ae8153123423381691172108a035c497091e017c180844b031201ac054815d032a10340cd81bd065a0cf42e885bf01ca16c428e80230d721892054c06b00be1264235846708d20c04225818908e609d4137861501ca158405481b30a3a1394010830b0b0e171408a855681530c6c0cb80de80d7119c3288499091a017c22580a9036201ac27381230d9e1392054c499092e1234233844b081a02a40d783f3065a22e41978125085102a6206848d00be0c040c480a90192143c2e8889701ba16fc072857f0b82171c47f82470fb215f4113855e8193017c49780c902ca037a064c48d092e103422580c881bf08e42d840a980be112c0c480a9021224bc2468497081a0c8c45c813f01be059411c413f8eda1dd437c87690eca0914153839d0ab20a42084c8ff01bf123424b840d019325fc19140a9925e143c2e880dd01ca15fc2d88553021a022447f813f0af9017e23b820700c60324209805f00c6037c210827902be057421987790d420ef413780a9024a0ffc45c842881bf124c06482070a16018c23b80df086609bc05483ff04aa07cc07340df8192081c28580df04a21de40bc826f002605ec07340df864a06d410380c90a16124c02f847701be056c0a940c98192247c137829c8193017c0e9812b00be018c1df820708ee078413783fb01520ffc0bc832f0ba203241bd82c909750326247810901920612164c05f086e2674359840a853b017c0e9c4330815017e094806300be10cc054815f02ba0c9c20683ff123e0cbc23b844b03a60a7431b87ab04f21f2411bc0bf046d074e1ff82070a16247c197863704f20f6c0e9899f03e60b2202fc477040e112c21081290a16017c3bc841704de004c0bd81510caa039a227c20b089d127e21e86cc892b020c344416b810605aa239c477082e1254239449d87461dfa248c0a508db0e6c335443382be0574009414982921d72212c4df123226da005c13b001605b220ec43313490dfe1bf88b488130c0c2c543bd80ea25e213dc27b07790de624f88b0827f04fc445432783c20c9a1b1c63d06e9099e0428266864f0c9c009815f06f104ce236813306c502de20480b688270efc22485a886f70efc289434d8882178a02fc2050252017a0edc52b0a76076a14ec34d0b5d09f618c831b0b12187a058c439053a0b8202fc0b100bd07b6008899a83b7076c13e81ec844f147c11342c3937e076a120c3db04810ab616182ac82df02140b7425b840e096a085c0b1021502d61af80b4816f11b405b837a87eb105c16e841285fb0bf406e43ad825e0ee421243a589f6180444d4367919618d2093c1270a810b1625c82c482b71ad41d2815a84af095c196425d893a105a0eac03303a9093e12e824e809f189c32c804f0b9d0d0600d841c857b110c248426185b20fd212fc2bd07dd097612f866904ba098432f425f84be098432c433f867e0d02162c48d07590af6199835485770af415d82cb057e0b143f542c986ce004a15ec2bb057a0b0415c87fa857b1fbc163887e85770b242eb82bb057a1ff22ebc7f9058622121a0c6470682194a06ac5d70c82035433846e18dc21f8a379c9450b2e01ec41546ef90e621b4184882c8dc32164158885c8593220443e82c90fd918e603e88e0831f2114411818f10a1149604281c70a4a134c3708638843701d410d46dd818e234212dc48d0766096a36ac43f0d9b13ec44d45318bda13ec23f85310b2110d649987e284db10d4136461592661b3c0d9443d887a1852359c40d123d102e192840b084102de05b87788d43247c4d3815a89db01ec2764105854a0412339c08b0d41177625c85dc8b13125c2c441e187f60782156c01b055919ae08a8770852f044414b404182220102082c2c9020918a604286288caf0cdc4cb4655891a195227dc4fb0cad02ce05985b483ab067c0ea4667897224e232bc42d0c29179e25c81350bcd13ee32b842b04d90fde33386730b361752138c47b09f506a61af83f70f4609c40d44657886217e22d3c1570b4d19561b2828a8c87081c12d41e184de078230fc3b9097223122f7c44b116d06de0db86c08bcb01c403a835682d305a406e43ad875a12ba2eec1351181042e01a810a86c311e4246836108e505a627281688b0306ac35581ae86cf0d9c14544fb880e13ec44d4529840e142e03183bf020d035606a8528819b12e409780cc838704bc0e184b689f710f432a442581ce260a210c207089a018c0d8424f8c9e093c32b440b813a2632092c0a10d990486092806d02410ebe1d7879c87bf0e6406d436f887a2642192c20700c611340d942878222047a120c47303e625f20d4c66b002505c61828976829b00ac02540a3905a03c44204009818a0594143841f06de0f7c24484070012028c11b81350c660c92051c0c507be17742c08421083e06fc0b8800d0096025c05183830849028e24d84a7048100261ef8933083e059445d828706de03142448407014606a40a68009005620cc4368793081621d2192c87308ae21a20a6c41f02ca0a1c1b780c50bba122420384fb07be160449988bb035200340a6804b06ca026c45c83250a15160647f85808bbb01d403987ac88170dac2ee44078c8627221c4c3890c3e1772143c2d1005e107c0b2888f0496) (ReplayFast.packedGroup 6 0x90c133409d813a000c42b806f114a21740a980dc813b11ec037809d029a1f8a04ec85f10c2000c42b801d0582046c1ea889f13ad000e084885910be05543f1815f0602027442e811b056a19cc2b3891909a6000c147409d86360c2c411809d10b5057e0848859056a031c037862f049a216c04e873910461554119873501f2141c41d80e9106a1c4408688610a72105442e4155807201bc0254109818e176406380390a86092c141815f106a004c3bc805f02d204e4201810910be01bc0e88075036a06e40aa885110aa198c0f484850bd10426422830110a61434411831b021105a642f806f0b56218c10a87e3059617cc2fa838b091217ea0afc85f018e00e42a1824b050611243bc86b1018e00e42a1824b0506112400987310e660efc07c805f01f612bc1c18663115614540c7838882a701bc0a64149817a1f8a063c0bd0fc6217c063885d058e054c42c8369070a21841e98391017615d40a4883a82a7217c063885d0282217c063885d055e0da41c880bd0aea085c3f1414187b2046e05d883a820718ec181824712221342063c0c706a2046c0a0885b054a215c12383690d6e040c4118023060e09942a3854d11da136439c85fd10b2054616a87e28283031c09fc06f024d046e063806f0236049e19783568237046c16d87e3054a031c037858f10b2217c1b4885b024e21841998356824f0924177809d107608cc411412593ba0e4a08dc351018f01bc0638859066209cc49840d98322049a063c93110be0c6c185882310b602f43f1809d856a024e124854f0bf90246063883a811f05ec2a3407986120cea038c305068901be0a9808f10c201c441d811100de21741eb812500f205041a285690a0e047c038883b012203a407680c880e3023c430811b00e601c43ab809d1046214c09f883102be13fc0b48189031a024c4288835022a05440bf80ef014a03620b4c15f09be01c403987571046025c3f18017012201bc42e80790d8a05c402a885710b60c04478415f80e201cc3ab8823012e057c3f1413f8122023c43085f1106a045403880730eae208c04b87e3002e01bc09286f2826324fc3624091811e046c238806f10ba0e64098813f106a0ea425484ad0762024441180ed01de20ec418809d10a605a401b8039108a06cc42b81910612176a0b4c399026204fc41a8091104603bc418808f0d0216b2048c08f073204fc3408835026203a4048883b01d6192c418413f823604c4074868b030a2152098c06f10ba023c4308169026220ec04b8181027e208a098c06f10ba023c43080790261061604784b110c10606037885d011e218403c8091107604c61eb8111078e14fc284811e8127046c237847100e21cc40c4818d0261023e037885d0126215c04780dd8fc618ec26788ed136e056a047c15b0126215c0478823004601bc42e8309136e15442ae84dd01b9056e1c2885882630904428409390be024c09880971076023c411802f02360494037885d070a216405e883101e2007c393885b049a26c446641318126046c092806f10ba1f8c098883b07b20e1406788590072085c283857507220da40ad810d106a07bc466415b8b5a14e20a4c4d512ad04c609882188127046c238812500de217403980710e621ccc42a80931046060441d80970e4a1f8c0c28113106a0e1442c85fd099e23b414787390486216c24e81490602056a0c2c7e3002e049403c85968303215442f81810fc60264429821f021e024c411806f10ba0f6431c4181821e024c411812500f2005c0b2c90313ad024e037885d011e024c04887e310a620ec10f810f09d2217a08dc153028201cc038811b10761c9442981810fc604940b2867482830c040cb8140823706043f1801710be0504092806f10ba0f644eb84d509b2141c2b581f7106a046c42b819b06020c140c2419b824a01bc42e80790689046e0c087e310be005c09289d709b215ac26884dd00de21741ec81410b3e102408d41818302216404c8853028201bc42e87310e660dfc0bc4181811e208c42f814100de21740cd885703020c0418288a910b50606037885d012e20ec42f8141024a19cc2b385651232157426e890501bb023c4118097107601e402980dd0301066e04b883b011e208c037885d061224d4339415b90a621140ad893f0469065e037885d060a216c18488a910ad065641a818592d6216a0c0c07900a6246c08d417b91da26da0a0c06f10ba21840b4814082f3116c431416987a6217a0b2c18903220634422818110a105064308141104605a441d8097027f059409f885a82cb025c3f1801700de217409284ab00de21740398301061205920b4c06f10ba049403c80730082158c1a28301060a0c2442d8165911a215a0afc12509a617f20adc7e306822112001c00313ad054e41181418126214c0378108827f1f8c00b806f10ba049418284aa824b01bc42e885f058e1f8c04c80e48237037c42d410988ae2172072c45710a5037e07480ed12be20d2037c0a110a6026c3f180951046005c04f883b00f21cc4399806f10b2217c15a89d7099e134426b88ed0ab61374293811110c2037c42283f10322046c0e340df8136027c0678381051e090c28a406f870a027c41d885f012a208c03c886107aa0444344806f01bb03a407683990193038c41a40a98dce1b94257406b88ce194402f844b00d6))))) (q (q (q (ReplayFast.packedGroup 6 0xe9419f4149854a01bc42f82c710ba225418583a30bbe105206fc003106203bc05284cf09a2130426e80db000620c4077806f022a044c4308855066e1f244c280de8283038c3a380e68257000c41880eb014a217c09586850fc604b442b413f80de24241978003106213fc275813f10a60f140dc83ec827f043406b412d849a00bc16d895c8257000c418810d0a72217404187110476218442b8385112a21641cc82b50bfd03f61cc889481f302243cc40f3800620c4052866b0732225442b80dd91fa04b4342409d86020c1414180351045008e31d84470811000e001802301ba215c079885d013a1e8c05e87e301fa03e2079c0dd000603cc3d180dd10ae217c05e87e3058204aa079c0dd10ae217c00183d109aa15d409f80bd0fc60b041ca80f309f6218a079c0dd10ae217c011800301e621643d180bd0fc60b041c2841b13020e941db80bb07de0974138413f81e6216416a87e300de008c001834b0462208c03d84cf017620ec1c283a110c104ae01185fd01f1047600e89d681e7000c07980dd0f4503ce01180f301f3192c41140f390be037442b82a9017a1f8c2fe84cf11da23f206ec0dd06e6008c2ec40dd81e6217406e885910be16643f182b501e621742cc87e30046075c41180390bfa13542ba80f906d202e207cc85f0f8e000a079c0dd10b2217c011806f055e03cc2b384d301f2216c08e88230bfa052208ec313046103ce06e885910be0abc00183d1017a1f8c04380f3068a208c18085fd023713542ba83a5072903e642f82af03f103760a48023000603e442e82cd090e17641b8811b1342037208dc2cd066201bc1aa40f981f2208c01c8023000603f4180830510b6269c44e845310c60b3c2ec828503520f2207ec85f058e17f426c856b00f6000c1e8834481f3217c01181d710ba03e43f18087058e047407940f9807201bc168804a81e7008c0eb885d00de08c442f800307a2021c163809281230a9416887e3010e05a2011c09110ae008c41180fd107603e441a810d000603a41e880bd0fc60074041811f0a0a134c01f80d18582217a048c023104603f441d80f9106a0434074800300de024418d80d101e6041e2cc87e281e721641e88083023e141428384d301e6211435e80fb856a217a079c6eb0dda214a048c023104603f441d80f9106a0434074800307a22174045811f0a0a134c04880bd0fc61b844ab409180de02443c787e28123008c41180fd107603e441a810d00060f44074885d0116047c28284d30122255a049c30106890246018885c8047000c07483d10046215c05e87e3012220ec049885d0062031e03d85fd02be13544308507050d024e049883501f6024441d80bd0fc6008c42b800310be01ec07483d100de031c0688859056a17f426884d509ba141c08f8711021e218442a83330f921a9406fc85109da214a068c2cd1141031e00b807b0e621ccc180831900a60f8427088610a0e1c42049c091107602f43f1801700f6013400183b901d20f4403780d103ee041c28285030942134c26e85fd00a60a94180825f05310246095800280e321743f18031858e217a011c02300f601f404887e28047217c0118149106a000c1e882c10bfa135428381f70235008e07480f31076008c42c82a9027e0c04184830710ba216c05e87e3052621841d181d8804703cc41d802301d2000c1e880310602014c2708507023e0444084403181e620ec01180e900060f44018805309b613842a28507023e044443086e9126e216a018c309060e217442d833101d201bc37480f310c220ec149815106a9000e00182a500e2037c42b8031012603a406383010622208c09fc0230292049e2fe807b0d5d031e038813f0061024e018807100de024c1888230812705240388031065e000c0638981054a208c2fe84d109ba01bc4228357060219d411a818f078a214a018c85f0126208c063864b006202f406f800305c6024c41187e310ae03a407e883b052604261c28860812702f406f80030fc6215c42d82a50bfa0c1c2678545126d00c605e87e310b601c400182a505a62164049800301be215c05e87e3003a0a9401880fd01f220ec41a808313ae043448140318062031c05c40df80e201bc06f830b024d037e0018071059a216416d87e3054a216c06f810901f2024a084c1d70127024c41140df800601c405d883b106a0434166885905b61f8c04182a5123901c642e885f028202ec05e885d1076022c0a688610212215c00182a50fc605540b888230bfa057c26c856b01be01c442d4171811601bc1188169860204741a241558fc6217441d814d10c2042442b8003054a03a40af81551045057e04580170bfa134426a84dd0a0e014c41381f7060206520aac0e90fc60534430885f10ba03e441a810d0a72141c1c2821710b1053642f885d029a03a405e87e3017620ec0888694829b053408d4153859e218a0a6c85d0116217c1e9810910ae000c152806f017a1f8c0a6834506021cd441185fd0082133a0a6c08b023b16942b3410990be2174084886107a602ec41d80bd0fc618ec14984d901d215ac04e858a8213096400180bd023902760378301061208c44114003813a000c06ec439080e218a001c0a7018e027442f88b3000611041c44003831210ec001809d02a6100c42b885f0fc60b04491843f0cea208c0cf843310a6) (ReplayFast.packedGroup 6 0x20c4052857111b21a1407580ae80c301c4411803d0052217c001883100de2164030806706020c44189885d0102215a030c85f10b2000c4188041106a0294038882301d203740918856807b00cc4308041106a01c4411885f05ce01bc3f1803d10ba0cbc188856d10b20ad403080e913a203ca030c0031062075c1d2885706d6049447e4033800620c4038882310be01b418083110626217442b80330fc618ec26885490dc6056a019c06d00e2208c189885706222174180885f000620c4019808110b100ce0368071104600cc0308063000620c442f831310ae0dac012831110ba0ae426483150602010441a80a5011e211406386850b9213e416b854d10c6101413540c790ba031c3ac80e4818f000c41880eb1076211442f885706d613240378863083219ec20284fb0cd1023e0368071104600cc031831110ba01bc497859d02f2214a019c00300e2208c03683130992215c0378831008220d4052830106222174019806501d2031c41d885f0d0a13dc26a863b01f900ce001883110be0dac01282b9005200cc3f188450c7613442a4834704d501b6036800f06b901b60478857066e000c4188041106a0294038882310be01bc03380e90d0a13c426080c710760bec1cc80db00da08bc07ec0c10fc5031e001883110be010441a80a50d0a13d4086828d027e2172047c0710246208a040c08f0dc501060388823008221844af80f510760e8c19b88f910ae020442e885f018e0c0426682b9000620c41b580250486094c132885901bf152c2b38672818f01c4411885f01022174020886112be03d441d83d907460cdc47c88570572000c418836b0efe1ba412182b710b10106040885d00e2208c42f80c701be03d441d808b07a6044408f80410a01037e063807110460b9c040885d007a217c00188310dea0c4c42b84c906d616da063c07110460b9c040885d007a217c1e98003106203a437a83010626215c012836b0572031c1a285670a9615cc135836f072d031e040885d05ce00f404580af818220ea01ec7e3010e00f2040c06f00e2208c188832f09e601c4411808110c20c44197885f01ea20ec17c83d5000620c4121824d04a6215c42c836b05520ada040c3a3041d01c6001883100de0134040883b01e201c40038861015e20d448483a312be050407382010e0a1792057c0811076000c41880f1000e217c052810d027e13d4342812b10ae140c44a88f307bd020642f8003106203043f1807b015e216415a85fd010220d4077823b01be001c07e8856810303043f1885f015e216415a85fd099e23b4173808110c20e8c063889511fa215a063c2e70182020408d8860815f0b9c060808110c21f8c42f80af106a031c08dc00701d2257a063c3e3079d02be129807b000620c4077823b02aa052442b407185ce02040018831003e217c037807d022203c41ea869d000e047c180812d0a0a215c48c88fd10b20b5403840818fc601ec01e4071866a0d5201ec85b10be00f442e83d30fc60b1c0018831003200fc26c856b068a0c0408d405388a6054a01ec85f0fc601bc197803d06ae000c418801900de1cc4399830106220c34185830f1046215c160812701d203c441d8137044a12c442a403d87a2217c00188310fc6006401e84d50aea014c3e0885680a71f8c0018831003201bc0c384e310c60b3414a8858805f0624422819110a601340c781b500de0742003c15f000e00ec01787e300a6214c2d181890309014e0178071005e02bc0c487e302be000c4188053014a20d442e8081003e049c2fe8301060a134c42d824d093a2184063883b045a215408b8920805f057c003885d00de18fc0bf4007809a01bc42280070312063c0c888a310a5001e42e8081000620c400f805109be24640af8151005e014c003806f00960a94168829110b105460a880af8fc601c44a0405382be21740018831003e217c0b4824d02e2014c3f181270bfa250418084d1031223640578369031a054401d816705061034172418d800620c400f885d02be217c0b4817100a61f8c0938301135506160c6894b10a105460c4804d00de0544451818e80a7057c037878f00a50606126879f1139014e42e815f10be05a40b880031062007c0298301030202bc27c8577115221841e98390830321740b4815f049a014c180802f06d20a0c16e817f88a6218a029c85d10b2057c42f816902e202040018831003e014c0bdc52309bd05c6157814910b105a642f815f10ba000c418801f00de216c18281690fc605c4152821482e3057c0018831003e217442f885b060a05a43f1806f0e4e1e3c42c4169858e049a0afc85d10ae057c15c885e82bf217442b80031062217c03cc59f09be13d4040836b0d0a001c03c4155800620c400f85fd024e0c0444e849d0732037c41a41518fc62114131885282470c4c03787350006251c03783130e6a05441d9812282a301bc0018151006a0c4c12682890e6a22b40aa81230896000c1b283a908661de407a83f5019d055618988a8818f000c41880f107ae031a0a8c3130e6a251c3d0414d855e217a0a4c2a500de053410a8148829b0a94126806f029a22741cf815109c621720a8c33d054a000c0388789005e0a0a0a6c2a500de0c2c10a807082931f8c0a482a5029a0c2c038414d849a01bc44e85df0d021d8c2c78283050212a442e803b117a)) (q (ReplayFast.packedGroup 6 0x4e316889a800f0014216844f0bd500160e781c502c6264c0f288488007001c00f800310ae0b34029885c8007001c15280031062008c3f18019000a13440214005800620c442f836b00461f8c019885b048e007c0038019054a040c42e82d310c60ab44228005107601bc2a488d904ca0c041838823135a03a407a80670d09001e01187e3000e215c068800710ae007c019885b000620c4037885f0f260dac0098301004a0c0c0d3885c804b0c0424383a50c9d004e00180071062215c42f836b004600cc42d802f10c2091c3f18019000a20ec13285470a9a151426c82eb0fb217f41cc883512c2208a003c029000e009442e803310b6007c12580230fc6217c163802f10c20f4c3228013118e0272017c385003d00a601187e3004a2174043801f000620c400c830110be0b1c01f84d90ad60d141e98108800f0094019800310621b240148823000e03a407780c88053000c01483d1004a2174019885b000a20ec41887310e660c8401780e901fe03d41f2883509222182017c3d100461f8c01880128053009442e801f049600cc42d80030b6a121c04e83a50cc1009600f806f06620d54399873100de007c0128823066200cc42d80051076000c418831706320e141c18861074e0d641e883e7005220d407b80e280530294077846c804b0c6c4504023800a02ba00fc0051076030442c87e301f6000c41880190066216c42c870d0e71004e002883b0066216c00188310032021c011803f10ae13642b5834506020c142d08822800b001400f885d07ae022c0888003106224844a48689125203a407588350052009442b824b00de007c01e8823004a215c01a806503120384009815903ce07c409c817310a100a600f885d10b2053401981f910b50096012801f007a208c002885d07ae00cc42d802308690096002801f10ba0f5c045803310b6000c41882a50052215c012824706060d142b3854b0d22217a014c02910b20a9400f803d1046001442e83d70222000c418806f05a21f8c017809100c100a6152801f007a208c002885d07ae022c088803310b601bc124806910ae217c14785551232141c2b380290a7101a6019885b0492001400f885d07ae022c181834511d6159a030c0e90e690106183893c803f00cc42d801f10ae001408880031062217c1b5806d0fc6010441a8061073201a4071895b00e20aa442c863310be007c42b803310b6000c418836b000a010441a8069022201b43f180610732038c073895b00e20afc4318201023214dc3824071800a217c1ea8649090e070c298864e80d300cc42d801f10ae0014088806d0fc6000c418836b048e0a9416a82ef10b1018600f8857000a217c001883106d60f54030856f00d20a941c8406990be01842b78003106200cc42d8005003e215c1b583d5048e01bc14b83910af60aa42ae885905d60cc43a04061800a15e414b4041814a03ac1cd8685128617da00fc01f0b321f8c42f800502220f5424a402f8032275c2c6898a803f000c41880e901e2075c41140058082215408780031062001442b80611046007c03e803d005e0594083402f90be218401780690fc500be0308823007a000c418807d00822154087885f10c20e1442c82b31292218c26e85d1005e184a030c00510ae218403787310e6601c4152806110ba0ccc22281d706360202038c04110aa043c001883100e21f8c00c808302c901c600288570082215442f886100de1cc4399807110ba0ccc22281d706360b6c040c207033a0f841a94071821e01bc04583d9073a1a242b5802981d2024c39a40058066216c42f804110aa043c03687e3000620c40028029104601f418387cd129100a61528932800b217c0208855021e01b43f1800310620dac12c8861000a022c03e808910ba208c42980290a6e06b443180710a8e23b4155885905aa186c18e884508320df41f540718066216c123800310620dac012826904ca101418081d510890016019885b021e01b43f18247000620c41b58025124225242ad84f50a9624a4280826506020c1c41180290dea188c074818901f21a144298005114e05d4428406d8582020c481811c808304640018041019d019e05288348083019c430806f00820ccc3e486a50066216c428885700de214c03682df0ba221143da8521098a1d0449b406d90a6115443140678082041c430885f00ce01a615a815a80cf020c001883100322184037804106661f2442889d709a21374033882301e20144276818910a606e43604067899e1464269808300de0ccc3e4885104121114352818910a624840bb87b5021a053a020c85f0066216c001883100de217401e808b07b2208c02087e30032008c16389d710ae133c26c8457006a14642b58853012601a445381d503122144422813d02e9010642f885d10c200cc42d80031062019c42c804110ae0c0c06f806c80832174229886305ba0102036c3030dc5010601e804080cf01bc19c807703720392030c85f055e056a020c933104500f6001883101e2001a019c00300e2208c01e802900c200cc42b831305a20602019c06701d201841298335007a010441a803310c204540018831014a01c4411885f0d0a13c426080db07320bdc188885d051a02ba033c071104600f4014803310c2010441a885f000620c4037806706220c4c42e885705720f4c1b583910006) (ReplayFast.packedGroup 6 0x742298772803f00ec27e401d803e009c011801c804f007400f82cd085626d200fc06f003b118c00e833100d9007602e8033054a00ac00e807701020b64013801f010a020c01c84cf008500e647688f500721c544898716810b0a9404284cf11da23d404482a5007323ec01c831f0e6d007e00e80330056017403b808105b2009c00f814b1201021600589d70cee1bda041c09f0f91007e0df82d9054a002c25384a3035602142678083054a275c00584a508ee11d425186770dee1d5c00f8992810b002c25384a303560b6415288ed011202143a8831f0ea502261528723063e1c82042c8ed054a002c042876b063e1d9a042c2a508ee11d4042818b007e135c29381c7043a0012040c2a500161dec39682e30f86021400d803f099e23b439c875b0f9501de02e8033054a00ac00e800b05a60b343bd872d004e021401f84cf09a223d426e88fb0e9201dc0b7875e80ef06fc396800b0ef6129c251814b00ee027c04a871303661b443d783f101da1bc203dc72d00161dec23b84a708ea128c0d986d113260e94180823480bb172c05f86928067007423b847508721ab439687d5006601ea01cc8fb0e7500ae00e803900ba0a9401586870e5a1c8c16c80270e420204041c00b0cee1c6a015c02b00ba1ab401c869f05b21a6c1228697054a118c1488919070e002c347808301ae1a0c05d85ca81070ccc25284790946043c08986830cfe027c44b83e307460d5c2e586c3065500ae02e82a50072002c23b84a7093611d400d80890ed61e5c042803f099e135c47a852711f61cec0b780830ea61efc0dd8229047a00ac38140898072017404482d91369022600d805d054a002c0448767010a224a044c24500ff006c152854f00870a94021405d8072007423b84750bf2017403f84390fa901fe2fc800b08ee11e403d868f0d2e1a7c154869b05020c6c1808679004201fc0c884ef021e045c34186310d5101ee2fc800b08ee11e416082b50f4a1dac140831b06020364363405d8d0e1c8c15a872a807300e423b84750df500e635687d5053e00ce25284a70936128c2fc803300f600e402e80a88107045c2cb402b847e0624002402780561a6c013868680470a7c21582e2803b020c00e80bf08ea11dc00e81630312002c253849b0946022436d81e50186087411e852500461b62044c01d08ee058c06181890016129c24d84750946079410e823d004601743a285250eed020e00e86a7017e16f2037c47708ea101a00ec01d00de1e0203dc47708f20b342a1406f8076002c23b84a708f2128c0b181ed0e0e0a2418d806e803b055c005847708ea1d84349801d00f61e5421c82d3054a1e0c33b8081899e23b418f407b80161d8422c852c80eb0eac305403385960b043d8402b803a006c390401f84ae0e92005c47708c211d4005801f097a270a00fc4770016058c00f847508f2118c019807513260e941b7847f0c0e1644015865b054a0a7c4d785e70782132c259838b06b608443dd866f0d4d01d603a871c806711dc23a842b080e01e40db8342805711dc23a85f90872101c1c687d48017002c00cc0c50b99002e040807b003e072423b84a708ea128c2318083005626bc4e3800b1176233c0cc866d01620ba403180e3003200ca041c637003d020600f847708ea10e431b8461010101ee00f847708c211d403d84390c6e0206151842280f7007c0e5807b074a0724473836f08ee11e401588bb08420fda03dc47708c211d41ee89c280f311dc23084750856109c203402b803e1184231802a80eb02fc36b401f803e01d425184a708ea11dc23081b9038206644e1401f88ea07943be84a508ee1184253845f0936128c2988401003e22ec4e1407588ea079423b81630e3a0f0c3de820b0ef9014e2288220807b26a401e89268013011c25c825b00a603340ea800880e30f2c31b406b80fe06440e34057871a18aa027c4410c39004e27d8012808f0edc0358006808304cc1b18376805718dc35d89ae80170d9414d83cd070d0026225806b05f9000e05e8003008e002c04b88410132026c49988330012028c41688330c261384283887310ea14e4088838510ed002e4378003013621cc43a82af0bf10026434882d03120644472894b1099000e0258215005621b4419807110ee000c4378875048a0dac15482ef01822102001c07110ee012c0158015042a24cc00480e900050026060886d106621d41b5882d1082028c08883d5127a1b4c02083010dde1b540c48871113a0cc424583af009d000e038804b03060054007893300ae002443a884d105a000c005886910ee0304420811107aa1b4c1e285b280e301c410a886d10ea0aa42fc4071870a21ba02bc0e900ea012c0158833042a21b40c1884d002a24cc416807110de01e4439832f10e20c1c03d84df129e015c11a8841031221a409481cc80f7246447e887480f30854436804b005620cc499882d054e01e443a407190da20b419a833110e221cc37782470b3e136c2a282ec80df25440d9406d86660e1a034c4250d89019e0a186aa80cb1c64046807f0fb901862ca84fb08fd014e1dc8642807b055c05381df074900d61fc841c80671f4c06a403181961b72017c1e30385000603d87cf000100a632683a4804b0edc25a4023917622640d5401f895e11940fa4019894e11940fd400788ee17ba002c007000a))) (q (q (ReplayFast.packedGroup 5 0x8340ed4019800214c41d284490c3e04bc234846708d611cc13e82f28027000c1d284c309f6004c30483670b75004e2fc838d0c11000e0018530801713ec493400380260e9400f800b000600642fc838f0902164c29583bb0585007e005836f0c1d00661b783f68007231c0058003050211ec2fc83510872006415d40038bf2002c0748189043a11ec031812902fa1eac02b8003080e10e405f87e5105a210400b845d0d31002e00583a5003b000409784b903fe0f6c294400b800213ec25c820306de00741d2844d00162224162860d08fe249c2c9852b0a76237405389730b8500761b785d48007032c20384390005006627d80c5000500562218585041a0af429981dd0a7a24b40f5400b80020092002c4fb0079000600c8005003a002c23b847500020054347874b0e5e02b448988f5099e0114152842f08721dea00ac4750002001400e800b08ee129c251801f02c6160409c8023015a00543a1816d11ea133c02282a5085e10e43e84015801602b401385f908b6128c00584a708ee058c2c08139001a06bc0f68045099e23d40b68014804f11dc23a82a508720412011c01d006500561528749002a1cdc31d84cf11da26dc14f873a802b11dc23c85ab0ba619f439d873f00c625d405c85590db2136429740018946008c4a684a5003a0514383803b065a00dc00a847702c60624005865d004e019401984a3094a0cb423b847908ae1b2c3d486df05e20a9401f800109ae03c42938223038d009e00587730d1e1afc3b381310c75008e002800b003e008c03c877a8047002c00f871b000a1cbc09d868f003a02b423a847708720a9435e84cf11ea05b200fc01d0066001400e801f08ae1d0a00fc475003e006c00e847711f6144447a84dd099e19dc152842f008610e43e8807b0c76131c3d8401f803a115c3944005804e007401980230072010c00f8027003a00140154043803a11dc23a82a508720402002c47508ee001410e816308ae1edc394801b0cee133c26b88ed0a4e1ce403587c50ba61b2a015c039004e007422b802b0f6d00e60138023003a107c22b87d0803f009c00e801f0067115c351401f804e007400f84570f6d007e013801d08ee118423a842308720a9400f802b08ae009a015c00b015a1bfc3d4401f8016129c251801f0366174c22b87290f8a006c3c28676804f002c00e80230d1e1dec20f876b0ee600ac35f80270e36007400587730d1e1dac15885f905c2174c3b7824900fd00ae0058773010e009c38d801b056211dc2538475094601340d98993074a0c040158193113500ae0bd8054804f002c23b801f00ce058c3b386bf031201a2011c00b08aa) (ReplayFast.packedGroup 4 0x7c003825b08d2119c23581d908e608ac219401f8036179c059802f074a01d430b401b854a0f44074821d0046048428284d312ae03a41e8821d004604842828919096e070c1dc86670bce04bc15284b9004a007c062801b05a61f9c39c86570fd10096152812f09720ee42cc875b04c20b343fa87390fed008e0e183b90cce12e40978023004a166413087e0804b03143ef40238972179c15280b3025e0ee40c4820501d2087406989410022001c011881d001e068c41b86291079008e0748189054a25041dc810b04c20a2440f81ed034620e4314883e8037062442187ef128205ac417801b001e213a00fc5bf0f6601243464019897204bc1dc80710199000600081fc8023000445b400f80020692006c00f0026003401680030a62058406286650c360de4020400f8026003401680030bf200441fe814702ba10c4025807301360d8417f85830a35003600189c10bf20034007838f0c21003e2d38012801b14c400083b50006004c006840f097204d42ee81fd0b6a0f2c1aa80a1119a08da006c7a3001a0d442fc82a103410036006801300060d7c1ba8497086600040b0814705150036001800d001e09fc05a401380060e940098019005202dc13d401980060e9400983bf00be13ec2fc801900b6015c24185930a62081423e804f0252)) (q (ReplayFast.packedGroup 3 0xc02383a4800300041b78004800303a400040058c1e16e400280070c09002e2f0806105e9000e00180098bce0e92000c5310b76000430840078156002a000c02f01660054000801d000e000c127400780020054059801d050212e4017812f07720f440c4820501d20874203843910861ecc09080110a0a140c26984dd000e1884417807d00a2008400b884f00621fba003c7b31266003c0d187ef109e259c4354001802a12e409783b90896001c02f825b00020eb4004805904360d541f4401584da00bc1dc8667069e0d242f38019003613ec0c486170bd2005430140198426006200dc3b90cce179c25c801b04b2) (q (ReplayFast.packedGroup 2 0x55c002800280030024000843d000d00261a680078652000a000c0350001000e00185ec800b014c29640038a6a000630c8003093e0004225860904ee0032000c001071612042ca80050c0212fa002c0010b36127c001805f0b75000e1a686cc80030004298800b001217e4009843102ae26a2000c5310002) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17744 : (runProg 6 (evenMask 217) (s17744,get4 s17744 0) p17744).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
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
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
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
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h55 h56 h63 h64 h75 h76 h84 h90 h107 h108 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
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
  have u119 := (R u55 Z2825 55)
  have u53 := (R u63 (R u56 (R u55 Z2827 55) 56) 63)
  have u51 := (R u63 (R u56 (R u55 Z2830 55) 56) 63)
  have u39 := (R u63 (R u56 (R u55 Z2833 55) 56) 63)
  have u23 := (R u63 (R u56 (R u55 Z2834 55) 56) 63)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4173 u20 20) u53 53) u84 84) u117 117)
  have u67 := (R (R (R (R Z4174 u20 20) u53 53) u84 84) u117 117)
  have u5 := (R (R (R (R Z4175 u20 20) u53 53) u84 84) u117 117)
  have u69 := (R (R (R (R Z4176 u20 20) u53 53) u84 84) u117 117)
  have u26 := (R (R (R (R (R Z5084 u20 20) u53 53) u84 84) u90 90) u117 117)
  have u27 := (R (R (R (R (R Z5098 u20 20) u53 53) u84 84) u91 91) u117 117)
  have u115 := (R (R (R (R (R Z5183 u20 20) u51 51) u53 53) u84 84) u117 117)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u123 := (R u121 (R u115 (R u107 Z3058 107) 115) 121)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s17744 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z6886,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u126 Z1536 126),(R u121 (R u115 Z2548 115) 121),(R (R (R (R Z5144 u20 20) u53 53) u84 84) u117 117)⟩,⟨⟨(R u7 Z338 7),(R Z7813 u108 108),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1759,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),Z5968⟩,⟨Z693,Z1924,Z3469,Z6318⟩,⟨(R (R Z1072 u69 69) u117 117),(R u107 (R u75 Z2228 75) 107),Z3757,(R Z6538 u28 28)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6957,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u115 Z2655 115),Z5256⟩,⟨(R u71 Z370 71),(R u115 (R u107 Z1805 107) 115),(R u126 Z3203 126),Z6008⟩,⟨(R Z781 u12 12),Z1969,Z3525,Z6370⟩,⟨Z1115,Z2334,Z3873,Z6592⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R Z7451 u28 28),(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,Z1658,(R u62 (R u56 Z2787 56) 62),(R (R Z5582 u53 53) u117 117)⟩,⟨(R u76 (R u75 Z577 75) 76),Z1833,Z3322,Z6060⟩,⟨(R u1 Z830 1),(R u56 Z2044 56),Z3615,Z6428⟩,⟨(R Z1177 u119 119),Z2401,Z4966,Z6644⟩⟩,⟨⟨⟨Z292,(R Z7594 u28 28),Z292,Z292⟩,Z1726,(R u121 Z2951 121),(R (R Z5748 u53 53) u117 117)⟩,⟨(R (R (R Z646 u69 69) u73 73) u79 79),(R Z1866 u108 108),Z3376,(R Z6156 u108 108)⟩,⟨(R (R Z911 u84 84) u90 90),(R u121 Z2115 121),Z3670,(R Z6494 u28 28)⟩,⟨(R (R (R u27 (R (R Z1365 u11 11) u25 25) 27) u28 28) u59 59),Z2488,(R (R Z5066 u20 20) u84 84),Z6791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6890,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1553,Z2589,(R (R (R (R Z5153 u20 20) u53 53) u84 84) u117 117)⟩,⟨(R u7 Z342 7),Z1763,(R (R Z3121 u108 108) u123 123),Z5976⟩,⟨Z703,Z1937,Z3475,Z6330⟩,⟨Z1076,Z2253,Z3823,(R Z6548 u28 28)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6990,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1638,(R (R (R u115 Z2665 115) u119 119) u123 123),(R (R Z5294 u53 53) u117 117)⟩,⟨(R u26 Z446 26),Z1820,(R u126 Z3207 126),Z6018⟩,⟨(R u76 Z796 76),Z1974,Z3563,Z6382⟩,⟨Z1123,Z2344,Z3877,Z6610⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z7512 u28 28),(R u76 Z182 76),(R u76 Z182 76)⟩,(R u1 Z1672 1),(R u126 Z2815 126),Z5665⟩,⟨(R u76 Z584 76),Z1837,Z3337,Z6076⟩,⟨(R u65 Z847 65),Z2061,Z3633,Z6442⟩,⟨Z1210,(R u107 Z2428 107),Z4992,Z6664⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z7695 u28 28),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1736,(R u121 Z2959 121),Z5777⟩,⟨Z652,Z1876,Z3385,Z6236⟩,⟨(R (R Z916 u84 84) u90 90),Z2136,Z3692,Z6504⟩,⟨Z1461,Z2500,(R (R Z5113 u20 20) u84 84),Z6857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6894,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u63 (R u27 Z1572 27) 63),Z2607,(R (R (R (R Z5174 u20 20) u53 53) u84 84) u117 117)⟩,⟨(R u71 Z362 71),(R (R (R Z1788 u3 3) u39 39) u51 51),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u58 58) u61 61) 62) u64 64),Z5988⟩,⟨(R u7 Z714 7),Z1954,Z3500,Z6340⟩,⟨Z1088,(R (R Z2264 u12 12) u43 43),Z3858,(R Z6558 u28 28)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7097 u28 28),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1643,(R u56 Z2683 56),Z5513⟩,⟨(R u76 Z477 76),Z1825,(R u63 (R u55 Z3231 55) 63),Z6030⟩,⟨(R u76 Z801 76),(R u71 Z2010 71),Z3572,(R Z6410 u28 28)⟩,⟨Z1127,(R u126 Z2382 126),Z3881,Z6622⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z7568 u28 28),(R Z268 u5 5),(R Z268 u5 5)⟩,(R u65 Z1695 65),(R u56 (R u55 Z2882 55) 56),(R (R Z5689 u53 53) u117 117)⟩,⟨Z599,Z1848,Z3352,Z6094⟩,⟨(R u65 Z854 65),(R Z2077 u120 120),Z3644,Z6462⟩,⟨(R (R Z1231 u84 84) u120 120),Z2454,(R (R Z5032 u53 53) u117 117),Z6682⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z7757 u28 28),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1746,(R u121 Z2963 121),(R (R Z5833 u53 53) u117 117)⟩,⟨Z663,(R (R (R Z1897 u5 5) u39 39) u53 53),Z3412,Z6286⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z2171,Z3726,Z6512⟩,⟨Z1487,Z2504,(R (R Z5127 u20 20) u84 84),Z6864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6898,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R (R Z1604 u79 79) u91 91) u127 127),Z2612,(R (R (R (R Z5188 u20 20) u53 53) u84 84) u117 117)⟩,⟨(R u71 Z366 71),(R u107 Z1793 107),(R u126 Z3199 126),Z5996⟩,⟨Z758,Z1962,Z3517,Z6356⟩,⟨Z1106,Z2295,Z3863,Z6576⟩⟩,⟨⟨⟨(R u65 Z70 65),Z7409,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1654,(R (R Z2718 u84 84) u120 120),Z5525⟩,⟨(R (R Z491 u73 73) u90 90),Z1829,(R u126 Z3306 126),Z6048⟩,⟨Z811,(R u71 Z2021 71),Z3589,Z6420⟩,⟨(R u71 Z1163 71),(R u126 Z2390 126),(R (R Z4914 u20 20) u84 84),Z6636⟩⟩,⟨⟨⟨Z287,(R Z7590 u28 28),Z287,Z287⟩,Z1712,(R u56 Z2891 56),Z5715⟩,⟨(R Z620 u5 5),Z1856,Z3359,Z6118⟩,⟨(R u26 Z882 26),(R Z2081 u120 120),Z3651,Z6476⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z2472,(R (R Z5060 u20 20) u84 84),Z6704⟩⟩,⟨⟨⟨Z334,Z7798,Z334,Z334⟩,Z1754,(R u126 (R u121 Z2997 121) 126),Z5954⟩,⟨Z683,(R (R Z1920 u69 69) u117 117),Z3420,Z6308⟩,⟨(R (R (R Z1049 u5 5) u23 23) u53 53),(R Z2186 u108 108),Z3750,Z6524⟩,⟨Z1497,(R u121 (R u115 Z2535 115) 121),(R (R (R (R Z5134 u20 20) u53 53) u84 84) u117 117),(R Z6874 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6887,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u126 Z1541 126),Z2560,(R (R Z5146 u20 20) u84 84)⟩,⟨⟨(R u7 Z339 7),(R Z7823 u108 108),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1760,(R (R (R Z3097 u28 28) u58 58) u64 64),Z5970⟩,⟨Z696,Z1925,Z3470,Z6322⟩,⟨(R (R Z1073 u69 69) u117 117),(R u107 (R u75 Z2230 75) 107),Z3760,(R Z6542 u28 28)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6961 u28 28),(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R u115 Z2660 115) u119 119) u123 123),(R (R Z5264 u53 53) u117 117)⟩,⟨Z386,(R u115 (R u107 Z1808 107) 115),(R u126 Z3204 126),Z6010⟩,⟨(R Z783 u12 12),Z1971,Z3545,Z6374⟩,⟨Z1118,Z2336,Z3874,Z6596⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),Z7466,(R (R (R Z165 u3 3) u12 12) u20 20),(R (R (R Z165 u3 3) u12 12) u20 20)⟩,Z1659,(R u62 Z2789 62),(R (R Z5639 u53 53) u117 117)⟩,⟨(R u76 (R u75 Z578 75) 76),Z1834,Z3326,(R Z6062 u28 28)⟩,⟨(R u65 Z840 65),(R u56 Z2047 56),Z3619,Z6430⟩,⟨Z1182,(R u63 Z2404 63),Z4973,Z6646⟩⟩,⟨⟨⟨Z293,(R Z7595 u28 28),Z293,Z293⟩,Z1729,(R u121 Z2952 121),(R (R Z5764 u53 53) u117 117)⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),(R Z1868 u108 108),Z3380,Z6160⟩,⟨(R (R Z912 u84 84) u90 90),(R u121 Z2117 121),Z3689,(R Z6496 u28 28)⟩,⟨(R u76 Z1439 76),Z2489,(R (R (R (R Z5069 u20 20) u53 53) u84 84) u117 117),(R Z6808 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z6891 u28 28),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R u63 (R u27 Z1560 27) 63),Z2596,(R (R Z5155 u20 20) u84 84)⟩,⟨(R u7 Z343 7),Z1764,(R Z3123 u108 108),Z5980⟩,⟨Z704,Z1951,Z3489,Z6332⟩,⟨Z1077,Z2254,Z3830,(R Z6550 u28 28)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6996 u28 28),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1639,Z2666,Z5296⟩,⟨(R u26 Z459 26),Z1821,(R u126 Z3208 126),Z6020⟩,⟨(R u76 Z797 76),Z1975,Z3564,(R Z6386 u108 108)⟩,⟨Z1124,Z2346,Z3878,(R Z6616 u108 108)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z7520,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,(R u65 Z1689 65),(R u126 Z2816 126),Z5666⟩,⟨(R u76 Z586 76),Z1838,Z3339,Z6082⟩,⟨(R u65 Z849 65),Z2067,Z3635,Z6450⟩,⟨Z1222,(R u107 Z2432 107),Z4995,Z6666⟩⟩,⟨⟨⟨(R Z298 u69 69),Z7710,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1738,(R u121 Z2960 121),(R (R Z5784 u53 53) u117 117)⟩,⟨Z653,(R (R Z1893 u5 5) u39 39),Z3386,(R Z6254 u28 28)⟩,⟨Z917,Z2151,Z3696,Z6506⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),(R Z2501 u108 108),(R (R Z5121 u20 20) u84 84),Z6858⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z6895,(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,Z1581,Z2608,(R (R Z5176 u20 20) u84 84)⟩,⟨(R u71 Z363 71),(R (R (R Z1789 u3 3) u43 43) u51 51),(R u126 Z3195 126),(R Z5990 u28 28)⟩,⟨(R u7 Z719 7),Z1957,Z3501,Z6342⟩,⟨Z1095,(R (R Z2266 u12 12) u43 43),Z3859,(R Z6560 u28 28)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z7135 u28 28),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1649,(R u115 Z2694 115),(R (R Z5517 u53 53) u117 117)⟩,⟨(R u76 Z479 76),Z1826,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z6032⟩,⟨(R u76 Z802 76),(R u71 Z2012 71),Z3574,(R Z6412 u28 28)⟩,⟨Z1128,(R u126 Z2384 126),Z3882,Z6624⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z7578 u28 28),(R Z269 u5 5),(R Z269 u5 5)⟩,(R u65 Z1698 65),(R u56 (R u55 Z2884 55) 56),Z5691⟩,⟨Z606,Z1850,Z3353,Z6108⟩,⟨(R u65 Z856 65),Z2078,Z3645,Z6466⟩,⟨(R (R Z1233 u84 84) u120 120),Z2459,Z5040,(R Z6690 u108 108)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z7761 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1749,(R (R u121 Z2964 121) u123 123),(R (R Z5839 u53 53) u117 117)⟩,⟨Z679,Z1899,Z3413,Z6294⟩,⟨(R (R Z1044 u5 5) u23 23),Z2180,Z3727,Z6514⟩,⟨Z1490,(R Z2505 u108 108),(R (R Z5128 u20 20) u84 84),(R Z6865 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6899,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R (R Z1605 u79 79) u91 91) u127 127),(R u115 Z2642 115),Z5222⟩,⟨(R u71 Z367 71),(R u107 Z1796 107),(R u126 Z3200 126),Z5998⟩,⟨Z761,Z1963,Z3519,Z6358⟩,⟨Z1108,Z2310,Z3864,Z6580⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7413 u28 28),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1655,Z2772,Z5544⟩,⟨(R u76 (R u75 Z573 75) 76),Z1830,(R (R Z3315 u120 120) u127 127),Z6052⟩,⟨(R u1 Z814 1),(R Z2024 u119 119),Z3591,Z6422⟩,⟨(R u71 Z1167 71),(R u126 Z2391 126),(R (R (R (R Z4917 u20 20) u53 53) u84 84) u117 117),(R Z6638 u108 108)⟩⟩,⟨⟨⟨Z288,(R Z7591 u28 28),Z288,Z288⟩,Z1718,(R u56 Z2897 56),Z5736⟩,⟨(R Z621 u5 5),Z1857,Z3372,Z6126⟩,⟨(R Z887 u20 20),(R Z2082 u120 120),Z3661,(R Z6480 u108 108)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R Z2475 u46 46) u64 64),(R (R Z5062 u20 20) u84 84),Z6713⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z7799 u108 108),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1755,Z3071,Z5956⟩,⟨Z684,(R (R Z1921 u69 69) u117 117),Z3441,(R Z6310 u28 28)⟩,⟨Z1054,Z2187,Z3752,Z6526⟩,⟨Z1498,(R u121 Z2541 121),(R (R Z5136 u20 20) u84 84),Z6876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6888,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u126 Z1542 126),Z2576,(R (R Z5150 u20 20) u84 84)⟩,⟨⟨(R u7 Z340 7),(R Z7844 u108 108),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1761,(R (R Z3118 u108 108) u123 123),Z5972⟩,⟨Z701,Z1928,Z3471,Z6324⟩,⟨(R (R Z1074 u69 69) u117 117),(R u107 (R u75 Z2233 75) 107),Z3763,(R Z6544 u28 28)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6980,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1635,(R (R (R u115 Z2661 115) u119 119) u123 123),(R (R Z5273 u53 53) u117 117)⟩,⟨(R u1 Z392 1),Z1818,(R u126 Z3205 126),Z6012⟩,⟨(R Z784 u12 12),Z1972,Z3547,Z6376⟩,⟨Z1119,Z2339,Z3875,Z6602⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u12 12) u20 20),(R Z7491 u28 28),(R (R (R Z166 u3 3) u12 12) u20 20),(R (R (R Z166 u3 3) u12 12) u20 20)⟩,(R u1 Z1663 1),(R u62 Z2790 62),Z5656⟩,⟨(R u76 (R u75 Z580 75) 76),Z1835,Z3328,Z6068⟩,⟨(R u65 Z843 65),(R Z2052 u39 39),Z3620,(R Z6434 u108 108)⟩,⟨(R u56 Z1197 56),(R u63 Z2417 63),(R (R Z4975 u53 53) u117 117),Z6654⟩⟩,⟨⟨⟨(R Z294 u69 69),Z7641,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1734,(R u121 Z2953 121),(R (R Z5770 u53 53) u117 117)⟩,⟨(R (R Z649 u69 69) u79 79),(R Z1869 u108 108),Z3382,Z6162⟩,⟨(R (R Z914 u84 84) u90 90),(R u121 (R u107 Z2121 107) 121),Z3690,Z6500⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z2490,(R (R Z5071 u20 20) u84 84),(R Z6846 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6892,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u63 (R u27 Z1566 27) 63),Z2602,(R (R (R (R Z5168 u20 20) u53 53) u84 84) u117 117)⟩,⟨(R u7 Z344 7),Z1765,(R u126 (R u121 Z3156 121) 126),Z5984⟩,⟨(R u7 Z707 7),Z1952,Z3491,(R Z6334 u108 108)⟩,⟨Z1079,Z2256,Z3833,(R Z6552 u28 28)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6999 u28 28),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1640,(R u56 Z2677 56),(R (R Z5299 u53 53) u117 117)⟩,⟨(R u26 Z460 26),Z1822,(R u126 Z3209 126),Z6022⟩,⟨Z798,Z1976,Z3566,Z6394⟩,⟨Z1125,(R u126 Z2377 126),Z3879,Z6618⟩⟩,⟨⟨⟨Z247,(R Z7529 u28 28),Z247,Z247⟩,(R u65 Z1692 65),(R u126 Z2818 126),(R (R Z5668 u53 53) u117 117)⟩,⟨(R u76 Z589 76),Z1845,Z3341,Z6084⟩,⟨(R u65 Z851 65),Z2069,Z3641,Z6452⟩,⟨(R Z1229 u84 84),(R u107 Z2438 107),Z5000,Z6678⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z7746 u28 28),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1741,(R u121 Z2961 121),(R (R Z5819 u53 53) u117 117)⟩,⟨Z654,(R (R (R Z1894 u5 5) u39 39) u53 53),Z3388,(R Z6256 u28 28)⟩,⟨(R (R (R (R Z940 u3 3) u20 20) u23 23) u51 51),(R (R Z2157 u46 46) u58 58),Z3713,Z6508⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),(R Z2502 u108 108),(R (R (R (R Z5123 u20 20) u53 53) u84 84) u117 117),(R Z6859 u108 108)⟩⟩⟩,⟨⟨⟨⟨Z35,Z6896,Z35,Z35⟩,(R (R (R Z1602 u79 79) u91 91) u127 127),Z2610,(R (R (R (R Z5179 u20 20) u53 53) u84 84) u117 117)⟩,⟨(R u71 Z364 71),(R (R (R (R Z1790 u3 3) u39 39) u43 43) u51 51),(R u126 Z3197 126),(R Z5992 u28 28)⟩,⟨(R u7 Z720 7),Z1960,Z3503,Z6350⟩,⟨Z1103,(R (R Z2267 u12 12) u43 43),Z3860,(R Z6562 u28 28)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z7322 u28 28),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1650,(R u115 Z2695 115),Z5519⟩,⟨(R u76 Z481 76),Z1827,(R u126 Z3302 126),Z6040⟩,⟨(R u76 Z803 76),(R u71 Z2016 71),Z3575,Z6416⟩,⟨(R u71 Z1158 71),(R u126 Z2386 126),Z3883,Z6632⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z7588 u28 28),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u65 Z1704 65),(R u56 (R u55 Z2885 55) 56),(R (R Z5694 u53 53) u117 117)⟩,⟨Z609,Z1851,Z3355,Z6112⟩,⟨Z859,(R Z2079 u120 120),Z3647,Z6468⟩,⟨(R (R Z1234 u84 84) u120 120),Z2461,(R (R Z5043 u53 53) u117 117),(R Z6694 u108 108)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z7764 u28 28) u108 108),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1750,(R u126 (R u121 Z2992 121) 126),Z5841⟩,⟨Z680,Z1902,Z3415,Z6304⟩,⟨(R (R (R Z1046 u5 5) u23 23) u53 53),(R Z2183 u108 108),Z3729,Z6516⟩,⟨Z1495,(R Z2506 u108 108),(R (R Z5131 u20 20) u84 84),Z6867⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6938,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1606,(R u115 Z2643 115),(R (R Z5231 u53 53) u117 117)⟩,⟨(R u71 Z368 71),(R u115 Z1797 115),(R u126 Z3201 126),Z6000⟩,⟨(R Z779 u12 12),Z1965,Z3521,(R Z6362 u28 28)⟩,⟨Z1113,Z2313,Z3866,Z6584⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),Z7436,(R (R (R Z162 u3 3) u12 12) u20 20),(R (R (R Z162 u3 3) u12 12) u20 20)⟩,Z1656,(R u62 (R u56 Z2783 56) 62),Z5545⟩,⟨(R u76 (R u75 Z574 75) 76),Z1831,Z3318,Z6056⟩,⟨(R u1 Z817 1),Z2030,Z3596,Z6424⟩,⟨(R u71 Z1169 71),(R u126 Z2393 126),(R (R Z4919 u20 20) u84 84),(R Z6640 u108 108)⟩⟩,⟨⟨⟨Z290,(R Z7592 u28 28),Z290,Z290⟩,Z1723,(R (R (R (R u57 (R Z2948 u25 25) 57) u58 58) u59 59) u61 61),(R (R Z5739 u53 53) u117 117)⟩,⟨(R Z625 u5 5),Z1860,Z3373,(R Z6130 u28 28)⟩,⟨Z897,Z2083,Z3663,Z6484⟩,⟨(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),(R (R Z2477 u46 46) u64 64),(R (R Z5063 u20 20) u84 84),Z6726⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z7808 u108 108),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1757,(R (R (R Z3092 u58 58) u59 59) u64 64),Z5958⟩,⟨Z689,(R (R Z1922 u69 69) u117 117),Z3443,(R Z6312 u28 28)⟩,⟨Z1060,(R Z2188 u108 108),Z3754,(R Z6534 u28 28)⟩,⟨(R u126 Z1530 126),(R u121 Z2542 121),(R (R Z5138 u20 20) u84 84),(R Z6879 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z6889,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u126 Z1546 126),(R Z2581 u58 58),(R (R Z5151 u20 20) u84 84)⟩,⟨(R u7 Z341 7),Z1762,(R (R Z3120 u108 108) u123 123),Z5974⟩,⟨Z702,Z1931,Z3472,Z6328⟩,⟨(R (R Z1075 u69 69) u117 117),(R (R (R u107 Z2236 107) u108 108) u123 123),Z3780,(R Z6546 u28 28)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6987,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1637,(R (R u115 Z2663 115) u123 123),Z5275⟩,⟨Z440,Z1819,(R u126 Z3206 126),(R Z6014 u108 108)⟩,⟨(R u76 Z795 76),Z1973,Z3550,Z6380⟩,⟨Z1121,Z2342,Z3876,Z6604⟩⟩,⟨⟨⟨(R u76 Z178 76),Z7510,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u1 Z1666 1),(R u62 Z2792 62),Z5661⟩,⟨(R u76 Z583 76),Z1836,Z3333,Z6074⟩,⟨(R u65 Z845 65),Z2057,Z3632,Z6440⟩,⟨(R (R Z1203 u20 20) u23 23),(R (R Z2423 u39 39) u43 43),(R (R Z4987 u53 53) u117 117),(R Z6660 u108 108)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z7650 u28 28),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1735,(R u121 Z2958 121),(R (R Z5775 u53 53) u117 117)⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z1871,Z3384,Z6164⟩,⟨(R Z915 u90 90),(R u121 (R u107 Z2123 107) 121),Z3691,Z6502⟩,⟨Z1447,Z2495,(R (R (R (R Z5111 u20 20) u53 53) u84 84) u117 117),Z6856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6893,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u63 Z1569 63),Z2605,(R (R Z5172 u20 20) u84 84)⟩,⟨(R u71 Z361 71),(R (R (R Z1787 u3 3) u39 39) u43 43),(R u126 (R u121 Z3157 121) 126),Z5986⟩,⟨(R u7 Z713 7),Z1953,Z3498,Z6338⟩,⟨Z1082,Z2259,Z3854,(R (R Z6554 u28 28) u108 108)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7014,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1642,(R u56 Z2678 56),(R (R Z5308 u53 53) u117 117)⟩,⟨(R Z462 u12 12),Z1823,(R u126 Z3210 126),Z6024⟩,⟨Z800,(R u71 Z2007 71),Z3570,Z6406⟩,⟨Z1126,(R u126 Z2380 126),Z3880,Z6620⟩⟩,⟨⟨⟨Z267,Z7544,Z267,Z267⟩,(R u65 Z1694 65),(R u56 (R u55 Z2879 55) 56),Z5670⟩,⟨(R (R u76 Z598 76) u108 108),Z1847,Z3351,Z6092⟩,⟨(R u65 Z853 65),Z2074,Z3642,Z6460⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z2451 u79 79) u127 127),Z5019,Z6680⟩⟩,⟨⟨⟨(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23) u39 39),(R Z7752 u28 28),(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23) u39 39),(R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23) u39 39)⟩,Z1744,(R u121 Z2962 121),(R (R Z5824 u53 53) u117 117)⟩,⟨Z657,(R (R (R Z1895 u5 5) u39 39) u53 53),Z3390,Z6284⟩,⟨(R u115 Z956 115),(R (R Z2161 u46 46) u58 58),Z3725,Z6510⟩,⟨Z1485,(R Z2503 u108 108),(R (R Z5125 u20 20) u84 84),Z6861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6897 u108 108),(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1603 u79 79) u127 127),Z2611,(R (R Z5181 u20 20) u84 84)⟩,⟨(R u71 Z365 71),(R (R (R (R Z1791 u3 3) u39 39) u43 43) u51 51),(R u126 Z3198 126),Z5994⟩,⟨(R u7 Z725 7),Z1961,Z3505,Z6354⟩,⟨Z1105,(R Z2268 u12 12),Z3861,Z6574⟩⟩,⟨⟨⟨(R u65 Z69 65),Z7403,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1653,Z2706,Z5522⟩,⟨Z484,Z1828,(R u126 Z3303 126),Z6044⟩,⟨(R Z808 u79 79),(R u71 Z2018 71),Z3579,Z6418⟩,⟨(R u71 Z1161 71),(R u126 Z2388 126),(R (R Z4911 u20 20) u84 84),Z6634⟩⟩,⟨⟨⟨(R Z272 u5 5),(R Z7589 u28 28),(R Z272 u5 5),(R Z272 u5 5)⟩,Z1706,(R u56 (R u55 Z2888 55) 56),Z5696⟩,⟨Z615,Z1854,Z3357,Z6114⟩,⟨Z864,(R Z2080 u120 120),Z3649,Z6472⟩,⟨(R u121 Z1279 121),Z2463,(R (R Z5052 u53 53) u117 117),Z6702⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R Z7766 u28 28),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,Z1752,(R u126 (R u121 Z2996 121) 126),(R (R Z5858 u53 53) u117 117)⟩,⟨Z681,(R Z1919 u69 69),Z3417,Z6306⟩,⟨(R (R (R Z1047 u5 5) u23 23) u53 53),(R Z2185 u108 108),Z3732,(R Z6518 u108 108)⟩,⟨Z1496,(R u57 Z2515 57),(R (R Z5132 u20 20) u84 84),Z6872⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6944,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1614,(R u115 Z2649 115),Z5251⟩,⟨(R u71 Z369 71),(R u115 (R u107 Z1799 107) 115),(R u126 Z3202 126),Z6002⟩,⟨(R Z780 u12 12),Z1966,Z3524,Z6366⟩,⟨Z1114,Z2330,Z3868,(R Z6588 u108 108)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z7442,(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,Z1657,(R u62 (R u56 Z2786 56) 62),(R (R Z5562 u53 53) u117 117)⟩,⟨(R u76 (R u75 Z575 75) 76),Z1832,Z3319,Z6058⟩,⟨(R u1 Z823 1),(R u56 Z2042 56),Z3613,Z6426⟩,⟨(R u71 Z1172 71),(R u126 Z2394 126),(R (R Z4933 u53 53) u117 117),Z6642⟩⟩,⟨⟨⟨Z291,(R (R Z7593 u28 28) u108 108),Z291,Z291⟩,Z1724,(R u121 Z2950 121),Z5741⟩,⟨Z635,Z1863,Z3375,Z6150⟩,⟨Z909,(R u121 (R u107 Z2112 107) 121),Z3668,Z6486⟩,⟨(R (R (R u27 (R (R Z1364 u11 11) u25 25) 27) u28 28) u59 59),Z2482,(R (R Z5065 u20 20) u84 84),Z6785⟩⟩,⟨⟨⟨(R u7 Z337 7),Z7810,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1758,(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),Z5966⟩,⟨Z692,(R (R Z1923 u69 69) u117 117),Z3445,Z6316⟩,⟨(R Z1070 u69 69),(R u107 Z2226 107),Z3756,(R Z6536 u28 28)⟩,⟨(R u126 Z1535 126),(R u121 (R u115 Z2547 115) 121),(R (R Z5142 u20 20) u84 84),Z6885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17744 ok17744)
