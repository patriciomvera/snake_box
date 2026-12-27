import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s38220 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375425) (lf 6125012663782550487052) (lf 57349)) (node (lf 6375596055) (lf 1035930175722176523) (lf 7453376415266868084784) (lf 6375596055)) (node (lf 12953526449) (lf 1117021358502264872) (lf 12953526449) (lf 12953526449)) (node (lf 1585320401457315872) (lf 954875277900152908) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 9731907717) (lf 3424615) (lf 6051252713483388846100) (lf 9731907717)) (node (lf 94569074278532) (lf 1117009263874179083) (lf 94569074278532) (lf 94569074278532)) (node (lf 15503777987) (lf 1008906378532012084) (lf 15503777987) (lf 15503777987)) (node (lf 131407546245291) (lf 1103478675124649996) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1187857) (lf 1008892084880637959) (lf 6125039693076896153626) (lf 1187857)) (node (lf 97318390243469) (lf 7379517370382741323804) (lf 97318390243469) (lf 97318390243469)) (node (lf 647243) (lf 9150422830154240180278) (lf 647243) (lf 647243)) (node (lf 141303956185273) (lf 134703463465030) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12416458903) (lf 105557411659787) (lf 7305658340891777351716) (lf 12416458903)) (node (lf 11363716796102272647188) (lf 6711312424) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332287332425) (lf 8486511182484352008250) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211543) (lf 6125057697579801018376) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1138821) (lf 3260743) (lf 828752500785184780) (lf 1138821)) (node (lf 53330676293661) (lf 1035933476472012864) (lf 891820484265033796) (lf 53330676293661)) (node (lf 5570650179) (lf 8264961094718503436332) (lf 5570650179) (lf 5570650179)) (node (lf 6913024035) (lf 1008922871475208276) (lf 6913024035) (lf 6913024035))) (node (node (lf 24740957888517) (lf 3482023) (lf 8781415872393642328084) (lf 24740957888517)) (node (lf 1035923583015338118) (lf 1053965465221333003) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128106595147913) (lf 981890277923356724) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449960551) (lf 134700241453078) (lf 7449960551) (lf 7449960551))) (node (node (lf 11879587985) (lf 112155286634507) (lf 7453232287984164061210) (lf 11879587985)) (node (lf 7449468971) (lf 8043645193033766928412) (lf 7449468971) (lf 7449468971)) (node (lf 6510207053) (lf 918834386253217846) (lf 6510207053) (lf 6510207053)) (node (lf 17248936159) (lf 16443572312) (lf 17248936159) (lf 17248936159))) (node (node (lf 50031738707987) (lf 9060515892) (lf 101166076330020) (lf 50031738707987)) (node (lf 100617327796375) (lf 918836583665713192) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610379350219) (lf 8043735284817523802176) (lf 122610379350219) (lf 122610379350219)) (node (lf 3522847) (lf 6494019600652427411464) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409359877) (lf 3424597) (lf 8781442889593360089100) (lf 1409359877)) (node (lf 12953329809) (lf 1008916274136809483) (lf 12953329809) (lf 12953329809)) (node (lf 46734412161093) (lf 8265042159511796252716) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029808136231) (lf 1035951066443448416) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 6346382602072256233604) (lf 3375485) (lf 828747003898052630) (lf 6346382602072256233604)) (node (lf 58827831861283) (lf 1117021358502264843) (lf 58827831861283) (lf 58827831861283)) (node (lf 120410416455883) (lf 1008918473160097844) (lf 120410416455883) (lf 120410416455883)) (node (lf 958563) (lf 134705744969760) (lf 958563) (lf 958563))) (node (node (lf 1220629) (lf 136347495235595) (lf 999900282681540634) (lf 1220629)) (node (lf 4362477615) (lf 8265096193911231774748) (lf 4362477615) (lf 4362477615)) (node (lf 14295916739) (lf 8634085132875273601078) (lf 14295916739) (lf 14295916739)) (node (lf 3260675) (lf 5682263782215928414216) (lf 3260675) (lf 3260675))) (node (node (lf 18143888236565) (lf 900819990360948790) (lf 8781442903887011250214) (lf 18143888236565)) (node (lf 12550824107) (lf 954873077803057192) (lf 12550824107) (lf 12550824107)) (node (lf 15101305045) (lf 1116998268758032448) (lf 15101305045) (lf 15101305045)) (node (lf 3522857) (lf 7453367386077380771848) (lf 3522857) (lf 3522857)))) (node (node (node (lf 11074183301) (lf 3244383) (lf 6493929535256949604372) (lf 11074183301)) (node (lf 12013887651) (lf 1117004865827602443) (lf 12013887651) (lf 12013887651)) (node (lf 7822338331541218279556) (lf 8265123224305089069100) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1071983720075411622) (lf 1103489669972656136) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 81605370723245044590002182) (lf 85770967089180) (lf 8781397859094644441110) (lf 81605370723245044590002182)) (node (lf 1417261) (lf 774704901304713244) (lf 1417261) (lf 1417261)) (node (lf 5167947789) (lf 123152013983796) (lf 5167947789) (lf 5167947789)) (node (lf 134155586912434) (lf 909818392046288934) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 1237015) (lf 1008900880973791243) (lf 7453232291282698944544) (lf 1237015)) (node (lf 3691421747) (lf 918828887084204072) (lf 3691421747) (lf 3691421747)) (node (lf 117112149942421) (lf 8043681238323460374586) (lf 117112149942421) (lf 117112149942421)) (node (lf 3244301) (lf 5903651732698609958920) (lf 3244301) (lf 3244301))) (node (node (lf 88521223348365) (lf 1035927979182309430) (lf 828759099868315690) (lf 88521223348365)) (node (lf 1581239) (lf 116554944118824) (lf 1581239) (lf 1581239)) (node (lf 1843423) (lf 8265123239698251857992) (lf 1843423) (lf 1843423)) (node (lf 3391797) (lf 6493920523659648335884) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548869) (lf 3506497) (lf 7305604284502109274124) (lf 548869)) (node (lf 1319071) (lf 1116994971498381370) (lf 8781560002974881234992) (lf 1319071)) (node (lf 17248559265) (lf 918828887084269612) (lf 17248559265) (lf 17248559265)) (node (lf 123709958095008) (lf 8486484170782192386124) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 1138699) (lf 3391851) (lf 828750302298767380) (lf 1138699)) (node (lf 94569074278532) (lf 119853479051275) (lf 94569074278532) (lf 94569074278532)) (node (lf 4899528773) (lf 1116992771199516724) (lf 4899528773) (lf 4899528773)) (node (lf 131407411765419) (lf 1103512759985618956) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 139277) (lf 1053928081825431563) (lf 7453205266386399789082) (lf 139277)) (node (lf 130303739076749) (lf 819740900799725596) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302214727) (lf 8043645207327418089526) (lf 5302214727) (lf 5302214727)) (node (lf 3113076) (lf 16443572408) (lf 3113076) (lf 3113076))) (node (node (lf 12416360585) (lf 109955995041803) (lf 6494019616045590200356) (lf 12416360585)) (node (lf 65424633159703) (lf 837769590141796392) (lf 65424633159703) (lf 65424633159703)) (node (lf 1549291054346960968) (lf 7527172407557188288576) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3326231) (lf 7305649318299359805448) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1204359) (lf 3195211) (lf 828753600296828940) (lf 1204359)) (node (lf 10625756967207516225552) (lf 1116998269764829248) (lf 1044957172494745668) (lf 10625756967207516225552)) (node (lf 13624713411) (lf 7379535393577343860780) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 1053958868151599188) (lf 15504007363) (lf 15504007363))) (node (node (lf 81000833945388945089052676) (lf 3473779) (lf 792714904183635988) (lf 81000833945388945089052676)) (node (lf 26940786663461) (lf 1117015862219309152) (lf 26940786663461) (lf 26940786663461)) (node (lf 1044945627757707400) (lf 1053947873035026484) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449927727) (lf 765696606900404250) (lf 7449927727) (lf 7449927727))) (node (node (lf 1812111379) (lf 116553870016523) (lf 828755800259641370) (lf 1812111379)) (node (lf 1450159) (lf 9150449837458353291292) (lf 1450159) (lf 1450159)) (node (lf 6510190665) (lf 8265096208204882935862) (lf 6510190665) (lf 6510190665)) (node (lf 17181819102) (lf 5460866824533992112136) (lf 17181819102) (lf 17181819102))) (node (node (lf 85232590957989897410068490) (lf 126450682724363) (lf 8191264186018032074788) (lf 85232590957989897410068490)) (node (lf 16711688377) (lf 102261292744744) (lf 16711688377) (lf 16711688377)) (node (lf 122610245066907) (lf 9150539929242110165056) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277089) (lf 828759097586614280) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2483134469) (lf 3211609) (lf 127555697999884) (lf 2483134469)) (node (lf 8265006124671624773776) (lf 109960491728968) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 55531042021381) (lf 7822338316140471222316) (lf 55531042021381) (lf 55531042021381)) (node (lf 13208400242012120989734) (lf 1117019159478976612) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 7527046286980775231620) (lf 3473789) (lf 7453205264187376533526) (lf 7527046286980775231620)) (node (lf 90068884532267569981440010) (lf 819740897712603164) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 120410416439491) (lf 1117004865827602484) (lf 120410416439491) (lf 120410416439491)) (node (lf 974931) (lf 1103489671851704356) (lf 974931) (lf 974931))) (node (node (lf 46731190509573) (lf 94567328546860) (lf 909811793030365210) (lf 46731190509573)) (node (lf 4362477609) (lf 981870487385358364) (lf 4362477609) (lf 4362477609)) (node (lf 1728659) (lf 1116992771199893558) (lf 1728659) (lf 1728659)) (node (lf 3449251) (lf 7231790284410349322248) (lf 3449251) (lf 3449251))) (node (node (lf 10477894764999764770828) (lf 954863185621057590) (lf 101166210547750) (lf 10477894764999764770828)) (node (lf 846779546229620890) (lf 1035937872303685672) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14832803997) (lf 8043699260418551283784) (lf 14832803997) (lf 14832803997)) (node (lf 3260715) (lf 891787498916200456) (lf 3260715) (lf 3260715)))) (node (node (node (lf 188423) (lf 3408225) (lf 1044917586854330388) (lf 188423)) (node (lf 55528088969251) (lf 981901276328181844) (lf 55528088969251) (lf 55528088969251)) (node (lf 954875284611965060) (lf 9150566939844758159404) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 15638249672) (lf 134705744773128) (lf 15638249672) (lf 15638249672))) (node (node (lf 1433745) (lf 819740897712504843) (lf 765694405930991638) (lf 1433745)) (node (lf 26941055082509) (lf 837755296490618908) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 126450683117620) (lf 112713566560397) (lf 112713566560397)) (node (lf 958549) (lf 1103478677137915946) (lf 958549) (lf 958549))) (node (node (lf 1252030384766599174) (lf 1035922479140667403) (lf 7453277327278972731424) (lf 1252030384766599174)) (node (lf 3959873587) (lf 94564711235624) (lf 3959873587) (lf 3959873587)) (node (lf 1098995421161226388) (lf 8633977048683239768122) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3162383) (lf 6493947543058389352456) (lf 3162383) (lf 3162383))) (node (node (lf 6936696433977169445004) (lf 1116992771199516683) (lf 127555698245674) (lf 6936696433977169445004)) (node (lf 1532087) (lf 1008926169741606952) (lf 1532087) (lf 1532087)) (node (lf 14967070927) (lf 9150566955237920948296) (lf 14967070927) (lf 14967070927)) (node (lf 3522869) (lf 7453151215494289850380) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 155659) (lf 3457347) (lf 6051252709085342334988) (lf 155659)) (node (lf 14966579355) (lf 954868683179196480) (lf 909835988728627270) (lf 14966579355)) (node (lf 141300197630113) (lf 94564711301164) (lf 141300197630113) (lf 141300197630113)) (node (lf 140752589652128) (lf 1035940071327170636) (lf 140752589652128) (lf 140752589652128))) (node (node (lf 614411) (lf 3539307) (lf 6493992585651732906004) (lf 614411)) (node (lf 56628003282983) (lf 1053962168901124186) (lf 56628003282983) (lf 56628003282983)) (node (lf 4899528713) (lf 981886979388424244) (lf 4899528713) (lf 4899528713)) (node (lf 1071986469458493610) (lf 1103475377126588436) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 3288604689) (lf 1116978478823964700) (lf 6493992588950267789338) (lf 3288604689)) (node (lf 8707709976289488486540) (lf 7379535384781250838556) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449731143) (lf 7527172402059630149686) (lf 7449731143) (lf 7449731143)) (node (lf 2105533) (lf 134705745264708) (lf 2105533) (lf 2105533))) (node (node (lf 101165137297544) (lf 116553870114827) (lf 828759099465662500) (lf 101165137297544)) (node (lf 11437512780695877238806) (lf 954863182198259752) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1794139) (lf 900825485301841984) (lf 1794139) (lf 1794139)) (node (lf 3277083) (lf 8781388844198808289288) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335435) (lf 3490125) (lf 6494019602851450667020) (lf 1335435)) (node (lf 123705863954589) (lf 918844284206678088) (lf 1071967769371279434) (lf 123705863954589)) (node (lf 14161600707) (lf 7822284272944942678060) (lf 14161600707) (lf 14161600707)) (node (lf 1053968771877191842) (lf 8486511200076538052698) (lf 1053968771877191842) (lf 1053968771877191842))) (node (node (lf 95117487743109) (lf 3408249) (lf 7453367392674450538516) (lf 95117487743109)) (node (lf 1333091880732508196) (lf 128649974808587) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 50033081294923) (lf 981894675969933364) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943823) (lf 1103473178908606496) (lf 16040943823) (lf 16040943823))) (node (node (lf 10403094675) (lf 123151745089547) (lf 8191120065332397817882) (lf 10403094675)) (node (lf 16040452267) (lf 900805694092541980) (lf 16040452267) (lf 16040452267)) (node (lf 12396644405983100600336) (lf 9150539923744552026166) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 17249018081) (lf 6051162634893771505672) (lf 17249018081) (lf 17249018081))) (node (node (lf 120409073885339) (lf 136347495333899) (lf 828755801064947750) (lf 120409073885339)) (node (lf 172627285393450) (lf 954868679756480552) (lf 172627285393450) (lf 172627285393450)) (node (lf 999920078253867162) (lf 8634058116775067467840) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162407) (lf 1044931879700398088) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630814725) (lf 3359067) (lf 8191264172823892541452) (lf 4630814725)) (node (lf 2886000675) (lf 981896878013235276) (lf 2886000675) (lf 2886000675)) (node (lf 112713432342723) (lf 8486421102795223040044) (lf 112713432342723) (lf 112713432342723)) (node (lf 131407277777063) (lf 1103464381204840456) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 385041) (lf 9060024331) (lf 7231862349700968775702) (lf 385041)) (node (lf 129204227498147) (lf 918820090991149084) (lf 129204227498147) (lf 129204227498147)) (node (lf 8634004080183119200394) (lf 1035944469373550644) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 679987) (lf 134705745002532) (lf 679987) (lf 679987))) (node (node (lf 10182981046450943836164) (lf 900814488306286603) (lf 1071941381092212762) (lf 10182981046450943836164)) (node (lf 106114751783085) (lf 9150593952646429409308) (lf 106114751783085) (lf 106114751783085)) (node (lf 48933972369477) (lf 7822284280641524072506) (lf 48933972369477) (lf 48933972369477)) (node (lf 3178761) (lf 5682272789415183171592) (lf 3178761) (lf 3178761))) (node (node (lf 1279039888305586188) (lf 981884783653765174) (lf 7453367402570055188518) (lf 1279039888305586188)) (node (lf 12953559213) (lf 981896874993221672) (lf 12953559213) (lf 12953559213)) (node (lf 53332690034767) (lf 8633995070778330677320) (lf 53332690034767) (lf 53332690034767)) (node (lf 3440941) (lf 8781559980984648679432) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1237127) (lf 3375461) (lf 6272586620770541846548) (lf 1237127)) (node (lf 55528357437477) (lf 116554944118795) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217785703672605851654) (lf 9150593961442522431532) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076801067) (lf 675616917771436044) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1695883) (lf 837755301926486044) (lf 7453277321781414592534) (lf 1695883)) (node (lf 1351106279510458380) (lf 954848888547082268) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 130305886822541) (lf 1117019159478976564) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121147495) (lf 134702523875376) (lf 8121147495) (lf 8121147495))) (node (node (lf 1237139) (lf 100064618266676) (lf 7453376406470775062560) (lf 1237139)) (node (lf 12282388643) (lf 100059182432296) (lf 12282388643) (lf 12282388643)) (node (lf 14967005335) (lf 8043735281518988918842) (lf 14967005335) (lf 14967005335)) (node (lf 3293455) (lf 693629115311538184) (lf 3293455) (lf 3293455))) (node (node (lf 8117414155484147122316) (lf 954865384644313146) (lf 909820589123387434) (lf 8117414155484147122316)) (node (lf 1499295) (lf 1117012562409111592) (lf 1499295) (lf 1499295)) (node (lf 14967070879) (lf 9150593976835685220424) (lf 14967070879) (lf 14967070879)) (node (lf 3522871) (lf 8781316788803793485836) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 548883) (lf 3342661) (lf 7305631306099873546252) (lf 548883)) (node (lf 1318945) (lf 1008911878707740736) (lf 127556906319946) (lf 1318945)) (node (lf 5033730115) (lf 7084369473998944649260) (lf 5033730115) (lf 5033730115)) (node (lf 6778806339) (lf 8265123246295321624660) (lf 6778806339) (lf 6778806339))) (node (node (lf 1663115) (lf 3375473) (lf 747678907909849108) (lf 1663115)) (node (lf 88859811084653856798556166) (lf 123152013983755) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933166948361) (lf 1116994970222805044) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726061) (lf 134705744871444) (lf 15906726061) (lf 15906726061))) (node (node (lf 10805715085) (lf 100064618266664) (lf 6272640667264605274138) (lf 10805715085)) (node (lf 3288719403) (lf 837755299309240348) (lf 3288719403) (lf 3288719403)) (node (lf 14966972615) (lf 900819987743703094) (lf 14966972615) (lf 14966972615)) (node (lf 1941725) (lf 1103512763877933126) (lf 1941725) (lf 1941725))) (node (node (lf 32437673631771) (lf 119856096297012) (lf 792723700276658212) (lf 32437673631771)) (node (lf 12416639143) (lf 1035927976698888232) (lf 12416639143) (lf 12416639143)) (node (lf 1558297154224275482) (lf 8043699256020504772672) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3440925) (lf 7305658325498614562824) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597603) (lf 3260753) (lf 8781415867995595816972) (lf 1597603)) (node (lf 15100813469) (lf 981894675969933323) (lf 15100813469) (lf 15100813469)) (node (lf 8338874188302428700867) (lf 9150449846254446313516) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1603345245796859940) (lf 1117012562409193562) (lf 1603345245796859940) (lf 1603345245796859940))) (node (node (lf 95118293049477) (lf 3506553) (lf 1071938082557329428) (lf 95118293049477)) (node (lf 32438747504683) (lf 1053968763756265483) (lf 32438747504683) (lf 32438747504683)) (node (lf 58829979607107) (lf 1053952271081603124) (lf 58829979607107) (lf 58829979607107)) (node (lf 1076488969238724782) (lf 1103490771094913056) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 12013723795) (lf 126450682626059) (lf 792718202718519322) (lf 12013723795)) (node (lf 1450033) (lf 8265060165114212745244) (lf 1450033) (lf 1450033)) (node (lf 6107586627) (lf 8634058111277509328950) (lf 6107586627) (lf 6107586627)) (node (lf 3187075) (lf 7453115184498247565320) (lf 3187075) (lf 3187075))) (node (node (lf 8043618172539944263818) (lf 864791193073483830) (lf 7305703377987562766374) (lf 8043618172539944263818)) (node (lf 1414162721943142426) (lf 1035933474257109032) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101305051) (lf 8634085138372831739968) (lf 15101305051) (lf 15101305051)) (node (lf 3309863) (lf 101164197281800) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221568645) (lf 3490139) (lf 5682272796012252938260) (lf 13221568645)) (node (lf 15235063971) (lf 112159514984524) (lf 15235063971) (lf 15235063971)) (node (lf 112713432342661) (lf 954857685714108460) (lf 112713432342661) (lf 112713432342661)) (node (lf 131407143297191) (lf 1103473177297993736) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 385031) (lf 85764591550475) (lf 828753600967917590) (lf 385031)) (node (lf 6862972516324592599178) (lf 85768618180636) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1679437) (lf 119853479051316) (lf 1679437) (lf 1679437)) (node (lf 2007219) (lf 101166210785318) (lf 2007219) (lf 2007219))) (node (node (lf 14295474325) (lf 954857684640038923) (lf 7453223284083444187168) (lf 14295474325)) (node (lf 97318457409680) (lf 94561490010152) (lf 97318457409680) (lf 97318457409680)) (node (lf 12544308436063486623812) (lf 8486367067296275890234) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3293449) (lf 7305586267904576503816) (lf 3293449) (lf 3293449))) (node (node (lf 86322065875085) (lf 100064618643510) (lf 909818390100131878) (lf 86322065875085)) (node (lf 12953542839) (lf 1053954470104891432) (lf 12953542839) (lf 12953542839)) (node (lf 1576312652513787934) (lf 954873078876897352) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3178801) (lf 5903624713299868942348) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9740061023700435124228) (lf 3506533) (lf 7305604288900155785236) (lf 9740061023700435124228)) (node (lf 29140078338053) (lf 1053958868151468043) (lf 29140078338053) (lf 29140078338053)) (node (lf 127007083520195) (lf 900819985864507444) (lf 127007083520195) (lf 127007083520195)) (node (lf 1630363545428901930) (lf 1103472078054785036) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1433759) (lf 954848888546885643) (lf 909828289865531414) (lf 1433759)) (node (lf 97318390292621) (lf 1035913683047710748) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062970472097464460) (lf 7822257256844736544822) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1693419988264583256) (lf 134701986283568) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10805764245) (lf 102258474123275) (lf 8781559994178788212768) (lf 10805764245)) (node (lf 837769598262853778) (lf 112155286732840) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14899888278) (lf 8265123232001670463546) (lf 14899888278) (lf 14899888278)) (node (lf 3227925) (lf 6493974564656153624584) (lf 3227925) (lf 3227925))) (node (node (lf 2214846487) (lf 981886982677020730) (lf 891813893100847152) (lf 2214846487)) (node (lf 21475368992) (lf 1117015860944044072) (lf 21475368992) (lf 21475368992)) (node (lf 6510338137) (lf 8634112164368642523208) (lf 6510338137) (lf 6510338137)) (node (lf 3473723) (lf 6493929530858903093260) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 90117) (lf 3408193) (lf 6272586616372495335436) (lf 90117)) (node (lf 10551960966121102983190) (lf 1053944576715079738) (lf 891809489148756016) (lf 10551960966121102983190)) (node (lf 12953526433) (lf 819749693805723692) (lf 12953526433) (lf 12953526433)) (node (lf 123710025212065) (lf 8486457149184428113996) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 13490004101) (lf 3457383) (lf 6125039689778361270292) (lf 13490004101)) (node (lf 11544076450) (lf 1117009265149542484) (lf 11544076450) (lf 11544076450)) (node (lf 15503843527) (lf 100062269456436) (lf 15503843527) (lf 15503843527)) (node (lf 130307900137643) (lf 134702523580428) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1140957193) (lf 1008892084880637963) (lf 6272613645666841002010) (lf 1140957193)) (node (lf 130304007577765) (lf 7822239228152575868956) (lf 130304007577765) (lf 130304007577765)) (node (lf 647239) (lf 7379562420672666271798) (lf 647239) (lf 647239)) (node (lf 140754200461544) (lf 111063023394890) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 12416376969) (lf 105562444922932) (lf 7453232293481722200100) (lf 12416376969)) (node (lf 1387172460461588500) (lf 126450682724392) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 66526963769429) (lf 9150593969139103825978) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227927) (lf 6272631650169745866760) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1204357) (lf 3293511) (lf 7453223273088327909388) (lf 1204357)) (node (lf 10625612834976808796176) (lf 1035933474257109003) (lf 1044943978355015748) (lf 10625612834976808796176)) (node (lf 6644392003) (lf 819749696892747820) (lf 6644392003) (lf 6644392003)) (node (lf 7181459523) (lf 8486511196778003169364) (lf 7181459523) (lf 7181459523))) (node (node (lf 42334217674757) (lf 3359091) (lf 7231916391796985692180) (lf 42334217674757)) (node (lf 1035927981061849222) (lf 1053965467436007520) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595131529) (lf 1008911876090232884) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960527) (lf 134705744887830) (lf 7449960527) (lf 7449960527))) (node (node (lf 792721505079361672) (lf 112159514787880) (lf 747682206444732442) (lf 792721505079361672)) (node (lf 7449468967) (lf 8265006121918684200988) (lf 7449468967) (lf 7449468967)) (node (lf 6510207049) (lf 8633995060882726027318) (lf 6510207049) (lf 6510207049)) (node (lf 2105583) (lf 134706147213400) (lf 2105583) (lf 2105583))) (node (node (lf 85231410240267290920763402) (lf 6711312395) (lf 127555698196516) (lf 85231410240267290920763402)) (node (lf 828762948696850582) (lf 954865381221548072) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 122610379350171) (lf 8265096213702441074752) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178785) (lf 828755799051681800) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483101701) (lf 3490133) (lf 882806691430170636) (lf 2483101701)) (node (lf 15100813457) (lf 109957874253831) (lf 15100813457) (lf 15100813457)) (node (lf 55530505183301) (lf 900814490185564204) (lf 55530505183301) (lf 55530505183301)) (node (lf 13208400242012121219142) (lf 1053965465221365856) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 7526974222789667537028) (lf 3391869) (lf 7453178242589612261398) (lf 7526974222789667537028)) (node (lf 90067113590792198824411146) (lf 1117021359777448042) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129206509478091) (lf 112156897542196) (lf 129206509478091) (lf 129206509478091)) (node (lf 958547) (lf 1103473179177041956) (lf 958547) (lf 958547))) (node (node (lf 29139004465171) (lf 136348770959400) (lf 1044942876024799258) (lf 29139004465171)) (node (lf 35737416605737) (lf 954848889621086236) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916691) (lf 9150593966940080570422) (lf 14295916691) (lf 14295916691)) (node (lf 3293443) (lf 5903624711100845686792) (lf 3293443) (lf 3293443))) (node (node (lf 18143888236557) (lf 918834388602028086) (lf 882806693175001126) (lf 18143888236557)) (node (lf 12550824091) (lf 981894675969933352) (lf 12550824091) (lf 12550824091)) (node (lf 15101305037) (lf 9150620994035402981440) (lf 15101305037) (lf 15101305037)) (node (lf 3162411) (lf 882780299661443080) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221666949) (lf 3277151) (lf 7231799298206673846292) (lf 13221666949)) (node (lf 15235113123) (lf 1117004867103031372) (lf 15235113123) (lf 15235113123)) (node (lf 918844288368394372) (lf 981879283478380588) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 136904835915977) (lf 1103490769484300296) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1187979) (lf 85765396856843) (lf 6494019608349008805910) (lf 1187979)) (node (lf 26941055131685) (lf 774704904525938716) (lf 26941055131685) (lf 26941055131685)) (node (lf 1495237412451287052) (lf 1035951066443415604) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007157) (lf 1103492970520854566) (lf 2007157) (lf 2007157))) (node (node (lf 30238650327059) (lf 1008900883859898412) (lf 747685504979615776) (lf 30238650327059)) (node (lf 3959857203) (lf 954857684640038952) (lf 3959857203) (lf 3959857203)) (node (lf 121510330671253) (lf 8265042167208377647162) (lf 121510330671253) (lf 121510330671253)) (node (lf 3260685) (lf 6051225685288554807304) (lf 3260685) (lf 3260685))) (node (node (lf 103914654638221) (lf 1053942375476805643) (lf 7453277332776530870314) (lf 103914654638221)) (node (lf 1581231) (lf 1035944469373550632) (lf 1581231) (lf 1581231)) (node (lf 15101321375) (lf 981894676641169480) (lf 15101321375) (lf 15101321375)) (node (lf 3424565) (lf 828743704692031500) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 155655) (lf 3522881) (lf 7453178237092054122508) (lf 155655)) (node (lf 14966595743) (lf 900825487650652224) (lf 1071953475720118320) (lf 14966595743)) (node (lf 106115557105825) (lf 954857684640104492) (lf 106115557105825) (lf 106115557105825)) (node (lf 1153045214564941984) (lf 9150566957436944203852) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 106507) (lf 3441003) (lf 7305631310497920057364) (lf 106507)) (node (lf 11544076420) (lf 119856096378970) (lf 11544076420) (lf 11544076420)) (node (lf 48933166964805) (lf 864793387331960884) (lf 48933166964805) (lf 48933166964805)) (node (lf 129207851638955) (lf 675621315817947156) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 2214731785) (lf 1053928084040663068) (lf 720660608680460314) (lf 2214731785)) (node (lf 6936768500368374268044) (lf 8633895967397272535068) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6375989323) (lf 864791190724673590) (lf 6375989323) (lf 6375989323)) (node (lf 2105589) (lf 1103490773510832196) (lf 2105589) (lf 2105589))) (node (node (lf 12416458889) (lf 112155286732811) (lf 828755800930730020) (lf 12416458889)) (node (lf 1396146124410372118) (lf 864791188308672552) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 1549304248486494280) (lf 7822320312737077985344) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3162395) (lf 7453223270889304653832) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335431) (lf 3375437) (lf 7453232280287582666764) (lf 1335431)) (node (lf 10625756967207516209168) (lf 1116998268757737483) (lf 1071984267817238596) (lf 10625756967207516209168)) (node (lf 14161584323) (lf 9150422824656682041388) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 1117009263874310228) (lf 15504007331) (lf 15504007331))) (node (node (lf 81000834017446539126980612) (lf 3539315) (lf 8781442893991406600212) (lf 81000834017446539126980612)) (node (lf 22542605918217) (lf 126452897726564) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044945627757707400) (lf 1116998268757737524) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 61030076833839) (lf 909811794976522266) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1812127763) (lf 119852807553035) (lf 7231889373497756303386) (lf 1812127763)) (node (lf 16040468655) (lf 7527172387765978988572) (lf 16040468655) (lf 16040468655)) (node (lf 630857) (lf 954863183272247350) (lf 630857) (lf 630857)) (node (lf 2105593) (lf 5534653800828964536328) (lf 2105593) (lf 2105593))) (node (node (lf 102815008792731) (lf 128649974415371) (lf 1044946175230820388) (lf 102815008792731)) (node (lf 136352328261814) (lf 1116994970222805032) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245001371) (lf 8265123235300205346880) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326241) (lf 7305703361494888349704) (lf 3326241) (lf 3326241)))) (node (node (node (lf 4630618117) (lf 3227993) (lf 7453367388276404027404) (lf 4630618117)) (node (lf 1335331) (lf 1035937872303685643) (lf 1335331) (lf 1335331)) (node (lf 97926090784102505085681668) (lf 8043699245025388494892) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407277777123) (lf 1117021358502264932) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 139275) (lf 3506557) (lf 6125057705276382412822) (lf 139275)) (node (lf 102816082665643) (lf 837755296490520604) (lf 102816082665643) (lf 102816082665643)) (node (lf 129206509461699) (lf 981901273039798324) (lf 129206509461699) (lf 129206509461699)) (node (lf 974899) (lf 1103490771363348516) (lf 974899) (lf 974899))) (node (node (lf 46732801187861) (lf 819749699509993516) (lf 8191264180520473935898) (lf 46732801187861)) (node (lf 3288670225) (lf 8486484144393913319452) (lf 3288670225) (lf 3288670225)) (node (lf 14698569923) (lf 9150620988537844842550) (lf 14698569923) (lf 14698569923)) (node (lf 3482023) (lf 7305577260705321746440) (lf 3482023) (lf 3482023))) (node (node (lf 1279039888305635348) (lf 954863182198259723) (lf 999900283486847014) (lf 1279039888305635348)) (node (lf 12953559227) (lf 1053952271081603112) (lf 12953559227) (lf 12953559227)) (node (lf 14832738461) (lf 8265060189303468556360) (lf 14832738461) (lf 14832738461)) (node (lf 3309867) (lf 1044943974328483848) (lf 3309867) (lf 3309867)))) (node (node (node (lf 319495) (lf 3440993) (lf 8781325800401094754324) (lf 319495)) (node (lf 55528894275619) (lf 1008922873824018516) (lf 55528894275619) (lf 55528894275619)) (node (lf 1630279) (lf 1008900881242652716) (lf 1630279) (lf 1630279)) (node (lf 136355080093896) (lf 1103512759717183496) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1695889) (lf 819740903416971292) (lf 8781415873493153955862) (lf 1695889)) (node (lf 11068262641749675245580) (lf 864776894657495068) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121509793849485) (lf 128649974808628) (lf 121509793849485) (lf 121509793849485)) (node (lf 958517) (lf 1103489672254357546) (lf 958517) (lf 958517))) (node (node (lf 1252030385236402182) (lf 1053936877918584843) (lf 909828290536620064) (lf 1252030385236402182)) (node (lf 3959840803) (lf 1035922479140667432) (lf 3959840803) (lf 3959840803)) (node (lf 9003002017000365523092) (lf 9150485882748046737466) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211535) (lf 7231817306008113594376) (lf 3211535) (lf 3211535))) (node (node (lf 8117288054694580748428) (lf 1116992772475125814) (lf 7453367404769078444074) (lf 8117288054694580748428)) (node (lf 1532079) (lf 119853479051304) (lf 1532079) (lf 1532079)) (node (lf 1827035) (lf 1008916274405441608) (lf 1827035) (lf 1827035)) (node (lf 3359031) (lf 666609716570521612) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 286731) (lf 3178821) (lf 6125039685380314759180) (lf 286731)) (node (lf 1302679) (lf 954868679756480523) (lf 108863999901766) (lf 1302679)) (node (lf 9445602263833815416992) (lf 1035922479140732972) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1859683) (lf 1053954470105088076) (lf 1859683) (lf 1859683))) (node (node (lf 1155211) (lf 3162479) (lf 7453223277486374420500) (lf 1155211)) (node (lf 56628540153895) (lf 1117012562409111563) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933166964745) (lf 1008908577555300404) (lf 48933166964745) (lf 48933166964745)) (node (lf 1062978719843958954) (lf 1103478675661520916) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 270353) (lf 94560953106443) (lf 828752501724708890) (lf 270353)) (node (lf 8707709974640019669132) (lf 7822257242551085383708) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893198023) (lf 7822320307239519846454) (lf 13893198023) (lf 13893198023)) (node (lf 2007277) (lf 1103512763743715396) (lf 2007277) (lf 2007277))) (node (node (lf 101165808402568) (lf 116557561364532) (lf 7231916400593078714404) (lf 101165808402568)) (node (lf 1396180759362191382) (lf 981884780365135912) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 52232909840411) (lf 8486403099391829803072) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326235) (lf 6272640657369000624136) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1597579) (lf 3178833) (lf 828755799320117260) (lf 1597579)) (node (lf 123708011454623) (lf 918844280247222283) (lf 123708011454623) (lf 123708011454623)) (node (lf 15235342531) (lf 8043645201829859950636) (lf 15235342531) (lf 15235342531)) (node (lf 1603345245797105732) (lf 9150593986731289870426) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 95118293082253) (lf 3424633) (lf 909808494495481876) (lf 95118293082253)) (node (lf 1333091880732508168) (lf 128652189450340) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 50032947060803) (lf 1008916274136809524) (lf 50032947060803) (lf 50032947060803)) (node (lf 16040943791) (lf 1103478676466827296) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013707411) (lf 9060515880) (lf 8781415875692177211418) (lf 12013707411)) (node (lf 1433767) (lf 8486403079600620503068) (lf 1433767) (lf 1433767)) (node (lf 1728595) (lf 8265123229802647207990) (lf 1728595) (lf 1728595)) (node (lf 17249018049) (lf 6272523563778688778248) (lf 17249018049) (lf 17249018049))) (node (node (lf 120409073868947) (lf 136348770959412) (lf 7453250308979743342630) (lf 120409073868947)) (node (lf 172627285393434) (lf 981890277923356712) (lf 172627285393434) (lf 172627285393434)) (node (lf 999920078253801626) (lf 9150566950839874437184) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3211559) (lf 8781442887394336833544) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9463472261) (lf 3391835) (lf 1044946173620207628) (lf 9463472261)) (node (lf 11208532131) (lf 981896874993221643) (lf 11208532131) (lf 11208532131)) (node (lf 117111478853827) (lf 8633995055385167888428) (lf 117111478853827) (lf 117111478853827)) (node (lf 128108608413863) (lf 1103466580228128776) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 647185) (lf 100064886702087) (lf 7453223278585886048278) (lf 647185)) (node (lf 129205167038635) (lf 954848888546983964) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634058124478226456714) (lf 1053958868151468084) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 13651122103079349665842) (lf 1103512761596231716) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 10182981059645083369476) (lf 918828887084204043) (lf 6125057710773940551712) (lf 10182981059645083369476)) (node (lf 106114751766673) (lf 1035913683048103964) (lf 106114751766673) (lf 106114751766673)) (node (lf 48933972369429) (lf 8043645209526441345082) (lf 48933972369429) (lf 48933972369429)) (node (lf 3211529) (lf 6051207670890045292552) (lf 3211529) (lf 3211529))) (node (node (lf 88521223397525) (lf 1008906381149601846) (lf 882796792335859750) (lf 88521223397525)) (node (lf 12953559197) (lf 1008918473160097832) (lf 12953559197) (lf 12953559197)) (node (lf 1576312652513886286) (lf 9150503904843137646664) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3457325) (lf 127552476348424) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1368199) (lf 3391845) (lf 6493947549655459119124) (lf 1368199)) (node (lf 29139809902597) (lf 116557561495636) (lf 29139809902597) (lf 29139809902597)) (node (lf 12027736542807803314182) (lf 1116987273641754668) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 61030076604459) (lf 693631316280950796) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1302663) (lf 864776894657298443) (lf 792716003695263766) (lf 1302663)) (node (lf 1351104630041640972) (lf 981870486713958428) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1062970472097464516) (lf 1117021358502264884) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8121147447) (lf 1103489672657010736) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302679) (lf 100059182432267) (lf 909815091565248544) (lf 1302679)) (node (lf 12282388627) (lf 102258474123304) (lf 12282388627) (lf 12282388627)) (node (lf 14161600663) (lf 8265096210403906191418) (lf 14161600663) (lf 14161600663)) (node (lf 3326223) (lf 8781343808202534502408) (lf 3326223) (lf 3326223))) (node (node (lf 8117414157133615890572) (lf 954865381221548043) (lf 8191264189316566958122) (lf 8117414157133615890572)) (node (lf 864793395251757214) (lf 123152013983784) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 1827023) (lf 1035937872303915080) (lf 1827023) (lf 1827023)) (node (lf 3359035) (lf 5682272791614206427148) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548899) (lf 3162439) (lf 7453205258689818394636) (lf 548899)) (node (lf 35736342749213) (lf 1008911876090232843) (lf 1071967774337515594) (lf 35736342749213)) (node (lf 5570601027) (lf 7379517379178834346028) (lf 5570601027) (lf 5570601027)) (node (lf 6778806307) (lf 981901273710936148) (lf 6778806307) (lf 6778806307))) (node (node (lf 1155085) (lf 3408241) (lf 6494019607249497178132) (lf 1155085)) (node (lf 88859811120682653817520134) (lf 1035951068658057312) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973286921) (lf 900825483422728244) (lf 5973286921) (lf 5973286921)) (node (lf 15906480301) (lf 1103472078725873686) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879456909) (lf 102263909990440) (lf 6494001596149522546714) (lf 11879456909)) (node (lf 3288719399) (lf 9150422815860589019164) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 8633977046484216512566) (lf 16040714439) (lf 16040714439)) (node (lf 1941693) (lf 134705745313866) (lf 1941693) (lf 1941693))) (node (node (lf 50029859676187) (lf 123154362794036) (lf 1044931881579446308) (lf 50029859676187)) (node (lf 12416639127) (lf 1116992771199516712) (lf 12416639127) (lf 12416639127)) (node (lf 1558297154224209946) (lf 8265060184905422045248) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3473693) (lf 7453232278088559411208) (lf 3473693) (lf 3473693)))) (node (node (node (lf 7158066364012550996100) (lf 3342673) (lf 828759097855049740) (lf 7158066364012550996100)) (node (lf 106113677893777) (lf 981894679258415176) (lf 106113677893777) (lf 106113677893777)) (node (lf 1613893) (lf 7527172396562072010796) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 8634112174264247173210) (lf 1892455) (lf 1892455))) (node (node (lf 112710479093893) (lf 3539321) (lf 6125012669280108625942) (lf 112710479093893)) (node (lf 32438613270563) (lf 1053968765970890854) (lf 32438613270563) (lf 32438613270563)) (node (lf 99739700883462732043010058) (lf 1117002666804314164) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 909361) (lf 909815093511405600) (lf 909361) (lf 909361))) (node (node (lf 12013756563) (lf 126453166161960) (lf 8781442897289941483546) (lf 12013756563)) (node (lf 26941189365801) (lf 918820092602056732) (lf 26941189365801) (lf 26941189365801)) (node (lf 6107586579) (lf 9150566945342316298294) (lf 6107586579) (lf 6107586579)) (node (lf 3195139) (lf 1044912088490803208) (lf 3195139) (lf 3195139))) (node (node (lf 8043618171440365453450) (lf 864791188308672523) (lf 7453277330577507614758) (lf 8043618171440365453450)) (node (lf 12685107379) (lf 1053947873035026472) (lf 12685107379) (lf 12685107379)) (node (lf 14832853205) (lf 9150593972437638709312) (lf 14832853205) (lf 14832853205)) (node (lf 3326247) (lf 127555697967112) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000375941) (lf 3539291) (lf 6051207677487115059220) (lf 10000375941)) (node (lf 11476983971) (lf 1035940071326973963) (lf 11476983971) (lf 11476983971)) (node (lf 117111478853765) (lf 8486457131592242069548) (lf 117111478853765) (lf 117111478853765)) (node (lf 1071984270166999238) (lf 792708309060026376) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 385055) (lf 85771235426332) (lf 7231871356900223533078) (lf 385055)) (node (lf 8633859947400709554314) (lf 1035913683047612444) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5167996997) (lf 1035947767908483124) (lf 5167996997) (lf 5167996997)) (node (lf 1859795) (lf 134702523793446) (lf 1859795) (lf 1859795))) (node (node (lf 14295408773) (lf 954857688331354156) (lf 1044925284241145888) (lf 14295408773)) (node (lf 105564995960976) (lf 819749693805658152) (lf 105564995960976) (lf 105564995960976)) (node (lf 12544308436063486623764) (lf 9150449853951027707962) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3326217) (lf 7453160220494521352200) (lf 3326217) (lf 3326217))) (node (node (lf 121506572230805) (lf 100062269456395) (lf 8191264187117543702566) (lf 121506572230805)) (node (lf 12953542831) (lf 1117004865827602472) (lf 12953542831) (lf 12953542831)) (node (lf 15101321435) (lf 8486457146985404858440) (lf 15101321435) (lf 15101321435)) (node (lf 3211569) (lf 6051198665889813790732) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9740205138888510980100) (lf 3539301) (lf 7453178241490100633620) (lf 9740205138888510980100)) (node (lf 55528894341157) (lf 1053958870366240852) (lf 55528894341157) (lf 55528894341157)) (node (lf 13893181639) (lf 918834384642424884) (lf 13893181639) (lf 13893181639)) (node (lf 1630361895557480490) (lf 1103473177566429196) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1695903) (lf 954848892238331932) (lf 999900282413105174) (lf 1695903)) (node (lf 95119232770189) (lf 1053928081825628188) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854107422429315212) (lf 8043618185729653817398) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 206716307161204) (lf 134705745100848) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10134659209) (lf 102263909990452) (lf 6272640672762163413028) (lf 10134659209)) (node (lf 29140480991253) (lf 116553870114856) (lf 29140480991253) (lf 29140480991253)) (node (lf 14094483606) (lf 981886980059775034) (lf 14094483606) (lf 14094483606)) (node (lf 3277077) (lf 7305631303900850290696) (lf 3277077) (lf 3277077))) (node (node (lf 6375612447) (lf 1008908580172857402) (lf 909828291610361904) (lf 6375612447)) (node (lf 175926222913568) (lf 126450683117608) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332690018337) (lf 9150620998433449492552) (lf 53332690018337) (lf 53332690018337)) (node (lf 3506491) (lf 7453160222693544607756) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 155653) (lf 3440961) (lf 6493947545257412608012) (lf 155653)) (node (lf 10805829787) (lf 1116994971229945914) (lf 909823887658270768) (lf 10805829787)) (node (lf 17248559289) (lf 864785690750517292) (lf 17248559289) (lf 17248559289)) (node (lf 141302345490593) (lf 9150539935839179931724) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 13490069641) (lf 3539303) (lf 6272613642368306118676) (lf 13490069641)) (node (lf 94569074278532) (lf 1008926169741606923) (lf 94569074278532) (lf 94569074278532)) (node (lf 8486430125394151096454) (lf 1035927976698888244) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407411962059) (lf 1103490769752735756) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 2214731789) (lf 85768618082315) (lf 6493974574551758274586) (lf 2214731789)) (node (lf 130304007577741) (lf 8043600157037493141532) (lf 130304007577741) (lf 130304007577741)) (node (lf 778319) (lf 7527136373262611120182) (lf 778319) (lf 778319)) (node (lf 140754200461496) (lf 16443179096) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 10805747849) (lf 109955995041799) (lf 747687704002871332) (lf 10805747849)) (node (lf 1499191) (lf 128649974415400) (lf 1499191) (lf 1499191)) (node (lf 66526426865737) (lf 1116994970223149114) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277079) (lf 6493992579054663139336) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335429) (lf 3342663) (lf 738667310608580620) (lf 1335429)) (node (lf 10625756950164884652048) (lf 1053947873035026443) (lf 1044946177378304068) (lf 10625756950164884652048)) (node (lf 97322144410151951708749891) (lf 8486322023603420708908) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 7181459491) (lf 9150593983432754987092) (lf 7181459491) (lf 7181459491))) (node (node (lf 42334217805837) (lf 3391859) (lf 7305703368091958116372) (lf 42334217805837)) (node (lf 1035927981531652230) (lf 1117015861950873696) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 127556839325892) (lf 105559827677236) (lf 127556839325892) (lf 127556839325892)) (node (lf 7449960495) (lf 1071939182538899478) (lf 7449960495) (lf 7449960495))) (node (node (lf 1204243) (lf 116553870016519) (lf 8781397861293667696666) (lf 1204243)) (node (lf 11879702699) (lf 864776897073512476) (lf 11879702699) (lf 11879702699)) (node (lf 647241) (lf 9150503894947532996662) (lf 647241) (lf 647241)) (node (lf 2105567) (lf 134705745477726) (lf 2105567) (lf 2105567))) (node (node (lf 85232590831888008332066826) (lf 9328951348) (lf 891802892078989348) (lf 85232590831888008332066826)) (node (lf 12953526455) (lf 981886979388424232) (lf 12953526455) (lf 12953526455)) (node (lf 121510733373595) (lf 954868680830386240) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211553) (lf 7305676339897124077576) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630585349) (lf 3539285) (lf 909828289194442764) (lf 4630585349)) (node (lf 15101075617) (lf 109960223293512) (lf 15101075617) (lf 15101075617)) (node (lf 55531042054213) (lf 8633977040986658373676) (lf 55531042054213) (lf 55531042054213)) (node (lf 13208400242012121219110) (lf 1117015860944076896) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 7527046280383705464964) (lf 3416479) (lf 8781343815899115896854) (lf 7527046280383705464964)) (node (lf 90068884478223274941366282) (lf 774704900767809564) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129206375243971) (lf 1035940071326974004) (lf 129206375243971) (lf 129206375243971)) (node (lf 958515) (lf 1103478676735262756) (lf 958515) (lf 958515))) (node (node (lf 46731190509587) (lf 94567060111404) (lf 8781532969282489057306) (lf 46731190509587)) (node (lf 3288703017) (lf 9150539909450900865052) (lf 3288703017) (lf 3288703017)) (node (lf 1794259) (lf 1035927976699265078) (lf 1794259) (lf 1794259)) (node (lf 3318163) (lf 6272559592575707807752) (lf 3318163) (lf 3318163))) (node (node (lf 15944730714125) (lf 918834384642424843) (lf 891813892429758502) (lf 15944730714125)) (node (lf 12550758555) (lf 1008916274136809512) (lf 12550758555) (lf 12550758555)) (node (lf 15101304989) (lf 9150639008433912496192) (lf 15101304989) (lf 15101304989)) (node (lf 3195179) (lf 1044942874816839688) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221798021) (lf 3318163) (lf 7453160227091591118868) (lf 13221798021)) (node (lf 8338730055520019054755) (lf 981901276059746388) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 954873085387358340) (lf 8486484153190006341676) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 136355080093896) (lf 1103492968507588616) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1187975) (lf 85771235524636) (lf 7231889371298733047830) (lf 1187975)) (node (lf 26941055131661) (lf 9150359765465805717532) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793849541) (lf 1053965465221333044) (lf 121509793849541) (lf 121509793849541)) (node (lf 991349) (lf 134705745018918) (lf 991349) (lf 991349))) (node (node (lf 10256632915856606773254) (lf 94567060504620) (lf 1044926383752790048) (lf 10256632915856606773254)) (node (lf 3557187619) (lf 981879282806915112) (lf 3557187619) (lf 3557187619)) (node (lf 1098999269653364932) (lf 900822186766958650) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3293453) (lf 6125012661583527231496) (lf 3293453) (lf 3293453))) (node (node (lf 121506840682637) (lf 1053942377691824182) (lf 792726998811541546) (lf 121506840682637)) (node (lf 1581215) (lf 1053958868151468072) (lf 1581215) (lf 1581215)) (node (lf 15101321423) (lf 8486484168583169130568) (lf 15101321423) (lf 15101321423)) (node (lf 3473717) (lf 7231790286609372577804) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 286727) (lf 3547567) (lf 693631314334793740) (lf 286727)) (node (lf 10671579287) (lf 900825487919087680) (lf 909834889216999492) (lf 10671579287)) (node (lf 106115288670369) (lf 981879282806980652) (lf 106115288670369) (lf 106115288670369)) (node (lf 1153045214564941984) (lf 1008918473428697164) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 221195) (lf 3457387) (lf 7453205263087864905748) (lf 221195)) (node (lf 1368103) (lf 1035947767908483083) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 900822184887795764) (lf 40136939708425) (lf 40136939708425)) (node (lf 1071986469458690250) (lf 1103472078591655956) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 3288473609) (lf 1116978478555529244) (lf 6125057707475405668378) (lf 3288473609)) (node (lf 8707709976289488486564) (lf 9150404801462079504412) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449731147) (lf 8633941017687197483062) (lf 7449731147) (lf 7449731147)) (node (lf 2105581) (lf 134703328460868) (lf 2105581) (lf 2105581))) (node (node (lf 87970997764232) (lf 112159514787892) (lf 7453250307880231714852) (lf 87970997764232)) (node (lf 1396180759362289702) (lf 900819985864507432) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1549304248956297288) (lf 8043681241621995257920) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3195163) (lf 738665111585325064) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597575) (lf 3391821) (lf 747674509863337996) (lf 1597575)) (node (lf 10805829789) (lf 1116998270033264704) (lf 127556637098054) (lf 10805829789)) (node (lf 15235326147) (lf 7379562415175108132908) (lf 15235326147) (lf 15235326147)) (node (lf 15772442819) (lf 9150639019429028773972) (lf 15772442819) (lf 15772442819))) (node (node (lf 81000834017453136398098442) (lf 3252619) (lf 909828289731313684) (lf 81000834017453136398098442)) (node (lf 26940786663433) (lf 126450683117579) (lf 26940786663433) (lf 26940786663433)) (node (lf 127556839325832) (lf 918844280247222324) (lf 127556839325832) (lf 127556839325832)) (node (lf 13503516619794991923246) (lf 134705744920602) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5570256915) (lf 119856096297000) (lf 7453250302382673575962) (lf 5570256915)) (node (lf 11745452199) (lf 8043681221830785957916) (lf 11745452199) (lf 11745452199)) (node (lf 794701) (lf 8486457137089800208438) (lf 794701) (lf 794701)) (node (lf 2105569) (lf 5682227753418909384712) (lf 2105569) (lf 2105569))) (node (node (lf 120407194837147) (lf 128652189450292) (lf 8781559996377811468324) (lf 120407194837147)) (node (lf 1531963) (lf 900825483422728232) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 981890278594658368) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227941) (lf 7453277314084833198088) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483200005) (lf 3277145) (lf 7453376395475658784780) (lf 2483200005)) (node (lf 2617548835) (lf 1117002667811340360) (lf 2617548835) (lf 2617548835)) (node (lf 97926681079912863791333380) (lf 8265060173910305767468) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608643271) (lf 1103458883646619656) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 139271) (lf 3539325) (lf 6272631657866327261206) (lf 139271)) (node (lf 129204361732267) (lf 864776894657396764) (lf 129204361732267) (lf 129204361732267)) (node (lf 129207314800843) (lf 1008922871206674484) (lf 129207314800843) (lf 129207314800843)) (node (lf 811091) (lf 909817292534661156) (lf 811091) (lf 811091))) (node (node (lf 46732801122309) (lf 837764092583575563) (lf 1044946174559731738) (lf 46732801122309)) (node (lf 4362477585) (lf 1008892085149630492) (lf 4362477585) (lf 4362477585)) (node (lf 14698569875) (lf 9150639002936354357302) (lf 14698569875) (lf 14698569875)) (node (lf 3547567) (lf 7453151213295266594824) (lf 3547567) (lf 3547567))) (node (node (lf 1279039888305635340) (lf 954863185889493046) (lf 127555698212902) (lf 1279039888305635340)) (node (lf 12685107373) (lf 1117002666804314152) (lf 12685107373) (lf 12685107373)) (node (lf 8265136760400524181660) (lf 918844281857867848) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3375405) (lf 909801897425715208) (lf 3375405) (lf 3375405)))) (node (node (node (lf 581639) (lf 3490145) (lf 6051225691885624573972) (lf 581639)) (node (lf 29140078370853) (lf 1008922871206674443) (lf 29140078370853) (lf 29140078370853)) (node (lf 56630151028807) (lf 8486511174787770613804) (lf 56630151028807) (lf 56630151028807)) (node (lf 16644907208) (lf 666609718516678668) (lf 16644907208) (lf 16644907208))) (node (node (lf 1302667) (lf 837755301658050588) (lf 7231916392896497319958) (lf 1302667)) (node (lf 1351106279510458404) (lf 900805692213329948) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 130305886871693) (lf 136347495727156) (lf 130305886871693) (lf 130305886871693)) (node (lf 2040053) (lf 909820591069544490) (lf 2040053) (lf 2040053))) (node (node (lf 10256632915856606773254) (lf 1116987273641295883) (lf 127555698163744) (lf 10256632915856606773254)) (node (lf 3959840787) (lf 1053936877918584872) (lf 3959840787) (lf 3959840787)) (node (lf 1098999269653250196) (lf 918836585276473402) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3244303) (lf 7305604282303086018568) (lf 3244303) (lf 3244303))) (node (node (lf 8117414157133615939732) (lf 864793387331960843) (lf 1044942877098541098) (lf 8117414157133615939732)) (node (lf 1532063) (lf 1035947767908483112) (lf 1532063) (lf 1532063)) (node (lf 14967070879) (lf 8486511190180933402696) (lf 14967070879) (lf 14967070879)) (node (lf 3408183) (lf 8191020978444014092300) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548875) (lf 3195205) (lf 6272613637970259607564) (lf 548875)) (node (lf 14966579351) (lf 981890280943468608) (lf 111063023157322) (lf 14966579351)) (node (lf 1597507) (lf 1053936877918650412) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 1117004865827799116) (lf 6913040483) (lf 6913040483))) (node (node (lf 1269899) (lf 3285391) (lf 828753600833699860) (lf 1269899)) (node (lf 56628540203047) (lf 1117012563684425818) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973286981) (lf 102261292744756) (lf 5973286981) (lf 5973286981)) (node (lf 1071985919098699946) (lf 134702523645972) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 401425) (lf 9060122664) (lf 7453223280784909303834) (lf 401425)) (node (lf 8707709976289488437388) (lf 8043618171436002656284) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966972619) (lf 8043681236124437119030) (lf 14966972619) (lf 14966972619)) (node (lf 2007261) (lf 134703462678598) (lf 2007261) (lf 2007261))) (node (node (lf 101165808386184) (lf 119855827861556) (lf 7305703376888051138596) (lf 101165808386184)) (node (lf 11437512780695877238806) (lf 1008906378532012072) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 50033349713947) (lf 8633977051981774651456) (lf 50033349713947) (lf 50033349713947)) (node (lf 3375389) (lf 6494001586253917896712) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335443) (lf 3211601) (lf 7453250294686092181516) (lf 1335443)) (node (lf 10805813393) (lf 954873081225707592) (lf 10805813393) (lf 10805813393)) (node (lf 14161633475) (lf 864785693166534700) (lf 14161633475) (lf 14161633475)) (node (lf 1603345245797105700) (lf 1035947767908565082) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 112710479126669) (lf 3449251) (lf 8191264177221939052564) (lf 112710479126669)) (node (lf 1333091880732491784) (lf 136347495727115) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 58829979623499) (lf 109957874253876) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040911055) (lf 134702523744288) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161191059) (lf 9328951336) (lf 7231916395095520575514) (lf 14161191059)) (node (lf 16040452263) (lf 9150485866255372320796) (lf 16040452263) (lf 16040452263)) (node (lf 6107603027) (lf 981884781036519478) (lf 6107603027) (lf 6107603027)) (node (lf 17248821441) (lf 6493884492663606050824) (lf 17248821441) (lf 17248821441))) (node (node (lf 6862900449933387776138) (lf 837769590141796363) (lf 765703202024013862) (lf 6862900449933387776138)) (node (lf 172627285327898) (lf 1008911876090232872) (lf 172627285327898) (lf 172627285327898)) (node (lf 990912328639266970) (lf 1008911876358930496) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3227943) (lf 891813890416492552) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000343173) (lf 3440987) (lf 8781559983183671934988) (lf 10000343173)) (node (lf 11476967587) (lf 981896878281670732) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289283) (lf 9150503889449974857772) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143526599) (lf 1103469878763061256) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 253963) (lf 136348770959367) (lf 1044925283570057238) (lf 253963)) (node (lf 129205167055019) (lf 981870486713860124) (lf 129205167055019) (lf 129205167055019)) (node (lf 8634058123378647646346) (lf 1117009263874179124) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2007267) (lf 792724801734443046) (lf 2007267) (lf 2007267))) (node (node (lf 10537312403) (lf 918828891312324652) (lf 6272631663363885400096) (lf 10537312403)) (node (lf 864788446912544912) (lf 1053928081826021404) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 46734814781461) (lf 8265006138411358617658) (lf 46734814781461) (lf 46734814781461)) (node (lf 3227913) (lf 6272568599774962565128) (lf 3227913) (lf 3227913))) (node (node (lf 88521223397517) (lf 1008906378532012043) (lf 7453376409769309945894) (lf 88521223397517)) (node (lf 12684992669) (lf 112156897542184) (lf 12684992669) (lf 12684992669)) (node (lf 12913153249393756454942) (lf 8043735289215570313288) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3506477) (lf 5534689831825006821388) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1630343) (lf 3424613) (lf 828747003763834900) (lf 1630343)) (node (lf 55528894308389) (lf 1035944471588290644) (lf 55528894308389) (lf 55528894308389)) (node (lf 12027736546106405347334) (lf 837769590141796404) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1630363545429098570) (lf 1103466580496564236) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1433735) (lf 900805696441352220) (lf 1044931880639922198) (lf 1433735)) (node (lf 1351106279510409228) (lf 1008892084880834588) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 990904631520952460) (lf 7084387493895012302902) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7986798647) (lf 1103490772168654896) (lf 7986798647) (lf 7986798647))) (node (node (lf 1499287) (lf 100064886702132) (lf 8191264183819008819232) (lf 1499287)) (node (lf 12550824099) (lf 105557411659816) (lf 12550824099) (lf 12550824099)) (node (lf 14966907031) (lf 8486457139288823463994) (lf 14966907031) (lf 14966907031)) (node (lf 3178773) (lf 6051252706886319079432) (lf 3178773) (lf 3178773))) (node (node (lf 1302559) (lf 954865384912748602) (lf 8781559999676346351658) (lf 1302559)) (node (lf 1581121) (lf 1035951066443415592) (lf 1581121) (lf 1581121)) (node (lf 1826975) (lf 1053952271081832520) (lf 1826975) (lf 1826975)) (node (lf 3391803) (lf 6124994649384040972300) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 720652912099065868) (lf 77978150488493595035746308)) (node (lf 53328528793629) (lf 105562176782400) (lf 127558248497246) (lf 53328528793629)) (node (lf 5033746499) (lf 7527091331768779194412) (lf 5033746499) (lf 5033746499)) (node (lf 7181492323) (lf 8486484175180238897236) (lf 7181492323) (lf 7181492323))) (node (node (lf 24740957921293) (lf 3441009) (lf 7453250299084138692628) (lf 24740957921293)) (node (lf 88859811120685952352403462) (lf 1035951066443415563) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128106595147973) (lf 918839882200645684) (lf 128106595147973) (lf 128106595147973)) (node (lf 130307833036972) (lf 792716005641420822) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 10805715081) (lf 105557411561483) (lf 828753601236353050) (lf 10805715081)) (node (lf 7449485359) (lf 7379562406379015110684) (lf 7449485359) (lf 7449485359)) (node (lf 16040845519) (lf 9150485880549023481910) (lf 16040845519) (lf 16040845519)) (node (lf 1810621) (lf 1103512764146368586) (lf 1810621) (lf 1810621))) (node (node (lf 50031738724379) (lf 123151745187851) (lf 8781442902787499622436) (lf 50031738724379)) (node (lf 12282388647) (lf 864793387331960872) (lf 12282388647) (lf 12282388647)) (node (lf 1558295504352788506) (lf 918839883811356736) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3490077) (lf 747672310840082440) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1089541) (lf 3375445) (lf 7453277316283856453644) (lf 1089541)) (node (lf 123705863938193) (lf 1008916274136809479) (lf 123705863938193) (lf 123705863938193)) (node (lf 55530505150531) (lf 7822320301741961707564) (lf 55530505150531) (lf 55530505150531)) (node (lf 61029808365607) (lf 9150621008329054142554) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 112711552835717) (lf 3187075) (lf 6272586621870053474326) (lf 112711552835717)) (node (lf 58827831877675) (lf 1117019159478976523) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291179273090748661770) (lf 954875276826345524) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 24696963120) (lf 134700912541728) (lf 24696963120) (lf 24696963120))) (node (node (lf 14161240211) (lf 128652189450280) (lf 909828290133966874) (lf 14161240211)) (node (lf 35737416622121) (lf 8633995046589074866204) (lf 35737416622121) (lf 35737416622121)) (node (lf 1745107) (lf 1008906378800791606) (lf 1745107) (lf 1745107)) (node (lf 3227907) (lf 8781280757807751200776) (lf 3227907) (lf 3227907))) (node (node (lf 8043618172539877081226) (lf 900819985864507399) (lf 792724799788285990) (lf 8043618172539877081226)) (node (lf 12685107371) (lf 1116998268757737512) (lf 12685107371) (lf 12685107371)) (node (lf 14832853197) (lf 1035933474257403968) (lf 14832853197) (lf 14832853197)) (node (lf 3408169) (lf 1071957875511640072) (lf 3408169) (lf 3408169)))) (node (node (node (lf 11074117765) (lf 3162463) (lf 6124994653782087483412) (lf 11074117765)) (node (lf 12013854883) (lf 1053954470104891403) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289221) (lf 8634031084182186917932) (lf 117111747289221) (lf 117111747289221)) (node (lf 1071984270166999206) (lf 1103478674856214536) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 647199) (lf 774704900767711243) (lf 7453232285785140805654) (lf 647199)) (node (lf 8633913991695816810634) (lf 1053928081825529884) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5167996941) (lf 1053962166686400564) (lf 5167996941) (lf 5167996941)) (node (lf 1859763) (lf 1103489671985922086) (lf 1859763) (lf 1859763))) (node (node (lf 117108525670533) (lf 981879282806915083) (lf 6494001599448057430048) (lf 117108525670533)) (node (lf 105564995944592) (lf 864785690750451752) (lf 105564995944592) (lf 105564995944592)) (node (lf 12544308434414017740820) (lf 7527172404258653405242) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3178765) (lf 1044917586049024008) (lf 3178765) (lf 3178765))) (node (node (lf 103914386186381) (lf 100064887078966) (lf 1044946175365038118) (lf 103914386186381)) (node (lf 12953542815) (lf 981901273039798312) (lf 12953542815) (lf 12953542815)) (node (lf 123710025195727) (lf 8634031099575349706824) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309873) (lf 6124985642184786214924) (lf 3309873) (lf 3309873)))) (node (node (node (lf 79791760605864921497911300) (lf 3359079) (lf 693635712381304852) (lf 79791760605864921497911300)) (node (lf 55528894275589) (lf 1117009263874179079) (lf 55528894275589) (lf 55528894275589)) (node (lf 127007486189767) (lf 954863182198259764) (lf 127007486189767) (lf 127007486189767)) (node (lf 13355938164155175485482) (lf 765688910319009804) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1695919) (lf 981870489734168604) (lf 909809594007109654) (lf 1695919)) (node (lf 130303739125901) (lf 1116978477548339228) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062970472097415308) (lf 8264979114614571089974) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1693419988264583256) (lf 1103512762401538096) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12416376981) (lf 105557411659783) (lf 6494001601647080685604) (lf 12416376981)) (node (lf 1387172460461703204) (lf 119852807651368) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14899789974) (lf 9150566947541339553850) (lf 14899789974) (lf 14899789974)) (node (lf 3326229) (lf 7453205256490795139080) (lf 3326229) (lf 3326229))) (node (node (lf 2080595991) (lf 1008908580441292858) (lf 127555698294832) (lf 2080595991)) (node (lf 175926222913568) (lf 136347495727144) (lf 175926222913568) (lf 175926222913568)) (node (lf 6510338081) (lf 9150639012831959007304) (lf 6510338081) (lf 6510338081)) (node (lf 3522875) (lf 8781325796003048243212) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 286725) (lf 3473729) (lf 828747003226963980) (lf 286725)) (node (lf 10805829783) (lf 1116994970222805003) (lf 8191264192615101841456) (lf 10805829783)) (node (lf 12953460897) (lf 900814488306352172) (lf 12953460897) (lf 12953460897)) (node (lf 140752589668572) (lf 981896875664425036) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 900799099506311300) (lf 3359083) (lf 6493974571253223391252) (lf 900799099506311300)) (node (lf 11074289796) (lf 1008926172627337306) (lf 11074289796) (lf 11074289796)) (node (lf 1646665) (lf 1053942375476805684) (lf 1646665) (lf 1646665)) (node (lf 131407411962027) (lf 134705744805900) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 3288473613) (lf 1035913683047514123) (lf 7305631313796454940698) (lf 3288473613)) (node (lf 103915460010125) (lf 8264961085922410414108) (lf 103915460010125) (lf 103915460010125)) (node (lf 909391) (lf 7822284278442500816950) (lf 909391) (lf 909391)) (node (lf 136905574121656) (lf 134705074077790) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 12416458901) (lf 109960223064116) (lf 1044926384021225508) (lf 12416458901)) (node (lf 30239992635415) (lf 136347495333928) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769417) (lf 9150639005135377612858) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293463) (lf 828752500516749320) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597573) (lf 3162443) (lf 1044925282898968588) (lf 1597573)) (node (lf 87046201075363972919820304) (lf 1053947875249963072) (lf 127556502880324) (lf 87046201075363972919820304)) (node (lf 13356277955) (lf 9150404810258172526636) (lf 13356277955) (lf 13356277955)) (node (lf 15772475619) (lf 1035944469373681748) (lf 15772475619) (lf 15772475619))) (node (node (lf 80999653353768227677749252) (lf 3424627) (lf 7453277320681902964756) (lf 80999653353768227677749252)) (node (lf 8486322024707295297670) (lf 1117015860944044043) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 110514207752328) (lf 1035933474257109044) (lf 110514207752328) (lf 110514207752328)) (node (lf 7449927759) (lf 1103469879971020826) (lf 7449927759) (lf 7449927759))) (node (node (lf 1543675923) (lf 116557292929064) (lf 6494019610548032061466) (lf 1543675923)) (node (lf 11879702695) (lf 8486367050803601473564) (lf 11879702695) (lf 11879702695)) (node (lf 794703) (lf 8043735279319965663286) (lf 794703) (lf 794703)) (node (lf 1958111) (lf 134706148212846) (lf 1958111) (lf 1958111))) (node (node (lf 85232590957989897477251082) (lf 126452897726516) (lf 909817290588504100) (lf 85232590957989897477251082)) (node (lf 16711622839) (lf 1008908577555300392) (lf 16711622839) (lf 16711622839)) (node (lf 122610245066955) (lf 8486457142587358347328) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244321) (lf 7453250292487068925960) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1409392645) (lf 3178841) (lf 101164465717260) (lf 1409392645)) (node (lf 123708011454609) (lf 109957874253835) (lf 123708011454609) (lf 123708011454609)) (node (lf 55531042086981) (lf 9150485875051465343020) (lf 55531042086981) (lf 55531042086981)) (node (lf 13208400238163494748198) (lf 9150621011627589025888) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 7527046286980976582794) (lf 3441021) (lf 6493974572352735019030) (lf 7527046286980976582794)) (node (lf 90068884532267570048622602) (lf 85765396955164) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 129207314784459) (lf 1053954470104891444) (lf 129207314784459) (lf 129207314784459)) (node (lf 974947) (lf 134702523777060) (lf 974947) (lf 974947))) (node (node (lf 46732801122323) (lf 94561490010123) (lf 7453376403172240179226) (lf 46732801122323)) (node (lf 4362477613) (lf 8265123215508996046876) (lf 4362477613) (lf 4362477613)) (node (lf 1728707) (lf 1053942375477182518) (lf 1728707) (lf 1728707)) (node (lf 3416479) (lf 6493920521460625080328) (lf 3416479) (lf 3416479))) (node (node (lf 18143888187405) (lf 918834388870463542) (lf 909828290939273254) (lf 18143888187405)) (node (lf 102816351084699) (lf 109957874253864) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832804045) (lf 7822338331533634011208) (lf 14832804045) (lf 14832804045)) (node (lf 3244331) (lf 7453376393276635529224) (lf 3244331) (lf 3244331)))) (node (node (node (lf 73735) (lf 3342687) (lf 675621313871790100) (lf 73735)) (node (lf 1351717) (lf 981901273039798283) (lf 1351717) (lf 1351717)) (node (lf 954875284410613892) (lf 8634058105779951190060) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16644907238) (lf 134699301928968) (lf 16644907238) (lf 16644907238))) (node (node (lf 1302673) (lf 819740903148535836) (lf 7453250300183650320406) (lf 1302673)) (node (lf 24741897609229) (lf 819740897712701468) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871749) (lf 1117015860944044084) (lf 130305886871749) (lf 130305886871749)) (node (lf 958565) (lf 1103512761730449446) (lf 958565) (lf 958565))) (node (node (lf 1252017190627065862) (lf 94564711235595) (lf 7453250305681208459296) (lf 1252017190627065862)) (node (lf 3557187603) (lf 1008900880973791272) (lf 3557187603) (lf 3557187603)) (node (lf 1098999269653364884) (lf 8486403096093294919738) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3326221) (lf 6272586614173472079880) (lf 3326221) (lf 3326221))) (node (node (lf 103914386137229) (lf 1116992772206690358) (lf 909828291207708714) (lf 103914386137229)) (node (lf 12550856879) (lf 1117009263874179112) (lf 12550856879) (lf 12550856879)) (node (lf 15101321375) (lf 8634058121173113978952) (lf 15101321375) (lf 15101321375)) (node (lf 3506485) (lf 7305577262904345001996) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 548871) (lf 3424579) (lf 8781343810401557757964) (lf 548871)) (node (lf 1302683) (lf 918839886428602432) (lf 127556503666756) (lf 1302683)) (node (lf 141300197695649) (lf 1008900880973856812) (lf 141300197695649) (lf 141300197695649)) (node (lf 140752589668512) (lf 9150593979034708475980) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 352267) (lf 3506539) (lf 720657310145576980) (lf 352267)) (node (lf 30239724216359) (lf 1053962166686400523) (lf 30239724216359) (lf 30239724216359)) (node (lf 5973286983) (lf 954865381221548084) (lf 5973286983) (lf 5973286983)) (node (lf 1071986469458690218) (lf 1103473178103300116) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 139273) (lf 1116978477548142603) (lf 6272631660065350516762) (lf 139273)) (node (lf 8707655931444491223180) (lf 7084387479601361141788) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6375989319) (lf 9150449851752004452406) (lf 6375989319) (lf 6375989319)) (node (lf 2105565) (lf 1103503967650562116) (lf 2105565) (lf 2105565))) (node (node (lf 101165808402580) (lf 116557292929076) (lf 765702102512386084) (lf 101165808402580)) (node (lf 1396180759362289686) (lf 918834384642424872) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 12691900407449987481672) (lf 8265042170506912530496) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3244315) (lf 1044925282630533128) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1204363) (lf 3457357) (lf 1044926382410612748) (lf 1204363)) (node (lf 106113677910173) (lf 918844280247222279) (lf 999910174259609674) (lf 106113677910173)) (node (lf 13624729795) (lf 7527136367765052981292) (lf 13624729795) (lf 13624729795)) (node (lf 15772442787) (lf 1008926170010091610) (lf 15772442787) (lf 15772442787))) (node (node (lf 81000834017453136196747268) (lf 3375481) (lf 7305793440084505690132) (lf 81000834017453136196747268)) (node (lf 26940786647049) (lf 126453166162020) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663051) (lf 954873077803057204) (lf 1663051) (lf 1663051)) (node (lf 16040943847) (lf 1103472079396962336) (lf 16040943847) (lf 16040943847))) (node (node (lf 10134659219) (lf 123154362794024) (lf 765696604954247194) (lf 10134659219)) (node (lf 1433771) (lf 8265042150715703230492) (lf 1433771) (lf 1433771)) (node (lf 794697) (lf 8634031089679745056822) (lf 794697) (lf 794697)) (node (lf 2105537) (lf 5903588682303826657288) (lf 2105537) (lf 2105537))) (node (node (lf 102814874558611) (lf 136348502523956) (lf 6494019617145101828134) (lf 102814874558611)) (node (lf 32439015923739) (lf 918839882200645672) (lf 32439015923739) (lf 32439015923739)) (node (lf 999920078253867210) (lf 8486484164185122619456) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3309861) (lf 792708307113869320) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630683653) (lf 3342681) (lf 909804096448970764) (lf 4630683653)) (node (lf 2885984291) (lf 954875280517398604) (lf 2885984291) (lf 2885984291)) (node (lf 97926681115943860034904068) (lf 918828888695078956) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 131407277777095) (lf 1103463281693196296) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 253969) (lf 3383707) (lf 6493992586751244533782) (lf 253969)) (node (lf 102815948431523) (lf 900805692213231644) (lf 102815948431523) (lf 102815948431523)) (node (lf 8043708269824413548682) (lf 116554944118836) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 811059) (lf 134701180977188) (lf 811059) (lf 811059))) (node (node (lf 10182836931262867980292) (lf 864785690750451723) (lf 8781559990880253329434) (lf 10182836931262867980292)) (node (lf 91880723694654925561987088) (lf 8486511165991677591580) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1744981) (lf 7379562422871689527354) (lf 1744981) (lf 1744981)) (node (lf 3383707) (lf 8781316786604770230280) (lf 3383707) (lf 3383707))) (node (node (lf 1279038238836817932) (lf 981884780365135883) (lf 1071957877524906022) (lf 1279038238836817932)) (node (lf 12685107357) (lf 954875276826345512) (lf 12685107357) (lf 12685107357)) (node (lf 1826911) (lf 8486421118188385828936) (lf 1826911) (lf 1826911)) (node (lf 3391789) (lf 8191264170624869285896) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1122439) (lf 3514795) (lf 6125012668180596998164) (lf 1122439)) (node (lf 24741763391493) (lf 116557293060180) (lf 24741763391493) (lf 24741763391493)) (node (lf 12027628456416746422278) (lf 8634085127377715462188) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1925227) (lf 1103463281961631756) (lf 1925227) (lf 1925227))) (node (node (lf 1433739) (lf 837755296490422283) (lf 7305703369191469744150) (lf 1433739)) (node (lf 11068262641749675245580) (lf 918820090991247388) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121509793800333) (lf 1053968763756265524) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007253) (lf 134705745051690) (lf 2007253) (lf 2007253))) (node (node (lf 12282159251) (lf 1116987274916986924) (lf 7453367399271520305184) (lf 12282159251)) (node (lf 12550856883) (lf 1116987273641295912) (lf 12550856883) (lf 12550856883)) (node (lf 14967005383) (lf 9150503897146556252218) (lf 14967005383) (lf 14967005383)) (node (lf 3260687) (lf 7453178234893030866952) (lf 3260687) (lf 3260687))) (node (node (lf 8117414157133615939724) (lf 918836587625283642) (lf 7453376411968333201450) (lf 8117414157133615939724)) (node (lf 1499311) (lf 1053962166686400552) (lf 1499311) (lf 1499311)) (node (lf 14967070927) (lf 8634085142770878251080) (lf 14967070927) (lf 14967070927)) (node (lf 3424567) (lf 1044916486805815308) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 286739) (lf 3227973) (lf 6493974566855176880140) (lf 286739)) (node (lf 1826975) (lf 981890277923356683) (lf 999910180299456586) (lf 1826975)) (node (lf 4765294659) (lf 1116987273641361452) (lf 4765294659) (lf 4765294659)) (node (lf 7181475939) (lf 8634112166567665778764) (lf 7181475939) (lf 7181475939))) (node (node (lf 1400971) (lf 3309935) (lf 7453232284685629177876) (lf 1400971)) (node (lf 88858040197222780681601030) (lf 123154362826848) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4899512329) (lf 1035930175722176564) (lf 4899512329) (lf 4899512329)) (node (lf 15906726093) (lf 1103489670777962516) (lf 15906726093) (lf 15906726093))) (node (node (lf 9731940489) (lf 3489988619) (lf 738675007189975066) (lf 9731940489)) (node (lf 1433647) (lf 8264979100320919928860) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 8265042165009354391606) (lf 16040714443) (lf 16040714443)) (node (lf 2007229) (lf 134705745281094) (lf 2007229) (lf 2007229))) (node (node (lf 1269787) (lf 119852807651339) (lf 7453277329477995986980) (lf 1269787)) (node (lf 12416639155) (lf 100062269456424) (lf 12416639155) (lf 12416639155)) (node (lf 1558297154224275530) (lf 9150485886046581620800) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3391773) (lf 828753600028393480) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597587) (lf 3244369) (lf 765688908372852748) (lf 1597587)) (node (lf 12953329821) (lf 981894678989979720) (lf 12953329821) (lf 12953329821)) (node (lf 15235375299) (lf 8486367059599694495788) (lf 15235375299) (lf 15235375299)) (node (lf 13134604253569890156580) (lf 1053962166686482522) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 112711552868493) (lf 3473785) (lf 8781559987581718446100) (lf 112711552868493)) (node (lf 1400875) (lf 136348770959460) (lf 1400875) (lf 1400875)) (node (lf 58829979639883) (lf 1035937872303685684) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911023) (lf 1103489671583268896) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403111059) (lf 126452897726504) (lf 7453277323980437848090) (lf 10403111059)) (node (lf 1958063) (lf 7822338307344378200092) (lf 1958063) (lf 1958063)) (node (lf 5704933443) (lf 8486484158687564480566) (lf 5704933443) (lf 5704933443)) (node (lf 3162371) (lf 7305541231908302716936) (lf 3162371) (lf 3162371))) (node (node (lf 8043492070650799079562) (lf 837769595577647158) (lf 828759099599880230) (lf 8043492070650799079562)) (node (lf 1414162721943142426) (lf 105559827677224) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 999919527894007962) (lf 8486511185782886891584) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260711) (lf 909828288926007304) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074084997) (lf 3473755) (lf 127552744783884) (lf 11074084997)) (node (lf 12013838499) (lf 112156897542155) (lf 12013838499) (lf 12013838499)) (node (lf 117111747322053) (lf 8043735273822407524396) (lf 117111747322053) (lf 117111747322053)) (node (lf 127008828350631) (lf 1103472077786349576) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 385035) (lf 85770966990876) (lf 6494001593950499291158) (lf 385035)) (node (lf 129205167022243) (lf 1008892084880736284) (lf 129205167022243) (lf 129205167022243)) (node (lf 8634058124478159274122) (lf 1008926169741606964) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007251) (lf 1103478676869480486) (lf 2007251) (lf 2007251))) (node (node (lf 14295408787) (lf 954857688062918700) (lf 6493992592248802672672) (lf 14295408787)) (node (lf 105564995961004) (lf 1116978477548732444) (lf 105564995961004) (lf 105564995961004)) (node (lf 48933972254741) (lf 864793389747929146) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260681) (lf 6493929528659879837704) (lf 3260681) (lf 3260681))) (node (node (lf 103914654638235) (lf 1008906381418037302) (lf 891803991590617126) (lf 103914654638235)) (node (lf 864795044787617948) (lf 1035940071326973992) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 12913153249393756454942) (lf 8265096218100487585864) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522861) (lf 5682263784414951669772) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1122313) (lf 3457381) (lf 7231817312605183361044) (lf 1122313)) (node (lf 55528088969221) (lf 1035944469373550603) (lf 55528088969221) (lf 55528088969221)) (node (lf 13490512067) (lf 864791188308672564) (lf 13490512067) (lf 13490512067)) (node (lf 1630363545429098538) (lf 1103469879031496716) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1695879) (lf 954848891969896476) (lf 8781442895090918227990) (lf 1695879)) (node (lf 97318390292645) (lf 85768618278940) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062962225558880396) (lf 7527109351664846848054) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2039929) (lf 1103492971191943216) (lf 2039929) (lf 2039929))) (node (node (lf 12282159251) (lf 102263641554996) (lf 1044946174962384928) (lf 12282159251)) (node (lf 12550824083) (lf 109955995041832) (lf 12550824083) (lf 12550824083)) (node (lf 14899888326) (lf 9150539925943575281722) (lf 14899888326) (lf 14899888326)) (node (lf 3195157) (lf 6125039683181291503624) (lf 3195157) (lf 3195157))) (node (node (lf 2214846491) (lf 981886979388424203) (lf 882806693846089776) (lf 2214846491)) (node (lf 21475369008) (lf 1053965465221333032) (lf 21475369008) (lf 21475369008)) (node (lf 1843297) (lf 1117002666804543560) (lf 1843297) (lf 1843297)) (node (lf 3440955) (lf 6272568601973985820684) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1106053) (lf 3227975) (lf 6272631652368769122316) (lf 1106053)) (node (lf 53330676293663) (lf 105559827677195) (lf 130857454469230) (lf 53330676293663)) (node (lf 5570617411) (lf 7822239236948668891180) (lf 5570617411) (lf 5570617411)) (node (lf 6913024067) (lf 9150566961834990714964) (lf 6913024067) (lf 6913024067))) (node (node (lf 42334217707533) (lf 3457393) (lf 765693306419363860) (lf 42334217707533)) (node (lf 819750800901554310) (lf 1053965467167572064) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 110514274869385) (lf 954868679756480564) (lf 110514274869385) (lf 110514274869385)) (node (lf 1957999) (lf 909809595953266710) (lf 1957999) (lf 1957999))) (node (node (lf 11879456905) (lf 109960223064104) (lf 7231871359099246788634) (lf 11879456905)) (node (lf 3154468903) (lf 7822284264148849655836) (lf 3154468903) (lf 3154468903)) (node (lf 5302231113) (lf 7822338321638029361206) (lf 5302231113) (lf 5302231113)) (node (lf 1153055660864929980) (lf 134705073340504) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 50031738740763) (lf 123154631229492) (lf 909828290805055524) (lf 50031738740763)) (node (lf 12282388631) (lf 900822184887795752) (lf 12282388631) (lf 12282388631)) (node (lf 12765570287405265141786) (lf 9150503900445091135552) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3522845) (lf 1044926382142177288) (lf 3522845) (lf 3522845)))) (node (node (node (lf 872488965) (lf 3391829) (lf 792710506137124876) (lf 872488965)) (node (lf 123708011454621) (lf 1008916276754251848) (lf 123708011454621) (lf 123708011454621)) (node (lf 55531042021443) (lf 8043681230626878980140) (lf 55531042021443) (lf 55531042021443)) (node (lf 65428391780423) (lf 9150639022727563657306) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 112711552966797) (lf 3219847) (lf 6493947550754970746902) (lf 112711552966797)) (node (lf 58827831894059) (lf 1117019160754192486) (lf 58827831894059) (lf 58827831894059)) (node (lf 99740291233317385855918090) (lf 981896874993221684) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974965) (lf 1103503965234642976) (lf 974965) (lf 974965))) (node (node (lf 7748434236364146507923) (lf 136348502523944) (lf 101165405241370) (lf 7748434236364146507923)) (node (lf 3288719401) (lf 9150503880653881835548) (lf 3288719401) (lf 3288719401)) (node (lf 14698586323) (lf 8486511180285328752694) (lf 14698586323) (lf 14698586323)) (node (lf 3252619) (lf 5534689829625983565832) (lf 3252619) (lf 3252619))) (node (node (lf 1286173) (lf 900819990092513334) (lf 1044931881713664038) (lf 1286173)) (node (lf 12685107355) (lf 918844280247222312) (lf 12685107355) (lf 12685107355)) (node (lf 14832853149) (lf 1053947873035321408) (lf 14832853149) (lf 14832853149)) (node (lf 3457321) (lf 7305793433487435923464) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13221601413) (lf 3211615) (lf 6272568606372032331796) (lf 13221601413)) (node (lf 15235080355) (lf 1053954472319729740) (lf 15235080355) (lf 15235080355)) (node (lf 954875284611965122) (lf 9150539918246993887276) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1044962122311188646) (lf 134702523547656) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 647215) (lf 774704907143184412) (lf 747680007421476886) (lf 647215)) (node (lf 8633913991695749628042) (lf 1116978477548240924) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 42336231399437) (lf 1117012562409111604) (lf 42336231399437) (lf 42336231399437)) (node (lf 1728691) (lf 1103490771497566246) (lf 1728691) (lf 1728691))) (node (node (lf 954848892909928580) (lf 981879286095626284) (lf 828753601639006240) (lf 954848892909928580)) (node (lf 1466419) (lf 900814488306286632) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486509076) (lf 7822320309438543102010) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3195149) (lf 8781325793804024987656) (lf 3195149) (lf 3195149))) (node (node (lf 121506572230797) (lf 1035927976698888203) (lf 8781559997477323096102) (lf 121506572230797)) (node (lf 1581243) (lf 1008922871206674472) (lf 1581243) (lf 1581243)) (node (lf 15101321435) (lf 9150539933640156676168) (lf 15101321435) (lf 15101321435)) (node (lf 3375413) (lf 6272559594774731063308) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9740205152083120300038) (lf 3408231) (lf 8781343814799604269076) (lf 9740205152083120300038)) (node (lf 88255274378863047984037892) (lf 1117009264881107028) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15503794375) (lf 981884780365135924) (lf 15503794375) (lf 15503794375)) (node (lf 131407546245323) (lf 1103475376589717516) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 7600842271574581133446) (lf 981870486713761803) (lf 6051252716781923729434) (lf 7600842271574581133446)) (node (lf 103915728511141) (lf 7084369465202851627036) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695823) (lf 837769592960401462) (lf 1695823) (lf 1695823)) (node (lf 206716307144792) (lf 134703329247300) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 10805764233) (lf 105562176487476) (lf 828753601907441700) (lf 10805764233)) (node (lf 1387172460461703188) (lf 123151745187880) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122059885166742) (lf 1008908577824047162) (lf 122059885166742) (lf 122059885166742)) (node (lf 3162391) (lf 1044923083607244808) (lf 3162391) (lf 3162391))) (node (node (lf 6375596059) (lf 102261292744715) (lf 1071957878195994672) (lf 6375596059)) (node (lf 12953559201) (lf 1117019159478976552) (lf 12953559201) (lf 12953559201)) (node (lf 6510288929) (lf 8043735291414593568844) (lf 6510288929) (lf 6510288929)) (node (lf 3350935) (lf 6051225687487578062860) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p38220 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x140499d53ab8942021a3bdc8950ef54ea640d8750a74f4a4c33053a5863e4b9a9d1c81d105322fc414481f812e0c9407f44d38132134a3b6c0e10ed21db445e88ad0ea2207c03d800908dd135e04c84d6a743125c298539f80fe4e769a08228a73703ac07e8358a73318f49265397807e02aa9cac0eb06b54e4e99f87c6a7231404033841d092211c29c6d38d01c14e3e033849108e94e363b6933f00f94d360338043049e4d3416447738ee603829c5c2e106b1059e0338166a7134cfc41b53878ed20382974d2e90531229646288a50da54e1603382ab008601e298ec06700f64c469888750a5ef042c156831b002d1ee61fa835a802f019c98e88650f720a5c00b800725ed4c7603387590f0e4c729c1c06702d54e060df8224a6ff039c07c835aa6fb0fd49bdc2e106a94de698b8354a6ef105c2819305803a0384982873a8f9721943e5530b812e4c2a40bc8ad102d4dd612a8310904b1ffc412537388020d6a993d32701c14dc602e936f85f64db612a82808ed71dac070530781c24c1c0d1526381c214c49318768a6d7046c1aa5369837e088a9b3d34104454d960338103014e01ec9b1d33f0ec14b7e03992de8587023c161536186860ff23fac8c50fe94d7e3c187a6a6bb22543e4535b82420d6a9acc83b0ffe1d9a9abc7cb10ca1d929aac10106b54d4e08d830106a94cce049811b06024cca9a8c2450c214d3e4598804a69b1f2c00e88650e854d2e1808358a6931bec461c7091162231446147bf8fca22843df52e581c24b9403d52df864e4b7a97cd2f90f8d214e46288528fe70d241fb474f8e9e1fca459c8b511651dc63b880e0907f231441f47d98dd60d8c1bf47c38f861f641a7534786c60df213bc11904ed1dde3bb88bf0ea54b8e08b92e2a6731bac1b19338a68b0b1407093050f894d0e45e87c28f6b22b43da53418f4e4cfe4568754a66b01ac1569334a67b01a40b3416d80d205b299dc11501c14ce61be92c107654cde46787f2a59b1bac1be92cd0df54cd602080788ebf22fc3af524d8da61c2492688a2a5db1b4c9768870a66701740605331811e01ac128931f058a4cbe3d9932d917e1f12995c06b263d4ca60fb81c301c202a4993c769117a1d72971c09300a603023a2c05300aa07c239cc7b10f721ce43a2875110464b8a992c76d01c14b8e971807ca64722b440f53218f722194411531f84a20a6298ec079000a05923edc8bf0fb51cfe39f80e08f0722b43c1473f8f0622b43b6416d81c21db439f878302d91f763a287dca5c700242384277812607849714273917a1dfa137c26f04ee09cc60852fd80d24bf298dc07901c24b969728750a63322543c8531787ea088a98ac1830af54bce97987b0a62707f40b253118e721dfc0b3530f917a1ec23c6c8bf0f194c3604b832f2617095416f481b917a206a984c0e10eda1cfc40f846ea60f1e34982c8bf0ed54c0e39c93018f46089297fc3f509fe088c07092e50f4506e604a81b8a5fb04ac97dc0e10eda4be639f878302cd1e163c288950f6d4bde0b2807925eb1dfc979c8bd0ea14bc63d292ef917e1dda976c8cf11450a2e04b828aa4f7026493d52eb8e8a1ee2444c8c511114ba63dc80e10e8a1dc2145c32f05b90a0e1418025051506f604a81bca5cf094414b41bd826e06f2972c8bd0ed14b8e02d80c0a5c301cc19992df84a60a7a44fc6bd0e971d2c44f48c191821c2296ec11f06b14b6e04a81bca5b311ac2bd47f18dde115c2e385648e9b1d343f852c1a5821fca382c6ef0e094b5e12e825f0dc14a8e1e985cb25454b5637686630e054b4e0ba83a2a5a302d427e52cf833a072a966c8b10fc323143f0474991661d2440283f6a5970ce41fb52c990120fe2400d27d00751d3e3a7880107f14b1e40087eb919e1faa962c22107f14b0e377853d0b9205642b347e38fc60fe43a48804a583233c3ef52bf86fe49fe384927f0fc54af61fc92bb90061d1e3a388c30e114ae61b092b785260e32453c8a70da5210645a884090a321444678794a56b018414252b390b221bc3fd52b1919e2142957c851119e22ba956c7490fde0e3a955d2a50dc14aa63cc92a7916a1f8a952c035006e18c2951c23b016a07ba92bc6d524ad4a861e9871ea53f0cbc16c529d8a6a14ec94dc44b003a204c45e8736a53322cc45a886aa52f095c12a83c8a52b0f2404b8255065e0b6a930c42f24c14a4e04c8513085e135a3ecc8bd0fb14a461e683c8a51f1cbc946c3d10e3d000600480050002140c247846f02ce4a2e4109289912a1e12943c485250b193437052838dce18e4940c70910ea49fe45a88c6a4fb095c12c86e0a4f7145426b52798a3a03fa93bc5c309f149d636d857890bb22f442e527381ca03cc124527198720f346ad526f8dda1c12936c35b24d703e4124526980de047c043526780de128c04352658a62206c931c8bd1065498604c8513099d497e38483f711862314401525d8d361b5c92dc5cb07aa1c7a92cc6d724af0f4c92ac5cb0e3d494e25a92518b2e493e3848851249b233c46046818d020cc416e524b84b60b62924c6e50df618d4923c8b110e72314439524585da490e38487d311422322920c4b50b3948fe09e81b6a47b1b942c386fe8dfb1b9437986fca47715042a1803aa4730da41d8523784b60cb41535235868e0bb237cc6e50df148ce295852f1c1d) (ReplayFast.packedGroup 6 0x14d499a800d0fbe21bc95885d10b2d1f0e04981170f854f8e97c916127c64fb47cd53f9814e4fe43b053eda7da471a9fdc52704514fe699f8078a7db04449f6909702fa43748ec93f50ea24fde24d807ea7eb04ac1398166a7e7109c23253f1849e010c9f7c2c5272601e29f6c067022207dc7708319011e0704094804100f21d443a98757267621bc97787a9034a0544112853527d7174492853e3a5f2458408881f70632023c9f1902b05ca070c8e381830312437484b81e900d2011c46d80a70f861d743b1808510de1ea4567852304494fa634c8310a7cf012412793e5814e4d5e9ab82c4a7c745840498117238e1f0e08881f70632023c0c190dd00d204ac3e192faa7c34ebc16247c38f86085c28291daa73f023c171824f0f614be69cf902b05ca041c97c8f9b007e471c0c0818721ba425c0fe812b27bf0714053876127bb1e0c99e539fa73e49b484b91c7070a0e6c0c590dd1f360434020931325121d5c03d849b23b110b6216842b0dc14f6e02e830909e203129e2c1ff10dd4bd603c92f526254e7e08c8ee325f23e6c9cf82af2306471c8ee8403030e4f6c0f181e5278a476484b805d06120314278869723a215b41a2855718b94f6e201805d0232082406080c304920c2418385c3278b1c7c9d5c70107554e7e9cf91c6a7431cac937539fa5f23e6c086939f030e425a9cfc18126ca43729cbc3f3066e4e1e39685e10e514d96020812903fa01e49a6c751266309cc99e5329871a4c863f587dea5f3062c8e352f78306439a974c1bf01814a769d287b725124c4a943d32108e149b60c391c68ed304543b448cf84024be2466c1ff25f9232e033939e8f630c643d848c980d64ba2463c1052651231629c929c917f01d494348bd811e4d3239cc06d0e7122d608793a0915b022c9b248ab824249b2453c1f92789228603a93aa82cf07e40b3489783f24bda44ac08b272d224e18f933080fb019c03e407980ce01e203dc06700f501fe033807e8c6f1b9c31b41a3811a068a14bc06b052d02ae04580aa815f022c05742c5811e0b120d2c08d034906a604681a888e701b4239447180da11c2053c08b014d12f604884bc88df01b4237447580da11d20d3c08d034d0a6e035829a853b01ac14e429980d60a620b4c06902d105ae034816a82cb01a40b244bb812212ea25fc091097d02a604580a8815b022c05643818dd60e021bfc6eb06fd0e0e37583828abf1ba42af455d8dd215722adc6e90ab50df6375837c8593023c16446fb8dca1bea37fc6e50dfd15663748558858f023c16346398dce18e2319c6e70c6518d63738634911b22d44534743916a1d0a440c8b511011fbe45a87ee90eb22d443a482d918a20b23e7c8c50f9d1e5e46287968e7b22b439e484b915a212a3d6c8ad0f591de6456877890df22f49c34737917a1cda413c8bd1125203645e882684072034101480b901a202a3fec80d0ff91fa640687e88faf20343eb47c1901a1f023cfc80d0f3d21b6437886c90b321bc42c484390de210a418c86f10611e76437879c884b2284212488791422232441c8a1110520be450882e90ef228443b47a1919e1e8243ec8cf110d219e467887c8fff1ffc433484f8ffe213a41dc7ff107520663ff881890cb219444b47af90ca1eba431c89510c5213644a884c8f5322543d4473b917e1cea40ac8bf10291c2646687089153232c38448a391921c22408c8c70e111b4e45586d2901f22a436947a191461b4a212c81108491d0e407842484071e84101401d8e8600723a0c74100391cf639e801c8e771cec00e47378e6e00729b3c10b00ce4d9a9eac06703ee0434156804103824d9a9d2c06b27494c4e095806926254d1e0fb93d4a66b1bac9a3529f812e4a7a98fc06524cd133e04c84ce8193024c06440c58126031214fc073053d134604c84d089ab026426a42a780e60a9a151c07305450a8603982a0854b01cc15242df812e0b7a16cc09705b10b6e04b82da85bb025c16e524b812e492a381c6ed0e05159e37785668d03025c340448580ea1212061c0930185030604980c0818f024c063456d8dde15b22b4c6ef0ad1159637785648ad71bbc2b5408780de021a383c6ed0e0d48fe04a923e836f02540db41b5812a06d20ddc095037549a602b9268a46f01cc91b52e78e5a1c7a3e1c06f09fe03fc19b850723bd1ec63e182c48f170ab408881f704a2023418d806b0252070402093350ea222f439b878b0f6200749ea81a5263e4b9c30f8539075e1bd49265367a6ce01e23aac7c7115a1d540f553d99e9a071479c53d7811e40ac84b82e502520714163879103454f5604681290382068a9cfc5ff09364e7a9e9c62d00751f4e45087d2a7a342b40f5c10d266907a60f5871d03d14f3e9e781c303823fa29e7d01b038a42329e6c69709e51f6e2e892168f8b1f6c3e253cb831241ea9e4c12b275f01a497c477f825607f43a888bd0efe059a9aec12b262307f4086806b26224cd23b4d3af0bfa1da445e87a3068e08a23c8d35d0f214f1e8fd82ad1f6d4cee45e878aa6070444048933b0bfe4c0c3b453c5824e05929e1c3132783046c1ad53bf806e119a9dec13100754eee13a9248a773081c07f53b78072119a9dac17b0af54ece12982868edf11fc2bd40e181c21dbc44a88630ba94ec60378057010d4ebe08a850501c14eb63b780e0a677)) (q (ReplayFast.packedGroup 6 0x3f327e7c7250e3d3f1e128831927c11da6049808f0ed217fc3b8886f0f961e8c162822505c24ba23b4c4ff0a0a140c2838fcf1f8e3f4410b807527c509de0fb8251063209dc08b8f4d038204a4a15916e84ef07dc128806b04ee1da28d6c1f70f8e1f24996878326321ea43b581a5044a17447e787271fa2144499e8fc70aea3d6a3b4c1110632023c8bb82c50ed23f3c39393f4a2ef4cb4a06876a84ef024c0fb82510632060c8bb82c505c20b8c141909321a604a413b51a9a6621dd213bc2e3022201ac18c808f0ed209dc8d48727235945de037811103ee01ac18c808f216b1f2499693190f521dac0fb90b5038204a411281a50ba245dc10b85ff245d45de27f80ff066e141c2ff9230a16b13fc2828507216a42dc10b93e2a2df039c074811103ee01ac18c808f211a0fcc1fa82230f4621bc35d8505281542361c2839b253a3d6a75dc38527ad1f0e0a8877b0e811ec600682510632066415687b10f86406c7be916b05ca041c16287cb0eca062418747c3855a09443e18185030e4f1a3e1c3190f86411485682e5020e071402393e48f870c643e182c50f961d9408a818b25f11f0e172818b1e711ec615682a904a201ac18c808f0f623df48ac916b22ee045c02980870312060c98f84a1211a43248b79171025207f43e147b18f620464154825100d60c6404793c7233e4864029818502fe021c98f90ad21f21284906812903fa48443e1c115009e4dda3d8c187055a09440c581811eb63d3409483190f620d1416247b183fa4eba13bc06b0632023c28392fa83330034128808f0f8604340cc82771d76406c17292bd0f614d76282850726ba4142a18c079007e41129f7c251261e4d0c14b82c9070a0eb41f9427783321f0c086800d04a20c6413b8187208a0b9401f93eea84b218c2ec535d8e4e415213bc1990f86003413b818127260b947f4935d1ff54e4e1288319058a1f1c99f942484ef094418c9045215a0b940f593930589066613b87c3033245ac086917302fa4324a17c12b03fa126ca16d34d00fd50ae1d6879183461e441645429875a068a0ccc2770f863b3475d810d001a09440358319011e423409481eb00821d443a9930f26861cdc977829726560b2430f86f5075e507c0cc886f284f141c28291790e4e45d213bc7c304ee0032a11d27d0511508699f807ca83b146c9e8c427090909de0868251063250749e8827705c20b143e3933f00fe126c90a53d1a83a5084975875927a15086a0e942100ba3b3408c825106320a5c99586f504a201ac18c808f1e0642b409481eb00821d443a9873726864bbc30f82c505920b841d780c1037e507e0a7941f02a15076a10805d021a061c0c0941d25d61d64a11541d9d9a0464128806b0632023c14b932b0dea50943a8875326864bbc16282c905c20ebc06081bf284e04a4020814f0e6e054437593350c3e5072a13c27328324192a12c10d284707ac03f849b21655086766919f1d9a061c0c0909326ba434a766c10d06320b8c9f8475584a201ac18c808f0eaa0b8c8498ecd025207ac02087510ea64c3c9a1873725de0a5c99582c90c3e053c0a886f5075e507e99a941d8a6e1e843ef4755821a094418c93f1058a1d54849541b87e64e7e19b87289777105c23847c3822a003412883190f862eec80d8f7d05ca0b143e58765273e0c3e80d93cf061e42325ddc25106322eec79c82e5058a1f1c3e587830eca4be40bc8f5b283307f4a0ac12b26794be679c93d9061e3d325ddc185031605fc82282e504a20c6416287c70f064be2187c047014d0c2e187871b06151f0e3e18bbb1efa4e7e0c4916a977706140c38fb68f8700343e18f7d04a2503c02981171d76024c18c939f22b2506497180c50b9607b438d941528364cb45dd82c4a82b50545ddc3471776505e14082590d255056037825100d60c640478893058a50543e59416a833094408b806f012601ac18c808f05c2224c162932d0f965064a0dc06b011e07d410b876b0a0a45d2a0cd415282f1dc40fe90c9030645aaa0ac4ff0d4e03fc19b9178a73f4af49cf540f80a6045c04783f50f620b8497180c50b960f4c0f647c3801a1f0ca078fb6a827109c24e8464a82320cc298540f9e9a04a40358319011e06047ad81fd25f65036282850728173f3c3938fd0a80b4a2499e54038d2e1c7a9fac6bb1fa11f0e3e1818b27e950069408636a7eb0b84971823705c6014c08c80c503ca467c9e6c34724324c7c9e68bbaa7c70cdc07f47c3801a094418c82c50f8e1e0c0c590ad025205fc3e190f8a5f342b487c81290f8707f499e400da5f245849f187c31f36471c08893f52056003417281c3007e05f405390dd0ec204aca0153f58f863e6c157918302220c649fa93ab85c20a0a202c40527554fd68e39401280a425c0be90dd23b207dc9fa87a3281317fc1125405a3065004a0291d8a80f4ac42cb5405825201740fb940526860b141258286a80b01043a887750f4601ec0a88581044950068e381c1212e05f486e812b23b24fd43a89401000e0b143e394038f06059aa00c49b00f54ffe09a86e08f87471c3e1818900194ff609581f70ec21d743b1878326761ea40b281a304460e149f6c3ad27af0fd41f9400d8632044481582e503864f9c0fb808f212e4f5c0948047014e1d843ae87630ef24cec9a187a902a2053c0d282c5044a) (q (ReplayFast.packedGroup 6 0x413e09481fd240a00fc081849b2639408e01f810327c91dfe0cc800d06361dfc0889023225a402c12882e5058a1f1c99f9177063644b48058251279604440e380472661408e8279023206a00fc0e18eed055a07dc08880790ea21d4c99d92ef0e121ff49c0909d02fa439c09588972472068a9c0c129268e053c9a6c3630761408e18d8251204600fc9a65023855a3b34811828305c24e4a97bc63b0cd1413e8278fa725ee413c81a8fa72702011c0c4909ca70304ac827903503863e9c0fb811100d64e041548189213a47c42ff82250f4e1e943bc87830f1a053c45381a306c24cd496083b0a763138405453818256413c81a81c31f4e07dc046811104320c6c035818903d247c446d920723e6085c9c0918d060e4ec456780e927fa02a42ff851f228d0c1e0fb808d010a17fc1839146a703099c174830b15894d7e0be8fe8a3570e141f9504f84a207dc0468111063601ac8d5904f27024d7c17281c3058a1f2499687cb0f521dac3b291ad844a414e29080aca09f01ac18d8251235600140fb8111235a413c17293e0a09f414c0c48005007a07dc10c93cf1fd2013c82584a3209e0004903904d20a2109ca0984630ade4ebe2e38566a35704449a68f3926be07dc10c812b209e17fc8d58189279e08929c0cf391eb6011c0be8f4ca6bf060c7fd51ad825602340888f3905ca070c8d682c4a69b04440e1933185ca4f923bfc00d063606643bf912d2016442412882e5020e0b143e3933f031645de7b782ad112700fc03c477f801a06643d8903522ce062c7d382ad020e1dfc0c090e68eff00fc3bf47558ea209cca0c400da24200348d94199912606648dd913723c63eb43aa917722d14c463ba87a3029e088c980c37d0fc247be40183f6a2ef042c0fb917721e205f4853804103820c2403d87570f5250249025177863e094409591ef055645dc8cb5201a4fa0a1a8f7c12b26621d44184807e8eab44dc04691e30302061c87890a703fa01043aa4785a67a1e1414e516fa67a453694487408eab046418f806b0126043c184807b0ea221bc8b7850300ea4802184c49b24090666449819923663e9c035831b055a04341848755213942d69a693848eab05f4873912d03fa02343aa85070a0a47d439391f28eab21bc3a8807f0ba3126c8f84309821a44b4046831b00d604a4020830922ce07dc0e081eb0ea21d4c3ab933b10de4bbc3d49347034a053c0a8822506c60ec429a85d10ff621642cb4309a25a04a40c0931121cd0c1e85a850300ea47ba13bc309060e1c7a0ccd14d04a201ac4498755020204640cc82a9055a3e2c7b78f7d03ee09dc7a6817d1eb604ac0be8f5b063245de9d793ab058909de0fb81c10632023c8bb82c50686088c3d1940d10dd06663aa811902024534128806b1126066413b8eab1ede4c0483d817d218607e4766852527564452980c251063207ac3a8930f26860a5c16492f986d248c61d991a7a66e230213bc7550232066408080e701d245340358319011e09dc0fb8ecd27260b848d387510eae21bc9f787a907ea4fea8d3c07f09360a0c8d3477f8efe01e2465c8cb09360fd403f93ef0ea1423601c84628ed321bc3b98751104a4be20ccc19922111d568a6825100d60c64449875505520ab47c58f6f00ba1ec40fb81150ed11d568a6825100d6224c91881110eaa3dbc9af907b00b605f4861914903f2126c2ff852500fe0b843ab80c10f524e023aad231229a09dc846805b00ba1d52846d08d02fa4e4c170828326014e4e0fb811104a201ac292508d83ee044410c825100d61d5429282e1018203142e581ed0e361c441e9941700d6094408881f70a4a4234859834727a948c68a682510632224c0cc8f6f22123b340c38181222a41ec861939300ba01040f5812705c21d443a980c126864bbc0df9230a6bf094418c804103d63b343a88753222a4c3c9a192ef00ba0a5c99582c505921bd4170933906d203041d981bf0fee053c3f78127071d4c06766811121a61dfc03f849b234d149618c808f058a1f1c996933f0ed6149403f52f980fa4ba6004846ea1271a5ca0b47559d9a1d540e09092a4630b2499c814ea413205426c844ca40f17ec11291aba6be4cf28a6c00d2241224e08b806f0126224c8dd913723c601ac18f808d22de062c0c49169214e48140fb8113229945be282916f042e481a8b7c4ff0a0e03fc19b92089127045c0378093112646cc896806b0636023408a90b5031606248b3909d23e207dc8a6c1c10bfe451e4379300a16b141485a821723e542d627f850701fe0cdc8fa489380a6045c449912100d60944043818b0306442486181f9216a0b841718283222942d608a8319011e0b14996876b229a140c250914691270c640478053022e01dc0378093001a1ec413b806b04a2086408882a9010e062444982c505c2030406285cb03da1c6c2798283094646aa449c1f721691a9e3d8811104320034128940f0d4e0b8c02982e1018203148cf85cb27991f6e2ab81508d4f04440fb825100d60c640478893058a1f2499693190f521dac85686a7038204a490d8225034a1c9c3ed508d843217fc30883471b7109de3d8811103ee0034128806b0632023c13b80e901ce045c8468fcd0bfe50343b8886f0f961e8c16493ed04513f460df815e84ef00343d8827700b604440fb825100d60c640c487698ed2) (ReplayFast.packedGroup 6 0x148c1624f03a09e1004194935d1e06070c3bfd0230a470b841ab451f8a46147c3bf4f038242509a236c30f215a11b2353c50510dd11b62368339208a45ac3538f0324bd42b6187846d06520c7c203820920a74fbc3a8943088db094418f846d058a0b8416483ad06521004828835501ce4fbc1f98751070a01e494e803f1ff50c3e194905321921d5c3d4830f05564f041fa8401233e45ac9b49332861f0c7c864875104a24d0c16282e10eae1ea487c916b22ee42b4781830ea2ef0ca408d805b018206fc9bc516180e2084c07f50f9a1921d4418f825126860b14170811b065210041aa50c982360ca49c293c108024d2c8cf5053880e0ca49e0504ba2d2467a7bec49b22913ce601f849709c201ec770d3630151233e9e788cf1ff6070c86448cf82fa3b8482247b5830e43e2236c31f011e01ac3e3932d267e1ed43b5807900fe4cac27f8045007e121c236863b20964f4482648cd8d2e1a4a29cd2c707ed0c3e18f8251011e01ac0948041038201e43a8875726761cdc3d481a5044a14e48f14303834e0034181830f1edd1ec635887288f23047c998430f823e0ca41ad840122790c0e18f82510606039c08f811b02423ce47be81c303ee0c3c7ad8fb702fa41447a683ad02521e42187c1f706520c7c128808f00d604ac3c883ad061e0fcc1c29313251250349d6430f88023eda181c303209e3eda181c329119e026c998830f0426060c3d8817b03d20c0c0fb916a86070c7c8bb806f04a2023c035919f00ae45ac46687a304460fd41aa82e106060b14485932d01fe13fc3b548cda68647423d8c1831dc10c3e998831f04a201ac8c1830f1dc21ec410b90f9025645ac90a9207242d1f2628788cc8f634cc40358251063e460c1878ee122ee01bc82990f9004200c4194831f04a204ac3c883ad233e45ac14082e1058a1f1c3e487830f521ec2829d18306520c7c128808f00d603fc27f886f0ed61e8c99682c9058a0eb417091b306aa4c5c8644ee1838645aa187c09b0652023c200818906aa4f3c17082c50f924cb43e587a90ed61d948d6830e919f0c7c1289161119e3b8480d81f702f64f3c7f481290f220eb4822905184260ca4200839b07e53b86109806f06520c7c128808f00d6024c0c180ff09fe45ac0fb90530ee24eb40df87cb0f52088c9be82c4919f0c7c128806b23063b847fd904502560ca4200835505c20b143e3878326260e140c493cf0f22233c1d6920520a13b868c1904f1dc243e4049806f06520c7c128806b02561e441d691b3042e485c46791d1a7160b128d9c31f011e01ac07f84ff264a1e0c9898385236645aa770d04f23060c7c1288ee105c20b143e38783282a43e28d9c0ff25fe0fca467c12b119d460e0fb81fd219145860bf9183037e45840c590f8a2c308242038329063e09440fe812b0f220eb41f9838522c24c4a8c1c2090652062c87c831f04a201ac0fe9053208945863c08355265a0b84162505380de023c04992e301fe0b8427f93449f3701c49dc4ee1837e4b8c0608f7d00b607047a641a7801a3b8489091b320a63e6c9b9902b007e040c194926d26ee45840fb938123060c848ef835b01d6474403d88ad0ea21d5c15c933b0f52068c0d38225025a17f492851d1890e125c24891dd23a24754213864f0909460e89091b320a63e6c9b9902b26ee45840fb926d020600fc033808d22ee460c8ed807b0ea21d4c3ab886f0ebe1ea405485210449476e081803f00ce121c24b849123a24754032842723b6118c3ae84d901514e0620091c6a6ef4ddc00651db811a21bc283850523be1c9c8ed5377880e0ca49ad526d838607148b0926d212d4dce006811b06524dcc8e35331865249e6203835aa40b085c1f951e380ce4fac43751bb8b8e1c7a8b4c40706524d4a829c00d238e047c827c401207b0ca41ad43dd87ba03fa181c3030d2609641434fc7842e149275dc6270d25232e29e87f08f63088c75d93128f1717fc2984199882e11ba006c199001a47ea3bfc22501521d7c3d2400d833200348f346a7807e070c9b34425884a203a292c33724f100360cc913d001a094418d852505ca0b143e587650f921ea4083808f00d61ec40fb81c3044a414c3b84525833244f40cc90450f6200340cc86a71f6e07dc3bf878b055a044418d90f90426149407488ca8a4b0ab4128806b00b6044429282e1018206fc90a849b0bfe01fc9a082249197232c90a478ba42a0ab4088942e8eff3c0c3c590ac8d4f1a9c3bf80050f6200340cc904f03ee0444047831b00d648547e382e125c606fc8b4477f80a6045c0cc877f009e021c90c84a324191a9e0cc86a7209e066400687b1063640f40fb812b0222023c035921522d3481c90b92fb042e045c037809309fe03fc19b850724351a9e02981170f6207dc088800d04a2023c18d806b03321a9c3bf82a90252021c8cf9219263e12849069377242140f63d8800d033206fc0e092e305c21dfc81e904f82f643e281ec1f7063609449e482c48eff42b40ccc1990efe46ec89b91e3207a0c7c128904f22d2070c0829177232e48147d693ab20454c7699d81a4a62304143ab87a924be088a902c189207a46ec18f913722d2070c0829177214e011c8dd831f03ee09440948791075e4c441398183267a43c28bbc2e727cd413e89b903d03163eb48278187214d413e827818121e1)))) (q (q (ReplayFast.packedGroup 6 0xedc556c6cb0df1296e49c872b157a1b9404680910a66493c2ce4907920e2ae42a289390e5a2a7438785af098e296a511c53f0b5d241e49c872b157a1b943968a9d0e5e288c387808d0122023c45488c10f3a21f48bb867b120e1b3c1db8a01135306c44b4c5450b6124e64b491dd10ae221c49c8aac92d3477442c89a9153a170453b86e9115124e68ee885710b61ff43e9885923aa24e434c8968a3ab0234045808f23c61c7c8ea896905e20d1c8ed8a22a3ab023404783cd23a924e68ee88570fa6022c04782f1068a24e290ac3cd0e3d08f69a783f8846308f411880fea42305642b35207868e0bc28f5c3370d7147764d48a9d23ba47ac54689a9153a47d62ef8606a3e7052c0e751f1910e228a8f5c9a9153a477404680910b36477e2e78606a3bb023404885b90b822a348b38a76a31b0b4c34749a9a31a47748ef8a8d23e6288c8f58a0113521c7c36b86e322e245dc48381b10bd616c28b8c79f0e1126a6045808f22e20f343cd896913521f4c179826d127147ae8f5808d011e47c28f9c08d011e0f7c50089a923cf1bac8f351f19352479e4608363266e0eda8efd1dd231a477c483808d0122479c38f86e30dde230453b92b122cd479e046809123ce167442c88a923d71bac4d451e7811a023c36186d111821c2499b879f076e45dc50083cb1445477e8ee918d011a02448f391670b3a29dc36186ef0e3e469c8ef51e7811a023c42d92b10ffa230436286e3076e1c7c1e78a00a3c71b8c45451df811a023c1e791d4a3bb47748f18906a3bb4774511808d012245dc3ca879f2562477c546859d0d861c228eed1dd07be28028f1c5cb14b714b452d51dd811a023c8ee83b4a3bf14b42de8a5aa3bb023404887fb0ffa216438486e90d8629dc2ce85bb1519476e1e591d5940226a48e8c363076d46ce12a82daa31b46342968a5b0d2e2ab655c8aad235b02440479168a31b221c55686e71145460e459888aa2f3230c37c5177811a022c8b55171811a022c1e7890722d708840e651698c2e19ea8b3c5350b394566048850d10dd43e6049811901fd439e2e592a307a603fc04981eea1a71c6c38e84f2a19316f42da480f8c8a220c40750b580be030a84ec061050d41563af881ca0a711c4827d3a900f94136313868ca09717140f9448d808a1234238901ba75201ea7bed0550c824132781c05301853bb62f488cf8a8a16ba463c20d026e06d227dc69b09f5183e2d4923e8c13183c38786088f6b0ca41ac4791823e1dfe02c92668a6f07ac3a992ef00820e1c09386e90dd6054a1c3c2ad1d9a0c7c1288067011e01040f581270ea21d4c39b930f26864bbc9d2932b05921bd41c3861f26720ecc0a987f70a6e22322e8c5450b72176c2d745258212012c27080aa8a4706d40dc813d0b5d147e021807c886318bc9e944118c621b82205c5c90e3d0c0e2f08606850b10cc21886e0834f1044205871e801b069c142800c85ff14f42b2428582024cc4142811322d50a16200832926a9069e0d3800d050a0c0c17f91e688db0ca4090840706a90c3e29a859685ff0ca489684010a4a0aac8c69353206a00fc17f909d0a3e0a0c17085d111590bfe20083290a4a0aac8c69353206a00fc89681c51e7247ac032830f21ce0e6c29182ff0f1e1e3498c9167267e1e943b181f700f6089429480a8861f1494155918d08020ca49a99035225a071479c91eb00ca0c3c046806b03fa4c4c1c2828f05fe459c9d5846c85ff0ca4090820906aa0fcc17f9297050d14962008329225a3bb419c8525213a05f487381fd02561dfc81a803f00f24bd43a883852676147c0d183ad26220fcc10491668eff42740be90e7025607f4200832926a642d48c64525808201e43a8933b225a4d948738523830241448b383ad268d147e0e1818722cd11b601f88ad014e147c993430f807e1e043af93ab014d0c1e126938525e60a5a181c285225a069c0068fa723ce0ca408f840103060624181835521ce427481a82e103fa04ac02393de8607062484e811f0f22459c0e0818321ce04ac0fe806f00d6024c029808723e20c1c903832323e63f1c8fa4285834e0034128831f06060ca4142830f201600fc89e84011efa01ec3a893430a450c3e1428329061e0aac88a913d08024d4a187c285227a046c194840126a64454194831f26f64fc2142c329050a07dc187916b024249e2187c28503ee07f423682ab061e0ca418f82510802149480d88cf0efd1496200828503ee07f423682ab061e0ca4090835505c20604128831f1ff61ed481181c520c90c3e187919f22d245aa236c28503fe07dc18f852508da460c80d9175007e01e43a8930f26561c9c8bc86410aea45c2236c52508da0a140fa8329063e101c829452588da0a14463904b0236024c0ff81f701ba07d4194831f230645d403891610a4a14648bc91710c82124439c932a918f07dc0fa8329063e4e143a893ef080e45aa236c28503fa07dc0fa8329063e10049f78751270a01e401f8041061e4d7c7fd430f88020ca49a990d303024562142c31f04a2023c035830f08da0aac7819045233e486401f904f01d604848b581c31e72408c90682e100ca0a1401c90c9264a231c99f84d900f6121c23150c98a0e140c90d92110c9e42b624e8484a09f0ca41ad8329080e45ac0e1938b20453c0e78184010652023c3b887cb0a47) (q (ReplayFast.packedGroup 6 0x12cc45e9300880b1b7c0c0857b00ea15e428c818b041243e41948f57021e10123bbc77702a110161c281810dbe15ec03a82090af2146487c83290666435c0c58f5708061d94301840500820cbc871831706be3a7473882490252075485f44058db21b7c15590f5219e49f402e8281080a09da74ec1810dbe3a2e2f085788c07180c0f282489ce3023c128806b1d3a01e43a8930f0e6e4cac20a861f0c761bd4242838f21ea1fb424e88a5083643b231ec20920c23f5419490f888430e1410484030dbe06042bc87270eca15ec03a8519030e062c36c835f1ce20c5c199832f084241747ea905f1e7e41ac156810d1d1609249cb86050c060eec1e1871f20b218f40964e8b8e4e41ac28c86d906be07540f181e520b204b431e8fce825b01e409687528c7b010c022905b27b6418a096c08f04a201ac74580790ea24c3c995863b0dea18f41c790690fda2294096873b082a106c242849d20c510861c281810dbe15e42bd851900ea1d94738832f06660c5c10484030e4e062c81c93970bd61c9412492c308421b4e09d92da884306fc36f857b06be10840f181150da510867958ff708423fd2369c1bf0dbe15ec36c81e50e3e1b4c8748f55217a010474f81290ea64bbc0a8855721ca3a96213805f09e2119a369c6df0af60d7c8548041084242ec87090df02523a7c3a986d30cde19cc94990dc9d3f010481846d3a65a4bbc9dc81512196155c9ed90da8843010403382ad03d609443a8875326864c3c977932b0dea0e3c3f6874d0fc21fd42108ecd05924cd40a7812907651086047866f0c3a4a4c74f86731d4a4314369812908421cda74fce9f218643f436981290aa60542854c6bb1ebd40e60c086df0af21c9c81c4e718412100c39386dd07e60f04738503987821b7c0c0857b00ea15e428c86dd07d639c2818c1eb00f6126c86f4e718806082410c90f901fe3ff47388ff701321a547fd8673257a289a3e5c80307f11d9636f81810af215ec0c3818b080608241c280e301d2040408c812107e617ac39383ad07820f0c1bb8375206240e43b286bb1ff91d96850804700ea0b1c8748f55217a126c0e28f39115a43941748427104e4332163c04706320b9485b82c70f8e1f2c99f87652152029c0e28f50a16f0b943379293216e3d7c3398f5aa16f011c85487530ebe225405384dd038a430a850d06720be3cfc24d831905ca00fc03d875126860b0c128829f20b940e61c2903925f6022c85b9071214207f4095831d241542de045831905ca42dc83e8f41093600fc03d8751268644cc14f906ea16f07f4095933d23a61e042838501265a42dc163866f25254bee7ef8ff11fae023c18c81fd0256482e28391d2a0730e14093920b25f640e4801831d0a0e02340fe91d2a5f7049c047831925f607f499e91d325121d5c9e485071e794f2602090a8a5f71aec80752e58cde19cc949900aa4170e14892913b0d763dca8e9c06925f54496023812721521d449a18273267a036c0fe9133053e4492899c6bb22660b9412882c2a24b1aec89251518d764542854c1eb00f601e424d8497055e0a7c8c291d3213701941435031a13642a40339031241643cc8f2903f2272141c1908127011e07140fe9306a1533da479a8f571f663e8404681c5025207f4034850706424c1a818c041093601ec3a8933b215240c489390e3038a04a40fe81a2a277049c0e290ab83fa4f743c781a2a15301d49a182a721ee0c847fc90a92792433c213882780ca00ea153c82704e64d0c093933d01b603740fe913b21560b2435682510c760a9c88d50ab8cde19cc9499136a153093c17382c2a1373d1c85490611fc242ac84d907300ce126c045803f0a0e0c840fe92e4a79b1cb439453cb8c521b829e4cff920c243b485f81c51e714f1e1a983d10d3602dc18847c586320d3c3e282c2a7730c6412782e305894eae07e80eb0542009404353318a264cc239fc1f90e7e05aa9c9c20f078a0cbc1f9538b878a4a7a1aec11b01890d5e1ae80e906ad4e069538804a6fb172c05f81f2a6f7185431a537990ce21c29bbc5c50c154dce399871ea6d317042b25365826206d29afc6e711514d7621d84e2a6ab1c243fe83b4a69f14fc2b2534b8e664d161d4926ea66310bc24253278f3e073a98bc875111520ae37588a288d320ac271445f88be009c234531380be13a42148460a6230d843f4837ca5ff210c45452f58b7614fc2b3529d907e21cc31986cd0ab14a5e22384e2a4f314fc2b5526d8116023c9035267918221f433c521b8a7a15a290bc7350c0d478e45188870cf5477629e8566a3b71fdc95387d8a3ab0b4c9484a8d951a156a89ec5bd098e16ba54ec5bf153920ae43e882a957b10ec2b24ab982ea15e254ec1b10b612a3642188b90df129de42a8a5b9082156a435c8b10df121a6434886b107e24e6459855b0d921be2483c939120e4cdc3958abd0dca2302525c6c70c65277e21d8632920f241c4ef85eb1519277e49c89070b9e1cac55e86e5011a0244927859a920f24e43958abd0e5a2a740468091120e2a345258a7722ce160c42a88b313bd292e4838a8d14b624e43958abd0e5a2a74387808d01222ae445889df0b0e15942b38a4b02ae15e42bb92c308ae05cc0be9261036e44f255cc9390e562af4500c6e50e8d277e49c872b157a1bf44ef8ab907d2280255cc08d011e) (ReplayFast.packedGroup 6 0x11c7a28f4f1e9a0c8433982c701460b12006c1fd02564cf43c0875f0136082428c80750f860e14201872704ba0c247a68fa727b244ec05783ad057a0fcc199800c861307f4095933d0f024bbc3af8829070a0b1c89d81c502a20eb405480af0dd20fcc069810706660ca47d08f9505ce0af41c484bd0846507a163c1fd02564cf43c08829265a022c7a28f4f064219cc28684bd23a6006c08382c91e8e0eb4153c32907e50976104851900ea1f0c12e84dd1e99097609581fd011644ec0e283ad07e60c5c199832904ba3e847d381070962474a12ed33d0f021d7c996808b04ba029c8e982e509623eb212ec09f020e3eb47ca84b504a20b12007c2090a3201d43e18f5b1e7e3d7c7aa8f51008e071428686730642042426e80a90eba4d0c40684bd097e003c00d9159033e0b22096c6dd0dbe06042bd83850412100c2bc87270a3201d43b287c3030e0e1c2f58e71031600fc08182a7061204b416384dd04ba01ec24d903d21e50b1e01f90f120ca43f419481c50936180a12ec75b10761d4c3af8103007e02a40df81c50492419c83585f70936141c298412d8dbe15e4393812d0d7643aa096c103070a1b7c2bc87270af614641af812d06660974163412d85ca0c64081803f084a41ac82e82ad02591096081803f038a109481842c78dbe15e44d687270af60fcc1d682c721411d0e374925e8613060410486df0af226b439390c50dba15ec28c80750f86026c2f58e71218613742ca83290d7642fa153c387020600fc04d82090dbe06042bd85790eca0e1420189ad0e4e061c18482a709ba14042ca833306521d0c3a9875b0ebe20ec05481bf049217dc298849b22a244e23a1c07900f6126c89c82ad2245165620181870dbe06042bc8209135a17ac2bd80750a32173c10c83f301fe17841dd824903e24b0c2e58a4f141e295429a859907f2202c42d42a78612040c01f86dd0412100c393851900ea1f0c4d685eb1ce241ec896914f2292126c03d87510b2a0fcc2f083ad06ea092489282a7037e180e1aa82e11159165619486bb226d10969b180a6880b21b445443098412146403a87c308061c9c36e81fd02564cf43c0878d144e16447388405007e040c09581fd267a4a243ab807b0f021d7c045849b084a44ec0e283ad01520fcc26e832906111016081803f025607f499e92890eae01ec045849b080a1096859909f21720c843a14405807e040c09581fd267a4a243ab8079055a1e043af913b038a0eb405383f305ca0ccc8da438784121b7c0c0857b0af2146403a87650f860e1420189ad030e062c2028387011a07f4095842521f20c5c2ca86030e87043c28091d28c07165436e86df030215ec1c28209080615e4393851900ea1d943e18387080a07f4095933d0f021e3451385911ce2061c0c589ad084a180c2b390f906520ccc944875725de0234034846b0b9e1b641af800d0eee4e5c3928249037e078c855871f1d4a396c0208151029e1ba429a859710aa216c95387fd06fa0ec4127873b0c4622343a183890aae476272dd0a72162425c0868045055a01e22cac3850412100c36f81810af21c9c2bd851900ea1d943e186dd070e10140fe812b267a1e043c68a270b2239c40c3818b135a1094301856721f21e1c43292ef0f0616547a68fcd07d6082430186d9272e1c9412481bf03c61c7c75287db1f81289e10481a9034a0eb40df93970491165603a82090a3243e41948333062e07f404680690f861c9c0c5835f0b2a289c7ca8fa11cb63ecc1c486730a1a4e643564a2780ea082428c90f9062e140408a93248fb7013c3ed47c3812e0cbc07f4425825607f404682090e4e1f0c0df90ab075a0fcc18b8333065210945134e71a526498452fc6970d1d289e79a9041021e482a3e1c2090bc20922212d33d25121d5c2128f3d022a482a212c10f25f601040f5807b093640b21c3c405070a100c36f81810af21d942bd8187031610941ba838708430ccc14f4387884a0eec1e08209135a1c9c03a85190eee1f0c1c38339065210823e1c5db049216fc0f84777841201d428c83eb21f114de2ab8588884b01a41c28209135a1c9c23586d906be0fcc9cb831706660ca419785eb0e4a09240df92c3070e180c0f1871f1d4a14dc3e18425224e446c8399139226a44dc0478251024e01043bb47c380d23d047b78f671ee23d947b581270122094402787778aae10643e1453789da4982212c10d00d2109483b907d20fe41c483d906f008a126420c808f04a201ec3a8915902c61cda212c10d024e01043bb81eb0ea64bbc212912b02a2155c8974425821a049c3bb81eb0ea20104034808f04a214dc2128737229e10648a247778082448c88f86718932155c3bb807a884b023c020812700d219c433991211d5645240f5838904a21d443a9873725de05442ab855308490e1e80190051fae3cb48078e7320024b941c349ad82760f0c45ec5eb25b510861c282090e4e1b741af83f301fe17842f583ad07820eec1e1809904921a540df81f10b9618f485584211e5918f6093812b1fad108604c90ab2006403c80583210ce622f2202c3850412100c36f81810af21c9c3b2857b00ea14640c3818b0dba0d7c210863d080a3cac7fe8ff906520fcc07f85e10bd60eb41e083bb078602641248ff71fe61a547fd81f1064204a433985cb117b2a4451389ad14be))) (q (ReplayFast.packedGroup 6 0x12cc982428187521afc0498097012a27e44788a8d0502236c2019063203a40b42e3892d124606740529002850300c4170802105023e4c0778031053e025c04a910f22f610047fd91889f2703bc018829f05c2038c04b826d212e407c7c982af06b246ba80fc0970802407a84bc18b0312418c4724ffb855a3e0c0c58ffa951b03bc17080e306b22a32802d3270e112a3647883a90d7e00c41708021151a4012827d04f07652a364fc82bd0e32026404b8a8d0d221abc7b489e18de61bc44f04a8d8dca279448586f30b7616e45469178a03f0aac1548fa0933349fc99a48f187521afc4fc88f113313fee04b9189203e0d1446d48f195463da437988f111d526661708021006226647fd9005a00a0a0484b499981de0b840718093012e02548018999221e0ba41ac9126a00b024c04a82e705c64012858c2bd1d51421604c80950bbe16ca831c09720c642c40e181c5210942c68318093012e3f7c0e09014a03f024c04b901f03864552827c7f711661bea485d04f12152a1e2e2823f03dd24e6372858311522044421893893f30f4c0498095046e27e40f481ef028205642df8a8713271b944c950ad86c242a61bf86eb24fd429e25a8596a0ef14d42ad50518ab614d44e8502d813202542dd905091e306744e845d18ba2274235fca090d7e23c483b891091e3024c04a902d0b92172c2df8a8314c62a5437492ff11e2050411b81e891e314d447850a18ab60dfc84fc7e91089425e0498097012a3ffc88782e52221414629f85b4a05b0f4c04980951ecb08dc0f74999804200c41404975a4fe0df235fc94313664ce413a8ab6884b024c04b8425133225d47b28f5f0d7e41441d489431366244454a819d2672099c136830b12dd1afe7b28425133225d47af8fa7122227ac54a8369033a0ecc3fe902d0d7e1c22816c425133225d47b28fa7122227ac1b48f5f205a2a5283fc5cf0b3141ee1ad830a8c97192c3705077833a3d7c54a50738dd626ca754c097012a0edc75491a6a0d70f440498021012e00c4834c2870625419e44387f8913f227c4515065914621dc31950638126025c04a90032206071c838505f910e19da82ec31101de038c1ad505b804200c414350599f5a23aa4bac999084a05844ba88eb0de60da4818c38f20621bea4bac9750849413e0ce8a9092eb25d47af81610dca1d1c38487ed0ffa0ecc0ce904713a13d7e04c80951ebd411e379838ea083185c31a497586d20d8c4ba50398e6a4d42816c19d02c240b2818c74d117540b61d992ad0fed4076017802102bd3ff6372858311f63fd60ce92308c1717843054f7386c64afa551c099012a15142da4a8786c61b9495f49f5807e01ec9b18894933327d437280ed258610940b080ef012602541f983d3046e27e40f481ef028216fc4cc89cd13ae3fd44e849998dca2a1c4c9c993133e3fd44cc4a878de60da41bf9321071d29a65348583150d2a3653d8583154527f64e6858313ad27e604980950b8a08e40f749f581da03bc7fe92c3084a024c04a89f5043208dc0bc818103e21c3c9378a83145a1ba495e49f5a586024c04a81e903de05040be870f0b9616fc9378a63152a2a0c4d985350fb21f9c42188f18aba111c55b4425812602547b988f1084a05f40bc89f5141249bc387871103dd27d67b988f1084a05e40a092c313ea26dc04980950de640740f785bf0b8a27e44fe85350b062a3280ecf7311e203b40778ffd87a60fca212cf7311e24b0c4fa86e9136e024c04a81e9030208e44fe8ffd0e2249bc2128a089ffb024c04a81f10e1e3ff49378a089ffb1ba4212c58308493fee17080ef01c60d627fcc74b11453fd62c1853514b7296c4084fcfa5fe15627e6c6e522f13dce7b98f651f4e3f0650489b71f5b1bcc7b44fa78e6649ba7b9c0ed01de3dcc50483a907e53dce4db86f312f60d840c1818101de0084018809512360a7c7b98fa71ee207147b0910105560a1c87f4fa79236024c01080311e5e404c155828720213dce4bd8f7303823dc27b9c91b12f6024c0108031012a3dc40e390011e5a0aac1438ffe9ee30dfc7b7c7e911761bea7b5c1c520393da637293489ecb03b407783f29ebf15142f585b69eb744fc0e290469eab0cb412d82a09ea3017c0624f4f857a230499b83b09e9b098413186e09e8f10ac29e84669e8b109c8564355824210341aa4f3f8c8211d279ec4d109ae16f44b44f2b8122142c4374ecd8bf21762755ceab245e17f48b94eab8bf217fc8ba4ea582360be40624e9f841e0f140da4e9d824239ce10480fe9cb7048452ac20b01fd293e1928358944f095416c4a0f84120ca420383f28eef14d42cc47658c72491c37d430980e20c22301c6170c6d16563e180ff012a0f2225fc4dd09b63f92212c8c30df9108e1a3925e87271af43a588b68717406c23743898d2a1a5c26743878b1a213c3ad430980ea15f2163c51b0e5109762818491209e11d2096c38b0d960e4a057c03f09ba02a2007c5930975003636e86df04120e140c58187030215e42bd851900ea1d9439389ad0f860e1c04d85eb1ce204b40068f6f1e823d9c7b98047064219cc26e859506660ca47b28f6904a2041c1729357015500360c5818703021b7c2bc857b0eca0e1410484030e4e26b41c385eb0dba146403a87c31ce204b4007835f03fa04ac99e8781265a1e34513800d000e) (q (ReplayFast.packedGroup 6 0x26e2555c9d905262aaa4d3c9710526269a7d7c2a905563eba85bd37b216726dc1be50b186b646f2850c35b1f5d425e03a80710a7a15ea849c9d305262a6a844c815089542164e98a9b052624ba7d8c2a91f6141d61ea937ca0e7049c8e950698e561c0a831c0f501ca0d6a4b2c26d04ea259282cc5bf0e3d414684f87d8a05b01cc0378f97236e0abc8bf501f855a0aac8c8501d803e00ac1434ffd8e2e41a27f9c75710421244237800900f51ce639c82989f834b1c1fc42658db61b7c1324fa78b7e07ca7b2c417091611ba7afc24d1eb70c8c14c4ebb8b921592754c531284220da745c51b09092afe3138694952b13a4545c429099d16a62d492da917b0f7c45e4a73a5ae0a7a534c3cf24a906a62c981a894b3151c21b86e093fb16ac93049eb8b7a130477649e5822e021a4f0c23d0dfd277e4aa86e093af0f540f7904b139b04c496d49558a2e1a1421b84d08c171cb4491860b02f225524e3c23126ed268645188870ce926664438856932701c40378245031925d64ba893304da26824bac27b04e224524b1c073054200c407f495f916221cc319495b90a207324a5c53d0dc1250e39a928c927b19a4381493b8d9e0e0249cc445126b185c31948eb8d921b2c85048df888618ca46dc6cb0df5235610487c2901f1a8430e86748d7f0f5434d80bf0621174601193be86d7017c06442bb8132025c75d42818dd626620a4c2811f4e199c0a442b9a362471c33991ce829302741e882810132024c04b82bb02920ae434c8693126a0c4418986910c260ce4133869f0d7a0dac31a42b9927603c4077893d0d721a8490f414993c202741e8828101e203bc04c8097029247a490c86fb116221cc15c86b9157619cc90f42b98132024c04b86990d262abc189861304ce18d20a4c0ef00620a7c04e83d1050203c415c81490ba21ae20a4c0ef00620a7c15c8149243d17460a48093012e1a644ee831106260ce413386bd26f60dae43a889c8293026404b869f0d4205244f242bb81de00c414f8281157e27ac4a182b9852647320a4c6990d21028e3758974813b02741b58fc0813f1b94461409d8502027c39a926f013e2a1c0a4809d050225bc48880a30b860ae48428a94857325bc543891106d2067415c90b115850ae604c80930d2e49da051c093012a298c0528ffb101e2a5204fc09d06d60a040a483690ba21afc531902d152a25bc46a80990126022401080970062025455b89b3051209ec8899021233e462c0cf81a10146027c15c82bb11b5203e0ce90068d7f026404985c70d7e24e456146bf92de41cc7a745d1813a0dac4b7814906d22a0c37485d10d7e203c7a78ac291a71bd430e924c901f026404b86970d26184c313924d0dea2afa39dc9b30296244235fc099012a14cc29a90c91529174604e836b09732aa42968a62896709c431c44058dea0a4c407436d8c2a1b9c926436b8e660a0493741a7813202542df85b2829302741408fa713d502862028600813b0a0421280990d7e069c46f8fad11d6275c4ad85d1139a234c37280930112025c04a819d0a6a1c24460879f256221f48b38599013a271c05284b320063fcc0e781cd057605240a2914d114d0276285819d11a6024c0448097012a170c4a589e5057a12e480190bd1d52027405082010d9e0db41b586770e761a943b5495ba05a27440ce80990126008404b80952252401c15e80a505ce27944e390932225255629e8e8a9297026404989398d2e13e2485c4470c65237e54389d711be24e247dc8430ab1237e3798a8707a6024c04a85c903e205044cf8f6f0fb1069e0498095034e23ec48583d311bd242e0d3905891f7242c47d85f7127125262e584f891f7242c37986e512be23ea49cc3690dca024c04a83d3046e07bc0f485bf02824afc4c9490b8bee1b94049809511d60f4c48589fd139a22a4421823703de07a42df814120a1242e1e98093012a237e2e48f64834f1afc3728281084a025c04a88df12162734384902d0f3e27440ce853d1272069c89782bd13c9069e29e86ef0126025c04a900d225e029417282e7138e44e488b85c70fe21a5c0d39269032524e62c389c10fe2271c05281cf039a050410c818e921706fc2fb86e506d21d1c458890b0dfa3d7c7fe8a689217109414086bf11be242c3728949102221d404c80970a7a15e439386950d22184c38c89df0ac9242e37287090ffa0da40df894b205a24e448583b292973d3c53d49498de61b9404980950e8e22c437c858714e62924816853d15161fc40ce8a59014a401a49cc3691e9d237e1408583012602547ad89388d7f0a044a586bf12b6255446f86f3012600bc01080951f26258c4a4815f02960914844907503863f8a7fdc5b921093e4e372895f8b0645e24aac6f307a62a1c4b189550a6a3fec2df895e92ab160c04c8093012a1be4458883f0ab615640a081f10b96255427084db20891afe4a58093012a40b44af8f930d7e252c7fac3690de606748274f93a05a257c1b486e50b923fd446f46bf91be0f4c0ac81f085030ea435f82811f263eb44a54ffb8132025429985350b6a257a434c8690c013e4e2008a8d8126025c82d830a936f21dc3f2491b86c20dfa140c3a90d7e0a0448d89b6950f0f4c0498095150d27e637986fa9237246c379897b04da24b61b092cc924717048ee48f1a102070c7ed48db8962) (ReplayFast.packedGroup 6 0x467e1e482f72529462e65a8dd902962cc28a8c03f22a116a609e85a89e07045c781518185ee4db28bdc53f0b6145e61089364a2eb1b8421691738c5600ea8acc41909b612ea8aac64f1d15454608193f88b5b04f42d692daa227083c1e2832f073604dc1f992db0a8a22f42bb50eb8d2e18b4262868ca1d343a48758ae104ea2b8a875c26d04e22bda874cac515b209ec56350b185a60c32857c08d025607f498250a1a64611ba4afc6f10c2a257c37d4f5b8c823d6a831c5cb03e51eb63b087ad04fd40762e3856aa01b07540614fb983aa06da7dac5350ab13e9697582989f3316ac0db4f898dae15fa50ec3852725235e49388d702962452016c02d0922287253ac1c70382403250ec02d091e28740a0807100de29d40c64f7b8e5a184253ac06f005a29d424384891f8643a4181c72d060529d6079806f1f7200b42448fc308060394124848725863e62535c1f9081f049c99e41eb84024cf2016c02d00ea444c207802d00ea29ac0f5849b240507ae2438a1d005a01d47bd8a75055a0c6c0f58751261e4074858824d25ee0a627bdc075215d3db697a84609e6f0d1c1fe4a6b881a418a0f1c1e30e3d23f62de84f88c0b172c47e440f9eb22872016c07500de28747da802d1f910d560e38105015100b6016854f00ea01bc2ab90a11f7d00b6037807500e20504079802914d60d5479b802d1eda06dc0ea818c805b01bc03a814114d60d5479b8e63090e039400f802d018603047ac8f7b1f121a6c03a80710afa4064532819d13e20f3438f840f0c0a49ca7c4c07500de13bc24a8fbe9ef7406447b4f5980de01c40a0818c805b01bc03a80711eb2049c0fe933d0f024bbc1aa8f37028206fc0a8804f009a3efc7c4802d0319255e2e491dc805b03949ed806f00ea398c07a802d003e07940f1871f081e4d4c7d591dd21d6118405f895686ab01bc03a80711eb2049c1aa8f6d03fa46a48a84355808e01bc03a80711eb2049c07a80f3005206dc96d81bf02a21dd43bc82730ec24cf406781f9078a029c7bd8fa505c20b941aa8faa94d701d403892f50afa176c1d48a6b0b0e29fa8a8c047038a0542874c02d003e1704874514f8b8e15b28a6c2e9015545162ea87ff0f1144fe40583f6a27750944105139849a0a5a89ac2bd247144ce3f48382a24b4cf43c487ff0bb1448e36f857ea23f173c184511b821a0ab418d911790de474c3a8800500f13ee603a8fb92227124424d9212a21f488c24c922c91930944464510784f643f61c190f5936e18e2878c31f26550c1e19182ab060d43ae1a38a10a1d3170c2304fb980ea01bc7da848f1f71438e29e9368a1b707e41144f6f9ede246a50eca1d212717841844a1da12e287429783a9154a01bc535858521b6424c2448fc2a12714bc1d48aa514d6161421d90930dfd436e2488a1ca17f121c33650558b8e0bfa50ec52f143a425c1d48aa500ea01bc0158a6b0b0a415453a50b98d960dfa82acfc9213a41548584a7580ea01cc53a91d6a163126c8d250af893648b250ed097143a42862438f98a12722c441f855ea0ab0aac497505390424c8c944932500224cf27d8c6db0af53e7e7d88f9ea05b185431950198b8e47727ccc02d003e11927c0cf81220e071480c4f81838e07048044f61898e1a327a5c69b017e13f27a4c41d09753d0e0fe92fc9e8322c4797c7e106f93cb613a933495572aac7a18f2903863d02555caab1e5e07147b04aab838e07047964a6f84f618e2510c01b000e414a50ec075143a124424b90ae943b01d40378f4b09123d224d3c751103611ba4a2d05501510ea64a2807500e201bc2bd9097274214cc1d489a7122a249c3758933143a247c253843b1f9d287603a806f005a007c243844508ca3f0c2489220934f03d4072807300de007c0158287134e3e747c682a92141269e07a80e500e6007c0158287134e461415790b0934f03d407282ab055a0d6c8cc4945928a4e841d390be928b4d2c4a28975874e4e824a2c07500de007c015894512ea12b43318287134e2aac85c82750dd6424c2ff80e501ea0d6c03a807100de46547c290cf22ae4644281810f030e3fcc8489289024e42ec0b48a2113730d849804975928a03d4072807500de007c015828712ea123c24d8f8905520d6c7d549759416261c51f89bf148a17fc1b0827506fa1f84401896586920ff24a2ca6f1f02251407a80e5003e00ac143835b1f3125162a786f701ea039403a807300e201bc016801f0056438c25684a70cc6119c143835b205a1c044b2899b12fe17fc1a4915d22fa15ec939897524ba25124b2c01f00560a1c4b289b9143a288486d90e586c242da4b2c0e501ea0d6c281810f14ea01d4038857b1fe621342c685ff069201cc8ae917d24e649744b250e38dd229d45058a3f21c317fc1a490dda5760ff2246c41709193e06037807301ca03d41ad8f95003e00ac1438f810692436e4bf8275143929be03a807100de436c25686630af614cc5374f9980ea01cc0378f9923020abc8dc50db94ea425c51a4a7580ea01cc037848f09363e62537d097139229d44c78a6f219b1bd430a86eb21970d8492650c580ea01c42bd50c386c209d485b50bf8e561c0c03a8071125e246448a83610dd642fc48f8663126624dc30a86f50af614cc92650bf8b02425c49350bba5024dea85cd0b905260d2451050b98692))))) (q (q (q (ReplayFast.packedGroup 6 0x9d49bd542f81360c52a15c42f0a261342a13c69f1341509610781b6a843185ca0fd2810c69268630b89a0a5331f641bf836119fd1be630092990df14abe957859ca77b02642b2856708524ef2a0bc03709ad50561e89356a81f1b943738cec949b00b45264a0b805a282aa06c6e50dd626baa05c32505bd47460cb91d0a7fb160c8f853fb806a4b6a9fcc54700754fd611680fea7df10ec49a51e38e5e1ca27b9c6eb1ee5215e28b833127dd1b0642b86c10d8619ec4cc859c90af23048f192b110ad4fc69279166a7df0b7c01c84d6a3071bc48c1880ea7db152401d53eb82ea15f29f3c5830b0a37ba9f2c17100754f8e3f98c00a7c31b6c2bb53df841a4f7609b81b6a4971be445887e1107e492a7a0cf410dfd4f6e45886fea1731d1c40888b1254e42e437d53d98a2e4f5e52c84d6a7ab08840e853d38c2a41929e8c61707714f3e30e91e2a733052c9cc53c980760ddc2a486e0a77f4a7445853b182ee04fe2a4813ea73308849c0c91b27020ff29cbc027050d4df623f91b4a6ef00ac07a82dea6e70d4c18a53578dda4dca9a9c36111a54d468e892c126694cae11e86fca64f1b943748cd4a643081407f52ffa54e246a97ec06506294bee13a9282a5ef099c1c1473f80d21cfa4c3c02d130d4b962c0858316694b362c085831bed4afe954838291eb00b447a4a35805a28d2956c6e7243d4a5611081caa4db096c19682dea4cf03a407382df006a06d275fc13102bd3af675e85f90bfe3afa925c55b0da20dfa90fc61723c547d6374814b200947c646186fe9d7b3af42fe8f1ea32f16042c18cba9d53043c75449d78b8a275a0a9c04f02a53ff63898ffc9fe7043c7f951898a8a2ae245ec2111179460608582249d9b1414766425d821e09728acc21713594536090921ea1631a6485850ab809245320d4c1ff0351252e377894a9e9708e49bb4f3f8a223cfa79cc10927613a761948e9c94db04ac8554a5782123ce2456c03f11592896032918093cb14048ac49ab84223e621aac04706a926a62e58f4a933b16fc4d448a780d2229a450c11f1141225608188949317190448345a9842216a24b3c73124dd248602989e48c1f0844307488b865a492a39cc6410e71215e366859c905f06c42d886df079119e6046808f23a1167e28e833101fd0bbe386871905de167c4b3882f0cf214b49a88856905f19e42e7859f0dd60234048808b12421a6444588a3118220bc958852d09c6166c42b843b088e2a3c9568a788f9f1f3c9364921931619e42e7859f0dd60234048808b0f9e49b449088a3118220bc958852d09c6166c42b843b088e25749568958931719e42e7859f011a0244512869913161f34958859b0a5a285c2ef885692cf259c177498b8116023c4a78953143d259e33c896710ae262638c870d0c0d25e6386872892cf14b42cf495384f60bca490c96711171a6455848578b3e1c64048808b011e2a8434c8961153209ec17987d10f9a1f5495392b11062138c21d844714da215c2b581410705215e04680910a6614fc2ce8a848fe308fc9bb46798b3e1bac3868091011e1fc48d686790cf61a7c36687290b9e494c544852d0bbe2a623f8c6eb23e10bc692182f08b3f167c375808b011e295c34d869712ce2ac492182f1068e287c8f8808d0122023c33d86cf11824cdc1db83df13fd167e3f8859f0d321a6c52e91ad0c2e222c43a83b912411fc6047808b04f60bcc3e7c7d70dd61c222cfc9530d2e25ac8d68617111621d448983b984ea18d2177c2ef0b3e0ee44c4869b0a56262a1dcc9a30f9e262c29683b913391f3e17786bb0dce0244047869724ce26aa1dcc3b90e321c348fa459f928e0d1448b43b993461b9c454859f13161c64048808b106221641dc84e28b3f25e44ce89970f9e264438c870d011a024434b87f1134626ac2998607235a173c44788590b3d1f3e046809122ce215c44387cf011a02448b38857105e022c2718447134525e64cb808d012225e442b918922ce26428c4c997011a02444bc88570b3a14cc3f8852d131525e6443852d0f9f262c34b89a3235a26aa1dcc08d012210ec223899112f21592177c70d122e0ee44d882ef13561a6434b9295128e268c4c587d104e221d49bd86390f9e241a177d18911221f5c8cb82ef120d465e8c4888911361a8435e49798a6614fc2ce899685df46244458875077226c438682ef128e1a6c4d1898b0c2e18cc3e7c44325aa2622177c9170116023c177468384e2268a1dcc917011a02440478683232e0f844b986f30df622c43e787f5252a26ac33d86cf07be0ee44bc52958116023c94a52ad8a7e4da294ac699128e0bbe4d1827105dd465e44588b307c21bec37989728d071c3404680910d0626ac8c4888b111e2224459885911361bec35e86c90d3e1ca42f585cf0b3e265a8c4d1ad13451a0e48b8091011e1a641ab894713460a0c13891890d06465a946c27126f5495619382a482a7155c0a9522f806a008c143476d8eda000c00a838aa43f1034124521984a60a8a909c01508dd460e8c186f8a417037c23a438987121a3a901c10d0e71476636f83a2a3af1d4403d51b9882e11ca510c51706621a2435c473994421ce28dac5450bd615da8d7c5eb12d1442e030815e9ed7111c3014a7594ea3dac88551a98242182270bd37b0c6a185c70b510f8922443a8d2c11f06b5) (q (ReplayFast.packedGroup 6 0x314ca238d228a774b0c66945218dce385a10fc04d07d2087c2908443072b1b9ca3b421f880a013410f86e7102221d429d839528ca30f229dc99d1961087e1f4821f0a5214863738811254e21d41ca8cbd1a3e511c6244395a7de532a10fcc2f0dce0fa437b83cf037e0eb4460874710221fac43e8803254e46b469c84b518624a0490f89a106be1a7c19094b50b9e494c364853b186e29b41ca821f0b1621243c693472151087e05081130a42087c983439580d60e544de4c37a58632ba617c3e9079e30dc62786e710224a9c2948c2f288e3412627c72b0dda327c2e48e3a986f185c37383cf1b16326c6c48c2d1a06172413d8361102230c436f948a809b1014376872b079e30dc0268e131bea11042c0946b1ed638da026cc370dd20fa40df83ad009a313c4ce85291c0d313e1f48cb518863464523c811254e20c41368bc6809b1ba429a804d0a52330c521cd21189e543c408404d996a37345238a431a3212d41b09253118242a42e7887d009a52d4363944a986f1bb41f4872b079e337461b90c31ed61ba4a268c66a1870fa486193538dd2204443a8938a1871ba440892a710ea34e46d8c447126930de37683e919ba1cac1e78c371b623dae2df8e3b8d3a1c7a61bc6e929ce38ec61b899d186538ee4ce8ca099bb1ba466e9473298a385e68d8c45295232e266eccdd0a6a1ba440892a71a72111c92985f928d534e661d8d11288e32b266ec581088a51aa61bc27b1ed530c637384b51182487ca36928091f7160447d4405a6961bb41f4872b079e41a4331869d0e3e17242df8c31186e10146658c572a16386a61bce3b17de337471b90c31a7110163748c370a5a101261bccd9181a52445be4c31986e30c45f28e2919a609d4a634c319862385c3759483080a20449e7887527a1385e2968cbc986f1ba461b8cc7102221d42968bd91c2609d470b4cc78a5a331a61bc5350dd2540c20284b5186e1d1c92988030bfa0fe261bc6e9186e342c9a98dbc986f1ba42239465126a30dc438887d101d1016202946510223484a87cbd5254e530aa81c6e90a5a540aa86c6e9088e51daa81d50329cd30c66d28c9f1862542e3739464a9cf36746179465193950863739420a5034ac443e94e69ed74a047b55509888e51eaa83c74b100d54162118ca2aa07108c60455018d3e173ca5a44398a8e11dc21c54ff868e0d145d954fd8a2a134aa7dc3450d7953e62a386e0a9ef4bbc40e4c51868e227a625d2b10b3110163758c4918a630746258b6118a214d41b0861d0d421012a7ac34916c9539e25a92410b361b342e786750d3e52d2a26c7471006539c5f753cf896a1bac460887d1152216438487e90c3a4f3c33a869f296a173c2cb925f0da20b8c1be4707874e1c1a44cc867113122362a286e08c4b14542684623916e220c32241a38b9e5132026c6eb10224a9c418804d06c222a442c90cb0c4a494c446924103fe188c09481a2a9e71bcc9a441a383464c643a0524fa49e1ddaa78c1ed03e2046406254ef8a6a49024cec5eb133953b63658f68a9d74a4c2bb42ed868a0bb2a74cd430b023472a72d4e51b45539e1a183f6a32f465c65d8ce70b0233528cbd4e7232e161c65754e79966161466654e58b0e362aa71cd290b0a345aa70c093013213e2a6fc09500625252a6ec4d329b7145428b94b4a9b31b948f854d7879e535401d81af292953561ba83770075534e04a809303e153460a892f10449533e46092b1248151d60ac9474a99b09b41be54cb8b920bfa97bc14125ed53260a59132a8af515c07f54c78dd62044953883107d234baa62c58128d5530e1368830a983200c1fe54bfa9460742a5ec6f1269152ee34f86bca97300ec1ba9174a69f16ec9a754b785d20e0aa5ac72b0e5152ce29e857693730d1c13d89b8a9631c3c39454afa49222c43678f2ea95b1b2c85954ab80b60302a54c27b262118061108600a94f05048ee54a582824bd2a51c6eb22e152864db937aa93f09ec13a8b66a93b18ac370549b84f6526613a8b6ea92f07642b5549587920cbc16d549384f62d92a45d2a710ea0e04a458636a92309c4a10548f80c6118aa46c26d17e5522e21d81410ad54b263ce92c8a91316ec29f806500c215aaa43c6eb262152161a1925ea9071bac713946518b552069538830a7a331649e88b62a8ff1bac3a34c1f8dd634aca328c1e8e931d2437d5347a68e0fe2a29c33928a551f613a89b8a8f721e449a48fb888a24e443cc8fb10f12d7613d827516b951e621a8576a5a3172c9685477a50224d2411c865104551d611b81f2a8e7111c2228dd0a8e31ba4927546f80ca1192a36c197056e0f22a35c5351f9d51a615b8312a8cf160c69e546584f65082a31c26d17c10efe1df91aea8c3185437892488f430d8437a87a0990b1bc4642545f8b06338aa2ec27516c5516e4db83829f9f1ba47e754599a86511c6385457816a08d40f754558672497aa29c21907f9514623f8576a89f1b9c9a4544d8e52512e34f8674a8931bc437d544784f620c61b0837c89c7111c37488a91022487c418887509c60b9c7b5482f8b7e0f3c4175133a2661c22988d3110e11511692182f2a887160c475c14b11d5510602e80c2a87f088495e543d86720c32a1dc583160d492e2c188eb91d6492aa1cc447029650de454927f06fe210ca1ac6d10ab950ce04d8312a863) (ReplayFast.packedGroup 6 0x54e4303553ba59e4aa695487d8847b08f437d5539848a170469786e904324af468644c1898216baa9bc32b1cb554d61f283e301fd4dce0599372aa67222c3305531822e0312a6bc425032540fe0738235207d3bb62df8eeca9331e343a9504b87a608fc8254eeda93216d4776821101fd344e68994d6aa5f14fc2a192daaa5b17240ac94d2aa5704d40f84a3f946a00b42c18a3eaa53176c4b455218a7a45d29fdc2b72699479604a80970791463e9fd82d8a07f4b6c0f7503781325482812d02523ca40fc1739198a04b409417182e9206d409681282e5231d549e192832b0d1d549615e83b09e73012c79c5523841e4b6aa90c4290075543ea878d630b0a35caa87c5832a1d547e99e801110dd4f960c6807127c9547619782deaa3719cc16254e3886a133a689d4e30b0e344a993c6eb264d546696983330541545e28c8484835b06b42d84d139a26345c2c18d1caa2b010c12e54adaa0a1b8280fc04100f53e1ea568f87203e45faa89c3631e9d544613682b0aa1f161c6af5507842e15f2a82c3712a0905be0b7818ca9d31514a4c54ada9d252b2a82c3730075540e19a82a0a23701ac88d54e9855e0aa47cb54e79f7647f4a72c2ad2399537e2a483730dc108b60f981f1045a4b6a7a0c3631e81252605f8948a9af53a469854c7a98e365c6d485811b75531ea7285850b06363aa62c2390c1152b68db901f1f5152a61bc842c8edb01b43b653ff82664ffa9fac23527e9529e2e584faa93316fc2d7549586c60d8467e54938dc204e42bd4e4797f20a4c72349d7816607ba118c23101fe02cc4eb489f8dd6227aa48ccab06922e1a1eec3db07b9522e34c85c51285520e1ea80b306a60c42a40c54b09a151b62e29458a1eb43d41be467b856e19eaa32c1b10b69454617491508cf712bc33d545d8c2e19d29e8c44727a1516611c8f7aa8af1a7c9c3544d84f651727a5c7310bc23d2aa25c4b5284f1b9ca13938694ef14d453b85989897312c4605407905220d29f7c73125a94d163989344a7a311146e953cf888e11146e451739f5a34f2865c5c90acd417e2e4905e933326649204e13887612aa6dcd4ad0c69353637086298c5245ca610c14118410136961804c984310ec2b644e380ca508a026c4e3184201346708d4d07d234f26a6c6e51c2631aa610c04d09c63084630c58329b130866678c2107d234aa610c6e518b22044953946310610136271804d1c560f7c0268c730dd2307e6e0925f06862ff2271c3df183e35344ce84e30dce36e46378c0f18c2185c29a83e918421bcc865535f93f232026dcc4e3148e1b9c6dc946519454d1e9ac8530a60f1b9c92f4d4d89c6013437383e919ce49fca2c44e3983e138c613c58313731b9c8f8455b90b24d7a271c04d0dce0fa42718c17184e204495394991061138e0268c1f07d20f3c4ce83df0dce4c1c2718cf31b8a26e46a644e38a6a1b9c9a3834711521d1c40884e31086216440192a707f608649e785cb0bfe156c0a081ed0bfa491a9e7ccc9288e34929a3c6e728ca32aa983c4231b654a069588776a48f065c3bb4e2d8be61ca260fce2d07d2491c63e8c1f1a5d491e37394f2a43f487c37f4e2d8dce013462f8e2d28ca335290fd2472081430e84f855ca167111c2228dca9c2f501c4384e1386c2204495394cd17e501361f48e13009a34f470b8e210b92338482fc3611ed7529c8544e179c26013463586e910224a9c670948d1061384e02686e71c2631bc672827b1c2e0f649888d409c2f01347098db9148e31ba709d34b009a185c3738e13181e228c43b8e169c7744fc43d4e1787722d9a709c6e728ca54126c5c275292530de13d94809823065c0f644e3896a138a521c74710063cda47dc76b105227922f8c6170ced14ee13a8d3885e30e9c93740bb868e0bc2026d34b07d2013405d85f10a7623ec5218cdd0a5e310a521c52f1b2123ee47d852f0dd6311430b881110ea0ee45af48fb8a5e09ec37587091022385c3f488750c2e20c41dc8b8c8a7723ec6528c1108461ba429d48fb9486291c47d92c31815291e373842294874b0c61b45f18e561bb453485cb079e06c45218a470dbe432454e809909da17c41f581ef075208d407f4d39906226dc8204cdd8dd6108a633c27b18bb42cc8204c538dd609ec627c811254e21d4624c37d0d9e18d261ed50707ed23ee60a8c0d180e14d447d8c10986f326c6548ca1194a327c2c084450a6a51ea07bc8a30c2e417a05dc04d01760a0c1ab83eb01ed26f6373949081ef41a4331872b24de02542e583e9079e0a944de80f70be611ec290857702fa060c0c091130a8e09940f984a700be535a4ded069035606c404a872b0dda29a41e193d7075226f407f84f1094608d40914c318c3a1bd43508c2f852619124dec1ab0b960f3c4de859481771cac02685cb079e41a4937899d14da30bc36f837506ee15ec03a8477093a4a4c27a8093017600ea617c5cb079e537ca4a83c900560cbc1f6852128ad29b60be818103d9115e22b94ca948f172c52183cf29be52541e4802b065e0fb4a2b4a438bde13042d949bd816a13d2290c5f308f615f2202c9990ce9087e23d86b8809b4d2c10f804d080a0fa4290853b0a521bac521453ba586333a290ccb5188634643758a46843f013420283e9043e1484373853b10224a9c43a89bd088629bc9618c5c937b))) (q (ReplayFast.packedGroup 6 0x3c440c18ea30c2229ac0fc87830f4e50240df92e5093e15eab04ce790aae1b5c74d84a109464c5477f52e58dda1bbc8cb814b25ca2d442c29608ac2f1bbc36b8eb51d823adc0c18059282615ea73cc6ed0dae39e475a8ec1030615ec250866c9cf3586473c85ff2c2d3a6e376866c9cf35874b0d8ec703063a6c0938a6b0f021e24977884f2c3e248473c8047038e0542b0fc4872c3d586e93484872c363c240c18ea314d61e24427961f8bfe1622b0dd26900ae0a1c12a82832c36587a934c057050e095414187170e2624849348310ac3f121c251961f03063bfc78085ff0a0616247b2881b108d587e36b857aac3b1b5c75a8ec11d5e060c1418057050e09542bd961b8e2e1c4c25088a112420c42b0cc7150e161842b0bc6ef1c422f7c13a8cccac2b11fc33356138e2a0c0ab08c5cf0aed4bb69768632ac1f3c4403295ee9dfb0c8c18d8efcac1b0934b05c31b053158266eb814b165d581e40d8812ac0b4994aae560389d2119aaf6c6ed2bda2d5a4a2c1092aba13744a256019cd2127473055ff9e12127477f55fd82420c52afdc10f0f6d57e60a58b34847b1bcc11e55f796a2052c71255f59c564b3472255f18b0a57c2af9cdeb259a3762af8c5871c4157be37793f2840f1b5c10582070af157b63778b430b062d3239dc1410e2a1c5c37686ef29a61cec54155eb8db21c5caf550c58dae4312af5d1e5084957a65bf814b15ad4fd638a871727ea03fc08d81f2aaaf013caab465d8cba198423f866cabcf1a64313868e985f1bd461747bf8f7e5442af2c4db101d578e31386af0d1d50f691c83f7056e50f2af0c33913a5577e37783d5081557761968660a53b09ec6dc486ba53a21aaaedc6e1073b198496b839cabb30b3c94855d78d5e196a846c02521190e76199839d053d575602d80c8aba7067499c55b7ab6e4772ae8c039053d573e13a8db8aa6f1474a9b55cd8d5e52d2ae5c51d0a2a41328dfc6af0cb9461e2a294e29f3f461c7cf8f8ea30f461c15682ab2335461e8c382af237d57262fe8226ab8f019c08683192759571638c871b03dd570e29e95c182ea15eaadfc6ef0b761c7aa68c12703f25342adec7190e3a0c42a98c0532a6156ee0be91dcab7314f455c4e178a6a185c2238633096a385aadbc0630ac956d609881350b6156ce2e4856aab631c5c38a81ecab5f071c0e090008e73144439c55ad820601f28fec33105bd423e37a908b852627ea753d1a323fa0aa48e64e778dd21d1a73ace771d4e071c73a4e77838a070473b5079a0f23f9a837d06f1fb941f67f5907d0386423a83cd08b038641e2837d06f0386420aad5cbfd170e09ec5b755a984da09c467655a7ab4e320c1368c22ab4f09d41388c02ab4b2adc4b7827b13651eb602482e90f5a42aaad1c04300f556861998a72ab3f00cc231559d87a607baacdcf4d05b1566628a85ab1515565e28a8a8aab2b096c32882a0ab27175409295918b2206daac7cf4d253d56363ab884d0b11562e20e850908e1562601f807aab0f170430855838046560aac2c3690765400e047808d2005560e01b8462a95300e401b94a8ab0320643b3557f8e621842a04c11328110cb612d832d053d55f67208e270b063922abdc53d0af11e2e247878aaaf310a4312439180d201ac1c850c9898e4322abbc5b90bbe16c219ac335054955d62dd91aea95f0914aa34db9a95e1b1c6dc54afa95e1bea9dbc065276e0a22ab9c7290bd655c628a84cea6af1a5c9ab556f8a9215ea4e9c61710ee221c4e98634a9d749eca75556d80ca40daa74c5eb29d103de37380f6a4070c6c90141e383ca078aab5c56f1e9955a60ec81b6a71b019c9c642a3a5ae0a8aab3c6531e89559602081290382042c0d2949900f5558e100840eaac3143c7b2555f8a063d92aaec509083a11baaadc12903ee069216ec2dd05b2098c34651818bf607ec8c05559826e26aa338c0410ce1102620483ff0e3d555e20b848b2aab155c22553bba776200a8bdc5bb22f5554e086807caaa31d5c03d554f8c4e4632a94c68909a14eee3fa8a9e954b052c48d4a9f86c60eca54dc43b094d2a5e2e492a094331fd41d946f98b061be24cdc07500e215142f5857e925f266c49749fb86d20e32444c87311124dec4e9c5f104ce0adc186499b93360ea45528a9704ea286454f861720824eec43d86f30fd2274c99a83e913f5286654d86af14312a6e54d899b152e185413a83b910f61fa499a89fb07d220c44e950858de23da250cd54f143254a454d86f10df622bc3f583e113a642141c6836907be27ea8c6c699231954a60398075152e286433083e10c26274c3799528943301cc03a8a190cc201d40388fb0943328641a48a9b07522a943788748aa9f0ea45525529a776266aa81c6592a053fce2818ff2a94f02fca5354658b7e5192908c5c924211fc639a87f090af1a2442b50b1879a42c2855c10721554e7e395939ea81f16e4a9452878dd6503a829c73105e113de034905289eb13dc38c84f49eb719049438f5a8f6f125c022807a87171edc3ab8079000e0a620b3cff309224a240b38019000a0e2aaa6c08d1e8552de3a3881110064a9ca5b83fcaa971b9c3a3554986a60d4407f460b8b82182aaa3c5e10c1155160ce8598aa871bacaa0c34924bd54fe0a587d8aa7354e49c3553d80c61182a9cd5390e4e1822a9cc5e10e5a) (q (ReplayFast.packedGroup 6 0x57b60fc816aabd7019423349f5820627d2af4c05b02bd574e02f86ef2ba5575e41a88290979574e2149602ab632f3413a8cbaa9a704b474a549f8dda0eac784548d80be57baa1ad1d309ee4f7600c846ea347468c8e682ab1f754a461079290a6ef538c2678f070dc14d9e10885a303714ce609d81b4a4b72dd45ae8bb6a37312442448fc4a29b016404344e589ca1684acb5105829650d485450ff84424b3a83ec14b215129d653a907ca17f0d1c843c6e521b94206049809727d1101625a84050b2d0aee34c82ba93431b9c4d050798d36496a55fc099012e2afa836d43f1221405e8439017038a4412478c8f120d9404680890ff038a4202809c22121b93ff6991955c9f030dbc8f24f35838a404a798cf8120f13cbe7978ffd1e620b8c79a4ffd85ca0b9c7c24fa181de03b404e83f29e67070c1124f2f9e663e0c1748fa09e1f189caeb4f07807200dc1bc4f0182ae05c40c8481f86260c549bb881e9dd70b4c1e690b11d930c4c75ec11b01850d9e2f5872882870d9c0a1837e9d731bbc77994131de93abe7578e689d6f4d8c44a46e38dc63352758c491092e3ac2759c14b15913ac6b078f169d5f124478b46e3888e33222f4c6d90e2e00c404b8021012647947fe809c825b43140a086d70bd23abc09681911e12081e250857a825b3abc2f49613025a050436b86e3040e15ec23d8eb09cf311ec2bd46e38dc63abc2f486ed0dae58542bd46e3825a062c37185e90dda39a47518efb0082049c0868e789d5f04b445e818b1d363abc7344eb18e2a1c5c8a694d31d393abe020812d0bd21bb445e86e31d46049c0878e7980f61d441398169070a100c1d546e3825a121c45e818b0dc6126c7344b03824e05a214dc24d05560a6a45ec6ed0cda3c222f4c12d03023c24371812d030205fc72f80411e12043c03d87510eae206c42685e90876155c2c485f91e0e22f4496c575094d22f6376866b0aea18ec8dc8f008bd304b40c0817f1cbe01042f446e38dda42fa2f4c10f00f61d4440d8f090dda19b4aff8f010a0611d41a8c63b0ccd08ae379892c825b58640a08e79031a05d40a08e79031a57ac376819507561b8c11585e9117a1bbc8cb855700e21c5438b83512c0204b458181f32b6241d405c8b7f041a0abc23d84772a92119c77943518dc608ac1a885831ceb3eb464043518dda08ac37791971cf205040ca83ab0dc617a445e848719ce2e1c75e82ab055e17fc7598eb106a20a9431d85ff021e149c75c95a3275211d245ec6ed0eca160c6768b8704e2305a3b2cb7f19c209c460745e984561b8c2ab81411cf2063437686ef02ea17a41418e571d5e3b447648041021658648cb8487093a01ec76587510bfe140c40d8ce719c2257c23a45e98e2a1c2c30881411cf20634376819504561b8c2ab88bd1d6e17a46738ce119021bcc3b245e9837e05040c695eb0dda06541d5855700e21c5c38986d70b0605cc2bb8eeb1cea4f742f4954922260c42775c6ed170e06fc75e8eeb1d924ccc02e82871de6094c7974eeb8dda2e1c0df805f0bfe3abc99982871d66094c1568eb09d7b17fc72a4eb78aae1bb475b8af50b062bf275bd5eb0dda0eac0a087150e2e07ccad89075016602e477548bd8dda08ac3779197028239e40ca83ab07ea1b8c2ab818d0e2a1c5cb008041025a06fc45e81f2825b08ac0a08e79031a1b8c37686ef232e2c0c6408ce70de6338423581612bd211fc67182930c2a191c3a6812c960715d475e48bd8dde41d405c857508ee119c75b422b8dc6155c0a08e79031a065438a87170dda1bbc0a5814d2ba60eacaf583f5160607ccad89619117a08ac83a80b301723bac2ba8eb7084e119a75bcec91e1e3adc7308301050e07ec779825326ce3cbe1568edc9dd701c436b85771e5e3b2475b8e611e164dc4180828702163bac779825309260c647e38edd26723c4a797c7170dde1c4c2338039050e1004889830c84571bbc1418e571d5e3b44764810b00be504c2ff8ecb04561ea47f948bd831a56c40ca8267041a1bb41d580710e161b5c20088bd0aee52341638f2ea91b3af46354f2f8e2e1c4c9b987c3061931aea4f948d18d522f609b88bc9607574c5818e790dc61c54797830302965824af682752bd1582637685f70b0657b4818c27515bd3cbe0a0818d06c21bb40ca83ab0296155c0b090310bee160caf68f2f0fda0e3c363863710f61fa499a83df163540c61b0814b028206340b090310dda1c541818b50aba7050473c817503192c0e3718e79028206340b886ed032a0eac0a58b02a8771b3c1be5339855a1ce2581c7150dda40e41ef8b032b62065c45e8ebd172a34f467e827526712c0ea1d8b0c8dc7050473c818d032a1c5438b86ed0dde1b5cb0486e32c2e05d41d58b911a5605c42bb8275236a22f41ef8d2714da33e4ae98b02ac2f1bbc0ba8c7c8dc7050473c8195031a058437686ef070a0eac3718cd50de61bec45787eb0dde1bb466a86f3071e0da41ef8c8e8dc7050473c818d032a582437186d70aee1bb43778be71c5609d40b8838507561c5438b91b5117a0f7c70f8a6d1aee574c5a246e38de61bec45886e30e8d40c63799030ac1358640a08e79031a058437686ef2c1205d475e8e25199a34a4379836120611d363a68884ac13050473c857503194b96085807a9cf31c5438586d71cf2155cb0b96091e12) (ReplayFast.packedGroup 6 0x5c47ea80d1024a001c27f85190a263fb47f482010122593c0b64007806e084c242863b01a2593c0098fed1fd63b34794829702d2126c7f0878725120b6c97587571fba01ec003829c852f3fac06881690f0e4a24975849b0eae0bdc14b8fdc8027593c01b8213090a18ec2a481711faa03440928e6f040214140b6808d00263f5c7ee813b0cad084e0b492890eae0ef479482131fba0b6c7f082f7821a1edc7f295671fdd0b6e01a82f7064e0b6a109c3bd1e5205a494487570f0e4bac24380d1052e084c7f080d305ed0ef60b487891076121cb18849f1fb23f947f585ff0f0a3d147f082f70ee658e2109cfef093a084a14bc2ad2cbe001c14b416982e23f54092816885ef0ca40b88fd501a2049401b8029005e07d473780ff2c8a04040908f291fb207e40b2816d2512023400187571fae01ec09d813d01bd0b6e2838ff10cb20a820d4d6370909037e24388bf1fdd03661cd8fe281af1a1437040d181a20c5c01a829f2c5603460688317024a00dc0118029005e07d47ee832306360c7c7f88fe11fbe035cb228f2901b20eb4a6a83c5077a3f5c06f919f1fb61c9c35c8fed05b6153426b8fe9270a52640d442db9cde192c7f740df9fba0c7c7ef80d9006e00bc014802306463fc401a8e6f0d0e4f2206ccfdd06363f840fa802f062e035c01480ff063e3f7c1918ff1006a39bc16f929f0d0e0d4ca6f83f281af3f741918ff10a2e3fa428d8fe7083a14747f6831f1fbe0c6c7f080df01b6036406b8317024a00d435882db05be0bdc1d683c51fb63f5c126859303521e3c3c9873d0ffe010c2eb8f290bfa5962b0dc6870dc1583e28b86851e79575e1cd84709ce3144cb2b8f290bf21414b2787b70ea21d6c42e883b116a136493085910ba5097e737961b1fda097c7f585f91fe2096c7ef8039004a598c2429567090e3f94aeb8e710a8a4b5aaebc5071fd2583c3c286730832575ab31cff11fbe03ac289847b1fd21a543399663010e3ca2b31c5f909364e1c6f7566187c20d6a31ec63d00f5597e1569552a27717f40fd8fe70a0644ec7f5565d813207d428a84a7065259127a2c7ff104a3f947a2955f1fcd3d1624385ff2c9e3d147f6850503f6564e29884d92a3649827a2cfef0ae2121c2ff82192c9e146c03a83390942193c7a28f2902463f943db875b10761e14981c0991f8d1e16b278fe92c1e140429847738a3607d41959645004222847f7406bac623f6403781f500d63f8408f87851fdd01ae035809103f614142ff964f03ea0c6c98187731e86474c0df87ff2b263f5aa8dc5910ba93d6e190951a89ef13dc2374ecd9d9a3fbc088c02711423f84aca96311fb204442178fe90122109c7f284f52c1e14047f585ff092a14c451788331eb621ba766d5171d9a58d47ee565b83ea0c5c18e965a9d9b14642ba8fd50ade545c0fa8e6f1d9a593c7f7864f117e3fc4191954d135a3f5ab2dd6451fc13b362838ff122aa3fba31ec49b1fd5084e3db8fe483eb07d4109820f042e3f5431e8fed1fd64cf43c487ff1d99593e08781132c9d5966b188fd8acaf3f947a28feeacab17f42ec565389120662b28cf4d05bd0436088810d2c9f3f64b188f28ac9b194c15055078426541ab25c789104a11d289dd13b2ac14e36087938c9f3704847cd56498a02106425e4f658a0620dc9918f64ac7f0a142424785866e455428d803301fd004e00880130f09406e281850520363f9a979d2f300f9547e10081fb1faa3f640bf963f1e5148deb1592370ca23fba32bc6570dc1498e02b8fdb05523f84b128fe3023e062c7ec8fef00d601647f2802722aa3fc41918fd503f23fac0899263092a17fc2838fe90a2655347eb951f0a6213644fe91870af1547e41b88330f06547a931c5010122044c250877f010e3f9425f802722aa3fc49d58fdd00d60c8c7f181831fd63f542ff849503f2498a9d5c4a10ca64eac2425647804202640718fe91fde021c25096411fcd5916037811f01fd209e14b92f300fd10b62168826ac8358bc089806d0a020244b208fe12b2a3ff499281fb2c8719047f647b98f7208a2b20c791097e044c2808feb0f163ff441b5595862e0c6418d831d1fbe3f74aca8ff0ac7f58bc7f08115055e010c03e8751103658f47f885172aba3fa2b1ec6bb1fc158ee2008fe2ac73141c7f8563789423fbab1ac6531fdd10369ad840d1fc558ce087807cac63062c7f1562f891e3faab16c51108e958ae1cc8fe2ac53127c8a648c9811e2322b13c3852b433f7c9c98fd68e73045419182ad09221ce2889c5ab25253d6e0fc8f5aa03715d47f64f5b8aea3f52238c4712c4d190639385718d763fc2238c1f703f63f5c7f685711cde11c4ad08fdc88e315d48898fdf1fce060c7948feb092611c43938ff088e311c479f8009203511c6288864104a2023c191807100d639bc7ad847105564c8c4128fdb0eb658a49928181091a01ec7ec8fe5007a07dc0fd8fd71fda025409b857124fa4564216803aac53042cb13c1811fb158960c18fe2a3b7476c54f5623877a0f5494f5621893a4552b0fc3d5016607ca9b2c56724224d927e1c48909223f0ab0ecdb50b063692b0dc56f25ad58660858222ac2f160c651858302962c8ab0acda91652052c655561382e606420d6c5bf0359583e27084db1fd1582673095d31cc9580e0bd94d3a9a63c12af7c1e12bd1)))) (q (q (ReplayFast.packedGroup 6 0xf47ea80df020201ac794808f011a03547ef8fd7143a005a147c0d9007a3f5406f810100d63ca40908fd903f2005c7f18385080205a4047808d2b4105a601e8fd501be04847ec81f9020201ac7948067222d036601e8fd501be04040358f2900ce0ab41558fe11fb63f8c09084011fb207e406c886f0ea205a400291d281b300f47ea80df02423f640fc808f011a589c06c416981be0404035863d1e51043612980df01d20a7a06cc0df007a3f54080806b1e52023c0088fdf02ca28949448fe50eae1eda01ec0d9007a05a47ee403d81be04340908fd9052e3f9c2ba8fed03f614147f585ff00d63ca424d91a9007a04040338291052a11fc5e28d1714820a3a14acbf51a7e241c147c28f10dd0a4606f810d02423f6414b8fe71fd617fc2ba91a91fda00f4080806b1e52019c31d8e711fd20344148829517290a5e01e881b01be0434090810100d63ca424885031e7e557423a8ff11fd218ec5108fdf063e1db4238819482d300f440d80df021a03a40358f291cde0a5c31d8a730ae63f9c80d938e807b3fac06f806b1e52043401e8fdd0ea2040407280e3000e39bc24d81690f6e3f6c7f292df04a60e84216403d908e1d4406f810d02423f64080806b1e52097c1558fef1fb63f8c7f5849b0bfe4b943db8589007a3f942a78a251fbe504c18f8fe70a06575c3b6425f81be0404035840d1e51043603580df024606047f140df877a043417b8fe70ae2037c28c82db1fd9037e17b8fe700ea01ac79483bd04be3f74156810d03ea1f0c7ef80df0c7643c49878751081b4fdc7f540df8ae20ef406f813b9faa0804b2140df881a0bdc7f3825f1fba0ef4086806b1e5215d47f58fed093617e4738813b1fd220dc29880df097d15c63208fdf012e0bdc7f38075077a07d432580ff066215c2325c3bd05ee3f9c28d85708c83103417b8fe7077a097c7ee831b00d63ca4156810d00ce023c46493250c764cfc27b8fe5084e190474585708c8301ac79483bd04be3f74243813a89ef011424b9632881b14147f682f71fce01d428385011fe24c0c7f442f788d60ef412f8fdd063601ac79482ad021a07d439c82f70922140c7f884f71fbe025c19880ff00e23f5432088d1081913de12f8fdd00d63ca41de82ad0e723fc423582f7066e13dc3208fd522c202547eb81ff0025190610080128b47168c0db44f784be3f74047850300d63ca424883bd06360ab4086840d80ce1da212fc33304bd0b6e2068fe284bf3fbc1de825f0ca215c212fc25f1fce0ef419c81f52c7a0a8416d896284bf194c12f865303ea146c4b1440dabae08047ea43bd9fc258ec81e438b865a4b7c189429b892258ca13fc2ab049a010cb19827f0f5e1d62088c29b00864bca035cfef2c4a3f542068ff107163f9c250864f22aa4cc401c81111fd2540c7f68fdd00d63faa1c5c3bd1fc25654b2796311fb258947ea8feb002b140c0fc848f07160054a1a440d877a58f21c5c48f07150ef6b188fd92c8e0ef42068ff0877b58c47ec81f50ee60ef47f396411fd110363c88fe5023e58c47ec96470c96021c0138feb0bfe125427b8fe71d9a4eac304840c89ef3fac24a85072c9e58c47ec96251faa07e42359641082e13dc320857c8c971e447f296311fb212847f3913b2c823fb4b2e8fe88c833fa428a965a881b2f149318fdc877b145c1959644871707e427b43278a0612245dd42f79fce3f7418d806d2c9e13fc35d8ff10a2e14747f48fed01221074b17930903f63f64b188f292aba20943ad807e85b70ce47f885171fd214747f6962f083a0244036964f09fe094c12d8fdb1fbe0c64a8f930884bf097cb264297ac5649520b4c04302024b9403e8fd9055e04847f0413b855a043499f807e81bf109c7f786bb2c423fc206bc4272c4103460fd8f2a800f39bc01b80071fce037c7eb813b027a034427f85110a1e14247f88fed1fd216ac06b84d681a303447f882970025034614b8fed02d2593c0038fe702e23f540688125005e07d435d8fe105b63f640fc81671e52591428a8fe90122474a16dc1690d7610347f04169866e3fc4194963c827f1a248fe40df82e23f5404680071fce0344b2785031e85004e3938fec800f0b6c79480130c76001c1c281711faa034401b8029005e39bc17b8fdd1fc604fc067820103f207f47f68fd91fae1464201813b027a4e4c74e8fdf1fc209441568299261e1d4406f807e827f05c47ea800705ee3f747f182db1e5205a4009863b070a01a40688037004600a401781f51cde0c9c1c58fe108020fccb2794d5027e0aac7f78fdb0c9a193c3708ff1027a3f5c046877110ca1ab43378357079a467a09fc037005e00a40118171000e0344009863b02d20b6c7948327070a07d47f1838b1fc210041f994d52c9e23247ef9393027d0e2e0b88fd505b63ca4009863b01a2049408682ad280a0e2a193c329065e3f847ef810d055a232217bd63500250b6e009847f02e23b342a4857882d3004c7f7864f2c71004e00981711faa00a401782971fda05a40fc8fd91d3a06a63208fe082d300dc0b881a91e52593c7ea8125267a05a494485070eae3fc43db8fe52c423fba0d4c037002606a214bc54902e2084e2e7857882d300dc0098485090e05c47ea80d1024a4cf48e9928900065542009c1711faa034409284ff0a32144c7f68fe904020244b2791d2800f) (q (ReplayFast.packedGroup 6 0xf4c9b94f498a123d2281ec4db2c911e4e0378792a03b140cb2942958bee0a5280dc627237d40360819588a00b00fcad650038382556a432c72d10c919360f0864c840b074c1024ff18116400a0dec20d03793fbe37795209ddb15147764fed885e51e27f4c069215d3f9e2e186109f930dc4a4e4fc3a28a103a7dfc283050e0954ade4f33823242d2704c6e50dd6337a68bc1192019200603088008b47041479941db842204c40ed85a299e716ac93d433186621a248d943338bae21743d1425b84b6123c7e1425b84b6125424d8fbe84b7096c91042a586660a92672c6e519a7228c3a3887711621bec36386cb0c6642a421d81410ad121ae223858310d532e637285831971237e37288111f9a21d436388de997314d4454946b10b2136c2cb424595f633cc1228ce5197231846694cefa77e1bfa675c6f11f99331e1a086a90d7932e61228ce51972331a511c5eb0b7646d4a158a229973091467288cb0a5e32e260ace090e092bee395824519ca331c57d8cb9048a14bc6724afb95f633ac37387030cc633bc45193d310ee10ec7e489a9182932a6534804c970b16f48d74afb990e32a41228ce515f6088468b8b8506920ff4403874b19d61b9ca5d8fec9a2f321c6548b850692091468b8ce494d31a6c5344d1799d61b9c68b4c87848a33946438fe919723f9c66988cb198d087ea28857707c6087a7f3cc87048a33942c18fe69fc708ec2094c879fc622c41f08c8726961bf46794fed8e52173c0504feb84aa47f27f4c24519ca161c7f3d34b19e50bd63e982f49fcb056c22d85688c1f183c2bd4fe3aa9633aa7f0c7350b8a18427efc5c325cd312e0ce8c4a848b1784122439387261bea7eec53520ee1664608c1411821091639682449fb711fca594fd98d3648527ebc615185d091630386090b82334c3748219048a4af46544fd590160fe27e4c66319de4a345c24f798296072a7bbc45f08ca017c93b4f7584f642da739c635136e39ca7b0c0ff0bde1ac4a5885b30b5e148c36d83df07d24e4c34a4f45aa6a17bc35891e28bdb3bb426680ff035b17b40d64f43814a490c17a4f3f8d5e413434a869911153cae37386e91bb118ae313862b05bd3ca62e385649e033c1c1424ecda36a0d9c06b934e9ce70d8c1c04e7184ea516c1dc4999896a266433a4e6f8c2a242a736c6e914b5382629e91dd0aca018c231842702fa15ea6ffd2c7071934de34b8a689a2f1d1c2ff94c0927709d437488a310224a0c43b92a70aae24ec1dc4d1584ea2872627c4d70d1d30f61b488a497eb17ac8c44bbb86922d7a52ac557215129062f58545227928ee62c8c5f16c6573c6054a258096112cac080a8943b1bac62749d184f621cc3f08c4892c7037c36d90c892930bc46d441678a06059a468c1f9044923261b190f490cb17943dbc6b50e5111c628a84708f5f0ccc9024793823a2352069c589108e212c40d87a708de037406982248f0b12648c0934125c91dcea0492f10fb51dc60948670801f142c007476d8412092407483f281db038c0768248826b04d49fc47698cee419c1d8473988ee14f4377845b093e541478092d325ae00ea353d171259d195e09881b6840b04c410281b68c9b0464325c05b0185190634983130a2e2a5231ec6971ec118de31b863d1ef20aac8ae463d855e0aa47bb4637a2ae3dd415691528c1b0f142d446038d320b4c1e683128b4b1bac92f457399b22df4606928d19b515c622e901c8a4314f48ee95c30aca056c0ab84812a0a45d225fc295097e2fa226bc2b7076112fe14a86f31a660f846d586e52a810a5614a938688eb0f540f6440b936e18da17bc547090215ea14ac69f052a0bdc3798d3307c236ac20586f31a660f846d58c3d0d7911c621484d688170d245f442f78d6a1adc37982f70816274468a85e108fe15f41de916088171adc35a82f70bc20fc42058a37147610361de80fe881711fc9f544098c12086495e43bd8486182217bc3030b8617042958dff05b71614a6c429f8e5a181a14ac2950de21bcc69b8e310e5a178430583e11c3a0cdc6d786b9052e37942c2829f0c1a08644f0429f8b8614ac704429782ea148214ac6f10de61b943578d3707c236bc3a3880307ee1bc41a48bec8523026428a8a54851f084496d425f8712135a12dcfc3092e3f220fac6270cc906a631694f882db0294a224169a4fe530a09dc2670c05043634c82d30d25037e26388cc81b30f3c377840a80f31ba4927406b8d36252201ec3371ce5005e09895688027044c3534005807a01ac002818c800f1c0c1d54005800a037c0908fe106323f7c18e8ff1063648dc7ee4005800a141428380131fe1001600b8fdd000a58ac01e8fd501be0404074806b1e520a949708fdb055e3f847f781210ca63f640b38fe6800b001401e8fd504023fb400b8fdd000e05a40d44005802e3f74003803d1faa037c080806b1e52019c98d8005008605b47ed83850219001e01e8fd501be0404074806b1e52001c0fa8e6f011e024404680d5000600447ef8fe91fae01e412d83c51d3e1d449c5926d25b609cc34c85a502ca587c20491aa802f00f47ea80df020201ac79480671cda005c1fa80d90ea21d5c09d87a91fb207e4b0c886f011a401206cc0d904bd04ee2018fe2802f0a3c7f080d9002e0a4401e813a85230a3c7f0803d1faa01ac88d8f28802f) (ReplayFast.packedGroup 6 0x25ec93888451ece36cc0ce83630dd648c24cfc91b258256124bdc97b260607444708845079a3dcc6c1822128fe200c1fe8349175525ee375930303a20f547b388e1108a0f3438e8141029625ec9c5926d1c3e4e3a4bdd1dd1c49238642293030e3a25ec4cf8f730282052c8ee93f70e3a0f4442288e112f6267c4fd8363215205040a591dd25c127ee0ce86eb271d278638295bb0af1267e4bd83cd07a2267c6ab8d151739267e4bd9303079a267c5d38d151afd267e4bd88e5108925ee98183cd0e2225ec64992d50a5e32324bdc8e1108a067438892d526060f444bd8cb3193608843a782f118f125ee422930307a225ec65283d107aa4c0c422871111c206744bd91450e9e0bc4641497b92f621b44c1c6e72a822dfa4bdc52f19451d3e3a7958491c33d9c1e888e1194225de5d98d151b59238698187111ece211447082f111ca34cc5f488af1c5d2396375943e91c3335c66c886d8dce50fa422c1d126060f54388884510da0bc45a8484587a20f54981884510da2bd45838ad7169a22be1a4947c90db0f441ea884510da2b1c57b8349260d21b61e883d503a2211443686eb26e6497a436c71107aa4b5443688ae9187345458448af8a5e2b3a436c3d51a2a14bc598484595d6190e5668d151649102e29e85652b86190cadc41d183a2102c41ec6e52171190e21395168c0314f48ee95c31e7e109c2b241d188161b949818f67079a0f4438e87170c8620f46498c8b12ee32444bd8221108a323c29e91dd02ae15943008587191a114c79f87470e12200c3cf83fd03a220047a692428c0308841fc932b101231d443695b90b9e1802422c221115e3f54422483d8dca23047b393030c8620f44708cd7199a14d40ce86e525624cdc2cc95850b9e3204461898311ca4faa4c1c6f7232e1bfa472c47f11c925fe097857891c3190c9818f67107a335c0ce899f125e1c7429e91dd02ae15940ad88e1116225fc97f935e92ff267c497862911cb512467148e18fea214cac283b319021b4483f8ab8907b190c7b383d1107a328445bc2210dca4af241ec64307a2102c1e68711033a22dc110883d11c2327c2c18a7691c3102c32188b7044214f438e856508760f444c1897f0dca1c5c4708c770a42329c9e98ca491c33fd4321483d8442173c2fd883d193e14f4adc857911b705cca0d48b78dca1a9a457c58320ed190e98183d50dca1c7438b8af511ca238432185870b062bb457891dd02ae0bfc2298af71e7e1d1c3f6843b0a7a3f9447088e512be2be47e4876f1fde2b9c0b0835f208d190e9ed87170e3a0f441ea840b079a2ba47b38af30c862384472883f20ee2bc42908ceb15f1190e5758ac70dee2b9c1d586f30dfa22c445788bb107e1fac405907713f60fdc57882a90a7a47748d0855382b6480226bc6af2099102e26b93030dee4e2c205919729b1135e4f0938b26063d9c1ea840b07a22c4c372871129b2501446d8ccd15ea154c2ab819d0c865124671847f19c24fac37d94770b9e1b2c12285992566135a321c8b1116e1fd442988830b32173c9f5872908d611fc34f8ce307661bc4367864291b7160c64f8af1044206741fc8803100a1fd445988db0765501666b8583199527862058fad07aa2b9c9c58c7d07a24c0c63b8c810442160c4f053f9aa0a00ec317894aa2770084acf4f41833a2a7a205c40b16264c0c1ea83d127f2153cb0b814b22762b3413a8f40a7f34fe49c5c14127154fe61e8840b1b4a573c5d8440b9626050437293031ece1c748ee840b02964fdc9c7819d1c36573c5ee53f79c4234545ef53bf84422592205c3d50e3a05048ee840b15a60f549ddcd151685102e98183d51626318456b94d90aae280445886fb0d8e2d3413a840b2669135e35784d72bcd4eae11089e0a7274eec1fc538fa0260a0438491e70672099c3cf82b70616026c8b5538b8e3a4772589d4d90e3a0f441e683d5270a4c0c0a091dd271635cc58982211746421e1a49086a717160c58b814b19254e160a08b0f1916052c8ee8d50a70706745ee526d993249b458d537386922b7a70fc19d1c3e052c66f53419a2a2c6298dc6c924a54c263338f9ea6071c741814aad803e00a40378aaca5ff252c9789504a5e7545c7d852f1884e570a970cda525bf34545d85237833a052c91b48b991721e9a96bccf5154a322a967d26129c615ea954c949195636ccb0a9050a4db052c6bb526380ca504a556c15f032122e63c194189127040c449483da0ee067441e8843266e22e455683b2a0a3414483b524fa9463de2921c09b06720c2a8d5c10501551a1638e87110bd646bc34291aaa37f1ba43758c9e98bb0d8c13a8c5c81430884050511982963dca85ec6e90dd62dea7b3c3d5079a1a149214897a24e440c88c90bd112e3d9a8a2cce115ee088465246858a8a1c7438b87110bd60d9c8d7914507de16bc28b88c70d0a46fc2bf5243879a0f4438e87110bd646ac8d75237a5523de2910d2ff0f3147f62a285eb12d146fe32a86b8a357083ca0d519f8e0a56ec2bd5175a3ba45c684b8f3ea2bb42d4185496992d2454e4638578a28b15148d786e1041e4ce289dcb250296369288dc6d90dbe5942163c5f3058d3cfe0ab815b0075168e0fb85a29a6f189c79f4ca99a6e32a288bc1f72ac91e160228784a1eb10dcb0740158226005285bc1f9270542be04795c6a0cf))) (q (ReplayFast.packedGroup 6 0x2d1e26e8894964f24d498b945c962b0154043476598d61d92478cb1511e12c8e0ce91e6964319cc8fd4b17812a4c8258ad011038e07047ff4b1388ca40642314b0fa44e12249164b0789c2012c2448417064e581c22649e193c205aa582c08b0122402a2d3c5a70a2a538a57fd64b267903462fe80d095ef140426e853126b202aa574c5c10ad91f2604687c8957b3cfc2b44a19a18e17fc879454d8a9a286253bc76f0a8e4fb250cc54b007505960fc816493c31444b25497b90424a24af644058c3a1a8420244ef89de42d24b1c10d0a2e46324a4c05d050d240e128831f0589240634c862f05a21a3a472c3cd05a64fa2461c6eb2991229628b95288b3f025c2cf4845811a4f12068c50102260344a084843841e0f0c99c48058922480a3c9cb6916c611145af47458c5a18bc79f46dba59e55c40ba862d14b21a3c1e093768bbb1bbc8dd45b5a5e649d2266c27b05010ffe2a285788413065ca0781970b6a0ffc08e820907c609221ffc11d041201bc2ee8249080e0ffc1ef84cd01fe42041f08fa0899b01bc07884cd1ec1177608e820900de17747fd80fe8bbb13342ee45b5823a01bc0cb85bf0f26258c40285b5013200f42f585b10db61d1434745b58b7e16cc2da86db0e4e1a52402c0f1099a16cc2da8fc70db61a523c9c5bf023a01bc04b8793099a16cc2da8fc70db618f434687458e361a643a2818529e117762dc85dd0b651fae0f481f30b7e548a3f1d28b28311dde047831926491d765ca8b9b0b062e42362cf4927465572321c5a922f24d9c2b34621997635ac6fd8bcd04ea528479644df8a2e2a2a1fdc5cf24a507460cb9392829b05341ea81d107f61b145ab8d1515bd0fee98181d11ece053436283cd09be360c38e862107f63892310ce330c3f0674a9f87df266e2a7a26fc64311ca1b121fdc3631ed5053632186c507f60f3438e87170e2221140a684df0c3e0884310875d1aea2e8c1788cf906c21bd41498dff07f11d763628643029a137c30f8221033a4e4a310c221246e1bac93f814b12360e0c1788b8904ea4a6230fc4df0c860f5438887170e3a0f341fd88450d8a0bc4310861f11862b22310d3bb15a5187e1b085350c421d7430f93408ebb34545a9462195b61bd41b68ad889bf190c7b383d50e220f341fd84df162a2d2c56a82f1160a187e84787ef100a1fca26fc14d0e221c5c38e83cd07f621143218f6709be35c470e8bdd04421c44178897b1a4d176670d8d1517b9137e0a6864304423d9c38883cd0d8a0bc426f87e32a7d137e67d8ba506924e620a6cf6726060f5438887170e3a0f341fd88450c861b14170814d1c6235e45f48b471c3254fc3ef87eb211e0bc4699414d8e221c5c38e8845029a2c5c6b98d8102960bc4a4a8cfd06fe1bd43ef8ba70fd64ada0a6c71109be2d045a78535029a0bc458387d915ae1f7c3f5908e829b240c48083630dd605340a382f1160e1bd456b908f0fda1fbc3f087f5114a201441892390c42187c30e873d0f8e4ee41fb44df8e22067426f8e2305e234a454f87f717be1fbc84744df833a14d40a592372a7e086c3ef87e725621e7442191670b3247cc2ae850b09be012c8d585d910ba1d72321c6c507f6074498183d5079a0f4438e87170e22190c6aa8b231b7636dc4228da3029636d430a8bb504ea39ca321c6431ece0f4438887170e3a0f341ea83fb03a236cc4228da11aa636bc59086c517660bc468486f52a7e1f7c3f5908a8c870f440e886430eee36a429e83fb1b861c7436286eb1b822af49e947778e221c5c38e83d1079a07441fd8643108a252438887170e3a0f441e683d503a20fec3218777108a35440ce8da70d8a341c37a8a9f0fee1fbc8458bb08eef2ca44228b1e8c8714d41e883d50d8a0fec1e6871113c21ddc53b8a190c8529de6ac82f119ea43346ab4a19833a48dca9f85fb25021f7a3bbc3d103a20b8493886c507aa2ca40ce854f2c2a1ddc54f49e18d8a0fec0e88f6707aa0f341e882e113c22864938819d1651286617083d1079a0f547b381d107f61b144f087110e3a28640ce82f115fe2c9c56682930dea0d8c37587470fda0e3250cc2f114ed27862a7871d0e2227843f68a1905e24aa49384a19943229de587938525ae427c83b4a19a0a2052c5938aff0dea422c56649e18fea20fc83b8a9f27091b161fd8f67079a0f4438e87170e221b1442289e1193e32846538c8b0a6a0bc463b83690dea0db465249e18e221c5c38e83cd07f61b1442293031ece28644f04845908a1c0a50cc71114320bc45b88b7f16fa2dcc110819d0e9d286638882f114ed2116178853d05fe467c42294a9143129de1a48a7723de1fd4aa58ae919ae32040ce958495d30d2411083fd100a1fbc641908f19d129de1a48c93191e08841fe8e771005286624e951693c30f341ea8ae907f62be43628711158e0d241788ae70a7314e4847497b9f82423a470cca115d6067464548458a7a27823e5c1bb03724f7c09e803701f612142bf46c587a24c0c0e88f6719be339c1ea8afd195608843e583cd19320f5457e819d0fea0ecc362874687f707449818f67079a0f4442288e112f6339c6558cdf193208840ce8a7721ba0fec3628a19100529de1e8949093f708440dc47778fee1fec420879d10b241dc7bc85fb0eed1a9e29a819d00f2296c2fd86a692f70f440e888e105c2) (q (ReplayFast.packedGroup 6 0x49844d78447228624f422386ad033a31ac25849af9e56378c29a961124a125c6332845f104610de2238437127b31ac6f24437888e450c912892f0b2626540ce843689632ccc2e2852d1bd910de2238c6b1bf62ccc2e28cb91bd90a7e2589261053e1caca6d84cf086e0e7449e492798a25404928439d8dda1b84357839c853f12c493084af1e56249c6e48dd31b8e0a7c37889711b9d0a7e29a8f9324a2372c2e7829e93373e4c9c38dca924f12c4930892712e319b47874927896225c449f8535095e3cac4c984470a5a31ac6f6872d23be4942356c9950aed12c6493869500ea249c34a898f0d2a117c25889708d2b189c357869489633cac3328993127e19bc29a844723da24bc8a19225096226541d787270d2a48ac309862d06424bb4a8b92230c7e1ab4ac549959ad6359c378886b0bc2358a4c9cdd91bee37cc3788f93060637aa4c7cdd3210a373a411cdf7210a37ca356c8230d5925c66f18dd51bca4f3c635493f9bbe42146ed4927856e249c49f86ed2b1e1a6426b89711b9235745918cac92e33cac4b88de3131e37524b8cf2b12e2263c6af8b23195d263e22388c118d64cdc6b3934d196d25c66b28b23196924fe493832f056e3cac4b8893f05b209844ca8993131d2656a4e871309ad264e19782d90c5e098433289930d1a1c4c37049938e4e586c7568f1b0b263c9249fcf2b12e2053449f498f9bc637546f28987888e31aa4b8cdc91aba06749aa493f8d32117c49f86d50d1a1abc3328f1b09b63c4249fc6991e564b9c38f87250e461a3482681f512e2378c6ea893f1bc925c622f892f11ea25c44bcc52d1bad25c62238df31bd6160c6754927865e249c38986992b3524fe9e793d2925f48a491285932285249e197845f124e0b6416e82610e4e1abcb0d86ed125d249e15b8f2b05a2249c376872b0e3e588c5888aed234e4d32493c45f124e1b5434687270d5e24be3328f1b1d5a3c9478885931bc64f3c6ea4927856e249c3968723209a24ba499c53506c61bc41b6492f9e5624bc4609337269a35946af8d63184e35aa497ccbb232e33ac65b4927829a1c7a48cc3cd18e92456a93936a921b0d2471d48f78e561c0cae6866891eb377c9e88df691db16e418148eb8dc210c600f843091cf57e46ef48d78b723dea41fc5eb07fd20be357954e8df3177c9e646778bc21816357872889f71a6438f442b859e172c05f8605085610d427d4605803e0f3c01d83c52a550ea600f882f153a0b3c2a643098e521a7c1d886cf0ced03ce31386af12f21a3a03ac66920d101c61cc832c80df1154794402d878a06e2015c6270d3254cc34a401fa1260ea400f4029882e112a00fc02d005601c4037801f046e064c0c6893f122a0e940a0891900ea3dba00fc02d127e00b484b801f0052057c0158993124e24bc48a88d7249501d63798918805b01d45269093212e01d4015802d01e60f844df40f3946a28fc184802b130e23ac47a823707a61bf44588853107e00b42e7899b146e14d47da8fdd0b2e172c26d8a3080eb266c8498a1500560e94497909701e626bc4c78971132a160c37e88b1107e3ed421d807500de129a079d40d24fe00ac07986050fb20f7c502460581e6285401583a513ce29fc552890d046e3d62079ca1500560e940799093125e28a447389f90df22994528858311d61812473c9c91386160c47585cb11cd1be684980f3142a00ac1d28a29125e22c43f0893311da4cd437c82750de62762476c9f113de160c47585cb11d91be645888530fc200ac88f892f00ea01c403787d9028206342bd8219046e14cc37c954511ed28a6849852d125d285684b802b00e2285411b8aac81e7425c0794a0b85523962079c0f3005601c40378029003e282c0af84030319282e0388aad01e700ac11b80f2926f09b4140493387be00aa079c02b07be00ac39783d301e601d4038806f0052007c4cd90c50af64b6c38f959d094e13c47a3491f8dde170497348698b7649e23a4d15b1efe0aac8b240f5a61e1d44b2f40e58a0611ba039c591099d00ae434807500de28a41d38749123e00ac49f8933126e199c709895e805700ac00f886914520a1c48f83a701ea0394039806f06b64c2248fc07500e601c42be8fb10e4e19823a4c02d123e261c3a4827514891d2650588691452261c1d38a4d005a247c1a493010d961d22683c3d5017e2e7634d83149453341c1d588689423185471d863490d328446938a2910d201d40398071173a05044c7857b23b227243798f6e9a4f03cc072807100de2e740c981590491284684b8a10945321a49d08a7f00de01c40c98b9d02b2182c9394869a74228a44d78869125e153c50848699a4e160c03a80710afa2e742e7814110d1349e10c8a14945301c40378a290282064254dc1fb04492846038806f142128a69d0807500e601c4514857b23b242b44f34a298612492c2f0892e942328440c94a1580e201bc0c94a1184722ab2311c6150c45282e6838a29141601d4037899b142a0c242f0892f212e28442c186ff116220fc54d8fb49a0f424c1d44cfb8c4e1abc3304cf58e1a1a32674c2af1f39275e11d89d699af0b5c1e44c758d32475436c86dd0e3e1c8c8c64c6b8dce4f4a1e3c6e1078e566a5d2c6f10de62e625cec06f00e206425a8cdf51e9e310a5a7c32f22352d2e88791b91f95226661888990d79) (ReplayFast.packedGroup 6 0x24ee0158793104524be4dc87ca90f312bc4d04823904600ac43c89279ba614b46f848799e563eb48f8886b97ea344a411c8ed0055067e795819e8f97376407b802b1e5623044089337254e32d4a9f8b310b7e17ac8d781972b0a462468c47b18d3650523c9c5bd06051d06223886b0d8e1b2443c86328d5b172c05a903e873b4b346f5407987a6172c9ab402b80564d2c03c402b80560d366ec8caf1a2a2f02015c07900563cac07b86ad069a378c6c68cb1187e09ec62888a32a161a7c6f3869707390d3629a834d0e8230b46298c9a8e831c243f48423180e3cb45af434d9b22310c65a892718a20d8c46084af0d3e4cdc5a8834d26991ab6376872b20f21ab4658911916591ab6376872b20f21ab426c8f2b0e82067429a88a31182312c3a592b1266e173c8b394b50d3e1af454f83b50632326c4c280d125791d0637690790d491ab6395918b196a2cc40ce899f0c6b0bc468c434d856e1a5c34840f79aca323468a8b9e80f303dc1a68079197634545e64079805601e41a683e10c691a965678d1515d918d67d683af1a2626e21d7c5c320710d3603c802b1bee0d3437983ae886f3eb41d7c3e11a3101e603c80f781ee37621cec7d310ee48d431a82b70c261a3a07bcddf195e573c5e040799e5601e46f18de9057e32c203ccf2b005601e407b819f073a37f4a10947708760ebc65d8a550a6a10dc52d46218d3602fc189439d80563cac03c819f073a36544518c9b2a1630b434d814d09621a7c9c384b7a98e26e2258c74b2bc21af21cec0f71e5600ac03c819f0a6a0e74386869b09621a7c39485cf24a21a7c38487fd23e212dc33994ed076112de9c393e689633cac451874b18a21af462283490f2651da1cec2bf073a47c49c39196873b0afc451874b110e1a7c62886bd06720914603947728ba274c21d84af21a50afe4518877057e292c7b442bf907a155c8f8419f9b220afc6fb869f033e536215fc8a30e961af41a48bc681ef01e40158f2b1aca35ac6a78d6901ee1a6c61482bf18a103de6a79477087603dc15fc69f073903de451874b110e508413380f728ba314435e82b7095e30a419c90d3061901e679580791bd242146f286af057e4ff425f42bf9f264e1c6f040799e5600ac03c82bf0d2e1c243fe84b1096e37ec31386af0d1e0adc1d783b0896f14d479584b71b261abc31086a3a98e47c225bc5351e5612dc3108695914621dc8f89197107a3da42ab8a4a8c4343ac34b872d0b861ca42e79251095e3ddc27944b791461d2c34f86af0d7a0d245e444b18c7652f43104437997609ec47389a9188d0ebe1b18cba857f35ac15f8d670d5e0e763d891f0857f1bc47e682c12a1d01e66f18d651b220afc68c839d1be61abc0cf801f0d2e135c26186af0c4e1a3c03c946b033a10ec59883f125a21f0a1cecdf70de20d367c98deb0583170c18142bf9bee0da4379842318861bec45888bb0fea202c1d983b107ee067415b83390d7e2cc214fc4b5164d067e96693871bd500ae015819f1ba237345df942104ea32b2109c01f07ca54d4aa48fe2833f00ac7958213033e37549e7829e833f084c0cf82bf034212c215fc2130056067c6ee94730a6a2f2c7e7893b15f5084e015819f04263cac6ec8df51bc612d429a88c1299e494c43e819d0b9e203c598839d1be5084e6b48d651abe35840d0c447096a385ca808b26833f00ac79582131b92374c6ae8dd11b8e373429a88c1266e067c6c481a1075e1bcc1f08d1083430f84ac28d10833f230499b834d033e068434f867313361b2c1db41a191461d2c35e8349177d067e1a684b728ee112421f8a33145e067c0d082bf0d3e4e1c63090b2857f228c3a580f70d7a0b0415f811526090ebe30b899b249a1a7c1d780f6869b14d446092b11146221ca3b8449087e28cc517945d22d2459c2cb86a30d4a0b040cf81a1086e1d041a688632caa4372109c02b042637546ee8dd9096312d44d0869f270e25e221bc19f03424c1214fd4771bcd084e795802b04260a7c21b88a3102221dc4598447126a242c6fe86c70df510de6fa8de30a6a533c929819d0b9e2cc41cec39d080b14b46f5439d803e292439693cd10ca0cdc4e3429f9ad235946b08d6b096a111c29a8b272a121a7c3d8421384260a7c2238c6b28ee37e214fcde31bea37dc6f98535096a1a848c1861d080a266496685cf033a37aca628b30842735a46b28d611ace12d422386a1164d00ae015821300ea1bb4ae686270b52084436986e084271ab410940798d5e189c46080792562173c8b38605095e33d2109c02b032e084c6e48dd31b8e373c378829f00f23e4c2e78dcb0b8a1f2a14fc6f1086d084e49f802b104606f42238197042604f4a91421398d63794109807880570a7c36b839d0e5612c449795cd0d5e135c34a802b0d3255ac94f493d833a02947ff492f80ea0e761ce86ad8cda1ab23d8d3872a1d1ab6787901b24c234da1cec39d131d10de7c983031b950e7649f829f0cca117c1ce870f104610dc258d4e30b4e1ec21cec29f0cca0e74299845f1326111c8a18c6b1f9e37946fd8583033a37b4a2c8b32873b117c6b28d5f1ac235ac6b384470de22654435892f1ac6538c3589386853f0a7c38c84b10d5a189c26b926107391ab603a84b1853e1c5438c84b10c4e1abc26b92612bb512c64c7829f127e199422f8971095e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f1a14fd2870d0a148407b802b0c160fa414f874f287e37c214fc29f19751a166fb80f71f5a1a12290c99300562cd42908b3081ef03dc457cd91175a345464d474f8a7a3392266c53d11a903de4c984cd01ee00ac39582f120d222bc4b8874f1d9a26fa3a7ccb51bd634645e3822106921d3c9c0819d02824bd46f149bf8dce230499b89af2b0a55040ce8bc2935f31e468a8b8c915f2cc45768b01115e2b3a4b8cd6510da358a266c99301ee133437389af12e237c24d7c4cd132603dc01585210a7a1b9c40888a919ca3da443a879d0d8e18cc21d921b269e05046598c8d21fe32c2290c53d19ca2bb2266c99301ee00ac6b28b311bd608842668d190e9e065c0ce95751bc51336524802b0a42171c26645218dde102e290840a934303a4935499f8be603fa2a1c5c925ea159c2a1822c9337266c26e84db2085266e90684e1208926661f08fa10f251ede2f987b6932b4b6cace42318bca179c1f1823093274b0c015498f9062246c1338985828224fa4bcc5c91829259ea548462927f41d4a298d068c430f54310459fa7860c3207bc60b005700ac1ef80f6803f007c2cf492f803e2c5a2a6c01f0a99242e00f8abc91ef007c53b4745803e1d12300c01f0c0123d600f93f89003007c40045ed803e17b2473c01f1e891ce600f87388a43007c2904291803e0a4209ac01f026918a600f862891ab007c6a6442d803e10b243cc01f2ad900f600f803c9047007ca5647cb803e4f223e1c01f27e91ec600f95488f27007ca9a46a5803e54da351c01f1dd91a5600f903687bb007c1ee4635803e5412118c01f0461186e00f94d48b2f007ca5c4595803e4ef22afc01f11a9148e00f8e5a896f007c3e144b3803e1652206c01f1d39102600f90f887f3007c873434d803e3f1a07fc01f01fd00ee00f803a857f007c91d419f90fe30ba07bc34d1e5603dc395819f057e2c7464d814b10224a9c178891b1a050afe0cf82bf1b2203dc39586ed005632a46c4844719364bec5d642bf803e067c5068d9101ee00ac64d8f4b163a052c829896720d2340c5d686690a7609d47388aa510ca365436686190c361f943ef83eb105e573435788ed10ee1f4c9588c2d05060d5c2e785e71b1a12cc1a282ed2122166407f817d0b2e1124867919d064204042868fe8833f067c15f80f71e560fe440892a70d4a1024206814b1a2a246c9d083a7171910361108747100625945bb4409996634545e243f9833e03dc3958f2b196a462c40892a7123618d21cec2211e6d0afe79581a18bc210220cfc0f70dda00ac395819f19520afc79581a110224a9c1ce8cad1876511c1f48d10834303dc376802b0e56067c65482bf1e5626743818669105e0fe4223840d19620684122440d9a2a51dc5e543f9995a34545df439d884614b462042bf8dda00ac3958ca90a45067e7a580f79e5603dc0cf86a31b2d067e1fc839d01ee3cac0cf8df10f622cd4454879d102221041108cbb11ce3de483b8197170a37a20cfc19f01ee0afa1fccf2b01ee148c34a892681ef0b0407b429f9f5a31e207bc01f270e1a7c01583ed07d6178447680f71b2228346c48d8d088e0a7c6ca86b1081903de9c383f91bee23d407b86af18d637ea1fcc3030e3a1c6401583e91e560fe400f93870d3e17841f4881111463eb462888751a22270460d890b0962182430995390486258c01e43f99f5a34621cec39d0b961714493839d0b96171415f8522873b0c0c1ce83f9096e365a1fcc39d0606157c79587931be20fe43d8d0e117990fe6015899d1bd214d479583f88f270e7418182be873b0c0c6fb839d00563cac40888b30dfa1a161f48d188abf0c0c2918927057f3cac2af82bf232d157e79591f08ab310c48c645239bd613362968dcc87f332ec4088fcf254e10ec4d48c47288e0fa468e40f79e5623d4a3b8dfc80f3177cabb94810b6500ae1a6802b07f216f48fe855900560fe42de84cd0f6201e407b8f2b0a46230499b887d0e560d9ca7491af0d3e12bc0cb945d153e321a291c0f71e56310c6fa82bd0e121f5c5e382ed04da32d2266c4cd01ee3cac2918b1d0e121fa4a9f8c9a8a473cac2af84cd00560fe42de85590e561bb434d86850e3d13362ac872b07f203dc0158f2b0a461e4c3769079185a133464d47939e5615641fc872b0dda41e42afc4231776497a291c72b0dda41e462188c1266e21f42f58a411bea0af418443f987f24d2c2ac44058a4616ca1fcc02b0bd600ac47683f912f2371a1fcc4051e5600ac2ac88ed0e8e200c2af88f70f2614b42ff83f91b111e4e85994771bdd157e01588ed0abe36242968d8e8abf00ac07b84051e5623b4211855f187600ac2a28f2b01ee15642af8dcb296a1a7c39586ed029a1e4c2df943f16551e4e2d7871f095e1a644d08dd08abf230499b88111082111c7e7855f0a661b441d981970b6216fc95e852d03822cba202c02b1b9a23b4202455981ee00ac79587cb104624bc2ac85eb0b7a1e4c4c2886b8d364a3a3c9c5bd0dae44f42d791e310f237f22accd970f2617ac6f8893f10d615644c2cc470b7a151452085af1bfa12bc15e92ac8ab3377c4609337102221042de91af032e0ecc3688559087626a44b8d43f166924fe46093370b7a56140cb91ae92770fdc15b83390d7d21e634f8878925f24ec01588230b7a03dc497886b235e0da43798197209d) (ReplayFast.packedGroup 6 0x3a416f4d478e6a279a6a2c2011f85190616886409a83189c357865c9a7f06142564c47812e024c07180ef20f512ae2558c469a6f00c401986308cd7117c3358b0f005534be37495409a5b0fc41f34903a74a4cbc4814d29a6623a2c3484c47988e00aa693d23f27be15e2691cb610a5a2d9a290c5212081347694881b6882349f42084d1b8d661ac407f435d80ba0d72079c6270d321abc07984d724c21982688cd1129b134667a6951c9a2328dc7b44bfb8c4e1abc69b865c9113189c357865d01e71abc19695e701e511f61388c8488f311e423e461d8c2e18745fd419f8c2e22240cf4d0d9c8a2d5c1108dc09a0b38942238e0e8bcf1cb435795e70c0a0b342f34d03867250ba67ec6e728010af615e8e4a99f3361489a8c72967314bc2958b38941b28343494cf78a924aaa2f3c5e707e51996253866499eb0cbc675c68f0d2218b42674ce9841e06e24bfcfd313ea415a09ac03b026a25fa265c4cb0d621a32672cb1d00b6180a14dc0430535334e93a86928f5f1b1c64240f391161ebc0794a378de21bcc51b48db8bd647f441f870f11b532ee2dd91fc996f0f2464d8656995f1d1c38488030ffa50f264dc20f07910af66c282bd18e532567d68a76991b57ccaf895f4961f2c3c24a848f2445321e764830c924f48cc4934c858dce507a63cc6b11c59233610091408d47131446644c988a611dc25541ad835a1324351447d88fa189c1c44c7586160c5434c9650850b0a142bd4b2196420ae25a5c45f169518a631486609497292c5554c538c4e252a623cc47092a126c7e24c51806e1192623d227092e3f4a525c8f10556292a264c4c901fd311612d802a88631a3c348809908612d2e5a5802a9887310c7d78f8d055a4662621d1bd19d246125e3c06308c90b9e8bf902905ce46c2590cb21055a2f1a590d1e1164247fa620cf8b1f2219cc7c146a78dd21a9a585c041007e0012459c10b04511be67dd8497241d177e5ed84b517e1101619586b880f30fc42dc83e90bbe1be4202851709a201e401b81b490474f2c314882291373eb444d953918823eb444d8d4111662c2c6868245288634bc9d585871196346a620c89b1f5a348c6a08d470e8234bc37282450a7a334a459c8b311363eb4a9c48b39f5a226c6a092c318c234ba44dcfad1166310437288a3110e1d1c44d8f69270e23b4363869f052a19d435e84b518860d245c74c439a0a12d46844c41858222ca61dd5cf0eb922ce4598c2f9f5a1bdca6c8a77152e34543ae48b391663eb4a6c8c2f1a7a0e5421d9054985f161c465802a95cf33e467e8cff0e8233da53bd4671a5522ce7d688b315ce536453b8a97072a345441e855717212b9e7d686e5185e22cc4518877187610ec90d8141107a2b9ca1f8c80987724d469e852d1a4122ce7d686e52586204445986fb29b21b2c54b90a91876347c2968d2898771b9445188770b06155c49a9172985f3eb46858c772b9e2e2a616c09701264172614c9210629306e04b80930625301e4908f96979b060c2be4bcb90ea36c25e4d4e9285646d25e3cfb71f7a19cc7d14bc5821e01ea3c8c9210f220c525e0c159079a47945e0917097870f345e0c375059e0f249488656977f050441e4bbb84ea20c25d6c31328160c525cfc293194d2d765ae925b04e230125c6d1b52662233a4cfc5f5133d2dde05980fe96bf044ca6849c787a6271a4ccc3df13310ea60d383a88e83160c3a049d787a2275a595c50516552d462438eb08f17044c3c54b1782262c5a0b3c10b02cd00b6107802c960b02345824b4f87822d3a59ac6eb29792cce37594b68c8319043474b2d8dce20422f6c5450bd9004e0fd8012965707ecb2a411185560442593d52f26c92c7634c8eea8f431bac3d0478b8a061e2a58bc1fb2b9119ee310867b294d2c46031846696031ad43c944b387da0fac2594afb847e171482581312b3911d60ac85c908e90d76180835c95db173c7ed4acf96c60d1c5d84abd96fe160c5bd4aadab0a325254bcc810b0631f253fd1eb270d29de69e8d2b1906510c5844a659c52390ca218b5494b733842c18cce94a31bcc3788d44949b03fc8b085f50af1292e83795af1e6a4402524c6f31909291629a90a6947f517c6684a379a7e160c6964a3580c200ea4f8c9f1061928ce1b0907c94631bbc4a1c5c1128528be08c831094531a6c2ee44cd8dde133250ac11b0c95283635884ce919f17ac4674a058b8a1cd4950454d8a9a16ba4f8d441062127be07580fb0491279e2dc871e93b30f4ca3a41ad8a8a06b216ec2dd0d21274e1e98fa69393362c5be49c7847607b24e1c19d299d0f9e1f780fe87470e8c1f3916088b3135422c80bd09f916560a683128adb56dc2ca44558b8e15b42b3856508aa45c22b6c5c70a820afc8b8845d0ad927061868949062126fe121803c8d6f1adc35a80fe935f11fcae1499384ce51a24b8c53521861f624adc3d5017e172c0f748d5847e3f82457c6e720c917c63778a96886f10ec1bec141243503de4ad859c805703dc9a580f7086e1b9c38487e900560f8468e8cbb06c256c41be402b805603dc21b8f690de60f843a78c788a4321c443e85f0886f37dc21b80f781ee22ba14fc6970bb903de14f90690cd200ac39582f101ee148437389af0e121fa4aa08b771236511c0a08b5f105e2f2ca3b86858876486a290ccb52a86)) (q (ReplayFast.packedGroup 6 0xe84ae7839d0cd6111c3a780f30d322e8c59a8ad317ea2f8caf182b72706479a1d0c0f307420e741db86990dca19ac21d8447088600ac33b86a31ed21c24365879f0ffa182c62784fe8d473da437889af192d19de33586e515e21d1c40188b1289229bc6a893bf19990ede1d0839d0cee2dcc372866b1ed21c2421d86cb0f3e1ff49a7860b09fe1abcaf382b7076e2b1c0ce8b7c89ff4d3c3788af919c6336c90d814121fd0e761d0839d2b9e1a8cae786e50f5e1c24874880b0c16259411084fe8d471ebc3358271088e302a1cec39d0e9e4a74335844716c50e761d086e50d461c244058ac716b20e745bf46a38c1619de335844716f50e86079821f0cee573c3358f69088e110c3788c9f0056329c29e8c5308fe1dbc1d08cfa8cef19dc10f866b08762dd41be883c8cef087c3358447176103ce33b80f31f5a573c63d467781e619ac22387af2b9e3eb433b45e7905e179a33bc21f11361bdcad38c7d163a3da44448a4881e703cc7d68b8e81e7364c335883d0876111c7d68141253a087c44d8b9116b621a458e80f3166a2e62335c6e5289e1b1c83246079aae160c4d78cbc8a83161c46f44ff95ea1d946c48c0e88571abc302842b2099132e78190b5094d06b66688a6f19dd00ce01981ac895b1bb4a7c42bb855a0aea23ac62d0995116631686a280df1504037442b8a2a1b6a109c3d10425100e37392ec866b1ce4ae14333804e1162182c09708550aee2818804843f0f8433b821f07be0aec19a8353141e0c1435786b5103d0c16397867707a6087c1ef8335141e1bdc15d8333060a1c9c3f88d10866710041a98727037e0fd42c88607034e207c58084ff0cce48748b681fb0bfa0ccc58b433585760f7c10f8677151a0cd435786b50f262f2433543358dee0aec333833508ea0aec3938677043e1bdc54683df0d6219ac3c983e50a36199c2018bcd095a2d2a358c3e30c0e1ae428b94e8857719dc10f83df1ab21d74507872f0fd619ac1f2872905761ac440fc3df07ca0f4c3c980950126571440f42bb8d320aecae587b08fd71cbc33b83d3043e0f7c6ac875d141e0c1420083e50dee199c78487eb1a210c162e495df060a197c0f747eb932a0c1450244759d4e353a201c5c908062c9c23a475d8cee087c6ac8a8d07be19ac359c7930d6317cc8f1469d8e5e31e2335c3d30476419c05987192b8a197e0f981312a45181e34c906720d6239a10fc6770dee26f410f869d0be20f7c39387f115ce3da4a6c86f30eb9087e10f89bd0cee1bdc35886af0d66199c19a8999197210043038f9f1a9d181e11d83df07ca0f4ca988189010a27640f981e90fd619ac38c918f006e34a210fc9bd0cee1cbc37b85bf0c0e1a746a686d70daa0f8c39385af2856145c26886b90072108432f821f0cd9181e33b85bf137a1cbc37b86b10d5e1acc1ef87271332181c4e98ba51b222e2437d8f71116205043fa89c71a46065c4e883b31751274e33389d308022fda4dec6771ab2319c34e85f107be4e1c8f185cf137a360c573c69d0be23da43798ae71b02357265cc6f717ee353a633c6f70cee35648f183df07c60f942f98cb918ce353a65cc62717f61974ae8957098cf08dc1e98667054a2fdc2008f9f2a62060c0c481f303d24b3c38c918f0d212fde152866717ee4b747534bf78cce35a24dec9bd2b9e2e246ca8c6717ed26f61228d8f137a2df45bf8b7919722dea6acc72f06cd19de1f086768d0b35fc2968d6c8cef1bdc37286771ab2360c6c983df171220447d68f6929b242a443a86c70eba050434286329ab3363433b8d792b9e19dc7d68d589abb35747b486f3152d35e61e88d9707be29dc3778d79107a3eb4a6c81411a7a161c1f1853d23ba00acb2887191fca321a6bccd9707be1b9434c8d791ed21c241b18a510ffa313e3578627189d29de7b486f314ee53625e5cfad1612357c69546779b42360c33b860b0dca3eb44089539171e2f2c5c846778e5e3da433b8ba49b43368cae78da31b4209143058f690de631eca868c7c9b431bdc9c383df1b4236326d1cd9707be182c6bc8fad06c62c2483e8d2a9b430f941e886990d5e1ac40a48667066a1e4c3d88f9f022e0c526cbc6e529e6320a6c8d085170536361f08d8c9b1f303c6048741181536366c68d8f1b224a746cacfad16b5363e6c78d939f5a2dc26c7cd8d1b1e09c43d74d91ab9e36326c7c6e529e6300a5c4c36106c62e226c6c3e10dca3da43798d21172e2c2461195a71b130d147a14d839f5a2e5a6c0cfad2b4e0a026bccfad19fd35d668e8d518d5e4e1a68eca511ed12c761698b1d1aa23394011802710d235d436e8d1d23a935d60868963099d250e377894297ef2fdc5ec874117c935cea77824492871a644a147af8f5e3da2537ccc5088e33424dbc9b714dd35c6221802a9ad7111c31c4d69854a468a4e9c237054a3a9c7cf95310312274a6b3ced11dca0aac7344d659e0e29626a6c3d320b1153634a854c95ef042457b405b80b635326b1c3e919752bee29e890a91c3327447094ef194108b62e4802302ba08b24ecc5c913b1265611f85c515f6265210fc5450bd6087c1b34d618f6e1e4a2f8c72f0be1357e0a5883c85eb0bd43f24d5d9f9a1bcc6accc7b0a5a32026abccc10b0e32b26aac3df06f1224e75b88929aa71524a494d51963a017c3014d4f974a3da26a6cc870c96) (q (ReplayFast.packedGroup 6 0x499419348d781d2039c1f94107820e1dda466c50109b622d245bd2c3203242d21e1c3c30da5143e139881b0a1e4f740f54889859a0c4a434c0fd272920fe19692550615207e0118c50900b296426742bf857e15a2248caab09223cc2400c37325551fae8e2850f23951f0e1a4834716d11ed61a18f428f4328bc4f8475d924213d23a7d27d0bc91ce6376872b20f11c6e1b993b08db73fe4a7d46b58dd62e02358c6e90dd6333a351c14b17cd1a4662f814b15c919de7e786cd115d09c64e48d8b04e23032332c70d0e36104a309d3af08c615a2303c27b1909180e31685b48bcb3d346434029ac0e00a22aec09701260c422a1c547007513e63f087f50965110e22180f30b960c0a262c4c50075110e07994d92586057444d86970dee3da43798443146d130629f84ab8bde13020aac5cb07a6418cace81552a450fe6a0b92da84ef172c278949682bb03cc0ae827707be0fe411b84078b961a6c39783df24ae497405f90752b3a04c4a91863d0e4e44f21fcc5cb0e5e1a6c835886b017e0fe41a984072b3a13e43c943f98d7e4c34683427781e608dc13b435986b22334860435983fa07fc87d42778e5e03cc0ae85cb07a609dc38f835908260f7c7d083e507c60fe427c8999016a12ac83144f98be627ac16381bd1f110fe61e9872f0826172c95183f914da267c1638f8884ef03cc1e9872f06b2104c1ef83e502ba172c13b90632b3a12ae0be8155107e4b6a13bc15d0d2e1c4c07983d30e5e0f7c7d083e507c6172c05a84f109da266413b84ab03d90d661ef8fa107ca0f8c39780f302ba172c1e986f70802150c38f92591e120d6407580b52546047c741866d09f2397c0df87c30262295caff92db0b5615da1acc3e306b1150e1ef80f302ba0f4c3da92a307ca02d4831813125b6047c9cd869708021cbc2f594e90a8a0d9c2738577080a193c23f86f9005512ae37b899f0f6e0b1c2be817b0cca12aa13bd4e90f6e548c3698cf6835b130c400415d81e60f4c10f84590e5e0f7c0d686ef0b9209dc2a1815d050e096412b894a835b116410f826709861cbc2f281ad1b721bdc54b919728c21bcc51f924926fa1edc3098617099e09140868bfa835b1bfc45887e1043e099c0d68873189106b637f88b110e6087c133921f08b21bdc122855d26f60cb46a081ac8bcb03cc11f84588abb091431c937b0d32578c53744c380724e5a1eed48307b908fe11f8a870fe2235c1ef823089671f646088a9e88b30a0c10f43fb8d2e0f341698603017a02dc22c80930c36326c2598d1b09861a421dbc2b72bc50e76133839c85b718543d040f387f603cc16d85c7076d0fee1fd82db01e63da437988cb190200ac2c394d887f7182c16dcfad05b60fec37b8c3b29b1110e689842b8c4e1abcaf1847f2bb90b6e1fd8fad05b50fee16080f285b72a5ca6c4297901a504211ec69f056e297a079c07904ce1eba03cc07901e6330c11e8b3b052e3834a218e011ed2536437885871c2226bc015423d80f203cc10f8d9d16760a5c7068d21044208f214bc0f300f2330c59d883d0282052c4918e0080f310ac03c829705b60fec07984430346087c44d92c50dca390cadc8bf51ed2173c98d8e2e888703cc10f844311350fee5df8922852f01e4079829705b60fec41e81411ac614b4ae191dd1ed2498438c86f109ae3902221cb4d29b23da42c386f1166226bc5a943fb885603cc37283fb029a2c7434c84431f5a22dc69e4443961232bc58c43fb885603cc1fd90bf1f5a308a1fdc3fb01e608848b943fb81e6157216dc297085603cc10f9145034625945c042978c1601e603c8443043e226c07986f70dca0a5c532860729b23da46af8c8d0d921bc47138bf508fe386c1fd93ea852f296ca6c40798886087c44d80f30dca0a5c7b488c10d8e21f416d8d5f00f238a216dc6c7043e226c079807916a90a5e4d28ccf05b60a5c65a444381e610ac22181a30c0e179441e814b1c4208844b28be08c0f03cc5a68c61168517962968ce0888703cc6ba85e11aa21cb47b483bd0de22abc221455d9f5a2c22215c55d043e03cc215889b1b7e56e42e786e517ea36b498d8f68885703cc10f855d194a1bbc41e814123ba4bd438c870f085642146de455d843e03cc5928da51abe329227fc14d07ad016e02d8bac88870fc468d87290bca0f9a1d0c4470ab9068e37292ba81e7068c22183a101e61d3c6608f6929b21bc43038cc48887182c1d043b78cd6308441e43a1876e068c33583a10cee32f46308cc0876f03cc0d183b7088613fc33bd5cf107a052c5e744ff967a0e841ca4443931a32f41229353195a0a5e2f08297077a34b21dbc1a30cd60e841db883d02962cd46a88e02876f1b943a388b12892354466243a195de2cdc41e855729b10e7696590b085e709c417941a383460fa407941a383461d3c1d041a38742573c1ce86e50cd6111c6b88ba31ed22cd43648be517c64df456989c317b901e636486e50bee1cb403c84bf096a068c92943a1873a03cc12283a1076e1b941ca8f690e1210ec22186c90de21e7c015934f0cee182c4d784fe8cef324464b8aed24a50ede37283951ed2111c6b886c90de2323c5788a6f26fa270c66543a1873a0914079821f0742327c37283951ed210ec22186c90de200ac653934f1fb60fec65043a1848a36c43a0887119464ac403c88e0873b) (ReplayFast.packedGroup 6 0x128c23140ad81a214145a683311f2e047c8db83192362113441b883526461d7c056955d238d02b608080e90d121484855917f04aa46cc09f82e1078a2554056452189b213844528429238511365a681011db614c426c84dd146a471a198c1fb0a0a2d3408080eb053620dc430853109b2137427091c72386546c545429b807e2d3499f92e481a301b42828b4d0202473c35d91b70242457c14d91c7083a137429880d1106e20d419888290d550a6e8e786bb236e047c090806d05361aec8db812122be07ec2828b4d020203ac35488df23860cc441b88610a62175c26c859115150cc65a693232c590a6e7cb803f22be022c5a680130ea24b92042c02d238a472c08d91b7010a2d0c8e3841d0232457c08d91b7022e3e5c03691cb169a1a7c198829b23850cc62828045119a136c7548837106a0344157881710520c64226852120790a6e8e3841d0232457c0fd811b236e01b42828b4d02020a6c8d890a10eed0a6e02f91c70236045c198936f1f2e3e1c14d917e866310742828b4d134d021608c915f03f6046c8db806d0a0a2d3408080850ea21d6c99f881b10761ddc19885310d7646c420a84d9114a473a042c11922be07ec08d91b700da14145a681011db6021429886bb09b2473c51a91b10eee22349918330946b2964452488d8232457c08b8f97169a195600492e486632d34282846e810b04648af806d0a0a2d3441b8833264602149098012810b046c8db80eb1db60c7418c91cf23621a240428a5909a1021608d91b7063246c418e91cf022e0cc47cb402da3961414446802d238e10bc32a9029022e046c7cb91b7063a0c6404291cf236220dc452933f066302dc274833123863e1c27b4655a396223401691c70a0a28d43b08767267e20ec04291b70242047c32a8f96946b472c446802d238e10bc0718a3d1f2e047c08e91b722be0c7418c91cf2362229434484d9252642ac1aa85bd22fe4254ada8255146928f601691c70a0a2be48db812114792be62178b4d063a0c6404291cf236220dc452933f09b2401419d8894947b00b48e380db0a0a2d3408086550ea21d6c42e883b2b2525560e1911c8cab457c01f8b4d25c900b62828b4d12aa20dc41a933f102e20a43af802d236e046c090811f2052457c7cb803f25c900b65a68edb063a0c648e791b1147a40a426e90ab22fe095401691c301ae019458b8f97023a195457c915e805b279479c85910b2606fc016911c8cab03ac0718427093e00ec242865527fd2c5ea729004947b045c7cb91cd239e2d3406b91c3008a136c27b8419207a1134157852092ab2d34080853109ba136c81491c3023646dc18e8b16911b472c282807d2052045c08d81191f2e46dc44686bb010a473c8e691c701ae23348e1488d9f2e457c5a6810101c102165a681010a62136404240e180ce20dc419933f0026000c03d4085a4c23b6c35d91cf12aa223203ed1cb0a0a2d34080808b00fa4364034820101c101f68e58505169a040407580e901c602148af811d1f363e5c8db8067007e01f4422911d147a3aa427091c30d762c5e8e780d7239928f609b8f97007e46dc5a6810129ca40343a9875f162e1aec51e407d807e2d340808751106601f429886bb29ca28f627091cf01ae470a513cf97007e019c8db8505169a040407484dd15ee14c475482e105ca20cc7c391b1108a289c1e2911c810b472c0fd808b0a0a2d34080808501c321bc07088330b2214c426c84dd166d021610c8b4d00ce3e5c042860914792d368e4849b092a123c7cb91c3238a473408f80d7169746dc5a1c6bb239d2cf684a8b3b965a471a59bd261238d2cd642e8b2a96671aec8db44638852118a598d36d23612cb60df81c3223a04c47cc4b2793ea42ac17082e522fe2c6619891b0962f02ac05482e5037e3a7c8d84af986aa425257ac6e711812bc690294b48c7b3a6438f44078dda1cac654422f8d36101c435906b047608bc36a8d1b0c7907c60f882b723a113fe6838feb0d7d0efe1df84fe95df0884405879f07fa340c9ea4aed8e5a3f9a573cb33297d24662df81b112312a5e6788a971b8616941a48bfe92771bac95e85a50e12086419c87e920ea4bdc68347df8e1e1c341ea80b32bfa587a0e8c1d102821f643ef87e1266e200c49d934c83a3172c05f83d520ea07c410c81d0955f1ba4a1b4a979c922cb49538cf107c2352c5dd8bfe85eb0d14a61826d05e929b6398860920d229b49d08a87830215f2537cb0d029634c2536d15524de151c0c0857894cb16acab846b18dce1ac2311c6f10c465122355c6ab09791a463488c1694bf0a0c7688a5bab561efcad4949b182d1efe5fe95a918e50ee61a282930f7e530a176c27505da1f449538875299a1b3c1dc47c38f862edc1a28c34949321946964a3787d603fa517c10b00fd283e03680910a124c92502c31b055244e21a8c76126460d44193432596ba496c652826d18690c4e38e871906260c5419291a493d73164a318cce93b3019402f8bac93a7057444d49c9a7b24e9a45fce3d1a760a4c5f846db8ade22fa33dc6e7072a5084451843b04ce221c33d423d8db608f492249c7a3aa1b7408649c38c2e490442a88750c6526f6223910489631a8425849998dd644ca4cac53d1e5210ec80c8e4517f20504673827521f926362b7927c91cf2334a0389e491c3423484d48df89c2)))) (q (q (ReplayFast.packedGroup 6 0x16240bc8847166a457a09cd1c9052e04e42ff817922bd0a5e29e92d884c33fcc0b3928904af457c121d419040a447209cd1c9091e153c2c4817b109a3fcc7cb40298a7a48448e68139238a232c24391c90a9e00b432590290052470c22984a31f2e3fcc0909289109a471c2c485ff0bf2457c8e58a65223a05e4025d41921b100a680e804b09c200a209cc8cb090e153c01684a1093a3e5c8e1934f29960114afd92610c961d4c8e3899b102a04e20d6d5fb09b610648448752827f193481441398832112a099d41922390486249811f883a14244d3900c823b06148af411989ba5812083c4d908bd036e82d81ac815b02b440940d18a0e14148e786a52395029e2708a2480fb1374298402d81a240a408b8f9700ce046c8db81072396029c8af81fb0bfa01f4282802d169a040407381192362036c17d8f87145e1d443ab87a9078608a488e83411089046603381fb0bfa141485787770f524cfc1148349145d036e01680e904c20f0416c40d1820e472c053915f03f617f42828b4d0202034429888390f52089406d9095014e457c03e80e7037e070c22640d189c203448e140db820e472c053915f0bfa14145a68101008e071c14b91c301a24d1c05440d180fa03ac26c84dd1516471a053c107239600b407580e701d210240909029236e029c84a80d10f1e036c17082e5023e46c488e81ff04c20b640e281292851036e068876101ce03a40758409205204747cb803f00fa04042928b470156470c8e384d91515034607380e901d61024814811d1f2e2d3409f40a780fa041c8e5802d040a44740ff80a701a2095c14340d181ce03a407584092052022c08e8f97007e04848db8107239614145a681011f0e45fc802938d05d21d4c18e83190ebe473c8d88b47015614848e340a7824246dc07380e901d61024814811d1f2e2d3403080631f0e45fc8e1900505d202169b1852480fb041c01686df0b2201f4042911d0b621c6438e85bd014e40a40e181c522be425408e8121236e034403080631f0e45fc18a91c305d213845b040d1805a164403e8085223a029c81481c5212a04cc083917b1fa1029e083802d0b2202148bd911d00fa06fc08c915f0382425409995e8810b01f40df8843005901f608391cb010a04e48af8121023a090c81481072396029c06d807d144e471406891c6814f04045a681072396141412190290272457c08e8f97024246dc2ea803f10c2217c99f875f200a0d140534139820e472c282810102710a5e27093471e71097e03691c48487041c8e58505020204648af81398bfa07ec2ea87ff0f56089208fc02d0dba1b7c0748edb05c20b9409c4107823e470c0838f972bf61d4440d8273203a47142ba825f21b108d610285910b5627948e34139878e46c208fd1c90272041e08f8107236d04e60168b4d01ce3e5c11a915f0bfe0a5c86c81390aea06548e280631fe61ea442685890a9e0cec0fb824286773f44a044297846a457c2ff8b4d02023b640fc825f0f064a243d3875704525504517425f805a50648ac911c846b00b45a680eb01ce03a42049029201a1d4440d8273046a4364a0c8243935a447211ac02d0dba2d34075839f0aea47141218241046a0394aae876d0e4e10548e383c1236a097a06ec5ff273a4b92016c0dd2052046c8db802d020f1aec39391ce81bb0cec8e1829701c603ac01680e9020e457c29191b701ba3e5c5a6900d13ea1d4417082e905ca20348bf91b10d7646cc8e7866f0d1240f48e3433b852e038c075802d01d2041c8af8523236e03747cb8b4d13ea0b8417482e522fe46c4032936c853714048e3429781c603ac01680e9020e457c29191b71686136401684dd238e169c76d89de820f03747cb803f239200b45a685ff25ca1d4c3ab875b0ebe1ea441d85a3223a041c8e1829709b2137414d4297969a04040738355015214c484a85011675041e06e8f97239200fc5a692e50eb620ec3a9875f0bfe00b407384e11e7223341aa8b3c81bb47240168b4d0202039c08b811d2052457c2ff81072386138406e81bf038e070c84a911d165a195c113d1c70b22140414b89e481bb045c8148107238613848e4811d22be17fc5a681011e721d8c3b387a9107614c406e9408820f041c8e2802d01d63b6c213849f0db64732083c1172052022c08e915f023e46dc8e4802d0202038c76d833b2386016408384d909ba471c21485a72af2565c5328591223a070c0fb8227034a049447542278a0601b42ff931926764eb43d18341044d041e281811d22be47240168b4d0f1620dc41a932310521d7c9748117205204748af8355212a040407380a9020e06fc0e18591089b195c88e433b823a457c08b902909c23d943c54331a23a0a6eacc91c6820f0404073835501523d2459e40ad90364072016d1cb005a02162fc91c8805b472c2828b4d005a47140429029015a457c08e81211f2e46dc01f80d1238e13745138af706763aa2068c11d1f2e00fc09091b701a214145a68101020e14c475488351f0e1d7c44a82e105ca2c62083c121236e04747cb8505169a03ac26c84e10a42470c8d8842909a219bc08387c7027f4cfc806410785ca0c6403682c52772092c00d917f10f2428408381ff0402447409b90d8815b022c0368505169a04040fd80ad00264c94419829b0a623e5c26c84dd09c2471c8e18059239a) (q (ReplayFast.packedGroup 6 0x47148e4848f0a06047401485f7005a021c214806f238e42d481481090231021e2b0854f238a47242478503005217dc2c488471096206c41b955d238e15dc2ed85152ae22a5426c9029021214c2004c009010e3e5a004c0092052089c03180d109b213748e38695239a127484640d1a392126c806875b10761d5c3d487530ebe040c08e80290bee14c428285070a02472c8e791c713560264593911d236e168c068915e8013472408e802d2956192c27484d9238e14040438f97021e126c11c8837106a4cfc41495a300f601fc8bf800926660bec25e94e701ae2c82043c063005a127c0434227805a0494097813121b244740fe82272052090c99e8789107608e48a68f9684730474016864b239200a42fb810f093604ca113c12f21b204c488e81fd024a472401485f7267a1e0c94487a70eae168c8af81851f2e126c80641e1823a00a42fb82972bf64e2445a411d8052047481481e10b8a3dea0e9c499239104e60bd857c82671364274829b0a61047601481bf0bee04cc8e1811d1f2e074c8af8139007f040c806803f0eae472c3d48a9a83a708e401441939f2e04e624d91c8823b047401481332386064c01691c9037e17dc10c8609027247142478503039205ec86c41c983f2234403e87a28273127c2ba81388327041411c915e826704cc0818105023a3e5a099c1bf0266436452b82d8827f49842bb4133837e04cc3b18f38826706fc01485f725121ea4a0c88d1223a074c8af411fa01a040c77040dd825e57a2025c31701fd00a68e480290bfe457c0bc90d9239200a42ff915f01ba472c09991c30392121c11391c50096128c7cb82611fe616449449419223a16ac8e386c5023e136409f404ba392089c0e480290bfe34fc8af40298266470c0e4804b02f243640148503067500a602581332386018c0148227238a064c0fe911d03a63afa198c4dd2051089e09991c3048607220c9d1c90392121c000807d0ea2064c5e28f9683270614025c1332386072402580e189464732057d1a5236d01f640d827308de006499e404ba2be044c06e91cb0266470c0e484871f2e012c0579029201a00fc0c9875b042a20ec59691c70a0201f2057c113005a024ca55864b09b213a48e385010a6220dc41a933f10524b94ad1800922fe12f417d834d0571012e7cb915f01ba472c09991c32392072424381bf007e40a40ec911d03ee50243d3878301c2012a01fc113007e40343a987570ebe1ea405480af0b46136419840e1837e3e5c06e91cb2392076488e81f728121ea42ba8ff32389037609991c32392072406e81bf01c243640bd8f97067a089c8af433d81c20f1a113d1810f523fcc19d40e1a39204cc8e181c901c2089c7cb40e182c2173c09991c301c2072206ed1c90b9e04cc8e181c901ba457c0bc90d9044e03847cb4227890e089c19dd1c5048712748e64227821e0804000850f23ad037609991c30392037410c85cf0326038624f857c81bb07ec0898505239217e409991c30392121c016817b1f2e019c070853109b242d4814808b007e403406e875107ea090c00940e183f6044c41b883901c24cfc3d4900d00fe568c4599029067a45fc99991b6826747240e484870266472c2fc8505044e457c19d90d902f63e5cafd87850eb606fc41d829711690cee28285f91656044c43187ff10721eac298833b11a1089e09991cb0a0a47242fc817921b2089c100911d040a16442ea818510c23e5c11ad33f2bf5089e0bc90d90392506418c9289238a1d5cafd839f1f2d04ce113915f030a072421d822722be0d6c86c8f972bf61d44139880d046a04ca113c43b0392089c86c835b82f624b2113d1c90bfe044c0e48487070e0a5c1ad911d026208444d58227036d0d6e0e4835b1f2e0c648e2839f894247321c3c1f9239206fca0487a50ebe3ce481481d9117244721adc161043201de03b8192867706fc14b43198fc6407214bc02d09b21384325902884870c5c1a0835b236d072601481c92392465c0a080290392472485490ad06be4b4c68941c984861bdc8e481c9238600b49378733092a0cec7cb95fb0ea21d5c40d8273109a40742c691c50bfe15d48af90d90416506412481d32239090e37b802d0486095e58a8f968487472c8e485f92392472c0e491c3008a126412b915f0b1a05e442390d907fe09cc12142578bf60e1c97241c984ae07248e2802923920a5c7cb849306321364281839f22be1134412875b201a57bc814444d83924714014846f082a2f1a1e3c17921b10e7e28184930f1620dc991933f0caa11ba18cc1c9238a124c014802d2a7a10a48e381212aba40a4410864d216a07643d4915f037e44740fb9408852f018c016808684af00a440f41c980c600a49f94139a29a064a014c1410a9e4724014829721b20c641cf8f97021e04e40ac819319662cbc10c8589108e2134139875728324034ad192bf039104e609c91c504ae109c2b18561073e3e5c08791c900520a5c86c83191db617fc2fc915f2396545c1e3911d28324a243ab900d2b4640a48bf8093131a45d21e3c063012a074c098859722f1095e1cf8f97239200a414b90d90632153c8e1934f2bf61d4413983c70bfe095a1e3d58d2bf50e7e014833b805a2c5218cc02d092a126c8e18f9700c6021a14bd1c9052e126c16cc17b1f2d0a5e8e48139238a153c2ba91cb0bf2) (ReplayFast.packedGroup 6 0x55640ea915f0b5606f409b8515152a470c108802d013203fc8e4805300261364276804b19e60b541a684308097125400490950aae013c20a842f08964714023c817106e1e2a009c0192052472400591cb2ab207548af85ff0b56145454a91c3092a002484a85572ae227f420a80d32389002e00c9029239212bc00490950bf200fc05480cd03aa457c0fd8069022608943d387a30f06212cab190d9041a04dc00591c309d20344009851304be011a009c099005a03fc03b84d08017044c2fc81fb044a1e9c42587790f4602642578009212a00b424a87db00160044023804b002503360548019205212bc01f8053239217e42e78009212a3c0c27484eb2386453c2ab8b410c12485c0bf8b1f15a643641a480e1236e473445091c48153006481484af007e014c8e485f90a0a02640049095005a06fc78184d909d2470c0278557092a02a4298883726461e0c40b884b2ac2558c225844f0b1e471486c841501e6144c4638635074502a68e48019205206fc257803f1e0613a48e184950012425402784d925c617e42828197019a032c089811522be46dc0bf82f9266643648d8917f049e351446280f6807f3e5c087803e80ef014ca98803b066e2402034c5fb0012425420a8429085e470c8e285570916034a00cc009212a0064054915e8033002484a8069223a071400c4069895e01dc03491cb0b5604641058019037e48fcaac857a823312bc03b80692396042600480af8aea064203bc0770206470c2898009212a00b400c84e1037e071488e817f125e436405791cb0b560fac4fd40af821214140574103805a58a2070d5632516558203bd1c52392002484a8019037e071488e817f21b2183c8e585f90a06080403b40dd80124254054c1c7003101a67cb8103007f47248e38009212a3e5c0208067093617e403d87510eae2134023803f0a6e470a023c85d103614142fc91c70a26145c8e291cf2c5a18fc072858d0d521bec2e9841f108a4aba01fd1c90bf23e5c24d850500124254020807b0eb620ec29884d9151616447cb91c90936002484a804100f61d4442e85f90a0a174a00cc03f236e04647cb8019015201940c988ad05c2037201fc1190326046407082e11f2e0064004909500d204a488e8047023e136426e91c7085229948e5803f08da457a08cc019015200b498f91cc815347340548019005a1dfa054c0a901c33e5c0c988ac80d3002484a8047003203440348f97201a1d4c97781510a9e22b4170811f09b24edc05440dd85ca2cc2054c2e1013600b408c8a4f05cd01a600c802d2c5201a2053c4291eda4982034c019239201a40688009212a011c05384d9015205443ba877d2676213c06e91cb0bf2162206ec4290012425453295970c4a44742c890030412457a054c069003210a405384d900b2153c0708460814f006403481090012425402380a90ec21de40a8854f01c20372034d1c90032002484a8047005a471c26e80691f2e029c243914c814f00640049095008e47248e384dd00d23e5c01689452c524712034c49b023d00668e180692386002484a91c91e721d843bc81090aae1f6c00c80a682333e5c8bf91b71f0e4542082c4e9005a42d4004895709d210a402f8466807f002484a81c70bfa00fa06ed3132052042421491c50a06002484a805908c213648e480dd02fe457c1aa93590f15037604c8009005a43642be8fb1031e145414883172a9a44742d58cf30abe00f41c440d1890e00b48a68192815f022c0049095005a049c10091d3081e0c5c3c0892f0ebe0d548af4077824e4492031d56129ee1f6a014c4d909ba118402f9028802b57ec9c488cc801300a408e80092386005486c812f052e438c0bd8f9701a2018a00ac0771f2e0054098911d0012470c3aa95fa80ef00a40c2954680d312548e440158012470c8e4802d002a121c24c8256802b0584004811d0052005403b8f9700aa438c0af4015802a44748e480290bee50643c49289109e1d5c2c4854f00d206147cb4069823a4034031d5e92051005600491c3002a472c03181851f2e14140f04063802a18240144015812a01a400a91c50012470c08e802d0a3208444d5865701fe471c2c883170122018c8af81f90a02044c47d40638012470c01485f7030a239c7cb4017808a4b9200ac029002a00248714015823a0054814801701ba436200bc161002a40a42358009238600a42be85db0bc6005c18c911c802b472400491c30916047401485f70a060a5c0848f650a61002608e8029005a005427785c30b7240a400491c5015e018c8e384e509be472c30487eb239e04241028179223a0d6486c87c902561aa457f40af8012021e8e2807d891e4722031c11d005a00542779029005216e42fb850900c63e5c0bd90d9030a457c08281c903864474107865680c70474016801509de40a409091c8802b00248e291c9023a00b4281848f002a20dc419933f0232471c0319029201a3e5c0bd818521b2457c0fc807c80c713a432540158012471404382272392123c2818063005217dc00a8f97021e14c426c8466802b00248e291c9091e140c01485f702f6061486c903922be00540fc8113062e01f43d190db068202ba113d1c9091e140c08e802d0852471c08c8837044e3e5c8a6818508a2457c85a83310f15089e01485f7021e08e41988530823347242478ffc810f))) (q (ReplayFast.packedGroup 6 0x2dba00dd287183e31ca00cc66b0876573c41e837d16c500565de8cab1a2a3702007cf63221a0ab4888400b98022f6c2ef86a108d219d2004c3e107be0522000c00f0002002412191c28013472400784870012425400d8f970082002c8e385570359003e00d8f97002a470c0e980152386002c8e384db0012005484a91c32392155c00d819102e2584c00591c70096472c28584191f2e010400c915f0896204c40c880d0eb612ec007900d0b2244747dc9028802b011c01f800b238e00048e680d7239e1434213801b1f2e472424d804b239617e46e58015258600a2025c01b02120002023c01b1f2e043c00591c70002473406b91cf0a1a002484a804109b2472424d807b0eb620ec29885f9015e472a01fc001239a035c9c3401b8002040c000839f001242548e1800b238e136c8e48557092a006c3ae8dc68037002490d4001810e00648af80010036043c03b401b8016471c8e2955d104a1d6c00c915f0002002484a901f00ed005600c915f0016471c00490950082043c00a807b23861d6c41d853109b2137479990288003000486c800b238e471400d807d2ab900b61e2951c8037002484a81270016471c20e8509005a3b6c40e882110524a2425e81eb283219bc8e5911d012a0d3415c860d078a3462000d0d909b2002484a81270016471c8e2841d00da00648af8091005a137426d90292386017c7998f511a2e06fc88e81fd003604548db82f9060247248d8917f0002093c8b7401b83fa002484a8127238a00648af800b238e006c3c087830f1a283c0d283170b26472c10584090a3a473c18e8321236e0be48d8401b83fa0024207909480330374814801b0032019c6034019803217f4089800b238e142c0fd80910012425402393250ed6451c99681bf03824474029803f2386044c00591c70032142c0fd809100124254213804b20e64362025c02d01ba40a401f91c300be03041708093026e231c01d83ad078a092c16191b0808f0374814803f2386017c00d8009008e4364025804f00a7471403e800b1ffa471a027c4271625012e06e9029007e470c02f8093003217f408981fb0b9e002c0049095005a1e9c1128229037e07041a080c109de44748db82f9060204dc9ef854d04ca16ba023c317003217f408981fb005a011c8db804b0f061e9c3dc404b801229ac84a40478012425409380190bfa044c0fd834104521e9c3c181ea807f006c06e9029003217f400591c7002a301a00dc0190bfa044c00591c70a16002484a84870036470c027841909b614c441b88172aaa472200dc33b090e037481480190bfa044c0fd800b238e00b420e803f23864724072882126461ea441b801b281100fe00591c7083a00642fe81130a16136c29888372646039200dc1bf026642d200cd1c92396002c8e38009212a00b406e81130bfe40a4049834d239e00647cb8041002a126c97291c30ea21d6c35d805f268620ec8db8133018a3a941ae82e1236245fc1278f5a8033037481491c92396002c8e38009212a006c8e280192386136c023803e803347342518018807f136caab401981ba006200dc02d01260d348e782170a3203fc1948b328033248481440138912140c0f58789104a0662005c009003240a401f80530026002c8e184e9093e029a005c04b037e00fc005911d0036472c0ff8009212a04a48e487db0eea09ccab190d90ee60172025c019205200fc029801b2396002c88e91c90012425401680c309d2470c24a85f90aae162400490950252212442392ef04e61f6cab181c100d1004e00c9029007e014c8e48009212a00b48e2804b0186136427480132385012e00d91cb239247140049095001644740948019205206fc0318105238500fe00d91cb095e00fa00dc009212a006481491c90036136427491c300963e5cafd8753102a555c05791c48097006c00c902909d2470c26c91c9001242540258013238901a686c805d82fe457a025c01b003240a402580bd085e473425088a122aa2d2a025c009003240a400d84e9229e470c01690950016447409484d9009603040df806922be47243ed877b0eae57ec7cb804f092a155c3be88190896106c3ba933b0b9e12bc76c9251034a05fc0fe90d88097002484a91c90aae013c24a805300ba3e5c8bf95fb0ea62054977844f289a054a00dc51500124254005911d0252006481491c9005a006c8e1804b018e0314a9881bf004e3e5c3ed8771099e1dd406785912639012e00490950036470c28a800b223a006481491c9005a0b84025802700a6017426786251f2e45fc2c8866f0932445c8af8291062e0b348d8824f058a08d43e3404b8036470c28a8009212a002c88e8129003240a48e4802d018606fc3ed8775267601a48af81e50096134c2c881a5019e07f433890d900ef05fc7cb4069801242548e4800b223a04a40fb877280970f5476d872509f5006e00c81052051004e0569556801700648148099005a002c8e585150b56084407f8013037e26ac0dc80350046030c06084ed05960f3419489c08027472400c90290016472c28a85ab152a470c24a8009212a155c0278211005a026407f801321b2049c3ed87750efa4d0c40d88192abe4714930911309b2112c00d804b13f607548af85ff16bd012e3378317075a0b5416491b08027002c8e5801920520024aac81d5032a0064814800b2396) (q (ReplayFast.packedGroup 6 0x840a6853d2b6e1c644ec8afa82171c641438c1a81db54b407640ab81560dc41b981350216026401d842f2b85042e05586dd06e20dcc08581350d32053429e86ef0d1a1a4c04b803b023a158c21384fb0e4215da08ec0ab06e6042c29e86ef01b61a6405586dd0d26025c09a837106e600ec21c86ef023a0bc496190e302ce01e449341678d32059c349809708a9059e04c84c4826b056c085d2f52b8602ac1b7810b026a1b7429e857112461a64930868d2436019422d80d700f204644934165941a1a3a09ac0210d320534aef80b9045a52243ef81670bd9042e055837306e21a640a6810b183600ec97880ab06e2053434c810b18360afa092c4532435042e0558371050d02ae055894b0c5e1a640a6853d0dde05d490d92c302a200bc22d8287183623aa055c94b02ae18b43178699029a14f437780db183645c2043cbbd15be08845fc402f82ee152400c871b0af200bc1f48642805f05dc2a480192ade127402483e10af2174491781770e3600bc0118035041a08440b787070036053420680aa8093127cab74019806e00bc01a9171103e00d4011828702ee55bc24e8707093e152473c8579005e00d400c803722e208a41d281870ba20e6426c848702ee049401a821700360b840a690d522b63e3c05581f9021627d419493c1010e50b200cc035005e00dc8b88131028215240bb8373024a008c21d838504ce08a40c483a7074a061cab781350a32207c24388f7093a174426c8399042e0124393801905c2053434d80ab06524f0407f897f020205942ca94df10021a2c86491d524ee089c41e8abc82cb3b9479383072c0102ae34d8315138202dc25b404989b2099c7cf8749065203fc080811b010e012400c82e1015627d43b08f5d0f060592114c37302ee00dc0118035005e45c4ab7951908fe11920dad52329d206d2113cbf117ce2eac4b88b86844b28b48368aa8843b045c253421b8c2a11f2109c69d0f25083623d956f0a8615ea104ce950e3d08161a885248403094c4a441ff865a495418641fd936e511a0fdd0ad171d07de22f846500be2e720edc17d03b615e20f8cf910d763e120f5c03500464a943e5412f825e16d49ff41e5862a015c7df41c5838a560a0f0c6eb2871075637386b483a71f6406841c999ea2bc20e3c70919fa1fa4a1d41c5806a00bc22a881e8387024c22a8f0283830d84994891a835b185430341a984f628420d2c3d509f5066637585a505021c2419c82670ffa4fec1864195a3ba1c3c38241938dce1c220c8c6170cf505ee2c28cee82d352cc06b94b482cf1a644444153a43220fa0a8c6270c05005e24c8016829316f4260413f8b7a12aa09bc20f078504ce34c86408257128c3c841218a8e0a1208fc72f04250476387840a82334774387870281eb010c07a8a04822b391c6a14113822a339c0898e74822b4d2c082411387c20412067c6af2bc620bc067410984ce42ea082cce11306328a081c6f707c2006a072c43b088e532c02340e1833a476a06ed4830e32275a069cf07035103466bf8c931a2a2e9a067c2cd15e103363f08bba818f42b46a140c59a361562061c3d109f50306384880b07fa0864abf40bd8bc252d2057c5c31fb102b67eb9379205902a610c8964810f409c81782ab1e7501f6ad38b7116b609ec5cb407ba1d21d94110832480ef086c10e8ca280db37141ca8dc080d31c5c36c83c880cf04b47674063848e08cc1f1886501fd0176377894b27fe0f846aa405385260002028c5cb07aa02fc0f88620809f461c09f404b8692227a023ce2117be345466640418dd605a201fc6a10692226200dc019007e1ebc00d4019803600643b2828300520c0a00cc325009e0d1c1a48b59007e006c6138018807f4a1c14183570f86014c336803f008e0eac1c2804b22ae061c0c0818b2122433c7c28041090e2c0c94487571789011e3e1828306ae464486e8324807f014c33684870cce1f0c00d828306ae00fc028805d0756018c7c28067008e0e6c8674047890e011c9724067808a01048c99091093a05f48ca8167219d018e031826f16d209e45c04063890e017410c806307360632031c113090e01740be863b00c6019c0348f571f663eac32895ed1f2a1e1c3c4824d25d62094905829c80d318ec97281110ea209cc03486512bda43da034d5ed21ad019e31d864f0ca63ecc08891c080c7121c02e817d0c76018c7ab81f913c211fc7d5406382fa121c31d92e502221d44139806300d2019c32990b721ad01a628895ed091a43b2033d2e50ea209cc033406384e6121c0be849d00c6019e85b90ee80c7206c31d962c80bb18ec14191911f52010c08592e502221d44000881b0ca2194c8ff962d23f1014614183850de60eac37d9191117644fc192403f80a619b424386670c761f0c14183570946128402883ab070a00fa028d19123ee47e40288b07064e105c81d881d241254c201fc0530cda128c10c803f0f860a0c1ab818903060174867906121da28642ab876515d227aa02ec35700a619b425087c30312128c333863b050601744538789104a018c025c04b0649018e8c983272329012e3e1804a80bb428c852897b064d014e3e1828306ae466c027c32500974a1c92f40478ea209cc85b403fa9b2006a014c5c30b8a01e200dca5b250e006c014803f143a2e1a01fca1d290a32aa014cc171a2a) (ReplayFast.packedGroup 6 0xe406780d3000e14f4309405b80aa008c37780190072033c0698699000e1abc55f904d0c4e240401d93ff08aa029c6a940558032033c01c86ef01a601543578abf12022bea02ac019000e00e406786ef01a601544a580230d32053429e905524361d3c097837880ab189c3178afb084a16d2011c02500421154003804900720064067802500460de437780270a7a1b8401581f50c160154493807900ca0eac37c4055804e14f402b805900aa3c0c189856a804f1bbc01c8699029a1cbc947829f2b7e017406d821306a6016c058802680b71bbc00c8039019e034c01c814d0dde1a6494780db0e5e0a7cadf805d000e016c01d40db80420492067c0390d3214f437780cf0b8e0fec93e94e108a9033e96186ef0a7a00e458e927d019e16ecaba856d119d033e01c82d3000e053429e80750e1e159c2b28cb7291e1b74214810c80eb0b4c34c8c7919d60fb43938d27009e271a024c0390d3200649a580cf000e01d201cc019029a14f4377800b26961cac51480390bea036c38c80490b92053468c83f301d20a9c4f8404981da012490d40ed800e182c0a6800b0e5628a401c90691d9a25e41f5853d227617d4ac181b70dde4e8447080db0ac600ac9a580190e4e1c64539812b0cd203b42bd86290302017c2488b3881db05342ba9285031a0f049ad87a081b7053451480071829012629e800b0e5641a4766814d000e28a44bc93a102fa15ec0ad8bc3213a14f42b28719029a306c6438afb169e10cc2564039a0d24e8429e81690af205f490d400b80160064961889b07be0122005d2c30c16002c1ef803913661bac11240398016182c003803908aa249a013c14d0a7a009cadb8afb0e324bf202dc037038a2bea01cc0070a7a009401a803906ea184c5e084cd0b762e32005c60b000e053429e86ef00b6002c012874f132a01b6297802a80170064036800b0126001c29e86ef0386036c4858f011889036e049845503861bbca54805f1e6645c49f2406d8a7a1bbc68c400b80b6001c00c86ef0b2a002c90d901900d9016e34d805a8093001c00c814d0a7a1bbc3978a291a32016c02485950aa61bbc90d806d80ca259a024c14d0e5e28a402d804906a6285445b921a80b7001c00c853d0dde1c64adb89670ac901260a6853d0dde0c3493e89c080134dd418a40079196053429e86ef2586001c17f921b269e1c640ab8049001215740368afb1786036c02d406d8e32053423b84c3062a0874265400981da11fc23d804900da0d4c20280090d6501b629e8fe511964b0c75e800705fe1c6400c814d071603b423f847724364d3c024806d02ae1c3c377889b024249bc06d81db185a038c02d412187562a5c4cd8bdb00a63492076c53d000e486c9da84a680db4984a7e8139094d0126003934f1196012402ec03900d90126003921b029a14f47f282ff009204943a2805c8093001c8718019029a01240908095013203bc84080ed138e4694a6b4121800e4d3c465853d024201b44854121800e486c29e8477276a001c23b84a68093001c90d815705fe1c6429e8fe52586232c00c814d031205f43b78c2d0e8a01246728c8705a22bec1bc84c9095a199a024c0072436002e0ab853d0dde036a003c53d1fca4b0c465801908a6002c02481210e1e17042dd856300da059cabd816f000e3ccc4f789a10a46082c47283f282ef03cc68e4007831a063c251800682df01240058699029a30b20b3c17127be00ec34a89c7084901b634c862f00d904868ee81570dde053400584fb08a614f47f2812122ea1c8c48041218d32006404a80970132271c21884250e4255ea024c1210016114c29e8fe52586232c0a685bb0ac60124092c0310215012602482410425012634c814d023a321c168803b02e201240c6412180161a64377928e823b1a64143825900db0b440b2400b8a7a3f9437792012586232c511860b08a610ec29e8fe500320534377807900da11ec23f849d093e41a454b811d0972048407488d706a631d4539809b1f3e002c30e8c00824342d45268329065e0c2a08ec07907da12e40f581b701c501b696188cb1446114c29e8fe50af605c49ef806d07be038c018811c81c700ec30d95d880db14f42bb85f30af6541c7f292c3119600640a686ef1a321094643871923ba56ec0bc806d11ae0a9c8ae406d8f62199200cc01901c601b409095c3090214f4377927d20b648bc2168afa824356e4ae185190dde58fa036d5c302ea006407180ab0a7a1bbc3b784770821006605589752586006403c95c30242109c29e817502ee1dbc09286ef01c6059c54b843b029a4a1c19a894b074a061c0b7870d2b0e01b46358d0d2579048600c92c302ea038c0a6853d0dde486c2b2815b0e32306c64381211e9a45c20bbc0192b72570c28c8175029a4234ac1913b084e18048b8803b0e32017c02c8315081a063200cc1750a7a232c34d9055275e117400c41679a6e1b82092c8cb01c602ac0a6853d0dde4774092921b1296432c38c845b005e306c266816e8033053460d80e30a7a15ec2bc84272a2e14f437780191045016e0b3805a82df18c42088167804a179209ac70f05e1038e09a853d01c63aea09ac0e306e60dc41b780ab029a14f437790552436159406d871900b504761438c4681c704741b8837301c64bc401d40e381de038cb308a8c823b0dc41b780ab004e))))) (q (q (q (ReplayFast.packedGroup 6 0xb4001803d01121cac20380cf150a25744e7899714a614a451c92d512560ee448340cf80061cac044808d01220bbc06c80d50dd6033c9f889ca81ab023404880e51321033e001872b005a0bbc06c80cf12b2010449440cf8dd6023404893f081130fa4001403d80060f3c0674011929e27b4046808f13024d44136891c800700b43768089011a023c07c94db00060044a5a939f21ea035489880cb11ae359401e91031e7a3fc4046808f0cfe245489385fd14360d1c4b040cb87e2032a06ac6890515032e04480ff070a02340478ff12252102408b811b07360e6444b4011800600b407c80cb1fe2536c3768089042e00442f594dd27ae49ec05a83e71e0d004607c802d00061c9c0658ff129b61cac37681bf00220354046808f0bd62a5489582ef03c633ac88185cb2806079c8388773225d032ea6d86ed011a022c445828b0d161a2410b958f096e169c05a9001201e15bc330898b2011000e07c802d0dda000c1458689296a1834ac7400381f203f4a6d872b005a1bb40df80cb0022000c06a808d0116023c73e80fb0b5608440de828f0da60fe44028ff70262172ca01800503ae405453587810f064bbc3d3814f0446108c8f3894c81f74e7c107818f07e503e6395802d0dda03e407d802d011a0244047912d05160cbc09082ef05b90486048808d011e44b4016929f04aa4454131888b22421cac14580f90dda1c9c340914b03c624548849137055245242fd893081fb1cac37680fb83ba077c09040f9811602440479035160a4a7c1078035036900b637680910116023c0958167005a03ec07c9035160a52d49cf9523026e00d409e961b05bd03e6a6d80fb005a059c09580fd025e0f547f880f902721afc9bf8178827304e47f84179a5b600dc098935b20ea133a07cc0f906564fa41fc412f81f652d207ec0fb005a059c42b94b481f7059c09580fd01f608441058215160a256c96740fd82ce00b409586ed011a022c39c80fd29fa55c401b8a5901a60a3c1cb900681fb1bb4048808b011e40d458292db0da616a401a86e101fa1caca8e82ef0d0e0bc40e440fd81160244047903501fa147428c862b02f2241a016c4070256022c048812f011e40d416782d3005a2c12097c16702f60b4c097417b82ce04ac0bd8ff0825f53f4097417b826e536c0bd418f8116023c1d3903282f71bb440241799efa0a84815416787aa033e376872b019d04ae1ea86ed0e56033c0b3872b025602fc1ea86ed011a0244047817902f61724aef84fb05fa5374896417b811a023c0bd818f13ee479c4cb418f811a02442ad916682f7023404789f323ce26420bcc1670e56023404889ff1512268c33c82ef0ff6577c42c916714e1059e044812b02f202e4059816f011a0244047816715121b045584179816602e41f683a90bde28da0b3c089017202cc0b7872b017e0234048808f29ba44b417e95df02cd05be8ea837707da03120b3c6e7011a024404788c1255a4ac453c9167151d05464f68679130104ae395812a827306f493086ed224615fc40280fb0b5904be7f684d48257077c1ea86ed02430bbc38f40bb8116023c05d40698fa6481a013d34b156a0bbc0348ac1004e46b4447812112da04bc5188a80824346b444887d71282022c04782f280d301a44d840e5a8e2459a034c06912da022c04782ef01ca0f2c50386790ff21f4c09040e580d225b409580e5121e009c39a808d0122022c38f8d470b822a4c5408133a2ce21448f9412b8116023c37789b115022ad409787d512a501a6072890f004e1cd4045808f07a2250c34c8a81025e1fec0958a0705a604cc4f380691cfe26c40d995e902963a42099c90f011a02440458a9322ce216c3cf80ec825f0394487808d01161e74076d1f3136103960138089011a023c07289b101da2b04a4586d5025e479c503412f92c61a6416983dc81db26c455a91ad11221ff407640e581ca2502086c953186e1f42072c96d156a023c17689b0804f4d2c0728091011a04349a58a93004e2a048b3885b0ffa04ae33c89b0804f4d2c046808b13620bbc2f8890f004e07343ca933701db19e4072c3df140d009e072810d26962a4c17785f10dde0234048808f01da16742cd85330bf6009c1ef8ce92b1e44ba076c0e526961cbc17789b110b61ff433c8a07079617740764125a9862502086c08d011603949a589b107be281c33c87f90ff61f4c3ce810d121e47cc1778a81024a1bbc2dd928f12d90496045808f0243254c55a410d93620f7c50386790ff2221c3e9808b011e16fc55a8953235a25b4560822f01db14b453040e5a6962a9a067c2ef20b1033607992c30886033402380cf216605ec01540cd819e00ac0668583088a33ba066c0cf088603946e38d1f0b0e1bf44588d1f197a03345e740e58a8200ac067c6f702ba274c06780e5000e3442072c443016203946048c1d045609d45b040e58dee05744e980cf01ca02c40799085182603b43a08c5a81db417c61240e5888603cc0588c4d18da03944af40cf88561a6400d40b181620b84063c6f7003502c61f0815c814f16f4435405d83a6044a02dc0c70225015659f8d9f0442383a01cc427291d00ce4eb83db0065008e96186ef0a7a053401c8055019e016c65d80b100460064069800700ba04bc05340b1a4fa18bc09940a781a60de40b381510dc1017601186ef0032) (q (ReplayFast.packedGroup 6 0x2fb41b08f7516ca261c83e8bd10e722b5201fc72b25aa4e841d386ed0692014468a8e351a6a00fc1dc82930a721bd471b8c631af60f3427d80bb0b8a29a404640bb969202c60a581c081574d2c4bb4091a9fe53d4619408b80461cac0458c0d187e4b54631934b18ca2d94a18890d1865022e015872b25aa4d2ca7f808f1196182c045408f8ae638ec650408ba9fe022c5f58bed03522eca045c08b011a4a3471d8dab0a5a3662046ce2f0a5a381a045cd151c6902261108a4280eb091413a8e4a80d31a8c5c340519a2a386a024c8ed1c8900f61ce88c2805b05040284027868a08f2008ccc915fa029460b4003802200b440183f700220d1c001802d1162012437d86f1120e1bfc013803d1aa225842c1858712b226bc4a8403d800600b445880490df61bc448386ff004e00646a880690226160c01e4069800600b445886ff00d2160c5388d15125101a654c8d151261012601688b1000627e401688b1004e000c37d86f1120e354406689da807b009c0558990804f00f4013808914ba01a4458882d0116012453c406980d201d2045c02701122974048808b105a4d74429808d26d201d2046c089011a0244299853f0b3a2a3a03ac03d004e022452e800300220fd444d80b1154225ac3a080748113022401e4027807a009c044c091011e4ab2013c00300220fd444d8089154201a401388b08113000c00883f5113600f4122929d12d60224484944300e90226001803d002236e413381a3130a20f203ac01914f1009e47683e90c16009a01ec03d000600441fa889b0df61bfc378890700d201d4001802b247a2a6203ac003135e2a642c18a7080d3000c00883f511361bec378890711da0fc418185c507d20fbc43281b900524c340654011800600f437d800300221bcc03483e112e501a600186f3002201d403483df136901d603486790ff6216400186f30d9201d404680910b3a273a03ac0110006023c03480750d8e1b2c37986f1120e17ac8f1872f07be181434f89b50ed2278a03ac003007a1bea034c3e100210126048808b252d009e42987f5011a024401380690cf20122034c8530fea27cc33c80268093459c4fb4027811a0244013403d916200b65008002804f26448b389968023009c1f48011005a23cc013808d011626048fa8019142500b601688b10fea009c1f48150805b000c01386ff28da006450d85831425009e4c089bb005a253c0138a1e805b287c00189bb0de6226c046809101e61bec45887f510a6054448c8a1722ce008c50940278116023c08640038006009c48e8003004e260401689bb0092253c04582f4805b25d40164003809200f44a38049007a244c0018049007a01a406c896080d300b401e80030092414c47680d50c16256201ec0030116023c01e807504320884498808900d21e6a044c003011a022c044892923e6245a044c02d0e62561a03ac34700065304046808b0f2e073201ec03d04da1a0a01ec3430116023c17580750f9e00f203ac7d3100e4d8201ec0030686022c04782eb0faa1e748bb87cd256200b404680910432044c39888ed132e459cac3899080070124001802711ba23cc01e88f90dd202ea01ec027000600b401e88ff0b761cac17783bf2b7d00f6013800311e6012401e88dc809300b402480750112000c013808d0122022c06789971302238c08989910a6a088407b40cf805a1cac17880cf00ea022401380e501ab023404591f301aa1e644e792a7154903960238a13125203668bb82210f3a20244b240d5811a02440458132819f1bac0448003011a024447f93f111f101d6305802d0e560224001808d0122023c06787990f361e54953888725624cdc06a91670b3616744c885cf0d9a19e4a5a89f30d3e0b0403a867d14f10356044800311fe265c5338679029627dc48d83e9139d033e0448003011a022c06788ff132e47cc53340cf805a000c046809120a6033c47188f911d223648b38855254e2eec48240cf811a024404581cd0432033c2cd85cf0c11033e016905310aa4a9ca3889911252272c5dd8a7081130224001802711da238c4c080ed02250226044802d004e023404580cf01b21cac07289ed079a035450991f302964882072c0cf01ca03b68bb82212591039647680d9019e023404580e50fce1e748f98047294a073a072c8ed12362a94a52804681b3022447680d901a20fa44ea40d9805a1cac04480d905e226d206cc2ef005a1cac37692150b7a0fa429689c4819f022400188ef019e0fa447440d585de56fa067c361005a1cac00185eb06ce1c0c1ff869f236a23640b0846b0c9e241c37a8293071e1d343244089805a000c01383ad0e56236c178802d805a009c5158003121e0224454879d22ee23b455340898dd626c201ec08b011e00f4903402d8006243c0138a2b011a022c549802d22ee2a9c0e781410112248c54040898006243c046808b01da00b60138a2b011a0244045808f0f361e543e992b1240e459c016896c807b1f34958808d012202ec361859c805b008c5404003800600b44f4803d07d2281a01ec00313621bac8d38678805b000c4d88003005a25b40018091011e00f456092ad156900f6001803d140e0d8448c8ab5152620bc48386f506da31ac85485330a6a10ec0a095b3150100f6375808d25f100b600180271456022c047812500d21f92001c02728da) (ReplayFast.packedGroup 6 0x1bb4333809708023c2205cc6ed14bd025e04b8869293e3c241c281751d46103476081f902d64a243ab80b9065646949e080b51cd23a1c243900c81730e143858f270e520fbc1cc899f1dca04041918507017502663778002812f1c5436a86d90e2e1bb43778713012e026407780f1154647943498eef1e361ae4793867315762b0c53d824514062a444998ab2816b39a40158eaf283a125c78840b38046000a04ec09d000638ac05990531a5502ce04e8be1000638ac66780b501b202e401593ef0166389a05cc09d000638ac05a8be101b20d24358852b0182170c70040b580064d2c715409d800638ac3958ccf2696036404e802b24de4b541d38be11c4e34ac059c6f50fe64b1c95c409d8a5e011a040c4f511fa10ec7da803e80f30dd466b4063812602cc05c816f035e06ac062400380c6000c6174063a8da00ec06380030076018c2f3817680c700ec44d40618b8a069201dc3e5007611640318237013a018c03c803b00c201342e583e102ba0f4c04080b503da4b6c09e8a7704ee17c205ac06302b201e41f0815d14ed02060f789cd03e501861f0806307a6027439780610b96500c2f4821304764a8c05a906302620f7c356406188b200ee01d823700c500ee1ef807907c2057403183d30e5e03b4040803b017e01843db8a510df622c407984f90d09018603185c907c203b404080eb07a600ec05f806107be1bdc10f84c32bd61acc07586b70a36199c25280d481e7044c2968cc280c30c0410f403b80c603b404083df07c60f840ae83d3013a03cc2e585c901f207a407b803b0802087c261826700c22c4408e84d5133634841158cc280771c64ade831500124c2c0308475007503de031809d07be03cc2e580f681f3018c04e83df01e6172ca9180f7a45e087a079c3d30cbe5672076c3d3012a00c40108093021607ba040c0630f621e4c059812300c60f4c397841307be02740aa81890102087c7df81f280f32354031d4af07c2057403194d901da3254465853d019e01e2076c15d000e325206ac02b161e453475794a928de07da031c06307c2057468e406387c205740318fad13b9018e06a80632a8d035601583e102ba53642c39172813b17ac397809d07c205743028d1c813b0f840ae809d01aa065c8bd8bcb034e03b206ac09d07be0f840ae80f2813b02741f0815d07be269406a85bd10d61b5c09f85b123c61e4c1a993c709fe499a06ac3e102ba320c37988ed02263e4c5118cce813b0f7c1f0815d0dca027406a80ed032e1c243fe80f3155a320a079c6e50e121ff47d68a9f19fd03b62df85b123c616cc2a5851709a24a8c3c940d581aa15142de83df12d1027e0148b74810f021c54b81150526343c1108b0c8007027c00140e58bc229b49c340d9a5c2327a045d0a90da239b2014cb9f18ed000e1f080030032031a001c0ed0dfe00a45fa83e10df61b2c36386e50116121c23f803f27d6173c07980030b06039406c954117e5036637f86fb0d961b1c06c40e581b25872001c6ff0df603cc36386cb0116011c00192df2c39000e24386ff000603945f040038df61b2c36486c70dca36e468a8af504fa09ac4929251215222bc95884190b3204a4296800281e7044c55e8583193e03960d185ff12c9022e37b919701ca3232014c0ed020605341f085e1270e21940ba93eb157211fc2a483030e3200a42e28c2d221629244df91a9011503b608180ed270e178447683f102ea0b049f58ab924ea146c2a38a7f0d3205941de84b681db1bec37886cb0d8e1bfc37b8a3f2afa345406c8be281cb00ac06c8587008d036652a88ae8117022c0c640d5850601e2067c6ef24fa138c95a8568819b4c9c211400380064a6a065c003260902ee001873e8157000c39b4091800621ba00ec0030039023e001873c811b48640ff408b92420792028c08d00a217646654051807e14bc045935300a234545f44051811a014404783f5007e121c82990690cd234542f38bee811701440458051007e14bc08984451c7624e481682451aa2336a047c08f07ea024401f84451c7609c431c408f999602ac62b405180a22ecc01f852f268a2fa2028c08d011e00fc0288275088a18e443d87e9177602ec4ba8d08817700fc297934507c234ca046c023011902ae1a389d123dd023604682711439023601f93a1269632845be834900460d5c13882831c7618e42959199087632fc24c914f03123e12045c34916f900fe046803f0152022c0118e2f18c2386a045c08b2b9e2fa404595cf1372160c0118bdc807f00fc05580bb07be35f205dc03f01160a045f882751c7102ae01f808b1b66550c5f8408d811a00fc00d408d811600fc046802a81530a547b4408d811a31a45f88e39068a0bb415b89d10f7a544414683e11a7622fc29d8e3f0d5e11e467d408d811a09c46dc408d97d6318c136822b07c234d2045c03f1962337c704808b197e14b425f93488117022c66f8b7d011a2bcc0548cdf08ae318466540a999be2df40458ca1097e1bec45d880b0152022c5768104811b32841a4808d020a12fc39686fb1176202c1fe82191fcd023611090868117337c70483e129e631fa01fc08b005600fc046808fa6963282046cb7d19b20d241fa8ccb0dd241a43318cdb011e261c65f873915e6404c08285c3018100fe045802b01561cac9d092d5074e00fc5ee8beb1726))) (q (ReplayFast.packedGroup 6 0x10c0c18f088013062400487150e2e1c2c38980d48013002479180970d763be2004c043008a1b5c0c1857900861c4c38b80130506015c14380970012045c82d834c8027019c096809900ce1cec00280450086025c38b86ed0e263b3c79084a109463c547868a5b062a045c0c18ea1024e004c1a68f1e80cf001402280430dae019c250931480cf011402187150e2e1c2c38981890c79001602180970e2e1c4c0338c290009019e9348042800b010c4908043008a06240c1806901321c5438b81f300e200140628066800b025c7468e9305d20012038c02b00861bb437786d718e6317c34884451d2e01649f9857a80d301140c5804280cb010c2518eff1e0a128438a87170e161bbc38986d701763ad42ff80470aae4ed41044045917a010c78484a100861b5cb01857a8087011404b86ed00e218ec021806500d239747748ed7021e43c4987875100fe121c3368efa80d301940218071008a02d4042810f017200ac38980970e2e0a0c4e0824b004a0c44261922f0c7601fc3a8930f2c1601a205cc6ed090e19b45a8408580861c4c04b8717016a0a0c4e0824b06221bb403280710c76011472c86bb2c1639a473587bb0cda193c412848701d9019602180710c76011404b87170dda1c4c05c8283062201940428e5f1cd219b406080c708fe398a063c43b08d6129a060c48709861bbc73096012ba657ac7318e671cca136420e958b01824c8c728883703021e2c72a40858e26025c38b82831382009418884c3245e1bb408782ad1dca19b4034c4871dca18ec0348edd2bf61d4440d832708fe3b7a034c6ef24c6574caf58edf1dc602fc9c8815f104a01a4747406580861c4c04b8717008a02e414189c1004a0c44261922f00e218ec37686ef1cba043c77d866d090e01947798eb92ba657ac77b80bf2722057c4128e9300d31d6c80f40658c76025c23f8ef50a061232021c09700860a0c12a937105c20a1c03280691cba3a040638ef280d302140218255050e019414182e126e2011403482ad1cf63b74063c4e1092e27d2034c04326e20954143806505060b8403886ed00d10216021937104aa0a1c032828305c201c402286ed010a031c034ce4d1cc21aec2928e691cd60d443278e628007000c03440c78c761aec0638f111dba3c4c15d864f1e15031e31d84f70ea21d4c40d875f064e14947438e890c9e3a12042c0971cba3a04779808509ed010e04b80b51df6025c05a8ec5008a3b5c1268e5d0086043c37680b900e218ec33684870a3e1d4498782991dfa193c12e8ef4816b1bb402280b900e218ec04b87170e26031c0758e590d7658347348e6b0f7619b405a864f104a121c18a80ed9cc6562c193960881d701c437680450172031c31d80970e2e1c4c08780eb0d763b94773866d016a193c24383151dbe147c3a8881b27220c9c77195d31db903ae03886ed008a02e406380430c7658343d9930f0ebe1d44b2f848701e619b407584f7291a3c42063c63b008a395c76182bb0d763b2c768864f1da502e605c80c71cae0ab476140c7855e282a05cc0971cba3b141558ed6816b01c431d86ed0cda121c0228097016a39747628ed7021e044428f8a5b0de61d441c9930f1ebd02d631d86bb018a395c7618ed30576193c7654071808a025c37686ef0cce39a477d8ee5021e0c6c15686bb1e4e02d4243807114423c6c0638ed101ea147c1c28759293e1f741fa834f05c202e422c83af185d031e141937105c23a1c8029363168d01c63768667012e3bec156831b021e3bbc0388251018e099c04c8a9717fa4dec43d87e901da0e1441340ed8dda2e1c04b8efb293e0fd499a87c4818f01c404b8efb0e2e1bb43898ed1061a09fc52d80f500360e140ae4045812e1c5c3768713051a01143338f551cd23bec03880c71da20c341578a5b16d62da435d8622818f025c38b871304a6031a038c2e10506025c77d8ed105c63bba022c07101da03bc02280f100e103ce37684870cda3aba078c2830c7603c43288f171da20abca8a40f1850618ec35d8ed3055e010c12e8f1881df01c432986590d763c9a022c071008a03b673486510d7639aa022c071008a3c5c32886bb1e310116038863b012e1c5c38980450ca23abc01584a901de0c5476895d3008603b40788f1a808b0b84038863b0daa1bb432d866d090e03cc07b8f13008a0c9c40e88250ebe1d6c29280ed1d12080476940f78d7601c2079c0970e2e1c4c07783152ba61aec7698f1d008603b4078d3a9272101c604b87170e263bec3298ef501e203cc18680711de103ce04b8efb0ca63bd40788ec5018b1bb437780c481e3025c37680ef04020a0c7798e8105c20812077c065276503b6157955281d73b4404b8efb0e2e1bb438983151d0e006c52d845909b242aa06ac12d0c79031e4e08282818348bc14180970e2e1bbc389812d08e6393c410909d22164a24004941903b2394a05dc18529a5025e04b83e10175025e05d85e9012e03041a9870b1ac1030605d86ed0506026452d84011d8d02ee06080c710d21c4c38b8c2d26fe1bb404b86d50dae0ca4b2293c10716197405d872728a1031e37683ab0dde0a0c76380c58006296a060c329012e4f048d280c501823a6c1cc8f0881831b5c06040c58dae02ec060c47f2b8102ee376801b05c21bbc015866d1d0e39a424b8b511e22359c0838892812f) (q (ReplayFast.packedGroup 6 0x12bc9499167094e15f42bb8197010605c421a80e28103173c1e680a90d36020404d80b722d6164c1f682491d5506ce005811b0362042401f8075006602fc2e5869b0a6a13f421d947a836306c40d5c1ab022506c6097810900ea23b401f84b5284e00ca005c109001506be2968112821304244178699079a04bc0b7803318d614b40b3891f02250426417816f07f600cc9438108819b046c00c811c804f009c0b7803304360382013c0cd05c2189c94380e102d6009a066c12100ea03341f0811d06d2549499b9287118103360898125019a232c03641ab8a5a04ba02dc05b02ee044a001c6eb0e8e200c0af93bf000506a6136810c826742b409941a783fa040a0d2c765064a50fc87441a396122b641498b5283430d8c1b080fc831f544c07541858bd600fa0bfc16b190902a634d80a882f7497c096405580aa4af409641798fea1f8499a89932699014e0a68096807700ec0294177807657da019c03b0065021e01d8086802300ec00840558076015202dc03b00b5045601d8114802b00ec00a4175807629ba0b7c03b152d05ae01d8a5a82cf00ec3714165807634120b0c03b124d057e01d961482bb00ecad24159807652420aac03b14c5054e01d89b282a300ec488414f80762aa20a4c03b150504fe01d858a827b00ec6ad4139807636ea09bc03b1c0904ce01d8d24826300ec62a412f80763322096c03b1b3d04ae01d8ade825300ec59f412780762b92092c03b1955048601d8c98823b00ec644411b8076335208bc03b1a1d044601d8d30821b00ec5fc410b807631c2083c03b1871041601d896e820700ec6a14101807635ba07fc03b185503f601d8d0081f700ec6bb40f98076282207bc03b165103d601d8b1a81e700ec5d540f180762f6a077c03b182d03ae01d8b6e81cb00ec57e40e180762e1a06bc03b1779034e01d8b9a817b00ec58640b380762f9a051c03b1689022e01d8a7c805b204446092a7266e00b203ac03b180200ec122808b1b0e01d4140408b8076022c1ef8dc4811700ec12286eb0e8e200c9f140798692306201dc6f7016600ec00d40098d360f341698009138101be1e985cb015d015e2d7803e80a740c457e404d888200aa024c3f5003500ce02480331c2a14b47224049a8da2d5c3058ced11da00fc0798d851c56052c85680e480670b0455b804d006616f402488cb0a7e05249a7806f2b6e07148fe91b500f21212024ce2b009200cc6868b570b7a33b406b91ae809b01246768dc100a6015c49d804c80af015c5ab8ced1c56052c02480d31c96022c0518c8c80af01246868b5719da37042e3802323ba31cc0a08ae680a700fc0248ced1b0a014c5ab8d0d00ae48dc0a090191c55014e6c2804919da37040e880531c89012602480ef01d601261ef8ced1b0a02f4722804901e200fc5ab80f31246050407040f399da187c71540bd9b0a02f45ab8ced250e204495380232a7e38aa05ec72f010a02f2019c0331b8233b494385bf133a36141b1925f050203b438492bd266e1fa410c83b109660b8c1ea8c72806703cc0194053a586014a019c0f5006616fc04c40338b7e33b4943854501ee36140d88a9d28ca2464019862481ef16fc4608709266e1fa411b83d3096503d602680ef81de3612079c5f7009103c61ef85f7156e012411887f081df33b43df828081db1bac460405398e633b42fb932700a62d5c0268d8506c6204495394cd17f9014e6768e2b0bee4c9c0df814b00a63434075872f1b0a1a9c41588c1007e221c99b8a410bd6392c15e830880a738ac676814b18e64c9c384879f0396065c02980eb1b0a02263538b85007d014e0448dc0809b014c02640eb99da31cc1ec8d4900822ff2029c05301d631ca029c82f00c60fa41ef8a9702a635241d5805317f903ae1ef8dc1250e108a072c3e91a91035e0cb924e81a72d5c6e080d3250e50fa069cced250e3914024860b0e5a00fc715842318e601845ab87090c3e230c405839d1b09028e6e092870146068472240a3817a17dc6e08ced250e13644658e2b0e8e1c24401879f01462d5c686907d0296230c9df83fd06ca1eb49ea40a399da37040698d49250e1d1c40180a306c60fa46c240a3a152028c0a08267127e006a069c5f70cde3704676928706c202f44658e2b0e8e2044384907d10064a9c3fe8b57131e013467c40bd8a5a3852027c04f274217845439546809f013c83480d70179013e07280d30e624b549d088ed0bc2551c16382c114fe013c4c483bd0302157c66940d381a6035206fc32517162edc5ba90e51771035612d84a70055034e9d0818b2a8d00b699a87d904ce00b2063c8ed007d0016002942280c3001403040c5800a3592053c005014d030e00280d28183001406140bb800a272205cc00509f502d60029284815f0014a0140a9800a3f7a04cc00510d5025e00292e6810b001483c407f800a0a8a03cc0050b2d01c60028a7280d3001493e4067800a1c7a032c999215a01f202bcb571a1a33b4a9d8d84808b0014003853d2845010e2de803e803b3e9400e403f80860b0401f804500ae14ac7054057808600fc24380e480a3111401540458152010e0218e2f00a238cc25f8f68808714bc01f4013800a02ba004c62f006a0b5c03c80df28490016009800500861b5c103804300120112009c00500861c543858013030605fc30880648027) (ReplayFast.packedGroup 6 0x4640ca921b21964064053843b001a001c331845b093a128c022836b06ae01fc2bd817102e60604ac8800f21d201ec5258aab1e62405c585825d18d61f0a007c8f125060d5c3e181a322f9003600281190cd2001480c921b2b0647740ca88e1014e1c3c29e90cb269600342bd817303060604ac880230f6e0dac1ab8019024612dc0078ae1158a3454571400d800a046429e80b5000a486c29e84270c26017c02c90192b060044846837902320654470934b004605a41ab857507820634006800f16b6300c68a8c22801f0084812400582b614f4908800f2696013c9d0872b004641a4002817d030e06241ab86690af215ec17b84830ca6193c05a85f5005e005c621863700f600c42ee95d52ae6048c26b84b7004900c6621871905fe305405784f109ce2d3c012c021005617fc6208c6e804300ac7974017a696008c29e9069001e19a405a872b0c9e00bc2418357009e00440ea81a5004a00e42b185dd09e202bc00b8b4f004207c2017c3bb07ad009600790690cd2008c9a583570e56004429e82ff1e521c64aea9573024607c426b84b7002e00860159024802f2da45ad8b591a722db2007c1412696004429e854f000e48440ab8357009e4e84395906902fa061c0c492d50af215ec15281850bea1274ac8800f03aa037c211806516b1003e1418c430c6e04ec423884d04e61d5c03d800f2832434400b8f52803329d40158aaa8023023c38782f10032006c0108035004a14f404780190b8e172406480690066029c1ec80db002200c2010c0190a7a033c04785c9014e0154adc8021042e5642010c021011e172401b8afb005e071202ac08f0b8e00642e4805506d6575490d40318b9200640184055811e00642e4803300aa00c60728031024d015600c801182d60042018c27b0061004604785c70032172401980a70b821c7400880ef0063266421b80cc80234a1c008803106de0f641e482b702da0152018c0a5020240841d280f30f6a04f2008c19d1ffe0a040084021811e171c05385c90e3a006404a80310042024c7c082890152041407c815502ba24f40a840a9826a023e4ba808e8143042c8838112811f023c8ee815705fe570c213815b003210ec05088f500ea0e5401940a1806603e40ae88c902a5023e00c83d90035022e3978b010e51009e07783ad004e022ca5781248117291c077403d825a4a1c01981590e12022c40587e9025204dc098953f007a0402045c15901da20449588841011e02a4045806b02dd023e09389bd1475022e135827d04ce056438487e911461d2c43b80ed256219bc054816f205a261c663843d02ca028c04580a10286023c3e382c5164603eca2a90b081531c3c38c84d70c0a20bc25785cf015206cc18780fa825b04b40ac80f7250e00cc38c81bf020e09ec0d6816d076e05ba0dfc12d02b203dc019802303c203620dec07300464c9a07ac0f5029603ea040c081024906ee3f9812a83670c3c2cd819d0145013602681b282b300cc2e493270e3206d438e80150036497c0ac81990373345407941ad820e06b409241b580c606461ef801a80c706d40318191006506de0498b76836b51b41ef8063004606be01986e7035e05ea0d9c10928d506be373881110ea14b40b2893480c70b841e781bf00ea1a6441783e905a6018c046866711ca0f7c1d5800123d2412418f825120463eec1f591a482f706bc0bd41b19a2a04320d7c12d069203c209fc23f00e6039409f9326834306841bf40fd817a3d0407e40a581fe02940804167823628ec13680b2827f031c9a585c1013204fa066c6e7038d0206039842301dd01ce07282e100160484039812510221d1c4408803019a059c040866f11824cdc39680c70c0a06740b795850e521a7c3f983b3076a240c36786cb0c89059e029812f0a5a178408940cd81ca014c097824502ce002c09088c1266e4ac40ce958529de03320b3c0e500e604943a38803018e0206040811280e7014c039812f018e06ba071c16f18620382062c3e1023a1cbc302816f00160314090407380a604bc005812101ca0674071813f0e32170408d8167048a0f84039816f07c2047400581212b0a1fdc3f780c5a11e0382039c86509ae0314039416780160484a77885b0ffa0f84ac2811c827f002c090819d0e5e03041228033004604bc08d81670a6a270a071c00b024203940ce872f00a604bc46092b10046038c08d80c11ae5014e005812101ca014c04c8043033a0f8497c811c80a7014c07287471006044c09280818442020201fc09b030a00fa029c69b0b86014a09dc487027d00ae24d802a8213160401540e38b22173206dc591037500fe2d8803e817f16dc01f40bb898e00fa054c5a1007d029e2dd803e814316e401f409b8a8a00fa041c3d101b501ae37390ba80170f340d880a90226002c0538023024a046c03580e5044239dc401808192ca0382035c99d00170f340d880a90d36042403a800b023602048cb809b0b9602fc019806b066626a421d845108e253ac041830510e204ec2ca409b879a06c4054811300164c9c1ef80e5024a08840ac90dc810721f4958803f00ea0f34257929322ce203c9f5857727c2065c0b786df079202ec1678420810300fc005811b0a6a4c9c1e681b10152044c084815303660394297802b07be0494050881111821c247e785cf10824ac43cf843b0102)))) (q (q (ReplayFast.packedGroup 6 0x76024804f04fa111c557837b028e004400b844700921d1c92f8987115e1fb41a086c70c3201ac1c8801d071901ae5ca8b990062006a027c011009d00fe008803f03c2013e2968bf2807f052c01f90ad172d00fe008814b14662e545c7814d0d362bbc0c94023800a004400b8055009a013c1b0806b007e14b4011403fa0fa00fa035c05b009301e40249487006d012603c80490022521c0894049802e01240368031170601ac5c04049809201ec03c8385000201d203dc07900f601e4a438b7880f7001485e948716f6204443a8d6b1701012600290bd00f2108c9888b58807f00fc042804880f301e40058b7080f3002c50e8b9680eb001400786eb0e1226643f4883100e90076126801c802b062c00a405580aa005203bc52d008d0176194805c80eb3acc5b8404b97a60d24025407380222d9c211802280cb0134032925e80e3060c00a406f83120052001c00300f100a6001802880d3000c04f406580062b3a031c00300ed000639c800080c3000c8df405f80062d7202ec0032349016e001832480b352d40004057800625f202ac7010001014e3958000809f000c5c5404d80060362025c0031b3501260018bae808f000c64e404580063672020c00315d500fe0018acc807b000c592403b800636d201cc003194d00de0018b74806b000c6524033800636f2018c663000100be0018c18805b000c63b40278006342a012c00306ad008e0018bb48043000c602401f800630d200cc0031915005e8348000801f003c569400d8d2e003200ad3a10001004e00183cd05a61a641f5859e801f003c04e4011809e0002007c001001e013c023400f800621b406c400b92ea0002003c0050139000e9a58001800a000c0058001000e009c01940038016000c0008099264e172c029400b8dd649fc001800b001e004c07a83e10341003e1ef80028017004c37587090fd20eb400180010016008c1e8869b001e17d42f987b1005e099c18a830d016e007c359400b8006004c37587470fda230499b801107c21c243f48363075a00bc0b3907d024e002c0954011a69a0adc54f83e100020eb400893c7033a03f40a8812b211e022c0b740138dd6000c000872f00de02140198075002631740c74013800600040da872f010a03fc03780752a1600ca003c1910241000e00b93270102005c00c80a30026001c00180468027005c0519327002a1d1c401800113323dcc07d80b302ce4efc00980468033005c99380150032052c3a388030375006e08480510ced006600c8999002e00ec0194019a64e005c00a87090fd21e7c3a38803000e00640128021277e43fc0794019a64e005c00380150e121fa448d874710060fa402d93bf01a5005e00081b5002e0064092801b264e1d1c401802d04ce4b2c683402d805a10ec4d4402da50600ca00cd327005a00649938423264e1d1c401802d0fe603aa00cc019020d004e3968012805f4cd407a8382804b05dc02e40218002010c0c2809b22a600fa007c007000202540a8814f029203e40a58088800f0b04000c025000200cc68a800f01e10006002932700e6046c0a9812f000e0084000881111821fbc958802f0b9e06142f9804d148a047c03a83a50d320474070842b211e05ba017c005264e0004460933710221fbc451888300e6054c01083e1018a047403a83690766038c1d8819701160adc06e4025800e17dc0d58001000a008e9938811254e05ac99a4021800a4c9c0bd800f8a5a001e0038075001e031c019944b000204bc62e80f0801f044c0d88032800f008c089800f000e0084003800f0046000409c81130d321c440cc40238e5a001c03081bd0e5a001c007802185c200140a6803d0171003ea57872f000e1a6400083ad001e1abc1f084d7018655ca007c007001e1cbc060808307a21a64000800504261a7407480e707c205bc08186f5021a045484781c10fda05dc0db8178801f04fc0894007800e0084a57800e804352bc0894007800e006e0248124800f001c007c10b03520a0400040078002001c0078019926e035a007ccdd000f041ca2b804b01d500060008191000d002e02080bc800f000409080ff01e609b450e80328003000400b83df000a0fa4003800b2856026c0c285768017018c063805b00161bac38487e911521e74007800302be05d40518185290e099c04d8057017e0f3438c874306720f14186400f80c6002c1e68019001e03dc08b8361013606141c08057017e099c38c8197078a50cc8f9400f923602f494a809b030a003a00cc91b0221001e03a81af00c6002c03a83e90066512c003813280030b8434c800100160f341ef8005003217dc01e8096803306d4005882f02de1bac1f488a310ee00cca1880f10a5a016a000c0050202048437580011022210407d853500320344396806101ea0e8401940198a5a0402000c0c70d32005c0da83e9079a20bc169808d0cce0f7c1d58001010e45b445587a0802f00cc0dc81208023010c04c400f832e02fa006c043017613ca003c137029604a2002c023000a003c01980070022005c491806d0019005e00780050066001c0a0806d0c160282007c005000e14f421d90e31e520582006c113034e042a003c53d00220034003800502d6006c019847f07c601c467d942100e90036002800702de00cc30a800502fe00ca002c0110a7a4d2c002892323ba) (q (ReplayFast.packedGroup 4 0x1854056902d08061a84438835f048a4ac492391d4803b001401b8035002e013400d8031007200240058069054a46f402e80d5087619da00dc01100da044a004c0050c7618541a2802106960cfc19c8057009a004400582a5022600b40348009003618cc9bd8e6f087e11241338269008e310c000806f00e20054020909921be458c0a281f90a4e032a004c005068a00840088113009a0534005802d0dea185419c80610d7601dc7eb80ad00021a6c43f8551033e30f412280090031006e43888670d763f5a009c00f00262d6400b8b81000a00440898b7b006e42f400d844716f20004a1f8ac680370014008811316f6006c084803118d62e0a00dc0050cee2dea009c00f000a00dc85e8422801f002c0028023217a012400b800f0026006c018807d084623048568b6b16d231ac2aa82da8037001485e806d00e5004e0028064801f00140248267002e015400d800f013a2e441ea8085179e230443e801d17ca004c34c8caf1745007600283952bca35c40188be28037007400b804904ce00fc008805524be006c02783d5010a2e3c5d0804b0d3232ba027cac915962b4434d814d195d006e00888a30092099c00b83cd0026012c000869b15b22b5c56e84b1003600c456d404b802e2e3c5ea81fb00962f641b0801b072a00c42aa88d317ad) (ReplayFast.packedGroup 3 0x601b80390002008401a928d10f61f0402d83450562002c0144009806a001401b804d00a20004010805f0c7221ec3e08283004a0d148cc802b056900060028057009a00dc008800b002e044c0168035003600c401c80690c2a002437a801508d61274323887f110a220443987c1113a18cc9bd8e6f05661af421f844904d2011cafd810f0a4e1a7c35486a100021d4402c82450082024405585cf001a018c0cd81630405005600280110226013400e814d0016005c01b8035003600c403482a5007200b402980610bfe01dc2fc80010d36010403380430a6a312c00c80230876155c06a806f002a420a011c5350dea))) (q (ReplayFast.packedGroup 2 0x54058803c8017005400c800b004d00660028015013a002669780128007002c009800100060ee400080150dd6108c0134003802600043758009005e000c92f4009802618ec1528025002a007c149834900110056000800d9a2a004a000c013000a00041a486b124bd002676a925e800300240008031002d) (q (ReplayFast.packedGroup 1 0x3c0018d150001000e0018033002200ec00b803100d9000e0088053003200540018005010a0114296803a800b0014005801305261bd40008019009a) (ReplayFast.packedGroup 0 0x2003400380090002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38220 : (runProg 6 (evenMask 217) (s38220,get4 s38220 0) p38220).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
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
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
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
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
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
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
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
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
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
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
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
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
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
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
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
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 10] [57] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [57] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 23] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 54] [57] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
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
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h46 h52 h54 h56 h61 h64 h76 h84 h90 h95 h107 h108 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u31 := (R u95 Z1553 95)
  have u104 := (R u40 Z2030 40)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s38220 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3614,Z6919,(R u1 Z3 1)⟩,⟨(R u7 Z723 7),Z4403,Z7712,(R u7 Z723 7)⟩,⟨(R u95 Z1637 95),(R Z5188 u84 84),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5711 u114 114),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u76 Z178 76),Z3787,Z7068,(R u76 Z178 76)⟩,⟨(R (R Z911 u84 84) u90 90),Z4583,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u107 Z1805 107),(R Z5320 u90 90),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2749,Z6058,Z2749,Z2749⟩⟩,⟨⟨Z334,Z4093,Z7294,Z334⟩,⟨Z1114,Z4954,Z1114,Z1114⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5429,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z3115,(R Z6542 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u76 Z578 76),(R Z4263 u90 90),Z7494,(R u76 Z578 76)⟩,⟨(R Z1312 u28 28),(R (R (R Z5082 u84 84) u90 90) u114 114),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2253,Z5567,Z2253,Z2253⟩,⟨Z3424,Z6793,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),Z3647,(R Z6949 u28 28),(R u65 Z20 65)⟩,⟨Z774,Z4450,(R Z7799 u108 108),Z774⟩,⟨(R u1 Z1677 1),Z5215,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z2522 57),(R Z5768 u114 114),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z264,Z3830,Z7117,Z264⟩,⟨(R Z966 u84 84),Z4659,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1854,(R Z5344 u90 90),Z1854,Z1854⟩,⟨(R u56 Z2826 56),(R Z6218 u108 108),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4147 u84 84),Z7326,(R u71 Z368 71)⟩,⟨(R u7 Z1145 7),Z4983,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u40 Z2032 40),(R Z5458 u114 114),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u127 Z3245 127),(R (R Z6694 u52 52) u108 108),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z618,(R (R Z4290 u90 90) u114 114),(R (R Z7527 u28 28) u108 108),Z618⟩,⟨Z1381,(R Z5104 u84 84),Z1381,Z1381⟩,⟨Z2323,Z5609,Z2323,Z2323⟩,⟨Z3467,Z6818,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3710,Z6991,(R u1 Z37 1)⟩,⟨(R u76 Z801 76),Z4487,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1723,Z5251,Z1723,Z1723⟩,⟨Z2632,(R Z5838 u114 114),Z2632,Z2632⟩⟩,⟨⟨Z294,Z3873,(R Z7178 u28 28),Z294⟩,⟨Z1041,Z4715,Z1041,Z1041⟩,⟨Z1899,(R Z5366 u90 90),Z1899,Z1899⟩,⟨(R u57 Z2935 57),(R Z6342 u52 52),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z440,(R Z4183 u84 84),(R Z7359 u28 28),Z440⟩,⟨(R u56 Z1191 56),Z5014,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u121 Z2117 121),Z5490,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3323,Z6732,Z3323,Z3323⟩⟩,⟨⟨Z653,Z4324,Z7587,Z653⟩,⟨(R u95 Z1484 95),(R Z5128 u84 84),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u126 Z2386 126),(R Z5641 u114 114),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3515,Z6857,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3753,Z7042,(R u65 Z69 65)⟩,⟨(R u65 Z854 65),Z4547,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1760,Z5285,Z1760,Z1760⟩,⟨(R Z2665 u123 123),Z5998,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4058 u90 90),Z7226,(R u7 Z317 7)⟩,⟨Z1076,(R Z4921 u90 90),Z1076,Z1076⟩,⟨(R u40 Z1937 40),(R (R Z5397 u90 90) u114 114),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z6425,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨Z493,Z4227,Z7417,Z493⟩,⟨(R u57 Z1239 57),(R Z5062 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2171,Z5524,Z2171,Z2171⟩,⟨Z3375,Z6764,Z3375,Z3375⟩⟩,⟨⟨Z689,Z4352,(R Z7633 u28 28),Z689⟩,⟨(R u127 (R u95 Z1586 95) 127),(R (R Z5151 u84 84) u114 114),(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨(R u127 (R u107 Z2433 107) 127),Z5680,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,⟨Z3564,Z6890,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3618,Z6925,(R u1 Z7 1)⟩,⟨(R u95 (R u71 Z739 71) 95),Z4416,Z7722,(R u95 (R u71 Z739 71) 95)⟩,⟨(R u95 Z1642 95),(R Z5197 u90 90),(R u95 Z1642 95),(R u95 Z1642 95)⟩,⟨(R (R Z2502 u104 104) u108 108),Z5727,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩⟩,⟨⟨Z194,Z3803,(R Z7072 u28 28),Z194⟩,⟨(R (R Z915 u90 90) u114 114),(R Z4627 u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u40 Z1819 40),(R Z5325 u90 90),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2761,Z6098,Z2761,Z2761⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4107,Z7301,(R u40 (R u7 Z338 7) 40)⟩,⟨Z1121,(R Z4960 u114 114),Z1121,Z1121⟩,⟨(R u7 Z1990 7),Z5435,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R Z6562 u28 28) u52 52),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4267 u90 90),Z7501,(R u76 Z586 76)⟩,⟨Z1361,(R Z5088 u84 84),Z1361,Z1361⟩,⟨(R (R Z2264 u12 12) u43 43),Z5587,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3430,Z6799,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3663,(R Z6961 u28 28),(R u65 Z25 65)⟩,⟨(R Z783 u12 12),Z4462,(R Z7815 u52 52),(R Z783 u12 12)⟩,⟨(R u65 Z1692 65),Z5223,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),(R Z5775 u114 114),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z269,Z3839,(R Z7124 u108 108),Z269⟩,⟨Z971,Z4668,Z971,Z971⟩,⟨(R Z1867 u104 104),(R Z5348 u90 90),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u56 Z2832 56),Z6245,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4151 u84 84),(R Z7333 u28 28),(R u1 Z392 1)⟩,⟨(R u95 (R u71 Z1163 71) 95),Z4989,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R u40 Z2041 40),Z5466,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),Z6713,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨Z625,(R Z4295 u90 90),Z7554,Z625⟩,⟨(R u76 Z1439 76),(R (R Z5109 u84 84) u114 114),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2334,Z5615,Z2334,Z2334⟩,⟨Z3472,(R Z6829 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3726,(R (R Z6999 u28 28) u52 52),(R u1 Z41 1)⟩,⟨Z808,(R Z4492 u114 114),Z808,Z808⟩,⟨Z1732,Z5258,Z1732,Z1732⟩,⟨(R Z2638 u52 52),(R Z5855 u114 114),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨Z298,Z3877,Z7196,Z298⟩,⟨Z1049,(R Z4906 u84 84),Z1049,Z1049⟩,⟨Z1908,(R Z5371 u90 90),Z1908,Z1908⟩,⟨(R u57 Z2940 57),Z6370,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z458,(R Z4192 u90 90),(R Z7384 u108 108),Z458⟩,⟨(R u56 Z1200 56),(R Z5030 u114 114),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5497 u114 114),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3333,Z6740,Z3333,Z3333⟩⟩,⟨⟨(R Z673 u30 30),Z4330,(R (R Z7593 u28 28) u108 108),(R Z673 u30 30)⟩,⟨(R Z1498 u125 125),(R Z5133 u84 84),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 Z2393 126),Z5655,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3522,(R Z6865 u108 108),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3759,(R Z7051 u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨Z868,Z4560,Z868,Z868⟩,⟨(R Z1764 u114 114),Z5290,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z6022 u52 52),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z321 71),Z4063,(R Z7234 u108 108),(R u71 Z321 71)⟩,⟨Z1088,(R Z4938 u90 90),Z1088,Z1088⟩,⟨Z1957,(R (R Z5403 u90 90) u114 114),Z1957,Z1957⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6450,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z4235,Z7438,(R (R Z517 u12 12) u43 43)⟩,⟨(R u57 Z1248 57),(R (R Z5067 u84 84) u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2186 u108 108),Z5528,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3382,Z6768,Z3382,Z3382⟩⟩,⟨⟨Z699,Z4363,(R (R Z7650 u28 28) u52 52),Z699⟩,⟨(R u127 (R u95 Z1592 95) 127),(R Z5165 u84 84),(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R u107 Z2438 107),Z5685,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3570,Z6895,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3627,Z6932,(R u1 Z12 1)⟩,⟨(R u71 Z746 71),Z4430,(R Z7748 u28 28),(R u71 Z746 71)⟩,⟨Z1652,(R (R Z5202 u90 90) u114 114),Z1652,Z1652⟩,⟨(R (R Z2506 u104 104) u108 108),(R Z5738 u114 114),(R (R Z2506 u104 104) u108 108),(R (R Z2506 u104 104) u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3809,Z7084,(R u7 (R u1 Z207 1) 7)⟩,⟨Z924,Z4636,Z924,Z924⟩,⟨(R u40 Z1825 40),(R Z5332 u90 90),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R Z2769 u125 125),Z6122,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z342 7),Z4116,Z7309,(R u7 Z342 7)⟩,⟨Z1126,Z4967,Z1126,Z1126⟩,⟨(R u7 Z1996 7),Z5443,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3203 126),(R Z6622 u52 52),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z4275 u90 90),(R Z7512 u28 28),(R (R u76 Z596 76) u108 108)⟩,⟨(R Z1365 u28 28),(R Z5092 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2295,(R Z5592 u114 114),Z2295,Z2295⟩,⟨Z3446,Z6805,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3677,Z6971,(R u65 Z29 65)⟩,⟨Z788,Z4470,(R Z7839 u108 108),Z788⟩,⟨(R u65 Z1700 65),Z5237,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2556 u114 114),Z5818,(R Z2556 u114 114),(R Z2556 u114 114)⟩⟩,⟨⟨Z285,Z3859,Z7146,Z285⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4679 u114 114),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1873,(R Z5355 u90 90),Z1873,Z1873⟩,⟨(R u127 Z2865 127),Z6298,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4163 u84 84),Z7340,(R u65 Z418 65)⟩,⟨(R u71 Z1171 71),(R Z4996 u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u40 Z2052 40),Z5471,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u126 Z3302 126),Z6717,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z635,(R Z4307 u90 90),(R Z7568 u28 28),Z635⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5117 u84 84),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R Z2344 u125 125),Z5628,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3498,(R Z6837 u52 52),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3733,Z7024,(R u1 Z45 1)⟩,⟨(R u1 Z823 1),Z4522,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1739,Z5263,Z1739,Z1739⟩,⟨Z2646,Z5962,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z305 7),(R Z3903 u84 84),Z7207,(R u7 Z305 7)⟩,⟨Z1056,(R Z4910 u84 84),Z1056,Z1056⟩,⟨Z1920,(R Z5377 u90 90),Z1920,Z1920⟩,⟨(R u57 Z2947 57),(R Z6394 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z462 u12 12),Z4207,(R Z7394 u108 108),(R Z462 u12 12)⟩,⟨Z1210,Z5040,Z1210,Z1210⟩,⟨Z2138,Z5511,Z2138,Z2138⟩,⟨Z3351,Z6748,Z3351,Z3351⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4340,Z7606,(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 Z1541 126),(R Z5140 u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2403,Z5659,Z2403,Z2403⟩,⟨Z3530,Z6873,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3775,Z7056,(R u71 (R u65 Z125 65) 71)⟩,⟨Z877,(R Z4567 u114 114),Z877,Z877⟩,⟨Z1788,Z5296,Z1788,Z1788⟩,⟨Z2732,Z6033,Z2732,Z2732⟩⟩,⟨⟨(R u71 Z326 71),Z4068,Z7242,(R u71 Z326 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4942 u90 90),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1969,(R Z5410 u90 90),Z1969,Z1969⟩,⟨(R u57 Z3020 57),(R Z6494 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R Z4254 u90 90),Z7468,(R u107 (R u76 Z523 76) 107)⟩,⟨(R u121 Z1276 121),(R (R Z5073 u84 84) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2228 107),Z5543,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3388,(R Z6775 u108 108),Z3388,Z3388⟩⟩,⟨⟨Z703,Z4382,(R Z7674 u108 108),Z703⟩,⟨(R u127 (R u95 Z1598 95) 127),(R Z5170 u84 84),(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨(R u127 Z2443 127),Z5691,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3579,Z6900,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3641,Z6939,(R u1 Z16 1)⟩,⟨Z758,Z4442,(R (R Z7757 u28 28) u52 52),Z758⟩,⟨(R u1 Z1666 1),Z5209,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2515 57),Z5761,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3826,(R Z7103 u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨Z940,(R Z4651 u114 114),Z940,Z940⟩,⟨Z1833,(R Z5338 u90 90),Z1833,Z1833⟩,⟨(R u126 Z2807 126),(R Z6162 u52 52),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4130 u84 84),Z7320,(R u71 Z362 71)⟩,⟨(R u7 Z1132 7),(R Z4973 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2021 71),(R Z5448 u114 114),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3207 126),Z6650,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z602,(R Z4284 u90 90),(R Z7518 u108 108),Z602⟩,⟨(R u95 Z1372 95),(R Z5097 u84 84),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5600,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3454,Z6811,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3692,Z6981,(R u65 Z33 65)⟩,⟨(R u76 Z797 76),Z4483,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1706,Z5245,Z1706,Z1706⟩,⟨(R (R Z2586 u52 52) u54 54),(R Z5826 u114 114),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩⟩,⟨⟨Z290,Z3863,(R Z7169 u108 108),Z290⟩,⟨Z1025,Z4695,Z1025,Z1025⟩,⟨Z1888,(R Z5359 u90 90),Z1888,Z1888⟩,⟨(R Z2874 u120 120),Z6322,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4171 u84 84),(R Z7349 u108 108),(R u65 Z427 65)⟩,⟨Z1182,Z5005,Z1182,Z1182⟩,⟨(R u57 Z2100 57),Z5484,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3318,Z6725,Z3318,Z3318⟩⟩,⟨⟨Z649,Z4318,Z7581,Z649⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z5122 u84 84),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u126 Z2377 126),Z5634,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3505,(R (R Z6844 u28 28) u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3739,Z7037,(R u65 Z65 65)⟩,⟨(R u65 Z847 65),(R Z4532 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1751,(R Z5271 u114 114),Z1751,Z1751⟩,⟨Z2658,Z5978,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z312 7),(R Z4051 u84 84),(R Z7217 u28 28),(R u7 Z312 7)⟩,⟨Z1070,(R (R Z4915 u84 84) u114 114),Z1070,Z1070⟩,⟨Z1924,(R (R Z5391 u90 90) u114 114),Z1924,Z1924⟩,⟨(R u121 Z2953 121),(R Z6409 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z479 76),Z4215,Z7405,(R u76 Z479 76)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5057 u84 84) u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2157 u46 46),Z5516,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3357,Z6757,Z3357,Z3357⟩⟩,⟨⟨Z683,(R Z4346 u114 114),(R Z7619 u108 108),Z683⟩,⟨(R u95 Z1580 95),(R Z5144 u84 84),(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z5666 u114 114),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3545,Z6886,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3782,Z7061,(R Z162 u12 12)⟩,⟨Z881,Z4575,Z881,Z881⟩,⟨Z1794,(R Z5315 u90 90),Z1794,Z1794⟩,⟨(R (R Z2743 u54 54) u61 61),Z6046,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z330 71),Z4083,(R Z7251 u28 28),(R u71 Z330 71)⟩,⟨Z1105,(R Z4947 u90 90),Z1105,Z1105⟩,⟨(R Z1974 u104 104),Z5421,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6518 u108 108),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4259 u90 90),Z7478,(R u76 Z573 76)⟩,⟨(R Z1282 u90 90),(R (R Z5077 u84 84) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),Z5559,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨Z3415,Z6782,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z710 7),Z4392,(R Z7690 u28 28),(R u7 Z710 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R Z5176 u84 84),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u40 Z2459 40),Z5698,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3594,Z6906,Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3615,Z6920,(R u1 Z4 1)⟩,⟨(R Z728 u31 31),Z4408,(R Z7714 u108 108),(R Z728 u31 31)⟩,⟨(R u95 Z1638 95),(R Z5193 u90 90),(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨Z2484,Z5712,Z2484,Z2484⟩⟩,⟨⟨(R u76 Z182 76),Z3789,Z7069,(R u76 Z182 76)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z4584,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u107 Z1808 107),(R (R Z5321 u90 90) u114 114),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2755,(R Z6062 u28 28),Z2755,Z2755⟩⟩,⟨⟨(R u7 Z335 7),Z4095,Z7295,(R u7 Z335 7)⟩,⟨Z1115,Z4956,Z1115,Z1115⟩,⟨(R u40 (R u7 Z1984 7) 40),Z5431,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R (R Z3118 u108 108) u123 123),(R Z6545 u28 28),(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4264 u90 90),Z7495,(R u76 Z580 76)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5083 u84 84) u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2254,Z5570,Z2254,Z2254⟩,⟨Z3425,Z6794,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3649,Z6953,(R u65 Z21 65)⟩,⟨(R Z779 u12 12),Z4451,(R Z7801 u52 52),(R Z779 u12 12)⟩,⟨(R u1 Z1678 1),(R Z5216 u114 114),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z2524 57),Z5769,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z266,Z3833,Z7120,Z266⟩,⟨(R Z967 u84 84),Z4660,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1860,(R Z5345 u90 90),Z1860,Z1860⟩,⟨(R u56 Z2828 56),(R Z6226 u52 52),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4148 u84 84),(R Z7328 u108 108),(R Z386 u104 104)⟩,⟨(R u7 Z1148 7),Z4984,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u40 Z2035 40),Z5460,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u127 (R u95 Z3246 95) 127),(R Z6698 u108 108),(R u127 (R u95 Z3246 95) 127),(R u127 (R u95 Z3246 95) 127)⟩⟩,⟨⟨Z620,(R (R Z4291 u90 90) u114 114),(R (R Z7529 u28 28) u52 52),Z620⟩,⟨(R Z1391 u123 123),(R Z5105 u84 84),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2325,Z5610,Z2325,Z2325⟩,⟨Z3469,(R Z6819 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3713,(R Z6993 u28 28),(R u1 Z38 1)⟩,⟨(R u76 Z802 76),(R Z4489 u114 114),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1724,(R Z5252 u114 114),Z1724,Z1724⟩,⟨(R Z2634 u52 52),(R Z5839 u114 114),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z295,Z3874,Z7182,Z295⟩,⟨Z1044,Z4716,Z1044,Z1044⟩,⟨Z1900,(R (R Z5367 u90 90) u114 114),Z1900,Z1900⟩,⟨(R u57 Z2936 57),Z6350,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z446,(R Z4184 u84 84),(R Z7375 u52 52),Z446⟩,⟨Z1193,(R Z5015 u114 114),Z1193,Z1193⟩,⟨(R u121 Z2119 121),Z5492,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3325,Z6733,Z3325,Z3325⟩⟩,⟨⟨Z654,Z4326,(R Z7589 u28 28),Z654⟩,⟨(R u95 Z1485 95),(R Z5130 u84 84),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u126 Z2388 126),Z5645,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3517,(R Z6859 u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3754,Z7045,(R u65 Z70 65)⟩,⟨(R u65 Z856 65),Z4548,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1761 u114 114),(R Z5286 u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2700,Z6002,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z318 71),(R Z4059 u90 90),Z7227,(R u71 Z318 71)⟩,⟨Z1077,(R Z4931 u114 114),Z1077,Z1077⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5398 u90 90),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2965,Z6426,Z2965,Z2965⟩⟩,⟨⟨Z505,Z4228,(R Z7419 u108 108),Z505⟩,⟨(R u57 Z1242 57),(R Z5063 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2180,Z5525,Z2180,Z2180⟩,⟨Z3376,Z6765,Z3376,Z3376⟩⟩,⟨⟨Z692,Z4355,Z7637,Z692⟩,⟨(R u127 (R u95 Z1588 95) 127),(R Z5152 u84 84),(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨(R u107 Z2434 107),(R Z5681 u114 114),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3566,(R Z6891 u28 28),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3619,Z6926,(R u1 Z9 1)⟩,⟨(R u71 Z740 71),Z4422,(R Z7729 u108 108),(R u71 Z740 71)⟩,⟨Z1646,(R Z5198 u90 90),Z1646,Z1646⟩,⟨(R Z2503 u108 108),Z5730,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3805,Z7075,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z4628 u114 114),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1820,(R Z5327 u90 90),Z1820,Z1820⟩,⟨Z2764,Z6101,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z339 7),Z4108,(R Z7303 u108 108),(R u7 Z339 7)⟩,⟨Z1123,Z4962,Z1123,Z1123⟩,⟨(R u7 Z1992 7),(R Z5437 u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3200 126),Z6602,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4271 u90 90),(R Z7502 u28 28),(R u76 Z589 76)⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z5089 u84 84),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R (R Z2266 u12 12) u43 43),Z5588,(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨Z3441,Z6800,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3671,Z6965,(R u65 Z26 65)⟩,⟨(R Z784 u12 12),Z4463,(R Z7817 u52 52),(R Z784 u12 12)⟩,⟨(R u65 Z1694 65),Z5233,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),(R Z5777 u114 114),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z270,Z3841,Z7127,Z270⟩,⟨Z973,(R Z4674 u114 114),Z973,Z973⟩,⟨(R Z1868 u108 108),(R Z5350 u90 90),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2838,Z6269,Z2838,Z2838⟩⟩,⟨⟨(R u1 Z398 1),(R Z4159 u84 84),Z7335,(R u1 Z398 1)⟩,⟨(R u71 Z1165 71),Z4991,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u56 (R u40 Z2042 40) 56),(R Z5467 u114 114),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z6714,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z628,(R Z4299 u90 90),(R Z7555 u52 52),Z628⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5113 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2336,Z5625,Z2336,Z2336⟩,⟨Z3475,Z6832,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3727,Z7010,(R u1 Z42 1)⟩,⟨Z811,Z4495,Z811,Z811⟩,⟨Z1734,Z5260,Z1734,Z1734⟩,⟨Z2640,(R Z5858 u114 114),Z2640,Z2640⟩⟩,⟨⟨(R u7 Z302 7),Z3878,Z7202,(R u7 Z302 7)⟩,⟨Z1051,(R Z4907 u84 84),Z1051,Z1051⟩,⟨Z1909,(R Z5374 u90 90),Z1909,Z1909⟩,⟨(R u57 Z2941 57),Z6374,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z459,Z4196,Z7385,Z459⟩,⟨(R u56 Z1201 56),Z5031,(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u121 Z2126 121),Z5501,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3335,Z6741,Z3335,Z3335⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4331,(R Z7594 u28 28),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1530 126),(R Z5134 u84 84),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2394 126),Z5656,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3524,(R Z6867 u52 52),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3760,Z7052,(R u7 (R u1 Z100 1) 7)⟩,⟨Z873,Z4562,Z873,Z873⟩,⟨Z1765,(R Z5292 u114 114),Z1765,Z1765⟩,⟨(R (R Z2716 u84 84) u114 114),Z6026,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨(R u71 Z322 71),Z4064,Z7237,(R u71 Z322 71)⟩,⟨(R Z1097 u30 30),(R Z4939 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1959,(R (R Z5404 u90 90) u114 114),Z1959,Z1959⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6462,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z4239,(R Z7447 u28 28),(R (R Z518 u12 12) u43 43)⟩,⟨(R u57 Z1253 57),(R Z5068 u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2187,Z5530,Z2187,Z2187⟩,⟨Z3384,Z6771,Z3384,Z3384⟩⟩,⟨⟨Z700,Z4364,Z7661,Z700⟩,⟨(R u127 (R u95 Z1594 95) 127),(R (R Z5166 u84 84) u114 114),(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R u127 (R u107 Z2439 107) 127),(R Z5687 u114 114),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3572,(R Z6897 u108 108),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3632,Z6933,(R u1 Z13 1)⟩,⟨(R u95 (R u71 Z748 71) 95),Z4431,(R (R Z7750 u28 28) u108 108),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1658,(R Z5203 u90 90),Z1658,Z1658⟩,⟨Z2507,(R Z5739 u114 114),Z2507,Z2507⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3818,Z7089,(R u71 (R u65 Z221 65) 71)⟩,⟨Z926,Z4643,Z926,Z926⟩,⟨Z1827,(R Z5333 u90 90),Z1827,Z1827⟩,⟨(R Z2770 u125 125),Z6126,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4123 u84 84),(R Z7310 u28 28),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1127,Z4969,Z1127,Z1127⟩,⟨(R u71 Z2016 71),Z5444,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3204 126),Z6626,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R Z4276 u90 90),Z7514,(R (R u76 Z597 76) u108 108)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5094 u84 84),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2310,Z5593,Z2310,Z2310⟩,⟨Z3449,Z6806,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3689,(R Z6972 u28 28),(R u65 Z30 65)⟩,⟨Z794,Z4471,Z794,Z794⟩,⟨(R u65 Z1701 65),Z5239,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2581 u52 52) u54 54),Z5821,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩⟩,⟨⟨Z287,Z3860,(R Z7159 u108 108),Z287⟩,⟨(R (R Z995 u28 28) u52 52),(R Z4680 u114 114),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1876,(R Z5356 u90 90),Z1876,Z1876⟩,⟨(R u127 Z2866 127),Z6306,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4166 u84 84) u114 114),Z7342,(R u65 Z421 65)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z4997,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2083,Z5481,Z2083,Z2083⟩,⟨(R u126 Z3303 126),Z6719,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z644,(R Z4308 u90 90),Z7572,Z644⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5119 u84 84),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R Z2345 u125 125),Z5630,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3500,Z6838,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,(R Z7025 u52 52),(R u65 Z62 65)⟩,⟨(R u65 Z840 65),Z4523,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1740,Z5264,Z1740,Z1740⟩,⟨Z2649,Z5966,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z306 7),Z3914,Z7209,(R u7 Z306 7)⟩,⟨Z1058,(R Z4911 u84 84),Z1058,Z1058⟩,⟨Z1921,(R Z5378 u90 90),Z1921,Z1921⟩,⟨(R (R u57 Z2948 57) u61 61),Z6398,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R Z464 u12 12),Z4211,Z7398,(R Z464 u12 12)⟩,⟨Z1222,(R Z5042 u114 114),Z1222,Z1222⟩,⟨Z2140,Z5513,Z2140,Z2140⟩,⟨Z3352,Z6750,Z3352,Z3352⟩⟩,⟨⟨Z679,Z4342,(R Z7608 u108 108),Z679⟩,⟨(R u126 Z1542 126),(R Z5141 u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2422 u43 43) u63 63),Z5661,(R (R Z2422 u43 43) u63 63),(R (R Z2422 u43 43) u63 63)⟩,⟨Z3531,(R (R Z6879 u52 52) u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3776,Z7057,(R u71 (R u65 Z126 65) 71)⟩,⟨Z878,(R Z4568 u114 114),Z878,Z878⟩,⟨(R Z1789 u43 43),(R Z5301 u114 114),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2735,Z6037,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z327 71),Z4071,(R Z7244 u108 108),(R u71 Z327 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4944 u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1971 u104 104),(R Z5413 u90 90),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z3022 57),Z6502,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R Z4255 u90 90),(R Z7475 u108 108),(R u107 (R u76 Z526 76) 107)⟩,⟨(R u121 Z1277 121),(R (R Z5074 u84 84) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2230 107),Z5544,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3390,Z6778,Z3390,Z3390⟩⟩,⟨⟨Z704,Z4383,Z7675,Z704⟩,⟨(R u95 Z1600 95),(R (R Z5172 u84 84) u114 114),(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R u127 (R u107 Z2444 107) 127),(R Z5693 u114 114),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,⟨Z3589,Z6901,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3642,Z6940,(R u1 Z17 1)⟩,⟨Z761,Z4443,(R Z7758 u28 28),Z761⟩,⟨(R u1 Z1668 1),Z5210,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2516 57),(R Z5762 u114 114),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z247,Z3827,Z7107,Z247⟩,⟨Z941,Z4654,Z941,Z941⟩,⟨(R u40 Z1836 40),(R Z5340 u90 90),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u126 Z2818 126),Z6178,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4136 u84 84),Z7321,(R u71 Z363 71)⟩,⟨(R u7 Z1135 7),Z4977,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2022 71),Z5450,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3208 126),(R Z6666 u52 52),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z603,(R Z4286 u90 90),(R Z7520 u52 52),Z603⟩,⟨(R u95 Z1373 95),(R Z5100 u84 84),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5601,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3455,Z6812,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3696,(R Z6982 u28 28),(R u65 Z34 65)⟩,⟨Z798,Z4484,Z798,Z798⟩,⟨Z1712,Z5247,Z1712,Z1712⟩,⟨Z2613,Z5828,Z2613,Z2613⟩⟩,⟨⟨Z291,Z3864,Z7175,Z291⟩,⟨Z1028,Z4696,Z1028,Z1028⟩,⟨Z1893,(R Z5361 u90 90),Z1893,Z1893⟩,⟨(R u56 (R u40 Z2888 40) 56),Z6325,(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4172 u84 84),Z7352,(R u65 Z430 65)⟩,⟨Z1183,(R Z5006 u114 114),Z1183,Z1183⟩,⟨(R u57 Z2102 57),Z5486,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3319,(R Z6729 u52 52),Z3319,Z3319⟩⟩,⟨⟨Z650,Z4319,Z7582,Z650⟩,⟨(R u95 Z1474 95),(R Z5123 u84 84),(R u95 Z1474 95),(R u95 Z1474 95)⟩,⟨(R u126 Z2380 126),Z5636,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3506,(R (R Z6846 u28 28) u52 52),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3741,Z7039,(R u65 Z66 65)⟩,⟨(R u65 Z849 65),Z4535,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1753,Z5272,Z1753,Z1753⟩,⟨(R Z2660 u123 123),Z5985,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4052 u84 84),Z7219,(R u7 Z314 7)⟩,⟨Z1072,(R Z4916 u84 84),Z1072,Z1072⟩,⟨(R u40 Z1925 40),(R Z5392 u90 90),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u121 Z2961 121),(R Z6410 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z481 76),Z4216,(R Z7409 u52 52),(R u76 Z481 76)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5058 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2159 u46 46),Z5519,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3359,Z6758,Z3359,Z3359⟩⟩,⟨⟨Z685,(R Z4347 u114 114),Z7620,Z685⟩,⟨(R u95 Z1581 95),(R Z5146 u84 84),(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R u107 Z2428 107),Z5667,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3546,Z6887,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3783,Z7062,(R Z163 u12 12)⟩,⟨Z882,Z4576,Z882,Z882⟩,⟨(R u107 Z1796 107),(R Z5316 u90 90),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6050,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z331 71),Z4084,(R Z7254 u28 28),(R u71 Z331 71)⟩,⟨Z1108,(R Z4948 u90 90),Z1108,Z1108⟩,⟨Z1975,Z5423,Z1975,Z1975⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6526 u52 52),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4260 u90 90),Z7489,(R u76 Z574 76)⟩,⟨Z1296,(R (R Z5078 u84 84) u90 90),Z1296,Z1296⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),(R Z5560 u114 114),(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,⟨Z3417,Z6786,Z3417,Z3417⟩⟩,⟨⟨(R u7 Z714 7),Z4394,(R Z7691 u28 28),(R u7 Z714 7)⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R Z5178 u84 84) u114 114),(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨Z2461,Z5700,Z2461,Z2461⟩,⟨Z3595,Z6911,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3616,Z6921,(R u1 Z5 1)⟩,⟨(R u71 Z733 71),Z4414,(R Z7719 u108 108),(R u71 Z733 71)⟩,⟨(R u95 Z1639 95),(R Z5195 u90 90),(R u95 Z1639 95),(R u95 Z1639 95)⟩,⟨Z2490,Z5715,Z2490,Z2490⟩⟩,⟨⟨(R u76 Z185 76),Z3792,Z7070,(R u76 Z185 76)⟩,⟨(R (R Z913 u84 84) u114 114),Z4623,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1814,(R Z5322 u90 90),Z1814,Z1814⟩,⟨Z2757,Z6074,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z336 7),(R Z4099 u114 114),Z7296,(R u7 Z336 7)⟩,⟨Z1118,Z4958,Z1118,Z1118⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5432,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R (R Z3120 u108 108) u123 123),(R (R Z6554 u28 28) u108 108),(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4265 u90 90),(R Z7497 u108 108),(R u76 Z583 76)⟩,⟨Z1341,(R (R Z5084 u84 84) u90 90),Z1341,Z1341⟩,⟨Z2256,(R Z5575 u114 114),Z2256,Z2256⟩,⟨Z3427,Z6795,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3651,(R Z6955 u108 108),(R u65 Z22 65)⟩,⟨(R Z780 u12 12),Z4455,(R Z7806 u52 52),(R Z780 u12 12)⟩,⟨Z1680,Z5217,Z1680,Z1680⟩,⟨(R u57 Z2525 57),Z5772,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨Z267,Z3835,Z7121,Z267⟩,⟨(R Z968 u84 84),Z4666,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z5346 u90 90) u114 114),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u56 Z2829 56),Z6229,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨Z387,(R Z4149 u84 84),Z7331,Z387⟩,⟨(R u71 Z1158 71),(R Z4985 u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u56 (R u40 Z2036 40) 56),Z5462,(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨(R u127 (R u95 Z3247 95) 127),(R Z6702 u52 52),(R u127 (R u95 Z3247 95) 127),(R u127 (R u95 Z3247 95) 127)⟩⟩,⟨⟨Z621,(R (R Z4292 u90 90) u114 114),(R Z7548 u108 108),Z621⟩,⟨(R u76 Z1426 76),(R Z5107 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2330,(R Z5611 u114 114),Z2330,Z2330⟩,⟨Z3470,Z6822,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3715,(R Z6995 u28 28),(R u1 Z39 1)⟩,⟨(R u76 Z803 76),(R Z4490 u114 114),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1726,Z5254,Z1726,Z1726⟩,⟨(R Z2635 u52 52),(R Z5841 u114 114),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z296,Z3875,Z7187,Z296⟩,⟨Z1046,(R Z4904 u84 84),Z1046,Z1046⟩,⟨Z1903,(R Z5368 u90 90),Z1903,Z1903⟩,⟨(R u57 Z2937 57),Z6358,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z447,(R Z4190 u90 90),Z7376,Z447⟩,⟨(R u56 Z1195 56),Z5019,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5494 u114 114),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3326,Z6736,Z3326,Z3326⟩⟩,⟨⟨Z657,Z4327,(R Z7590 u28 28),Z657⟩,⟨(R u95 Z1487 95),(R Z5131 u84 84),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u126 Z2390 126),Z5648,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3519,(R Z6861 u52 52),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,Z7047,(R u65 Z71 65)⟩,⟨Z859,Z4558,Z859,Z859⟩,⟨(R Z1762 u114 114),Z5287,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R (R Z2713 u114 114) u120 120),Z6006,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4060 u90 90),Z7230,(R u71 Z319 71)⟩,⟨Z1079,Z4935,Z1079,Z1079⟩,⟨Z1955,(R Z5399 u90 90),Z1955,Z1955⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6442 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4230 u114 114),(R Z7421 u52 52),(R Z514 u12 12)⟩,⟨(R u57 Z1244 57),(R Z5065 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2183 u108 108),(R Z5526 u114 114),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3378,Z6766,Z3378,Z3378⟩⟩,⟨⟨Z693,Z4356,(R Z7639 u108 108),Z693⟩,⟨(R u127 (R u95 Z1589 95) 127),(R Z5153 u84 84),(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨(R u127 Z2435 127),Z5682,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3568,Z6893,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3620,(R Z6928 u108 108),(R u1 Z10 1)⟩,⟨(R u71 Z742 71),Z4424,(R Z7742 u28 28),(R u71 Z742 71)⟩,⟨Z1649,(R Z5200 u90 90),Z1649,Z1649⟩,⟨(R Z2504 u104 104),(R Z5732 u114 114),(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3806,Z7076,(R u7 (R u1 Z205 1) 7)⟩,⟨Z917,Z4631,Z917,Z917⟩,⟨Z1822,(R Z5328 u90 90),Z1822,Z1822⟩,⟨(R Z2766 u125 125),Z6114,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z340 7),Z4114,Z7307,(R u7 Z340 7)⟩,⟨Z1124,Z4964,Z1124,Z1124⟩,⟨(R u7 Z1993 7),Z5439,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3201 126),(R Z6614 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R Z4272 u90 90),Z7506,(R (R u76 Z594 76) u108 108)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5090 u84 84),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R (R Z2267 u12 12) u43 43),Z5590,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3443,(R Z6802 u108 108),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3672,(R Z6967 u108 108),(R u65 Z27 65)⟩,⟨(R u76 Z785 76),Z4464,(R (R Z7828 u52 52) u108 108),(R u76 Z785 76)⟩,⟨(R u65 Z1695 65),Z5235,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2550 121),Z5784,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z271,Z3854,(R Z7131 u28 28),Z271⟩,⟨Z976,(R Z4675 u114 114),Z976,Z976⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5352 u90 90),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R Z2851 u63 63),(R Z6286 u52 52),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4160 u84 84),Z7337,(R u1 Z405 1)⟩,⟨(R u71 Z1167 71),Z4994,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u56 (R u40 Z2044 40) 56),Z5468,(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z6715,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z629,(R Z4300 u90 90),Z7556,Z629⟩,⟨Z1447,(R Z5115 u84 84),Z1447,Z1447⟩,⟨Z2339,(R Z5626 u114 114),Z2339,Z2339⟩,⟨Z3491,Z6833,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3729,Z7016,(R u1 Z43 1)⟩,⟨(R u1 Z814 1),Z4506,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1735,Z5261,Z1735,Z1735⟩,⟨Z2642,Z5954,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z303 7),Z3879,Z7203,(R u7 Z303 7)⟩,⟨Z1053,(R Z4908 u84 84),Z1053,Z1053⟩,⟨Z1911,(R Z5375 u90 90),Z1911,Z1911⟩,⟨(R u57 Z2945 57),Z6377,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z460,Z4199,(R Z7386 u52 52),Z460⟩,⟨(R u56 Z1202 56),(R Z5036 u114 114),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u121 Z2128 121),Z5504,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3339,Z6742,Z3339,Z3339⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4332,(R (R Z7595 u28 28) u52 52),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 Z1535 126),(R Z5136 u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2396,(R Z5657 u114 114),Z2396,Z2396⟩,⟨Z3527,(R Z6870 u108 108),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3762,Z7054,(R u7 (R u1 Z101 1) 7)⟩,⟨Z875,Z4563,Z875,Z875⟩,⟨Z1771,Z5293,Z1771,Z1771⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6029,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z324 71),Z4066,Z7240,(R u71 Z324 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4940 u90 90),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1960,(R (R Z5406 u90 90) u114 114),Z1960,Z1960⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6469,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z519 u43 43),Z4247,(R (R Z7451 u28 28) u52 52),(R Z519 u43 43)⟩,⟨(R u57 Z1254 57),(R Z5069 u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2188 u108 108),(R Z5536 u114 114),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3385,Z6772,Z3385,Z3385⟩⟩,⟨⟨Z701,Z4371,(R Z7665 u52 52),Z701⟩,⟨(R u127 (R u95 Z1595 95) 127),(R Z5167 u84 84),(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨(R u107 Z2440 107),Z5688,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3574,Z6898,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3633,Z6934,(R u1 Z14 1)⟩,⟨(R u71 Z749 71),Z4438,(R (R Z7755 u28 28) u108 108),(R u71 Z749 71)⟩,⟨Z1659,(R Z5204 u90 90),Z1659,Z1659⟩,⟨(R u57 Z2509 57),(R Z5741 u114 114),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3823,(R Z7097 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z935,Z4644,Z935,Z935⟩,⟨(R u40 Z1829 40),(R (R Z5334 u90 90) u114 114),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R Z2771 u125 125),(R Z6130 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R Z4126 u84 84) u90 90),Z7314,(R u40 (R u7 Z344 7) 40)⟩,⟨Z1128,Z4971,Z1128,Z1128⟩,⟨(R u71 Z2018 71),Z5446,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3205 126),(R Z6638 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R Z4282 u90 90),Z7515,(R (R u76 Z598 76) u108 108)⟩,⟨(R Z1367 u31 31),(R Z5095 u84 84),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2313,Z5594,Z2313,Z2313⟩,⟨Z3451,Z6807,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3690,Z6976,(R u65 Z31 65)⟩,⟨(R u76 Z795 76),Z4474,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u65 Z1703 65),(R Z5241 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z5823 u114 114),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩⟩,⟨⟨Z288,Z3861,Z7160,Z288⟩,⟨(R (R Z996 u28 28) u52 52),(R Z4687 u114 114),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1879,(R (R Z5357 u90 90) u114 114),Z1879,Z1879⟩,⟨(R u127 Z2868 127),(R Z6310 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4168 u84 84) u114 114),Z7345,(R u65 Z422 65)⟩,⟨(R u71 Z1174 71),Z5000,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2089 57),(R Z5482 u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3306 126),Z6720,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z646,Z4315,(R Z7574 u108 108),Z646⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z5120 u84 84),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R Z2346 u125 125),(R Z5632 u114 114),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3501,(R Z6841 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3737,Z7026,(R u65 Z63 65)⟩,⟨(R u65 Z843 65),Z4524,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1743,Z5266,Z1743,Z1743⟩,⟨Z2651,Z5970,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z308 7),Z3966,(R Z7213 u52 52),(R u7 Z308 7)⟩,⟨Z1064,(R Z4913 u84 84),Z1064,Z1064⟩,⟨Z1922,(R Z5380 u90 90),Z1922,Z1922⟩,⟨(R u121 Z2951 121),Z6405,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z467 76),Z4212,Z7399,(R u76 Z467 76)⟩,⟨(R Z1229 u84 84),(R Z5043 u114 114),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2145,Z5514,Z2145,Z2145⟩,⟨Z3353,Z6752,Z3353,Z3353⟩⟩,⟨⟨Z680,Z4343,Z7612,Z680⟩,⟨(R u126 Z1546 126),(R (R Z5142 u84 84) u114 114),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2423 u43 43),Z5664,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3533,Z6884,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3778,(R Z7058 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z879,Z4570,Z879,Z879⟩,⟨(R Z1790 u43 43),(R Z5313 u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6038,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z328 71),Z4074,(R Z7246 u52 52),(R u71 Z328 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4945 u90 90),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1972 u104 104),Z5418,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z3033 57),Z6506,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R Z4256 u90 90),Z7476,(R u107 (R u76 Z529 76) 107)⟩,⟨(R u121 Z1279 121),(R (R Z5075 u84 84) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2233 107),Z5546,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3412,Z6779,Z3412,Z3412⟩⟩,⟨⟨Z705,Z4384,Z7677,Z705⟩,⟨Z1606,(R Z5173 u84 84),Z1606,Z1606⟩,⟨(R u127 (R u107 Z2446 107) 127),(R Z5694 u114 114),(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,⟨Z3591,Z6904,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3644,(R Z6942 u108 108),(R u1 Z18 1)⟩,⟨Z762,(R Z4446 u114 114),(R (R Z7766 u28 28) u52 52),Z762⟩,⟨(R u1 Z1672 1),Z5211,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2518 57),Z5763,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z261,Z3828,Z7112,Z261⟩,⟨Z943,Z4655,Z943,Z943⟩,⟨Z1847,(R Z5341 u90 90),Z1847,Z1847⟩,⟨(R (R Z2821 u114 114) u120 120),Z6189,(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4139 u84 84),(R Z7322 u28 28),(R u71 Z365 71)⟩,⟨(R u7 Z1139 7),Z4979,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2023 71),Z5452,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3209 126),Z6670,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z609,(R Z4287 u90 90),Z7521,Z609⟩,⟨(R u95 Z1378 95),(R Z5102 u84 84),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5602 u114 114),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3456,(R Z6814 u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z35,Z3707,Z6986,Z35⟩,⟨Z799,Z4485,Z799,Z799⟩,⟨Z1718,Z5248,Z1718,Z1718⟩,⟨Z2626,Z5830,Z2626,Z2626⟩⟩,⟨⟨Z292,Z3866,Z7176,Z292⟩,⟨Z1032,Z4703,Z1032,Z1032⟩,⟨Z1894,(R Z5363 u90 90),Z1894,Z1894⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z6334 u108 108),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4176 u84 84),(R Z7356 u28 28),(R u65 Z431 65)⟩,⟨Z1187,Z5008,Z1187,Z1187⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5488 u114 114),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3321,Z6730,Z3321,Z3321⟩⟩,⟨⟨Z651,Z4321,(R Z7584 u108 108),Z651⟩,⟨(R u95 Z1475 95),(R Z5125 u84 84),(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨(R u126 Z2382 126),(R Z5638 u114 114),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3509,(R Z6847 u28 28),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3750,Z7040,(R u65 Z67 65)⟩,⟨(R u65 Z851 65),Z4539,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1756,Z5273,Z1756,Z1756⟩,⟨(R Z2661 u123 123),Z5986,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u7 Z315 7),Z4055,Z7221,(R u7 Z315 7)⟩,⟨Z1073,(R Z4917 u84 84),Z1073,Z1073⟩,⟨(R u40 Z1928 40),(R Z5393 u90 90),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u121 Z2962 121),Z6418,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z484,Z4223,Z7412,Z484⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5060 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2161 u46 46),Z5521,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3372,(R Z6762 u52 52),Z3372,Z3372⟩⟩,⟨⟨Z686,(R Z4348 u114 114),(R Z7621 u52 52),Z686⟩,⟨(R u95 Z1582 95),(R Z5149 u84 84),(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨Z2429,Z5668,Z2429,Z2429⟩,⟨Z3550,Z6888,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z164,Z3784,(R Z7064 u108 108),Z164⟩,⟨Z884,Z4581,Z884,Z884⟩,⟨Z1797,(R Z5317 u90 90),Z1797,Z1797⟩,⟨(R Z2745 u61 61),Z6053,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z332 71),Z4090,(R Z7279 u108 108),(R u71 Z332 71)⟩,⟨Z1112,(R Z4950 u90 90),Z1112,Z1112⟩,⟨(R Z1976 u104 104),Z5424,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6530,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4261 u90 90),Z7490,(R u76 Z575 76)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5080 u84 84) u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),Z5564,(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,⟨Z3420,Z6787,Z3420,Z3420⟩⟩,⟨⟨(R u7 Z716 7),Z4396,(R (R Z7695 u28 28) u52 52),(R u7 Z716 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5181 u84 84) u114 114),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u40 Z2463 40),Z5703,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3596,Z6916,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3617,(R Z6922 u28 28),(R u1 Z6 1)⟩,⟨(R u71 Z736 71),Z4415,Z7720,(R u71 Z736 71)⟩,⟨(R u95 Z1640 95),(R Z5196 u90 90),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z5726 u114 114),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩⟩,⟨⟨(R Z190 u84 84),Z3801,Z7071,(R Z190 u84 84)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z4624,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1818,(R Z5323 u90 90),Z1818,Z1818⟩,⟨Z2758,(R Z6094 u52 52),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z337 7),Z4103,Z7300,(R u7 Z337 7)⟩,⟨Z1119,Z4959,Z1119,Z1119⟩,⟨(R u40 (R u7 Z1987 7) 40),Z5433,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R (R Z3121 u108 108) u123 123),(R Z6558 u28 28),(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4266 u90 90),(R Z7499 u52 52),(R u76 Z584 76)⟩,⟨Z1355,(R (R Z5086 u84 84) u90 90),Z1355,Z1355⟩,⟨Z2259,Z5582,Z2259,Z2259⟩,⟨Z3428,(R Z6796 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3661,(R Z6957 u52 52),(R u65 Z23 65)⟩,⟨Z782,Z4456,(R (R Z7813 u52 52) u108 108),Z782⟩,⟨(R u65 Z1689 65),Z5220,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2544 121),(R Z5774 u114 114),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z268,Z3837,Z7122,Z268⟩,⟨Z969,Z4667,Z969,Z969⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5347 u90 90),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u56 Z2831 56),Z6234,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4150 u84 84),Z7332,(R u1 Z389 1)⟩,⟨(R u71 Z1161 71),Z4986,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u56 (R u40 Z2038 40) 56),Z5465,(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,⟨(R u127 (R u95 Z3257 95) 127),(R Z6710 u52 52),(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩⟩,⟨⟨Z623,(R Z4294 u90 90),(R Z7553 u108 108),Z623⟩,⟨(R u76 Z1430 76),(R Z5108 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2332,Z5612,Z2332,Z2332⟩,⟨Z3471,Z6823,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3725,(R (R Z6997 u28 28) u108 108),(R u1 Z40 1)⟩,⟨Z804,(R Z4491 u114 114),Z804,Z804⟩,⟨Z1729,Z5256,Z1729,Z1729⟩,⟨(R Z2637 u52 52),Z5845,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z297,Z3876,Z7191,Z297⟩,⟨Z1047,(R (R Z4905 u84 84) u90 90),Z1047,Z1047⟩,⟨Z1905,(R Z5369 u90 90),Z1905,Z1905⟩,⟨(R u57 Z2939 57),(R Z6362 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z450,(R Z4191 u90 90),Z7377,Z450⟩,⟨(R u56 Z1197 56),Z5029,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5495 u114 114),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3331,Z6737,Z3331,Z3331⟩⟩,⟨⟨Z663,Z4328,(R Z7591 u28 28),Z663⟩,⟨Z1490,(R (R Z5132 u84 84) u114 114),Z1490,Z1490⟩,⟨(R u126 Z2391 126),Z5653,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3521,Z6863,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3757,(R Z7049 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨Z864,Z4559,Z864,Z864⟩,⟨(R Z1763 u114 114),Z5288,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z6014 u108 108),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z320 71),Z4062,Z7232,(R u71 Z320 71)⟩,⟨Z1082,(R Z4937 u90 90),Z1082,Z1082⟩,⟨Z1956,(R Z5401 u90 90),Z1956,Z1956⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6446,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4231 u114 114),Z7428,(R (R Z515 u12 12) u43 43)⟩,⟨(R u57 Z1245 57),(R Z5066 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2185 u108 108),Z5527,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3380,Z6767,Z3380,Z3380⟩⟩,⟨⟨Z695,Z4362,(R Z7646 u28 28),Z695⟩,⟨(R u95 Z1590 95),(R Z5155 u84 84),(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨(R u127 Z2437 127),Z5683,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3569,Z6894,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3625,Z6931,(R u1 Z11 1)⟩,⟨(R u95 (R u71 Z745 71) 95),Z4428,(R (R Z7746 u28 28) u52 52),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1651,(R Z5201 u90 90),Z1651,Z1651⟩,⟨(R (R Z2505 u104 104) u108 108),Z5736,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3808,(R Z7078 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨Z922,Z4635,Z922,Z922⟩,⟨(R u40 Z1823 40),(R Z5330 u90 90),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R Z2767 u125 125),Z6118,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4115,Z7308,(R u40 (R u7 Z341 7) 40)⟩,⟨Z1125,Z4966,Z1125,Z1125⟩,⟨(R u7 Z1995 7),Z5441,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3202 126),Z6618,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R Z4274 u90 90),(R Z7508 u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5091 u84 84),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R Z2268 u12 12),Z5591,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3445,(R Z6804 u52 52),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3675,(R Z6969 u52 52),(R u65 Z28 65)⟩,⟨Z787,Z4469,(R Z7837 u108 108),Z787⟩,⟨(R u65 Z1698 65),Z5236,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2551 121),(R Z5817 u114 114),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z272,Z3858,Z7145,Z272⟩,⟨Z982,(R Z4676 u114 114),Z982,Z982⟩,⟨Z1871,(R Z5353 u90 90),Z1871,Z1871⟩,⟨(R u127 Z2862 127),Z6294,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4162 u84 84),(R Z7339 u108 108),(R u65 Z415 65)⟩,⟨(R u95 (R u71 Z1169 71) 95),Z4995,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u56 (R u40 Z2047 40) 56),Z5469,(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z6716,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z631,(R Z4306 u90 90),Z7567,Z631⟩,⟨Z1464,(R Z5116 u84 84),Z1464,Z1464⟩,⟨(R Z2342 u125 125),Z5627,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3495,(R Z6835 u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3732,(R Z7023 u108 108),(R u1 Z44 1)⟩,⟨(R u1 Z817 1),Z4516,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1738,(R Z5262 u114 114),Z1738,Z1738⟩,⟨Z2645,Z5958,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z304 7),Z3881,Z7204,(R u7 Z304 7)⟩,⟨Z1054,(R Z4909 u84 84),Z1054,Z1054⟩,⟨Z1919,(R (R Z5376 u90 90) u114 114),Z1919,Z1919⟩,⟨(R u57 Z2946 57),(R Z6386 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z461 u12 12),Z4203,Z7387,(R Z461 u12 12)⟩,⟨Z1203,Z5037,Z1203,Z1203⟩,⟨Z2136,Z5509,Z2136,Z2136⟩,⟨Z3341,Z6747,Z3341,Z3341⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4339,(R Z7596 u28 28),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1536 126),(R Z5138 u84 84),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2401,Z5658,Z2401,Z2401⟩,⟨Z3528,Z6871,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3763,Z7055,(R u71 (R u65 Z115 65) 71)⟩,⟨Z876,(R Z4566 u114 114),Z876,Z876⟩,⟨(R Z1787 u43 43),Z5294,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2719,Z6030,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z325 71),Z4067,Z7241,(R u71 Z325 71)⟩,⟨(R Z1099 u54 54),(R Z4941 u90 90),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1968,(R Z5408 u90 90),Z1968,Z1968⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6486 u52 52),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z522 76),Z4248,Z7462,(R u76 Z522 76)⟩,⟨(R u121 Z1274 121),(R Z5071 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u107 Z2226 107),Z5540,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3386,Z6773,Z3386,Z3386⟩⟩,⟨⟨Z702,Z4378,Z7667,Z702⟩,⟨(R u127 (R u95 Z1597 95) 127),(R Z5168 u84 84),(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨(R u127 Z2441 127),Z5689,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3575,(R Z6899 u52 52),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3635,Z6935,(R u1 Z15 1)⟩,⟨(R u95 (R u71 Z751 71) 95),Z4439,(R Z7756 u28 28),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u1 Z1663 1),(R Z5206 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2512 57),Z5743,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3824,Z7101,(R u71 (R u65 Z232 65) 71)⟩,⟨Z938,(R Z4650 u114 114),Z938,Z938⟩,⟨(R u40 Z1831 40),(R Z5335 u90 90),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u126 Z2806 126),Z6138,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4127 u84 84) u90 90),(R Z7316 u108 108),(R u71 Z361 71)⟩,⟨Z1129,Z4972,Z1129,Z1129⟩,⟨(R u71 Z2019 71),Z5447,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3206 126),(R Z6646 u52 52),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z599,(R Z4283 u90 90),Z7516,Z599⟩,⟨(R u95 Z1368 95),(R (R Z5096 u84 84) u114 114),(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5596,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3452,(R Z6808 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3691,(R Z6978 u108 108),(R u65 Z32 65)⟩,⟨(R u76 Z796 76),Z4482,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u65 Z1704 65),Z5242,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2585 u54 54),(R Z5824 u114 114),(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨Z289,Z3862,Z7162,Z289⟩,⟨Z1023,(R Z4688 u114 114),Z1023,Z1023⟩,⟨Z1885,(R Z5358 u90 90),Z1885,Z1885⟩,⟨(R u127 Z2869 127),Z6318,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4170 u84 84),Z7347,(R u65 Z424 65)⟩,⟨(R u95 (R u71 Z1175 71) 95),Z5002,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R u57 Z2091 57),Z5483,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3317,Z6724,Z3317,Z3317⟩⟩,⟨⟨Z647,Z4316,(R Z7578 u28 28),Z647⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5121 u84 84) u114 114),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2347 u125 125),Z5633,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3503,(R Z6842 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3738,(R (R Z7032 u52 52) u108 108),(R u65 Z64 65)⟩,⟨(R u65 Z845 65),(R Z4531 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1749,Z5269,Z1749,Z1749⟩,⟨Z2655,Z5974,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z309 7),(R Z4050 u84 84),Z7216,(R u7 Z309 7)⟩,⟨Z1067,(R Z4914 u84 84),Z1067,Z1067⟩,⟨Z1923,(R Z5390 u90 90),Z1923,Z1923⟩,⟨(R u121 Z2952 121),Z6406,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z470 76),Z4214,Z7400,(R u76 Z470 76)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5045 u114 114),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2151,(R Z5515 u114 114),Z2151,Z2151⟩,⟨Z3355,Z6753,Z3355,Z3355⟩⟩,⟨⟨Z681,Z4344,(R Z7614 u108 108),Z681⟩,⟨(R Z1547 u90 90),(R Z5143 u84 84),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2425 u63 63),Z5665,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3534,Z6885,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z141,Z3780,Z7060,Z141⟩,⟨Z880,Z4571,Z880,Z880⟩,⟨(R u107 Z1793 107),(R Z5314 u90 90),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6042,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z329 71),Z4082,Z7247,(R u71 Z329 71)⟩,⟨Z1103,(R (R Z4946 u90 90) u114 114),Z1103,Z1103⟩,⟨(R Z1973 u104 104),Z5420,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z3071,Z6510,Z3071,Z3071⟩⟩,⟨⟨(R u107 Z535 107),(R Z4258 u90 90),(R Z7477 u52 52),(R u107 Z535 107)⟩,⟨(R u121 Z1280 121),(R (R Z5076 u84 84) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z5549,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨Z3413,Z6780,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z707 7),Z4391,(R Z7689 u28 28),(R u7 Z707 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R Z5174 u84 84),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2454,(R Z5696 u114 114),Z2454,Z2454⟩,⟨Z3593,Z6905,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3645,Z6947,(R u65 Z19 65)⟩,⟨Z768,(R Z4447 u114 114),(R (R Z7768 u28 28) u52 52),Z768⟩,⟨(R u1 Z1674 1),Z5212,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2521 57),Z5766,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z263,Z3829,(R Z7114 u108 108),Z263⟩,⟨(R Z964 u84 84),Z4658,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1848,(R Z5342 u90 90),Z1848,Z1848⟩,⟨Z2825,Z6209,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z366 71),(R Z4142 u84 84),Z7324,(R u71 Z366 71)⟩,⟨(R u7 Z1141 7),Z4981,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u40 Z2031 40),Z5454,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z6690 u108 108),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z615,(R Z4288 u90 90),(R Z7525 u28 28),Z615⟩,⟨(R u95 Z1379 95),(R Z5103 u84 84),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R Z2321 u61 61),Z5606,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3458,(R Z6816 u52 52),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3708,(R Z6988 u108 108),(R u1 Z36 1)⟩,⟨Z800,Z4486,Z800,Z800⟩,⟨Z1720,Z5250,Z1720,Z1720⟩,⟨Z2630,Z5833,Z2630,Z2630⟩⟩,⟨⟨Z293,Z3868,Z7177,Z293⟩,⟨Z1038,Z4704,Z1038,Z1038⟩,⟨Z1895,(R Z5365 u90 90),Z1895,Z1895⟩,⟨(R u57 Z2933 57),Z6338,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z436,(R Z4182 u84 84),(R (R Z7358 u28 28) u108 108),Z436⟩,⟨(R u56 Z1189 56),Z5010,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u121 Z2115 121),Z5489,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3322,Z6731,Z3322,Z3322⟩⟩,⟨⟨Z652,Z4322,(R Z7586 u52 52),Z652⟩,⟨(R u95 Z1476 95),(R Z5127 u84 84),(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R u126 Z2384 126),(R Z5639 u114 114),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3512,Z6856,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3752,Z7041,(R u65 Z68 65)⟩,⟨(R u65 Z853 65),Z4540,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1759 u114 114),Z5275,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R Z2663 u123 123),(R Z5990 u28 28),(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u7 Z316 7),Z4056,(R Z7223 u108 108),(R u7 Z316 7)⟩,⟨Z1075,(R Z4919 u84 84),Z1075,Z1075⟩,⟨Z1931,(R Z5395 u90 90),Z1931,Z1931⟩,⟨(R u121 Z2963 121),Z6422,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z491 u90 90),Z4224,(R Z7413 u28 28),(R Z491 u90 90)⟩,⟨Z1235,(R Z5061 u84 84),Z1235,Z1235⟩,⟨(R Z2162 u46 46),Z5522,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3373,Z6763,Z3373,Z3373⟩⟩,⟨⟨Z687,Z4351,Z7622,Z687⟩,⟨(R u127 (R u95 Z1583 95) 127),(R Z5150 u84 84),(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨(R u127 Z2430 127),Z5670,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3563,Z6889,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3786,Z7067,(R Z166 u12 12)⟩,⟨Z887,Z4582,Z887,Z887⟩,⟨(R u107 Z1799 107),(R Z5319 u90 90),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2748,Z6054,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z333 71),Z4091,Z7293,(R u71 Z333 71)⟩,⟨Z1113,Z4953,Z1113,Z1113⟩,⟨Z1977,(R Z5425 u114 114),Z1977,Z1977⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6538 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4262 u90 90),(R Z7491 u28 28),(R u76 Z577 76)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5081 u84 84) u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z5566 u114 114),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3422,(R Z6791 u52 52),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z720 7),(R Z4399 u114 114),(R Z7696 u28 28),(R u7 Z720 7)⟩,⟨(R u95 Z1635 95),(R Z5185 u84 84),(R u95 Z1635 95),(R u95 Z1635 95)⟩,⟨(R u40 Z2472 40),Z5709,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3613,Z6918,Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38220 ok38220)
