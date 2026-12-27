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
private def s39849 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473729) (lf 7305793448880598712356) (lf 90117)) (node (lf 1302683) (lf 1116998269764829248) (lf 1302683) (lf 1302683)) (node (lf 5570601027) (lf 1053944574500094004) (lf 5570601027) (lf 5570601027)) (node (lf 123710025212113) (lf 114358336815112) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 9740205152083120300038) (lf 3408241) (lf 936857585955946544) (lf 9740205152083120300038)) (node (lf 819750800901554310) (lf 954848888546983964) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912455614601) (lf 8265123229802647207990) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835915977) (lf 882806691430170636) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 2214731785) (lf 9060122664) (lf 2214731785) (lf 2214731785)) (node (lf 7449485359) (lf 9150620974244193681436) (lf 7449485359) (lf 7449485359)) (node (lf 7449731143) (lf 8265123239698251857992) (lf 7449731143) (lf 7449731143)) (node (lf 8121147447) (lf 7453367392674450538516) (lf 8121147447) (lf 8121147447))) (node (node (lf 12416360585) (lf 128649974415371) (lf 12416360585) (lf 12416360585)) (node (lf 12282290327) (lf 1117021358502264872) (lf 12282290327) (lf 12282290327)) (node (lf 53332287332425) (lf 6124985639985762959368) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162391) (lf 7453277323980437848090) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597573) (lf 3195211) (lf 936845490656772134) (lf 1597573)) (node (lf 15100813471) (lf 1117002666804314123) (lf 15100813471) (lf 15100813471)) (node (lf 46734412161093) (lf 954875276826345524) (lf 46734412161093) (lf 46734412161093)) (node (lf 6913024035) (lf 7453151215494289850380) (lf 6913024035) (lf 6913024035))) (node (node (lf 42334217805837) (lf 3539321) (lf 127556637884486) (lf 42334217805837)) (node (lf 58827831877675) (lf 864776894657495068) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829174300739) (lf 8043681238323460374586) (lf 58829174300739) (lf 58829174300739)) (node (lf 129207851638955) (lf 8781559983183671934988) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1812111379) (lf 126452897726504) (lf 1812111379) (lf 1812111379)) (node (lf 3288719405) (lf 119852807651368) (lf 3288719405) (lf 3288719405)) (node (lf 114912724066449) (lf 8634085149367948017748) (lf 114912724066449) (lf 114912724066449)) (node (lf 1941725) (lf 7453232285785140805654) (lf 1941725) (lf 1941725))) (node (node (lf 102814874558611) (lf 918834388870463542) (lf 102814874558611) (lf 102814874558611)) (node (lf 12550824091) (lf 9150404810258172526636) (lf 12550824091) (lf 12550824091)) (node (lf 122610379350171) (lf 1044919785072312328) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178785) (lf 6493992592248802672672) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1409392645) (lf 3277145) (lf 936857585284857894) (lf 1409392645)) (node (lf 3422855203) (lf 1053958870097805396) (lf 3422855203) (lf 3422855203)) (node (lf 13490495621) (lf 1117021358502264884) (lf 13490495621) (lf 13490495621)) (node (lf 15235326117) (lf 7231817308207136849932) (lf 15235326117) (lf 15235326117))) (node (node (lf 7527046280383705464964) (lf 774704907143184412) (lf 114362363347012) (lf 7527046280383705464964)) (node (lf 8633913991695816810634) (lf 7084387479601361141788) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8634058123378647646346) (lf 9150639005135377612858) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943847) (lf 693635712381304852) (lf 16040943847) (lf 16040943847))) (node (node (lf 46731190509573) (lf 918828887084204043) (lf 46731190509573) (lf 46731190509573)) (node (lf 105564995960976) (lf 954865381221548072) (lf 105564995960976) (lf 105564995960976)) (node (lf 14698586323) (lf 765688910319009804) (lf 14698586323) (lf 14698586323)) (node (lf 3187075) (lf 127557308694550) (lf 3187075) (lf 3187075))) (node (node (lf 1279038238836817932) (lf 1116992771199516679) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1581231) (lf 8265060173910305767468) (lf 1581231) (lf 1581231)) (node (lf 15101305045) (lf 828753600028393480) (lf 15101305045) (lf 15101305045)) (node (lf 3244331) (lf 114361558630432) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7231862348606289805445) (lf 3490145) (lf 127555698245674) (lf 7231862348606289805445)) (node (lf 29140078338053) (lf 1117015860944044039) (lf 29140078338053) (lf 29140078338053)) (node (lf 15503794375) (lf 7527172402059630149686) (lf 15503794375) (lf 15503794375)) (node (lf 13208400242012120989734) (lf 1044923083875680268) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1433745) (lf 981870489734168604) (lf 1433745) (lf 1433745)) (node (lf 130303739125901) (lf 8486403079600620503068) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724033677) (lf 9150539929242110165056) (lf 114912724033677) (lf 114912724033677)) (node (lf 958515) (lf 6494001592850987663380) (lf 958515) (lf 958515))) (node (node (lf 1252030384766599174) (lf 102263909990452) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 1387172460461703188) (lf 1117002666804314152) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 117112149942421) (lf 96764875702320) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326217) (lf 6493992588950267789338) (lf 3326217) (lf 3326217))) (node (node (lf 8117288054694580748428) (lf 1035930178205564986) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12953559201) (lf 9150638997438796218412) (lf 12953559201) (lf 12953559201)) (node (lf 15101321423) (lf 792708307113869320) (lf 15101321423) (lf 15101321423)) (node (lf 3506485) (lf 747687704002871332) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 286727) (lf 3178821) (lf 936859784173928484) (lf 286727)) (node (lf 1826975) (lf 954873081225707592) (lf 1826975) (lf 1826975)) (node (lf 14161584323) (lf 954868679756480564) (lf 14161584323) (lf 14161584323)) (node (lf 141302345490593) (lf 127552476348424) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 1138699) (lf 3506545) (lf 8191264192615101841456) (lf 1138699)) (node (lf 8486322024707295297670) (lf 1116978477548240924) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595131529) (lf 8634085132875273601078) (lf 128106595131529) (lf 128106595131529)) (node (lf 61030076604459) (lf 101164465717260) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10805715085) (lf 102263641554984) (lf 10805715085) (lf 10805715085)) (node (lf 11879702699) (lf 954857684640038952) (lf 11879702699) (lf 11879702699)) (node (lf 14966989007) (lf 8634085142770878251080) (lf 14966989007) (lf 14966989007)) (node (lf 206716307161204) (lf 936859783100186644) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 101165808402580) (lf 136347495333899) (lf 101165808402580) (lf 101165808402580)) (node (lf 16711622839) (lf 918828887084269612) (lf 16711622839) (lf 16711622839)) (node (lf 1549291054346960968) (lf 666607517547266056) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3293463) (lf 114361558581274) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1204363) (lf 3391821) (lf 891813892429758502) (lf 1204363)) (node (lf 15100813469) (lf 1008918476045942860) (lf 15100813469) (lf 15100813469)) (node (lf 11953832472922519257092) (lf 1008922871206674484) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1925347) (lf 1044916486805815308) (lf 1925347) (lf 1925347))) (node (node (lf 81000834017453136398098442) (lf 3391869) (lf 127556906319946) (lf 81000834017453136398098442)) (node (lf 90068884532267569981440010) (lf 1008892084880834588) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291233317385855918090) (lf 8265060181606887161914) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1062978719843958954) (lf 7453160227091591118868) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 12013707411) (lf 136347495235595) (lf 12013707411) (lf 12013707411)) (node (lf 3288703017) (lf 136347495333928) (lf 3288703017) (lf 3288703017)) (node (lf 8265082710607389065360) (lf 8486511200076538052698) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17248936159) (lf 1044928582104989718) (lf 17248936159) (lf 17248936159))) (node (node (lf 6862900449933387776138) (lf 981884783385329718) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953559227) (lf 7527136367765052981292) (lf 12953559227) (lf 12953559227)) (node (lf 122610245066907) (lf 7453205256490795139080) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195173) (lf 6494001599448057430048) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630683653) (lf 3440987) (lf 8191264187117543702566) (lf 4630683653)) (node (lf 12013838499) (lf 1117009264881107028) (lf 12013838499) (lf 12013838499)) (node (lf 14295801989) (lf 7822257256844736544822) (lf 14295801989) (lf 14295801989)) (node (lf 15906414757) (lf 693631314334793740) (lf 15906414757) (lf 15906414757))) (node (node (lf 253969) (lf 819740903148535836) (lf 1044946177512521798) (lf 253969)) (node (lf 26941055131685) (lf 8264979100320919928860) (lf 26941055131685) (lf 26941055131685)) (node (lf 182524098199620) (lf 8265042170506912530496) (lf 182524098199620) (lf 182524098199620)) (node (lf 16040943791) (lf 6272613642368306118676) (lf 16040943791) (lf 16040943791))) (node (node (lf 10182981046450943836164) (lf 981879282806915083) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3959857203) (lf 900825483422728232) (lf 3959857203) (lf 3959857203)) (node (lf 1728707) (lf 765696606900404250) (lf 1728707) (lf 1728707)) (node (lf 3260675) (lf 6051252716781923729434) (lf 3260675) (lf 3260675))) (node (node (lf 103914654638235) (lf 864793387331960843) (lf 103914654638235) (lf 103914654638235)) (node (lf 1532079) (lf 8265096202707324796972) (lf 1532079) (lf 1532079)) (node (lf 14832803997) (lf 936839991085285384) (lf 14832803997) (lf 14832803997)) (node (lf 3375405) (lf 7453376406470775062560) (lf 3375405) (lf 3375405)))) (node (node (node (lf 581639) (lf 3408231) (lf 1044946175633473578) (lf 581639)) (node (lf 11611185285) (lf 1053968763756265483) (lf 11611185285) (lf 11611185285)) (node (lf 8486430125394151096454) (lf 8633977046484216512566) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407277777063) (lf 1044925282898968588) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1695883) (lf 1008892087766876188) (lf 1695883) (lf 1695883)) (node (lf 130304007577741) (lf 9150503880653881835548) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886822541) (lf 9150566950839874437184) (lf 130305886822541) (lf 130305886822541)) (node (lf 811091) (lf 747678907909849108) (lf 811091) (lf 811091))) (node (node (lf 1237139) (lf 109960223064116) (lf 1237139) (lf 1237139)) (node (lf 30239992635415) (lf 1117004865827602472) (lf 30239992635415) (lf 30239992635415)) (node (lf 117112082825364) (lf 13959602264) (lf 117112082825364) (lf 117112082825364)) (node (lf 3260685) (lf 1044925283838492698) (lf 3260685) (lf 3260685))) (node (node (lf 8117414157133615890572) (lf 1116994971498381370) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12953460897) (lf 918834384642424884) (lf 12953460897) (lf 12953460897)) (node (lf 15101321375) (lf 114361558433800) (lf 15101321375) (lf 15101321375)) (node (lf 3424567) (lf 7453250307880231714852) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 286739) (lf 3211591) (lf 1071984265669754916) (lf 286739)) (node (lf 53330676293661) (lf 1008916274136809479) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235342531) (lf 1053947873035026484) (lf 15235342531) (lf 15235342531)) (node (lf 1013431976714698912) (lf 5903624713299868942348) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 614411) (lf 3424627) (lf 1071971072335527984) (lf 614411)) (node (lf 26940786647049) (lf 7822194192156302082076) (lf 26940786647049) (lf 26940786647049)) (node (lf 1044945627757707400) (lf 9150639002936354357302) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1630361895557480490) (lf 936856484028383244) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 11879456905) (lf 109960491499560) (lf 11879456905) (lf 11879456905)) (node (lf 11745452199) (lf 1053936877918584872) (lf 11745452199) (lf 11745452199)) (node (lf 16040714443) (lf 9150539935839179931724) (lf 16040714443) (lf 16040714443)) (node (lf 17181909224) (lf 127557308678164) (lf 17181909224) (lf 17181909224))) (node (node (lf 1269787) (lf 837769595577647158) (lf 1269787) (lf 1269787)) (node (lf 32439015923739) (lf 1053936877918650412) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909840411) (lf 1044917586049024008) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244315) (lf 936856484967907354) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597587) (lf 3375445) (lf 999900283486847014) (lf 1597587)) (node (lf 12953329809) (lf 1117004865827602443) (lf 12953329809) (lf 12953329809)) (node (lf 13490495683) (lf 1008926169741606964) (lf 13490495683) (lf 13490495683)) (node (lf 15504007363) (lf 936831195260567564) (lf 15504007363) (lf 15504007363))) (node (node (lf 112710479126669) (lf 3506557) (lf 15570960568) (lf 112710479126669)) (node (lf 102815948431523) (lf 6863008536317934354460) (lf 102815948431523) (lf 102815948431523)) (node (lf 120410282221763) (lf 8486457139288823463994) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906726061) (lf 6125012668180596998164) (lf 15906726061) (lf 15906726061))) (node (node (lf 14161207443) (lf 819749693805658123) (lf 14161207443) (lf 14161207443)) (node (lf 4362477609) (lf 918834384642424872) (lf 4362477609) (lf 4362477609)) (node (lf 1008921229187940496) (lf 9150639022727563657306) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17181819102) (lf 909828289865531414) (lf 17181819102) (lf 17181819102))) (node (node (lf 8043618172539877081226) (lf 1008906378532012043) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953559197) (lf 8486367059599694495788) (lf 12953559197) (lf 12953559197)) (node (lf 999920078253867162) (lf 828752500516749320) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260711) (lf 747685504979615776) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074084997) (lf 3162463) (lf 127554489614374) (lf 11074084997)) (node (lf 15235080355) (lf 1053962168901124186) (lf 15235080355) (lf 15235080355)) (node (lf 12027628456416746422278) (lf 7379562420672666271798) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 129757540286628) (lf 6125039685380314759180) (lf 129757540286628) (lf 129757540286628))) (node (node (lf 385035) (lf 837755296490422283) (lf 127557309120586) (lf 385035)) (node (lf 11068262641749675245580) (lf 8043645193033766928412) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 114912724082885) (lf 8043699256020504772672) (lf 114912724082885) (lf 114912724082885)) (node (lf 3014766) (lf 7453205263087864905748) (lf 3014766) (lf 3014766))) (node (node (lf 10537312389) (lf 1035922479140667403) (lf 10537312389) (lf 10537312389)) (node (lf 3959840787) (lf 1008911876090232872) (lf 3959840787) (lf 3959840787)) (node (lf 1744981) (lf 792724801734443046) (lf 1744981) (lf 1744981)) (node (lf 3482023) (lf 7231844337501482516506) (lf 3482023) (lf 3482023))) (node (node (lf 103914386186381) (lf 918836583665713163) (lf 103914386186381) (lf 103914386186381)) (node (lf 864793395251757214) (lf 8265123224305089069100) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 53332690034767) (lf 7453250292487068925960) (lf 53332690034767) (lf 53332690034767)) (node (lf 3522861) (lf 1044946174962384928) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1630343) (lf 3359083) (lf 114361558761520) (lf 1630343)) (node (lf 56628540203047) (lf 1117021358502264843) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166964745) (lf 8265060179407863906358) (lf 48933166964745) (lf 48933166964745)) (node (lf 127008828350631) (lf 1044926382410612748) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433759) (lf 1053928081825431563) (lf 1433759) (lf 1433759)) (node (lf 8707709976289488486564) (lf 9150539909450900865052) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898132620) (lf 9150620994035402981440) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859795) (lf 828759098391920660) (lf 1859795) (lf 1859795))) (node (node (lf 10805764245) (lf 119855827861556) (lf 10805764245) (lf 10805764245)) (node (lf 11437512780695877238806) (lf 1053958868151468072) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14967005335) (lf 6051162634893771505672) (lf 14967005335) (lf 14967005335)) (node (lf 3244303) (lf 747682206444732442) (lf 3244303) (lf 3244303))) (node (node (lf 6375612447) (lf 954868683179196480) (lf 6375612447) (lf 6375612447)) (node (lf 106115557105825) (lf 1035927976698888244) (lf 106115557105825) (lf 106115557105825)) (node (lf 1827023) (lf 936856483759947784) (lf 1827023) (lf 1827023)) (node (lf 3440955) (lf 7453277329477995986980) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 828759099599880230) (lf 1106053)) (node (lf 10625756967207516225564) (lf 1035937872303685643) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1613893) (lf 1008916274136809524) (lf 1613893) (lf 1613893)) (node (lf 1153045214430625952) (lf 6493920523659648335884) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 1663115) (lf 3424633) (lf 127556503666756) (lf 1663115)) (node (lf 25841543503907) (lf 8633850931400998748188) (lf 25841543503907) (lf 25841543503907)) (node (lf 50033081294923) (lf 8265006138411358617658) (lf 50033081294923) (lf 50033081294923)) (node (lf 130307900137643) (lf 936859782563315724) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 14027202705) (lf 119852807553035) (lf 14027202705) (lf 14027202705)) (node (lf 16040452263) (lf 105557411659816) (lf 16040452263) (lf 16040452263)) (node (lf 114912858317001) (lf 8265123246295321624660) (lf 114912858317001) (lf 114912858317001)) (node (lf 3113076) (lf 7453178242589612261398) (lf 3113076) (lf 3113076))) (node (node (lf 85232590831888008332066826) (lf 900819985864507403) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414162721943142426) (lf 7527091331768779194412) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1558297154224209946) (lf 6272586614173472079880) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3440925) (lf 1044946174559731738) (lf 3440925) (lf 3440925)))) (node (node (node (lf 872488965) (lf 3490133) (lf 7453367402570055188518) (lf 872488965)) (node (lf 8265006124671624773776) (lf 1008922873824018516) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 117111747322053) (lf 1035951066443415604) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638225093) (lf 6125012663782550487052) (lf 15638225093) (lf 15638225093))) (node (node (lf 112711552835717) (lf 100064886702087) (lf 130857454469230) (lf 112711552835717)) (node (lf 129205167055019) (lf 8043600157037493141532) (lf 129205167055019) (lf 129205167055019)) (node (lf 129207314768067) (lf 8486511182484352008250) (lf 129207314768067) (lf 129207314768067)) (node (lf 1957999) (lf 7231817312605183361044) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 864785695783780396) (lf 1220629) (lf 1220629)) (node (lf 864788446912544912) (lf 1035927976698888232) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5704933395) (lf 9150639029324633423974) (lf 5704933395) (lf 5704933395)) (node (lf 17249018081) (lf 936857584211116054) (lf 17249018081) (lf 17249018081))) (node (node (lf 15944730714125) (lf 1035927979182309430) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953542831) (lf 8043681230626878980140) (lf 12953542831) (lf 12953542831)) (node (lf 15101305051) (lf 936838891573641224) (lf 15101305051) (lf 15101305051)) (node (lf 3424553) (lf 7453277327278972731424) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13221601413) (lf 3318163) (lf 7453277332776530870314) (lf 13221601413)) (node (lf 1351717) (lf 1035951068658057312) (lf 1351717) (lf 1351717)) (node (lf 12027736546106338197510) (lf 8265006136212335362102) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 65428391780423) (lf 7305631306099873546252) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 81605370723245044590002182) (lf 900805696709787676) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1351106279510409228) (lf 9150449837458353291292) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 121509793849541) (lf 8043735284817523802176) (lf 121509793849541) (lf 121509793849541)) (node (lf 3014704) (lf 6272631656766815633428) (lf 3014704) (lf 3014704))) (node (node (lf 954848892909928580) (lf 100064618266676) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12550824099) (lf 954873077803057192) (lf 12550824099) (lf 12550824099)) (node (lf 12544308436063486623764) (lf 792727000757698602) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3211529) (lf 720660608680460314) (lf 3211529) (lf 3211529))) (node (node (lf 121506840682637) (lf 981886979388424203) (lf 121506840682637) (lf 121506840682637)) (node (lf 175926222913568) (lf 8486511174787770613804) (lf 175926222913568) (lf 175926222913568)) (node (lf 1576312652513787934) (lf 7231916385199915925512) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3375413) (lf 6272640672762163413028) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9740061023700435124228) (lf 3506539) (lf 7453367408067613327408) (lf 9740061023700435124228)) (node (lf 88859811120685952352403462) (lf 819740897712603164) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912455614661) (lf 8265096208204882935862) (lf 114912455614661) (lf 114912455614661)) (node (lf 1044962122311188646) (lf 828759097855049740) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1187857) (lf 1116978477548142603) (lf 1187857) (lf 1187857)) (node (lf 8707709976289488437388) (lf 9150566931048665137180) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5302214727) (lf 8043735289215570313288) (lf 5302214727) (lf 5302214727)) (node (lf 991349) (lf 1044931880505704468) (lf 991349) (lf 991349))) (node (node (lf 12416458903) (lf 126452897726516) (lf 12416458903) (lf 12416458903)) (node (lf 12416639127) (lf 1035951066443415592) (lf 12416639127) (lf 12416639127)) (node (lf 14899888278) (lf 1044912088490803208) (lf 14899888278) (lf 14899888278)) (node (lf 3178773) (lf 7305676349792728727578) (lf 3178773) (lf 3178773))) (node (node (lf 10805829787) (lf 1008911876090232843) (lf 10805829787) (lf 10805829787)) (node (lf 9445602263833815416992) (lf 900822184887795764) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 193520556818520) (lf 909801897425715208) (lf 193520556818520) (lf 193520556818520)) (node (lf 3350935) (lf 909828290805055524) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155653) (lf 3506497) (lf 7453367401470543560740) (lf 155653)) (node (lf 14966579355) (lf 1116998268757737483) (lf 14966579355) (lf 14966579355)) (node (lf 5033746499) (lf 1116994970222805044) (lf 5033746499) (lf 5033746499)) (node (lf 123710025212065) (lf 999913475613114376) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 13490004101) (lf 3441009) (lf 891809489148756016) (lf 13490004101)) (node (lf 1035923583015338118) (lf 981870486713860124) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128106595147913) (lf 8486484158687564480566) (lf 128106595147913) (lf 128106595147913)) (node (lf 16712016073) (lf 891813890684928012) (lf 16712016073) (lf 16712016073))) (node (node (lf 3288473609) (lf 3489988619) (lf 3288473609) (lf 3288473609)) (node (lf 3154468903) (lf 9150638988642703196188) (lf 3154468903) (lf 3154468903)) (node (lf 7449862223) (lf 8486484168583169130568) (lf 7449862223) (lf 7449862223)) (node (lf 7986798647) (lf 936856484565254164) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416458889) (lf 128652189450292) (lf 12416458889) (lf 12416458889)) (node (lf 828762948696850582) (lf 819749693805723692) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 66526963769429) (lf 6493920521460625080328) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211543) (lf 792718202718519322) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1204359) (lf 3244363) (lf 792724799788285990) (lf 1204359)) (node (lf 123708011454623) (lf 1117002668079775816) (lf 123708011454623) (lf 123708011454623)) (node (lf 42336097181701) (lf 1008918473160097844) (lf 42336097181701) (lf 42336097181701)) (node (lf 7181459523) (lf 936830095748923404) (lf 7181459523) (lf 7181459523))) (node (node (lf 80999653353768227677749252) (lf 3187075) (lf 114362766786634) (lf 80999653353768227677749252)) (node (lf 90067113590792198824411146) (lf 900805692213329948) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829979607107) (lf 8265042167208377647162) (lf 58829979607107) (lf 58829979607107)) (node (lf 1071986469458690250) (lf 114358605250572) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1812127763) (lf 126450682626059) (lf 1812127763) (lf 1812127763)) (node (lf 35737416622121) (lf 123151745187880) (lf 35737416622121) (lf 35737416622121)) (node (lf 123709085556881) (lf 9150593983432754987092) (lf 123709085556881) (lf 123709085556881)) (node (lf 1941693) (lf 936839992024809494) (lf 1941693) (lf 1941693))) (node (node (lf 120407060603027) (lf 954863185621057590) (lf 120407060603027) (lf 120407060603027)) (node (lf 12550758555) (lf 8264979109117012951084) (lf 12550758555) (lf 12550758555)) (node (lf 121510733439131) (lf 6051252706886319079432) (lf 121510733439131) (lf 121510733439131)) (node (lf 3211553) (lf 7453223284083444187168) (lf 3211553) (lf 3211553)))) (node (node (node (lf 2483134469) (lf 3342681) (lf 891803991590617126) (lf 2483134469)) (node (lf 2886000675) (lf 1053958868151468043) (lf 2886000675) (lf 2886000675)) (node (lf 14295867589) (lf 7084387493895012302902) (lf 14295867589) (lf 14295867589)) (node (lf 15906709701) (lf 7305604284502109274124) (lf 15906709701) (lf 15906709701))) (node (node (lf 7527046286980976582794) (lf 85770967089180) (lf 999913479639646276) (lf 7527046286980976582794)) (node (lf 8633913990596238000266) (lf 7379535384781250838556) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8634058124478159274122) (lf 7527172407557188288576) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411994831) (lf 1044919785877618708) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 46732801187861) (lf 954857684640038919) (lf 46732801187861) (lf 46732801187861)) (node (lf 105564995944592) (lf 981886979388424232) (lf 105564995944592) (lf 105564995944592)) (node (lf 14295916739) (lf 792710508083281932) (lf 14295916739) (lf 14295916739)) (node (lf 3195139) (lf 1071971070590697494) (lf 3195139) (lf 3195139))) (node (node (lf 1279039888305586188) (lf 1116992772206690358) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1581215) (lf 8486421102795223040044) (lf 1581215) (lf 1581215)) (node (lf 15101305037) (lf 7231871349203642138632) (lf 15101305037) (lf 15101305037)) (node (lf 3260715) (lf 127555698163744) (lf 3260715) (lf 3260715)))) (node (node (node (lf 73735) (lf 3514795) (lf 7453367404769078444074) (lf 73735)) (node (lf 88253503491431971867082756) (lf 1117015861950873696) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13893165251) (lf 7822320307239519846454) (lf 13893165251) (lf 13893165251)) (node (lf 131407277777123) (lf 6272631652368769122316) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1695889) (lf 981870486713761803) (lf 1695889) (lf 1695889)) (node (lf 97318390243469) (lf 8633977032190565351452) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301325) (lf 8265123235300205346880) (lf 121510062301325) (lf 121510062301325)) (node (lf 974947) (lf 828753600833699860) (lf 974947) (lf 974947))) (node (node (lf 1252030385236402182) (lf 105562176487476) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 11363716796102272647188) (lf 954875276826345512) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 121510330671253) (lf 111063023394890) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178765) (lf 828752501724708890) (lf 3178765) (lf 3178765))) (node (node (lf 8117414157133615939732) (lf 1053944576715079738) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12953526449) (lf 837769590141796404) (lf 12953526449) (lf 12953526449)) (node (lf 1843423) (lf 1044931879700398088) (lf 1843423) (lf 1843423)) (node (lf 3522869) (lf 1044926384021225508) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 155659) (lf 3195205) (lf 909817290588504100) (lf 155659)) (node (lf 1318945) (lf 954873077803057163) (lf 1318945) (lf 1318945)) (node (lf 15235326147) (lf 981890277923356724) (lf 15235326147) (lf 15235326147)) (node (lf 123709890896033) (lf 1071984263790706696) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 106507) (lf 3539313) (lf 1044946176036126768) (lf 106507)) (node (lf 26940786663461) (lf 774704901304713244) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107132035209) (lf 9150593966940080570422) (lf 128107132035209) (lf 128107132035209)) (node (lf 1630363545429098570) (lf 127555697999884) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 11879456909) (lf 102263909990440) (lf 11879456909) (lf 11879456909)) (node (lf 11879702695) (lf 981879282806915112) (lf 11879702695) (lf 11879702695)) (node (lf 16040730831) (lf 9150593976835685220424) (lf 16040730831) (lf 16040730831)) (node (lf 1693419988264583256) (lf 909808494495481876) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 101165137297544) (lf 136348770959412) (lf 101165137297544) (lf 101165137297544)) (node (lf 16711688377) (lf 954857684640104492) (lf 16711688377) (lf 16711688377)) (node (lf 1549304248486494280) (lf 1044916486537379848) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3326231) (lf 101165405241370) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335435) (lf 3457357) (lf 909828290939273254) (lf 1335435)) (node (lf 106113677893777) (lf 1035940071326973963) (lf 106113677893777) (lf 106113677893777)) (node (lf 11953868501719538221060) (lf 1035944469373550644) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1859779) (lf 8781316788803793485836) (lf 1859779) (lf 1859779))) (node (node (lf 81000834017453136196747268) (lf 3416479) (lf 1071967774337515594) (lf 81000834017453136196747268)) (node (lf 96218878664867) (lf 1035913683047710748) (lf 96218878664867) (lf 96218878664867)) (node (lf 99740291233317385788735498) (lf 9150503897146556252218) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1071985919098699946) (lf 936831195797438484) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14161191059) (lf 136348770959400) (lf 14161191059) (lf 14161191059)) (node (lf 35737416605713) (lf 837769590141796392) (lf 35737416605713) (lf 35737416605713)) (node (lf 941365585509941392) (lf 8634085152666482901082) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2105583) (lf 7453277321781414592534) (lf 2105583) (lf 2105583))) (node (node (lf 8043492070650799079562) (lf 981884780365135883) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12685107373) (lf 7822284272944942678060) (lf 12685107373) (lf 12685107373)) (node (lf 122610245001371) (lf 936836692550352904) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227941) (lf 828753601639006240) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630814725) (lf 3473755) (lf 1044946175365038118) (lf 4630814725)) (node (lf 15235063971) (lf 1117009263874179083) (lf 15235063971) (lf 15235063971)) (node (lf 7822338331541218279556) (lf 8043618185729653817398) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 129757943185604) (lf 1044919785340747788) (lf 129757943185604) (lf 129757943185604))) (node (node (lf 385041) (lf 819740897712504843) (lf 114362497564742) (lf 385041)) (node (lf 26941055131661) (lf 9150422815860589019164) (lf 26941055131661) (lf 26941055131661)) (node (lf 182524098199564) (lf 8486403099391829803072) (lf 182524098199564) (lf 182524098199564)) (node (lf 16040911055) (lf 828750302298767380) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537312403) (lf 981879286095626284) (lf 10537312403) (lf 10537312403)) (node (lf 3557187603) (lf 918839882200645672) (lf 3557187603) (lf 3557187603)) (node (lf 1728659) (lf 909811794976522266) (lf 1728659) (lf 1728659)) (node (lf 3318163) (lf 6125039693076896153626) (lf 3318163) (lf 3318163))) (node (node (lf 86322065875085) (lf 864793392365174842) (lf 86322065875085) (lf 86322065875085)) (node (lf 1532063) (lf 8486457131592242069548) (lf 1532063) (lf 1532063)) (node (lf 14832738461) (lf 747672310840082440) (lf 14832738461) (lf 14832738461)) (node (lf 3391789) (lf 936857584882204704) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1122439) (lf 3424615) (lf 114360618516522) (lf 1122439)) (node (lf 94569074278532) (lf 1117019159478976519) (lf 94569074278532) (lf 94569074278532)) (node (lf 1646665) (lf 9150485880549023481910) (lf 1646665) (lf 1646665)) (node (lf 128108608413863) (lf 828753600296828940) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1302663) (lf 1035913683047514123) (lf 1302663) (lf 1302663)) (node (lf 103915460010125) (lf 8265096193911231774748) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898132676) (lf 8486511185782886891584) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811059) (lf 1044926382947483668) (lf 811059) (lf 811059))) (node (node (lf 1302679) (lf 116557292929076) (lf 1302679) (lf 1302679)) (node (lf 65424633159703) (lf 981901273039798312) (lf 65424633159703) (lf 65424633159703)) (node (lf 990909030104334484) (lf 5460866824533992112136) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3293453) (lf 6272640667264605274138) (lf 3293453) (lf 3293453))) (node (node (lf 1302559) (lf 900825487650652224) (lf 1302559) (lf 1302559)) (node (lf 17248559281) (lf 954863182198259764) (lf 17248559281) (lf 17248559281)) (node (lf 1827035) (lf 127555697967112) (lf 1827035) (lf 1827035)) (node (lf 3522871) (lf 1044928583044513828) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 548883) (lf 3227975) (lf 6494019617145101828134) (lf 548883)) (node (lf 53330676293649) (lf 1008916276754251848) (lf 53330676293649) (lf 53330676293649)) (node (lf 14161633475) (lf 1116998268757737524) (lf 14161633475) (lf 14161633475)) (node (lf 1153045214564941984) (lf 6051198665889813790732) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 1155211) (lf 3252619) (lf 127555160703024) (lf 1155211)) (node (lf 1333091880732508196) (lf 8043555121041219354652) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1044949476249747592) (lf 7379562422871689527354) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13355938164155175485482) (lf 1044942875085275148) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 14026940553) (lf 112159514787880) (lf 14026940553) (lf 14026940553)) (node (lf 1433771) (lf 1116987273641295912) (lf 1433771) (lf 1433771)) (node (lf 14966972615) (lf 9150566957436944203852) (lf 14966972615) (lf 14966972615)) (node (lf 17181909176) (lf 1071971070456479764) (lf 17181909176) (lf 17181909176))) (node (node (lf 50031738724379) (lf 864791188308672523) (lf 50031738724379) (lf 50031738724379)) (node (lf 172627285393450) (lf 1116987273641361452) (lf 172627285393450) (lf 172627285393450)) (node (lf 50033349713947) (lf 5903651732698609958920) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277083) (lf 936859783502839834) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597603) (lf 3391829) (lf 127555698212902) (lf 1597603)) (node (lf 15100813457) (lf 1117004867103031372) (lf 15100813457) (lf 15100813457)) (node (lf 117111747289283) (lf 1035947767908483124) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007331) (lf 1044917586317459468) (lf 15504007331) (lf 15504007331))) (node (node (lf 112711552868493) (lf 3539325) (lf 130855843856494) (lf 112711552868493)) (node (lf 129204227498147) (lf 7084369465202851627036) (lf 129204227498147) (lf 129204227498147)) (node (lf 129206375243971) (lf 9150539925943575281722) (lf 129206375243971) (lf 129206375243971)) (node (lf 1941709) (lf 6272586620770541846548) (lf 1941709) (lf 1941709))) (node (node (lf 12013756563) (lf 819749699509993516) (lf 12013756563) (lf 12013756563)) (node (lf 91880723694654925561987088) (lf 954863182198259752) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1728595) (lf 8634112177562782056544) (lf 1728595) (lf 1728595)) (node (lf 2105593) (lf 127555698081814) (lf 2105593) (lf 2105593))) (node (node (lf 1286173) (lf 1008906381418037302) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 8633941012189639344172) (lf 12684992669) (lf 12684992669)) (node (lf 999920078253801626) (lf 7231862342004387381256) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3309863) (lf 1044926383752790048) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221568645) (lf 3211615) (lf 1044957170481479718) (lf 13221568645)) (node (lf 12013887651) (lf 1117012562409111559) (lf 12013887651) (lf 12013887651)) (node (lf 98531217785703672605851654) (lf 7527136373262611120182) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 129757942939812) (lf 6272613637970259607564) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 647179) (lf 837755301926486044) (lf 127556905533514) (lf 647179)) (node (lf 1351106279510458404) (lf 8265006121918684200988) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 121510062301387) (lf 8265060184905422045248) (lf 121510062301387) (lf 121510062301387)) (node (lf 24696963120) (lf 936836693355659284) (lf 24696963120) (lf 24696963120))) (node (node (lf 14295474325) (lf 1053936880133685292) (lf 14295474325) (lf 14295474325)) (node (lf 12550856883) (lf 1035933474257109032) (lf 12550856883) (lf 12550856883)) (node (lf 48933972369429) (lf 101166210785318) (lf 48933972369429) (lf 48933972369429)) (node (lf 3547567) (lf 7305631313796454940698) (lf 3547567) (lf 3547567))) (node (node (lf 121506572230797) (lf 954865384644313146) (lf 121506572230797) (lf 121506572230797)) (node (lf 1581121) (lf 8486484153190006341676) (lf 1581121) (lf 1581121)) (node (lf 53332690034719) (lf 936842190108573704) (lf 53332690034719) (lf 53332690034719)) (node (lf 3178801) (lf 8781559994178788212768) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1122313) (lf 3391851) (lf 101166881636400) (lf 1122313)) (node (lf 88858040197222780681601030) (lf 1117021359777448042) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933166948361) (lf 8633995060882726027318) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407143297191) (lf 828755799320117260) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695903) (lf 1053928084040663068) (lf 1695903) (lf 1695903)) (node (lf 8707655931444491223180) (lf 8265123215508996046876) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854107422429315212) (lf 9150639008433912496192) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859763) (lf 7453277320681902964756) (lf 1859763) (lf 1859763))) (node (node (lf 10134659209) (lf 119852807651339) (lf 10134659209) (lf 10134659209)) (node (lf 12416639155) (lf 1117009263874179112) (lf 12416639155) (lf 12416639155)) (node (lf 14161600663) (lf 6124949611188743929864) (lf 14161600663) (lf 14161600663)) (node (lf 3260687) (lf 1044926383350136858) (lf 3260687) (lf 3260687))) (node (node (lf 2080595991) (lf 954868679756480523) (lf 2080595991) (lf 2080595991)) (node (lf 106115288670369) (lf 1053942375476805684) (lf 106115288670369) (lf 106115288670369)) (node (lf 1826975) (lf 7453376393276635529224) (lf 1826975) (lf 1826975)) (node (lf 3473723) (lf 936845490522554404) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1138821) (lf 3408201) (lf 7231916401692590342182) (lf 1138821)) (node (lf 10625756967207516225552) (lf 1053952273296474184) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 42336097181763) (lf 1035937872303685684) (lf 42336097181763) (lf 42336097181763)) (node (lf 1859683) (lf 828743704692031500) (lf 1859683) (lf 1859683))) (node (node (lf 1155085) (lf 3449251) (lf 1071964475802632260) (lf 1155085)) (node (lf 32438747504683) (lf 9150359765465805717532) (lf 32438747504683) (lf 32438747504683)) (node (lf 58829174317131) (lf 9150449853951027707962) (lf 58829174317131) (lf 58829174317131)) (node (lf 131407411962059) (lf 909804096448970764) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 7674638256168252833928) (lf 119856096297000) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1958063) (lf 109955995041832) (lf 1958063) (lf 1958063)) (node (lf 123709085573325) (lf 8486484175180238897236) (lf 123709085573325) (lf 123709085573325)) (node (lf 2105581) (lf 7453205264187376533526) (lf 2105581) (lf 2105581))) (node (node (lf 85232590957989897410068490) (lf 900819990360948790) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12685107371) (lf 7822239236948668891180) (lf 12685107371) (lf 12685107371)) (node (lf 1558295504352788506) (lf 6493947543058389352456) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3473693) (lf 114359544774682) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409359877) (lf 3539285) (lf 936856485773213734) (lf 1409359877)) (node (lf 1335331) (lf 1008922874092453972) (lf 1335331) (lf 1335331)) (node (lf 13758963909) (lf 1053965465221333044) (lf 13758963909) (lf 13758963909)) (node (lf 15638225061) (lf 6272586616372495335436) (lf 15638225061) (lf 15638225061))) (node (node (lf 112711552966797) (lf 85764591550475) (lf 936857587298123844) (lf 112711552966797)) (node (lf 129205167022243) (lf 8264961085922410414108) (lf 129205167022243) (lf 129205167022243)) (node (lf 8043708269824413548682) (lf 8634085135074296856634) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449960551) (lf 7305604288900155785236) (lf 7449960551) (lf 7449960551))) (node (node (lf 29139004465171) (lf 900814492534374444) (lf 29139004465171) (lf 29139004465171)) (node (lf 105564995961004) (lf 1053942375476805672) (lf 105564995961004) (lf 105564995961004)) (node (lf 6107586627) (lf 909801899371872264) (lf 6107586627) (lf 6107586627)) (node (lf 17249018049) (lf 936859783234404374) (lf 17249018049) (lf 17249018049))) (node (node (lf 18143888187405) (lf 1053942377423388726) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953542815) (lf 8265042159511796252716) (lf 12953542815) (lf 12953542815)) (node (lf 14832853205) (lf 738665111585325064) (lf 14832853205) (lf 14832853205)) (node (lf 3457321) (lf 936845490254118944) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11074183301) (lf 3342687) (lf 1044931881982099498) (lf 11074183301)) (node (lf 29139809902627) (lf 1035951066443415563) (lf 29139809902627) (lf 29139809902627)) (node (lf 113812943986883) (lf 8486367065097252634678) (lf 113812943986883) (lf 113812943986883)) (node (lf 61029808136231) (lf 7453205258689818394636) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1187979) (lf 954848891969896476) (lf 1187979) (lf 1187979)) (node (lf 97318390292645) (lf 7822320292945868685340) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713566560397) (lf 8265096213702441074752) (lf 112713566560397) (lf 112713566560397)) (node (lf 974965) (lf 6493992585651732906004) (lf 974965) (lf 974965))) (node (node (lf 1237015) (lf 100059182432267) (lf 1237015) (lf 1237015)) (node (lf 12550824083) (lf 981894675969933352) (lf 12550824083) (lf 12550824083)) (node (lf 12544308434414017740820) (lf 909820591069544490) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3227913) (lf 1044923084815204378) (lf 3227913) (lf 3227913))) (node (node (lf 103914386137229) (lf 981886982677020730) (lf 103914386137229) (lf 103914386137229)) (node (lf 175926222913568) (lf 8634085127377715462188) (lf 175926222913568) (lf 175926222913568)) (node (lf 1576312102422429726) (lf 7305703361494888349704) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3391797) (lf 828753601907441700) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9740205138888510980100) (lf 3539307) (lf 936856486444302384) (lf 9740205138888510980100)) (node (lf 100617059360931) (lf 837755296490520604) (lf 100617059360931) (lf 100617059360931)) (node (lf 128106595147973) (lf 8486457137089800208438) (lf 128106595147973) (lf 128106595147973)) (node (lf 1071983720075411622) (lf 7231916387398939181068) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1140957193) (lf 1116978478823964700) (lf 1140957193) (lf 1140957193)) (node (lf 1433647) (lf 8486511165991677591580) (lf 1433647) (lf 1433647)) (node (lf 6375989323) (lf 8265096218100487585864) (lf 6375989323) (lf 6375989323)) (node (lf 958549) (lf 909828289731313684) (lf 958549) (lf 958549))) (node (node (lf 12416376969) (lf 126450682724363) (lf 12416376969) (lf 12416376969)) (node (lf 101717107859607) (lf 1053965465221333032) (lf 101717107859607) (lf 101717107859607)) (node (lf 14094483606) (lf 5682263782215928414216) (lf 14094483606) (lf 14094483606)) (node (lf 3195157) (lf 7453250302382673575962) (lf 3195157) (lf 3195157))) (node (node (lf 1319071) (lf 1035933474257109003) (lf 1319071) (lf 1319071)) (node (lf 1597507) (lf 954865381221548084) (lf 1597507) (lf 1597507)) (node (lf 1585320401457315872) (lf 8191264170624869285896) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3375425) (lf 114361558663204) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 286725) (lf 3522881) (lf 936856485638996004) (lf 286725)) (node (lf 1302679) (lf 1116998270033264704) (lf 1302679) (lf 1302679)) (node (lf 13356277955) (lf 900825483422728244) (lf 13356277955) (lf 13356277955)) (node (lf 141302345490641) (lf 127557308579848) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 13490069641) (lf 3457393) (lf 936859784979234864) (lf 13490069641)) (node (lf 1035927981061849222) (lf 1008892084880736284) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107132035269) (lf 9150566945342316298294) (lf 128107132035269) (lf 128107132035269)) (node (lf 136355080093896) (lf 909828289194442764) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 3288604689) (lf 9328558120) (lf 3288604689) (lf 3288604689)) (node (lf 7449468971) (lf 819749693805658152) (lf 7449468971) (lf 7449468971)) (node (lf 14027448523) (lf 8634058121173113978952) (lf 14027448523) (lf 14027448523)) (node (lf 2039929) (lf 7453376399873705295892) (lf 2039929) (lf 2039929))) (node (node (lf 828750302433935496) (lf 136347495333895) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12953526455) (lf 864785690750517292) (lf 12953526455) (lf 12953526455)) (node (lf 66526426865737) (lf 7453151213295266594824) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227927) (lf 1044931880908357658) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335431) (lf 3342667) (lf 1044931881713664038) (lf 1335431)) (node (lf 10805813393) (lf 981896878013235276) (lf 10805813393) (lf 10805813393)) (node (lf 46734412128261) (lf 1117004865827602484) (lf 46734412128261) (lf 46734412128261)) (node (lf 7181459491) (lf 666609716570521612) (lf 7181459491) (lf 7181459491))) (node (node (lf 81000833945388945089052676) (lf 3219847) (lf 111063023157322) (lf 81000833945388945089052676)) (node (lf 90068884478223274941366282) (lf 954848888547082268) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99739700883462732043010058) (lf 8633977048683239768122) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1071986469458690218) (lf 127552744783884) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 10134659219) (lf 128651921014824) (lf 10134659219) (lf 10134659219)) (node (lf 4362477615) (lf 126450682724392) (lf 4362477615) (lf 4362477615)) (node (lf 123709085524113) (lf 9150621005030519259220) (lf 123709085524113) (lf 123709085524113)) (node (lf 1810621) (lf 1044926383081701398) (lf 1810621) (lf 1810621))) (node (node (lf 120409073885339) (lf 954863182198259723) (lf 120409073885339) (lf 120409073885339)) (node (lf 102816351084699) (lf 9150422824656682041388) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733373595) (lf 6125039683181291503624) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244321) (lf 936838893184253984) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630618117) (lf 3359067) (lf 936859784308146214) (lf 4630618117)) (node (lf 11208532131) (lf 1053958870366240852) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289221) (lf 7379535399074901999670) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906709669) (lf 7453178237092054122508) (lf 15906709669) (lf 15906709669))) (node (node (lf 7527046286980775231620) (lf 85765396856843) (lf 127557309071428) (lf 7527046286980775231620)) (node (lf 8633913991695749628042) (lf 7822257242551085383708) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1679437) (lf 7822320312737077985344) (lf 1679437) (lf 1679437)) (node (lf 131407411994799) (lf 6051252713483388846100) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 46732801122309) (lf 954857684640038923) (lf 46732801122309) (lf 46732801122309)) (node (lf 1466419) (lf 1008908577555300392) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 909804098395127820) (lf 14295916691) (lf 14295916691)) (node (lf 3227907) (lf 127553415872534) (lf 3227907) (lf 3227907))) (node (node (lf 88521223397525) (lf 1116992771199516683) (lf 88521223397525) (lf 88521223397525)) (node (lf 12550856879) (lf 9150503889449974857772) (lf 12550856879) (lf 12550856879)) (node (lf 15101304989) (lf 7305658325498614562824) (lf 15101304989) (lf 15101304989)) (node (lf 3309867) (lf 7453367399271520305184) (lf 3309867) (lf 3309867)))) (node (node (node (lf 188423) (lf 3539297) (lf 936859784576581674) (lf 188423)) (node (lf 10773096719422698307588) (lf 1117015860944044043) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15503777987) (lf 8043681236124437119030) (lf 15503777987) (lf 15503777987)) (node (lf 128108608643271) (lf 828752500785184780) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1302667) (lf 1008892084880637959) (lf 1302667) (lf 1302667)) (node (lf 130304007577765) (lf 9150485866255372320796) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323533) (lf 8486484164185122619456) (lf 130306155323533) (lf 130306155323533)) (node (lf 974931) (lf 7453232284685629177876) (lf 974931) (lf 974931))) (node (node (lf 10256632915856606773254) (lf 105557411659787) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1387172460461588500) (lf 981896874993221672) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 120960574963908) (lf 13960151157) (lf 120960574963908) (lf 120960574963908)) (node (lf 3195149) (lf 7453223280784909303834) (lf 3195149) (lf 3195149))) (node (node (lf 8117414157133615939724) (lf 1116994971229945914) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12953526433) (lf 864791188308672564) (lf 12953526433) (lf 12953526433)) (node (lf 15101321375) (lf 891813890416492552) (lf 15101321375) (lf 15101321375)) (node (lf 3359031) (lf 6494019616045590200356) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 286731) (lf 3342661) (lf 1044946175230820388) (lf 286731)) (node (lf 35736342749213) (lf 981894675969933323) (lf 35736342749213) (lf 35736342749213)) (node (lf 13624729795) (lf 1008911876090232884) (lf 13624729795) (lf 13624729795)) (node (lf 141302345375905) (lf 5534689831825006821388) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 221195) (lf 3359091) (lf 8781560002974881234992) (lf 221195)) (node (lf 22542605918217) (lf 6715389547731715719196) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044949476249747652) (lf 8634112154473037873206) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1630363545429098538) (lf 1071957875780075532) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 14026940557) (lf 105557411561483) (lf 14026940557) (lf 14026940557)) (node (lf 1450159) (lf 1008900880973791272) (lf 1450159) (lf 1450159)) (node (lf 13893198023) (lf 9150639012831959007304) (lf 13893198023) (lf 13893198023)) (node (lf 206716307144792) (lf 1044946174157078548) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 101165808402568) (lf 837769595309211702) (lf 101165808402568) (lf 101165808402568)) (node (lf 136352328261814) (lf 981879282806980652) (lf 136352328261814) (lf 136352328261814)) (node (lf 1549304248956297288) (lf 7453160220494521352200) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3162395) (lf 127555698114586) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597579) (lf 3490125) (lf 114361558679590) (lf 1597579)) (node (lf 123705863938193) (lf 1053954470104891403) (lf 123705863938193) (lf 123705863938193)) (node (lf 11953868503918561476612) (lf 1053958868151468084) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1859747) (lf 6272568601973985820684) (lf 1859747) (lf 1859747))) (node (node (lf 95117487743109) (lf 3441021) (lf 13960151128) (lf 95117487743109)) (node (lf 102816082665643) (lf 1053928081825628188) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410416455883) (lf 8043735281518988918842) (lf 120410416455883) (lf 120410416455883)) (node (lf 1941739) (lf 1044917586854330388) (lf 1941739) (lf 1941739))) (node (node (lf 10403111059) (lf 94561490010123) (lf 10403111059) (lf 10403111059)) (node (lf 4362477613) (lf 864791188308672552) (lf 4362477613) (lf 4362477613)) (node (lf 1008921229322190992) (lf 9150593986731289870426) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2105567) (lf 936845489583030294) (lf 2105567) (lf 2105567))) (node (node (lf 8043618172539944263818) (lf 981884783653765174) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12685107357) (lf 8043645201829859950636) (lf 12685107357) (lf 12685107357)) (node (lf 120410684874907) (lf 1044923083607244808) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162407) (lf 7453232291282698944544) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9463472261) (lf 3490139) (lf 8781559997477323096102) (lf 9463472261)) (node (lf 11476983971) (lf 1117009265149542484) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 8264979114614571089974) (lf 1630279) (lf 1630279)) (node (lf 129757943185572) (lf 8781343810401557757964) (lf 129757943185572) (lf 129757943185572))) (node (node (lf 647185) (lf 819740903416971292) (lf 127557309087814) (lf 647185)) (node (lf 24741897609229) (lf 7379562406379015110684) (lf 24741897609229) (lf 24741897609229)) (node (lf 1495237412451287052) (lf 8633977051981774651456) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16040911023) (lf 7231844334202947633172) (lf 16040911023) (lf 16040911023))) (node (node (lf 14295408787) (lf 1008900880973791243) (lf 14295408787) (lf 14295408787)) (node (lf 3959873587) (lf 954868679756480552) (lf 3959873587) (lf 3959873587)) (node (lf 14698569923) (lf 909815093511405600) (lf 14698569923) (lf 14698569923)) (node (lf 3416479) (lf 6272613645666841002010) (lf 3416479) (lf 3416479))) (node (node (lf 103914386186389) (lf 900822189384204346) (lf 103914386186389) (lf 103914386186389)) (node (lf 1499311) (lf 8634031084182186917932) (lf 1499311) (lf 1499311)) (node (lf 8265136760400524181660) (lf 1044926382142177288) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3440941) (lf 936859783905493024) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1237127) (lf 3457383) (lf 127554758049834) (lf 1237127)) (node (lf 1368103) (lf 1117019159478976523) (lf 1368103) (lf 1368103)) (node (lf 48933166964805) (lf 7822338321638029361206) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407143526599) (lf 7453232280287582666764) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1433735) (lf 1035913685531148316) (lf 1433735) (lf 1433735)) (node (lf 130303739076749) (lf 8486457122796149047324) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117504253868195217548) (lf 8634085138372831739968) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 679987) (lf 6494019607249497178132) (lf 679987) (lf 679987))) (node (node (lf 1499287) (lf 116553870114827) (lf 1499287) (lf 1499287)) (node (lf 1396180759362289702) (lf 1008922871206674472) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 120960574849172) (lf 5682227753418909384712) (lf 120960574849172) (lf 120960574849172)) (node (lf 3162383) (lf 828753601236353050) (lf 3162383) (lf 3162383))) (node (node (lf 2214846491) (lf 918839882200645643) (lf 2214846491) (lf 2214846491)) (node (lf 17248559265) (lf 981884780365135924) (lf 17248559265) (lf 17248559265)) (node (lf 14967070879) (lf 1071957875511640072) (lf 14967070879) (lf 14967070879)) (node (lf 3359035) (lf 828759099465662500) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548899) (lf 3260743) (lf 828755801064947750) (lf 548899)) (node (lf 10625612834976808796176) (lf 1008916274136809483) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15235375299) (lf 954873077803057204) (lf 15235375299) (lf 15235375299)) (node (lf 9445746397716005126304) (lf 6124985642184786214924) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 1269899) (lf 3375481) (lf 909834889216999492) (lf 1269899)) (node (lf 1333091880732508168) (lf 8264916049926136627228) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1044949476249731208) (lf 7822284280641524072506) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 131407546245323) (lf 7453376395475658784780) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 11879587985) (lf 116557292929064) (lf 11879587985) (lf 11879587985)) (node (lf 16040452267) (lf 100059182432296) (lf 16040452267) (lf 16040452267)) (node (lf 16040714439) (lf 9150593979034708475980) (lf 16040714439) (lf 16040714439)) (node (lf 16712007864) (lf 1044957169273520148) (lf 16712007864) (lf 16712007864))) (node (node (lf 50031738740763) (lf 900819985864507399) (lf 50031738740763) (lf 50031738740763)) (node (lf 172627285393434) (lf 7084369473998944649260) (lf 172627285393434) (lf 172627285393434)) (node (lf 1558297154224275530) (lf 6051225685288554807304) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293467) (lf 909811793030365210) (lf 3293467) (lf 3293467)))) (node (node (node (lf 7158066364012550996100) (lf 3424597) (lf 1071957877524906022) (lf 7158066364012550996100)) (node (lf 15101075617) (lf 981901276059746388) (lf 15101075617) (lf 15101075617)) (node (lf 13758931139) (lf 1053962166686400564) (lf 13758931139) (lf 13758931139)) (node (lf 15772442819) (lf 5903651734897633214476) (lf 15772442819) (lf 15772442819))) (node (node (lf 95118293049477) (lf 3383707) (lf 15570763864) (lf 95118293049477)) (node (lf 129205167038635) (lf 7379517370382741323804) (lf 129205167038635) (lf 129205167038635)) (node (lf 129207314784459) (lf 8265123232001670463546) (lf 129207314784459) (lf 129207314784459)) (node (lf 1941677) (lf 6493947549655459119124) (lf 1941677) (lf 1941677))) (node (node (lf 14161240211) (lf 837764092583575563) (lf 14161240211) (lf 14161240211)) (node (lf 106114751783085) (lf 981884780365135912) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107603027) (lf 9150621011627589025888) (lf 6107603027) (lf 6107603027)) (node (lf 2105569) (lf 7453367393773962166294) (lf 2105569) (lf 2105569))) (node (node (lf 18143888236565) (lf 1035927978913873974) (lf 18143888236565) (lf 18143888236565)) (node (lf 864795044787617948) (lf 9150449846254446313516) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 990912328639266970) (lf 7305649318299359805448) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326247) (lf 7453250305681208459296) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000375941) (lf 3244383) (lf 1071984265803972646) (lf 10000375941)) (node (lf 15235113123) (lf 1117012562409111563) (lf 15235113123) (lf 15235113123)) (node (lf 12027736542807803314182) (lf 7822284278442500816950) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892455) (lf 828750301761896460) (lf 1892455) (lf 1892455))) (node (node (lf 385031) (lf 864776894657298443) (lf 15570960472) (lf 385031)) (node (lf 1351106279510458380) (lf 8486367050803601473564) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 130306155323595) (lf 8486421113790339317824) (lf 130306155323595) (lf 130306155323595)) (node (lf 24696963120) (lf 720657310145576980) (lf 24696963120) (lf 24696963120))) (node (node (lf 14295408773) (lf 1116987273641295883) (lf 14295408773) (lf 14295408773)) (node (lf 12282388643) (lf 1053947873035026472) (lf 12282388643) (lf 12282388643)) (node (lf 48933972254741) (lf 909818392046288934) (lf 48933972254741) (lf 48933972254741)) (node (lf 3383707) (lf 7453205266386399789082) (lf 3383707) (lf 3383707))) (node (node (lf 88521223348365) (lf 954865381221548043) (lf 88521223348365) (lf 88521223348365)) (node (lf 21475369008) (lf 8634058105779951190060) (lf 21475369008) (lf 21475369008)) (node (lf 12913153249393756454942) (lf 1044928581165465608) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244337) (lf 114359947427872) (lf 3244337) (lf 3244337)))) (node (node (node (lf 40134925950981) (lf 3441003) (lf 127555698294832) (lf 40134925950981)) (node (lf 88859811084653856798556166) (lf 774704900767809564) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1477229061188665412) (lf 9150503894947532996662) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 1071984270166999238) (lf 7453250294686092181516) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 1695919) (lf 1116978477548142599) (lf 1695919) (lf 1695919)) (node (lf 8707709976289488486540) (lf 8486484144393913319452) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898083468) (lf 8265060189303468556360) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1728691) (lf 936845489448812564) (lf 1728691) (lf 1728691))) (node (node (lf 12416376981) (lf 119856096297012) (lf 12416376981) (lf 12416376981)) (node (lf 101717107957927) (lf 1008926169741606952) (lf 101717107957927) (lf 101717107957927)) (node (lf 14966907031) (lf 6493884492663606050824) (lf 14966907031) (lf 14966907031)) (node (lf 3293455) (lf 6494019610548032061466) (lf 3293455) (lf 3293455))) (node (node (lf 6375596059) (lf 981890277923356683) (lf 6375596059) (lf 6375596059)) (node (lf 141300197695665) (lf 1116992771199516724) (lf 141300197695665) (lf 141300197695665)) (node (lf 1843297) (lf 936857583271591944) (lf 1843297) (lf 1843297)) (node (lf 3506491) (lf 792723700276658212) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204357) (lf 3490121) (lf 7305703377987562766374) (lf 1204357)) (node (lf 10805829789) (lf 1117002666804314119) (lf 10805829789) (lf 10805829789)) (node (lf 46734143692867) (lf 1053952271081603124) (lf 46734143692867) (lf 46734143692867)) (node (lf 7181492323) (lf 7231790286609372577804) (lf 7181492323) (lf 7181492323))) (node (node (lf 24740957921293) (lf 3473785) (lf 909835988728627270) (lf 24740957921293)) (node (lf 32438613270563) (lf 819740897712701468) (lf 32438613270563) (lf 32438613270563)) (node (lf 50032947060803) (lf 7527172404258653405242) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407411962027) (lf 8191264172823892541452) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1204243) (lf 123154362794024) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 112155286732840) (lf 1450033) (lf 1450033)) (node (lf 123709085573321) (lf 9150566961834990714964) (lf 123709085573321) (lf 123709085573321)) (node (lf 2105565) (lf 7453223278585886048278) (lf 2105565) (lf 2105565))) (node (node (lf 102815008792731) (lf 918834388602028086) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685107355) (lf 8043600165833586163756) (lf 12685107355) (lf 12685107355)) (node (lf 12765570287405265141786) (lf 7453178234893030866952) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3490077) (lf 6125057710773940551712) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483101701) (lf 3178841) (lf 882796792335859750) (lf 2483101701)) (node (lf 2617548835) (lf 1035944471588290644) (lf 2617548835) (lf 2617548835)) (node (lf 14295834821) (lf 1117015860944044084) (lf 14295834821) (lf 14295834821)) (node (lf 15906660549) (lf 6493947545257412608012) (lf 15906660549) (lf 15906660549))) (node (node (lf 6346382602072256233604) (lf 85771235426332) (lf 936859786321412164) (lf 6346382602072256233604)) (node (lf 6862972516324592599178) (lf 8633895967397272535068) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8634004080183119200394) (lf 9150593969139103825978) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449960495) (lf 7453178241490100633620) (lf 7449960495) (lf 7449960495))) (node (node (lf 46731190509587) (lf 900814488306286603) (lf 46731190509587) (lf 46731190509587)) (node (lf 97318457409680) (lf 1116992771199516712) (lf 97318457409680) (lf 97318457409680)) (node (lf 6107586579) (lf 666609718516678668) (lf 6107586579) (lf 6107586579)) (node (lf 17248821441) (lf 1044946174291296278) (lf 17248821441) (lf 17248821441))) (node (node (lf 1279039888305635348) (lf 1053942375476805643) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1581243) (lf 9150485875051465343020) (lf 1581243) (lf 1581243)) (node (lf 14832853197) (lf 1044925282630533128) (lf 14832853197) (lf 14832853197)) (node (lf 3162411) (lf 1044931881311010848) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221666949) (lf 3408225) (lf 909828291207708714) (lf 13221666949)) (node (lf 29140078338083) (lf 1035951068926492768) (lf 29140078338083) (lf 29140078338083)) (node (lf 13490512067) (lf 8633941017687197483062) (lf 13490512067) (lf 13490512067)) (node (lf 13208400242012121219142) (lf 936836692818788364) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1187975) (lf 954848888546885643) (lf 1187975) (lf 1187975)) (node (lf 97318390292621) (lf 8043681221830785957916) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301381) (lf 8486457142587358347328) (lf 121510062301381) (lf 121510062301381)) (node (lf 958563) (lf 7453223277486374420500) (lf 958563) (lf 958563))) (node (node (lf 10256632915856606773254) (lf 100064886702132) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 837769598262853778) (lf 1008916274136809512) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12544308436063486509076) (lf 909823889604427824) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3260681) (lf 6125057707475405668378) (lf 3260681) (lf 3260681))) (node (node (lf 121506572181645) (lf 1008908580441292858) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953559225) (lf 9150593961442522431532) (lf 12953559225) (lf 12953559225)) (node (lf 15101321435) (lf 7453277314084833198088) (lf 15101321435) (lf 15101321435)) (node (lf 3424565) (lf 7305658340891777351716) (lf 3424565) (lf 3424565)))) (node (node (node (lf 79791760605864921497911300) (lf 3285391) (lf 882802289893998640) (lf 79791760605864921497911300)) (node (lf 127005875298467) (lf 864776894657396764) (lf 127005875298467) (lf 127005875298467)) (node (lf 110514274869385) (lf 8634031089679745056822) (lf 110514274869385) (lf 110514274869385)) (node (lf 16712016103) (lf 7453277316283856453644) (lf 16712016103) (lf 16712016103))) (node (node (lf 2214731789) (lf 94560953106443) (lf 2214731789) (lf 2214731789)) (node (lf 3288719403) (lf 8634085118581622439964) (lf 3288719403) (lf 3288719403)) (node (lf 7449731147) (lf 8634031099575349706824) (lf 7449731147) (lf 7449731147)) (node (lf 958517) (lf 114361558532116) (lf 958517) (lf 958517))) (node (node (lf 10805747849) (lf 126453166161972) (lf 10805747849) (lf 10805747849)) (node (lf 12282388647) (lf 1117015860944044072) (lf 12282388647) (lf 12282388647)) (node (lf 14899789974) (lf 5903624711100845686792) (lf 14899789974) (lf 14899789974)) (node (lf 3227925) (lf 936842191316533274) (lf 3227925) (lf 3227925))) (node (node (lf 14966595743) (lf 1035933476740448320) (lf 14966595743) (lf 14966595743)) (node (lf 4765294659) (lf 981886979388424244) (lf 4765294659) (lf 4765294659)) (node (lf 193520556818464) (lf 1044946173351772168) (lf 193520556818464) (lf 193520556818464)) (node (lf 3408193) (lf 101166076330020) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 548869) (lf 3547567) (lf 936857585150640164) (lf 548869)) (node (lf 14966579351) (lf 918844284475113544) (lf 14966579351) (lf 14966579351)) (node (lf 13624713411) (lf 918839882200645684) (lf 13624713411) (lf 13624713411)) (node (lf 123710025113761) (lf 1071971069651173384) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 900799099506311300) (lf 3482023) (lf 909823887658270768) (lf 900799099506311300)) (node (lf 1035927981531652230) (lf 1035913683047612444) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912455598217) (lf 8486511180285328752694) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925227) (lf 114361558466572) (lf 1925227) (lf 1925227))) (node (node (lf 9731940489) (lf 100059182333963) (lf 9731940489) (lf 9731940489)) (node (lf 7449468967) (lf 900814488306286632) (lf 7449468967) (lf 7449468967)) (node (lf 14027448519) (lf 9150566955237920948296) (lf 14027448519) (lf 14027448519)) (node (lf 1693419988264583256) (lf 936857584076898324) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 87970997764232) (lf 136348502523956) (lf 87970997764232) (lf 87970997764232)) (node (lf 136902151184567) (lf 900814488306352172) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526963769417) (lf 936830095480487944) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277079) (lf 909828290133966874) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597575) (lf 3375437) (lf 882806693175001126) (lf 1597575)) (node (lf 12953329821) (lf 981896874993221643) (lf 12953329821) (lf 12953329821)) (node (lf 97926090784102505085681668) (lf 981901273039798324) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892579) (lf 8191020978444014092300) (lf 1892579) (lf 1892579))) (node (node (lf 81000834017446539126980612) (lf 3375485) (lf 999910180299456586) (lf 81000834017446539126980612)) (node (lf 90068884532267570048622602) (lf 981870486713958428) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 99740291179273090748661770) (lf 9150485882748046737466) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1071986469458493610) (lf 6493929535256949604372) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10403094675) (lf 136348502523944) (lf 10403094675) (lf 10403094675)) (node (lf 35737416605737) (lf 128649974415400) (lf 35737416605737) (lf 35737416605737)) (node (lf 1008921229322191048) (lf 9150639019429028773972) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 140753327849660) (lf 7453250300183650320406) (lf 140753327849660) (lf 140753327849660))) (node (node (lf 120409073868947) (lf 954863185889493046) (lf 120409073868947) (lf 120409073868947)) (node (lf 846779546229620890) (lf 7379562415175108132908) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122610245066955) (lf 6493974564656153624584) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277089) (lf 1044925284241145888) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2483200005) (lf 3391835) (lf 909818390100131878) (lf 2483200005)) (node (lf 11476967587) (lf 1117009263874179079) (lf 11476967587) (lf 11476967587)) (node (lf 13758931077) (lf 7527109351664846848054) (lf 13758931077) (lf 13758931077)) (node (lf 15637979301) (lf 936833394283855884) (lf 15637979301) (lf 15637979301))) (node (node (lf 139275) (lf 85771235524636) (lf 1071971073677705284) (lf 139275)) (node (lf 1417261) (lf 8043618171436002656284) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 8043681241621995257920) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943823) (lf 6125039689778361270292) (lf 16040943823) (lf 16040943823))) (node (node (lf 10182836931262867980292) (lf 954857688331354156) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3691421747) (lf 1116994970222805032) (lf 3691421747) (lf 3691421747)) (node (lf 1794259) (lf 114358605488140) (lf 1794259) (lf 1794259)) (node (lf 3252619) (lf 1044957169407737878) (lf 3252619) (lf 3252619))) (node (node (lf 88521223397517) (lf 1116992772475125814) (lf 88521223397517) (lf 88521223397517)) (node (lf 1532087) (lf 8043735273822407524396) (lf 1532087) (lf 1532087)) (node (lf 14832804045) (lf 7453232278088559411208) (lf 14832804045) (lf 14832804045)) (node (lf 3326251) (lf 936856485370560544) (lf 3326251) (lf 3326251)))) (node (node (node (lf 319495) (lf 3359079) (lf 909820589123387434) (lf 319495)) (node (lf 11611185315) (lf 1117015862219309152) (lf 11611185315) (lf 11611185315)) (node (lf 15503843527) (lf 8265042165009354391606) (lf 15503843527) (lf 15503843527)) (node (lf 131407277777095) (lf 7453223273088327909388) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1433739) (lf 1008892084880637963) (lf 1433739) (lf 1433739)) (node (lf 103915728511117) (lf 8633995046589074866204) (lf 103915728511117) (lf 103915728511117)) (node (lf 121509793800333) (lf 8634058116775067467840) (lf 121509793800333) (lf 121509793800333)) (node (lf 974899) (lf 936839991890591764) (lf 974899) (lf 974899))) (node (node (lf 12282159251) (lf 105562444922932) (lf 12282159251) (lf 12282159251)) (node (lf 1499191) (lf 1008918473160097832) (lf 1499191) (lf 1499191)) (node (lf 120960574963860) (lf 114362766237770) (lf 120960574963860) (lf 120960574963860)) (node (lf 3244301) (lf 738675007189975066) (lf 3244301) (lf 3244301))) (node (node (lf 8117414155484147122316) (lf 1116994970222805003) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17248559289) (lf 900819985864507444) (lf 17248559289) (lf 17248559289)) (node (lf 15101321423) (lf 909828288926007304) (lf 15101321423) (lf 15101321423)) (node (lf 3408183) (lf 828755800930730020) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548875) (lf 3162439) (lf 114360215863332) (lf 548875)) (node (lf 53330676293663) (lf 981894679258415176) (lf 53330676293663) (lf 53330676293663)) (node (lf 14161600707) (lf 1035933474257109044) (lf 14161600707) (lf 14161600707)) (node (lf 1153045214564942032) (lf 5682263784414951669772) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 352267) (lf 3391859) (lf 114361021169712) (lf 352267)) (node (lf 26940786663433) (lf 7084324429206577840156) (lf 26940786663433) (lf 26940786663433)) (node (lf 936859236700815496) (lf 9150620988537844842550) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1630363545428901930) (lf 7453367388276404027404) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 10805715081) (lf 109960223064104) (lf 10805715081) (lf 10805715081)) (node (lf 16040468655) (lf 1035922479140667432) (lf 16040468655) (lf 16040468655)) (node (lf 14966972619) (lf 8634031101774372962380) (lf 14966972619) (lf 14966972619)) (node (lf 141303956185273) (lf 114359142121492) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 101165808386184) (lf 837769590141796363) (lf 101165808386184) (lf 101165808386184)) (node (lf 1531963) (lf 1008900880973856812) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 936831194992132104) (lf 1794139) (lf 1794139)) (node (lf 3195163) (lf 7453367395972985421850) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335443) (lf 3539277) (lf 101166210547750) (lf 1335443)) (node (lf 123708011454621) (lf 1053954472319729740) (lf 123708011454621) (lf 123708011454621)) (node (lf 117111478853827) (lf 1117009263874179124) (lf 117111478853827) (lf 117111478853827)) (node (lf 15772475619) (lf 7453160222693544607756) (lf 15772475619) (lf 15772475619))) (node (node (lf 95118293082253) (lf 3473789) (lf 122059750834270) (lf 95118293082253)) (node (lf 129204361732267) (lf 1116978477548339228) (lf 129204361732267) (lf 129204361732267)) (node (lf 129206509478091) (lf 8265096210403906191418) (lf 129206509478091) (lf 129206509478091)) (node (lf 15906726093) (lf 6051225691885624573972) (lf 15906726093) (lf 15906726093))) (node (node (lf 12013723795) (lf 94567328546860) (lf 12013723795) (lf 12013723795)) (node (lf 3288702993) (lf 900819985864507432) (lf 3288702993) (lf 3288702993)) (node (lf 1008921229322158224) (lf 9150621008329054142554) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1958111) (lf 1044931880639922198) (lf 1958111) (lf 1958111))) (node (node (lf 8043618171440365453450) (lf 1008906381149601846) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953559213) (lf 8265006130714777223212) (lf 12953559213) (lf 12953559213)) (node (lf 999920078253867210) (lf 6272631650169745866760) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3211559) (lf 936839992695898144) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000343173) (lf 3539291) (lf 114360350081062) (lf 10000343173)) (node (lf 12013854883) (lf 1035947767908483083) (lf 12013854883) (lf 12013854883)) (node (lf 56630151028807) (lf 9150422830154240180278) (lf 56630151028807) (lf 56630151028807)) (node (lf 127558517031076) (lf 6051252709085342334988) (lf 127558517031076) (lf 127558517031076))) (node (node (lf 253963) (lf 837755301658050588) (lf 114362766000202) (lf 253963)) (node (lf 26941055082509) (lf 7822284264148849655836) (lf 26941055082509) (lf 26941055082509)) (node (lf 182524098150412) (lf 9150485886046581620800) (lf 182524098150412) (lf 182524098150412)) (node (lf 1076488969238724782) (lf 7305631310497920057364) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 117108525670547) (lf 1008900883859898412) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959840803) (lf 981890277923356712) (lf 3959840803) (lf 3959840803)) (node (lf 14698569875) (lf 909817292534661156) (lf 14698569875) (lf 14698569875)) (node (lf 3449251) (lf 828750302701420570) (lf 3449251) (lf 3449251))) (node (node (lf 121506572230805) (lf 918836587625283642) (lf 121506572230805) (lf 121506572230805)) (node (lf 1499295) (lf 9150539918246993887276) (lf 1499295) (lf 1499295)) (node (lf 1826911) (lf 6494019600652427411464) (lf 1826911) (lf 1826911)) (node (lf 3457325) (lf 8191264183819008819232) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1368199) (lf 3539303) (lf 909828291610361904) (lf 1368199)) (node (lf 56628540153895) (lf 1117019160754192486) (lf 56628540153895) (lf 56628540153895)) (node (lf 40136939708425) (lf 8043699250522946633782) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407143526567) (lf 747674509863337996) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695879) (lf 1053928083772227612) (lf 1695879) (lf 1695879)) (node (lf 6936768500368374268044) (lf 8634031075386093895708) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707800064226900869260) (lf 9150593972437638709312) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13651122103079349665842) (lf 7453250299084138692628) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 12282159251) (lf 116557561364532) (lf 12282159251) (lf 12282159251)) (node (lf 1396180759362289686) (lf 1035944469373550632) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 14967005383) (lf 5903588682303826657288) (lf 14967005383) (lf 14967005383)) (node (lf 3211535) (lf 7453232287984164061210) (lf 3211535) (lf 3211535))) (node (node (lf 2214846487) (lf 918839886428602432) (lf 2214846487) (lf 2214846487)) (node (lf 106115557171377) (lf 1008906378532012084) (lf 106115557171377) (lf 106115557171377)) (node (lf 14967070927) (lf 7453367386077380771848) (lf 14967070927) (lf 14967070927)) (node (lf 3391803) (lf 7305703376888051138596) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 7453250308979743342630) (lf 77978150488493595035746308)) (node (lf 10625756950164884652048) (lf 1035937874518523976) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8338874188302428700867) (lf 981894675969933364) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1153045214564843680) (lf 6272559594774731063308) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 1400971) (lf 3408249) (lf 114362364133444) (lf 1400971)) (node (lf 1400875) (lf 8486276978811053899804) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 8043645209526441345082) (lf 1663051) (lf 1663051)) (node (lf 131407546245291) (lf 936857583540027404) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 14027071633) (lf 116553870016523) (lf 14027071633) (lf 14027071633)) (node (lf 1433767) (lf 102258474123304) (lf 1433767) (lf 1433767)) (node (lf 16040845519) (lf 9150621000632472748108) (lf 16040845519) (lf 16040845519)) (node (lf 140754200363192) (lf 6272586621870053474326) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 85231410240267290920763402) (lf 900819990092513334) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 172627285327898) (lf 7379517379178834346028) (lf 172627285327898) (lf 172627285327898)) (node (lf 1558297154224275482) (lf 6125012661583527231496) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3375389) (lf 8191264180520473935898) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1089541) (lf 3473749) (lf 7305793449980110340134) (lf 1089541)) (node (lf 123708011454609) (lf 981901273039798283) (lf 123708011454609) (lf 123708011454609)) (node (lf 14295802051) (lf 1117012562409111604) (lf 14295802051) (lf 14295802051)) (node (lf 15772442787) (lf 6051225687487578062860) (lf 15772442787) (lf 15772442787))) (node (node (lf 112710479093893) (lf 85771235328007) (lf 127558248497246) (lf 112710479093893)) (node (lf 102816082649251) (lf 7822239228152575868956) (lf 102816082649251) (lf 102816082649251)) (node (lf 129206509461699) (lf 9150566947541339553850) (lf 129206509461699) (lf 129206509461699)) (node (lf 15906480301) (lf 828747003763834900) (lf 15906480301) (lf 15906480301))) (node (node (lf 7748434236364146507923) (lf 864785690750451723) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751766673) (lf 1008906378532012072) (lf 106114751766673) (lf 106114751766673)) (node (lf 5704933443) (lf 9150639026026098540640) (lf 5704933443) (lf 5704933443)) (node (lf 2105537) (lf 936856484699471894) (lf 2105537) (lf 2105537))) (node (node (lf 18143888236557) (lf 1035927976698888203) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953542839) (lf 7822320301741961707564) (lf 12953542839) (lf 12953542839)) (node (lf 999919527894007962) (lf 7453223270889304653832) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3408169) (lf 7231916398394055458848) (lf 3408169) (lf 3408169)))) (node (node (node (lf 11074117765) (lf 3277151) (lf 828759099868315690) (lf 11074117765)) (node (lf 8338730055520019054755) (lf 1117012563684425818) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736546106405347334) (lf 8043645207327418089526) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 61029808365607) (lf 7231844329804901122060) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 647199) (lf 864776899690758172) (lf 130855843250264) (lf 647199)) (node (lf 1351104630041640972) (lf 8633941003393546321948) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114912724082829) (lf 9150503900445091135552) (lf 114912724082829) (lf 114912724082829)) (node (lf 24696963120) (lf 6125057704176870785044) (lf 24696963120) (lf 24696963120))) (node (node (lf 117108525670533) (lf 1116987274916986924) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282388627) (lf 1116998268757737512) (lf 12282388627) (lf 12282388627)) (node (lf 12544308436063486623812) (lf 114360350318630) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3178761) (lf 936836693758312474) (lf 3178761) (lf 3178761))) (node (node (lf 103914654638221) (lf 954865384912748602) (lf 103914654638221) (lf 103914654638221)) (node (lf 21475368992) (lf 9150566939844758159404) (lf 21475368992) (lf 21475368992)) (node (lf 1576312652513886238) (lf 828759097586614280) (lf 1576312652513886238) (lf 1576312652513886238)) (node (lf 3309873) (lf 127554086961184) (lf 3309873) (lf 3309873)))) (node (node (node (lf 40134926016521) (lf 3457387) (lf 7305793455477668479024) (lf 40134926016521)) (node (lf 88859811120685952419553286) (lf 85765396955164) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1477229061188648968) (lf 8043735279319965663286) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 1071984270166999206) (lf 1044928581433901068) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 7600842271574581133446) (lf 1116978478555529244) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8707709974640019669132) (lf 8634058096983858167836) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1695823) (lf 9150503904843137646664) (lf 1695823) (lf 1695823)) (node (lf 15168323762) (lf 792714904183635988) (lf 15168323762) (lf 15168323762))) (node (node (lf 10805764233) (lf 123154631229492) (lf 10805764233) (lf 10805764233)) (node (lf 12416639143) (lf 1117012562409111592) (lf 12416639143) (lf 12416639143)) (node (lf 14899888326) (lf 7453115184498247565320) (lf 14899888326) (lf 14899888326)) (node (lf 3326223) (lf 828755800259641370) (lf 3326223) (lf 3326223))) (node (node (lf 6375596055) (lf 981890281211904064) (lf 6375596055) (lf 6375596055)) (node (lf 141300197630113) (lf 864793387331960884) (lf 141300197630113) (lf 141300197630113)) (node (lf 53332690018337) (lf 936859782294880264) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522875) (lf 1044931881579446308) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335429) (lf 3162443) (lf 7453277330577507614758) (lf 1335429)) (node (lf 123705863954589) (lf 1117002667811340360) (lf 123705863954589) (lf 123705863954589)) (node (lf 46734412128323) (lf 1117002666804314164) (lf 46734412128323) (lf 46734412128323)) (node (lf 6913024067) (lf 7305577262904345001996) (lf 6913024067) (lf 6913024067))) (node (node (lf 24740957888517) (lf 3506553) (lf 114362498351174) (lf 24740957888517)) (node (lf 58826892337187) (lf 837755296490618908) (lf 58826892337187) (lf 58826892337187)) (node (lf 58829979623499) (lf 7822320309438543102010) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411765419) (lf 1044946173620207628) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1543675923) (lf 123151745089547) (lf 1543675923) (lf 1543675923)) (node (lf 35737416622125) (lf 116553870114856) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709085556937) (lf 8486511196778003169364) (lf 123709085556937) (lf 123709085556937)) (node (lf 2105533) (lf 828753600967917590) (lf 2105533) (lf 2105533))) (node (node (lf 120407194837147) (lf 918834384642424843) (lf 120407194837147) (lf 120407194837147)) (node (lf 12550824107) (lf 8264961094718503436332) (lf 12550824107) (lf 12550824107)) (node (lf 122610379350219) (lf 936833394015420424) (lf 122610379350219) (lf 122610379350219)) (node (lf 3522845) (lf 6272631663363885400096) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630585349) (lf 3227993) (lf 7453376409769309945894) (lf 4630585349)) (node (lf 2885984291) (lf 1035944469373550603) (lf 2885984291) (lf 2885984291)) (node (lf 117111478853765) (lf 1117019159478976564) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906660517) (lf 828747003226963980) (lf 15906660517) (lf 15906660517))) (node (node (lf 7526974222789667537028) (lf 774704900767711243) (lf 1044946177378304068) (lf 7526974222789667537028)) (node (lf 8633859947400709554314) (lf 9150404801462079504412) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8634058124478226456714) (lf 9150620990736868098106) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 7449927759) (lf 936833394820726804) (lf 7449927759) (lf 7449927759))) (node (node (lf 46732801122323) (lf 900814492802809900) (lf 46732801122323) (lf 46732801122323)) (node (lf 864788446912544912) (lf 900822184887795752) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1745107) (lf 747674511809495052) (lf 1745107) (lf 1745107)) (node (lf 3162371) (lf 114359276339222) (lf 3162371) (lf 3162371))) (node (node (lf 1279039888305635340) (lf 1053942377691824182) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1581239) (lf 7822338316140471222316) (lf 1581239) (lf 1581239)) (node (lf 14832853149) (lf 6272640657369000624136) (lf 14832853149) (lf 14832853149)) (node (lf 3195179) (lf 909828290536620064) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221798021) (lf 3440993) (lf 114361558712362) (lf 13221798021)) (node (lf 29140078370853) (lf 1053965467436007520) (lf 29140078370853) (lf 29140078370853)) (node (lf 13893181639) (lf 9150449851752004452406) (lf 13893181639) (lf 13893181639)) (node (lf 13208400242012121219110) (lf 720652912099065868) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1302673) (lf 954848892238331932) (lf 1302673) (lf 1302673)) (node (lf 95119232770189) (lf 8265042150715703230492) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323589) (lf 8634031095177303195712) (lf 130306155323589) (lf 130306155323589)) (node (lf 958547) (lf 936838892378947604) (lf 958547) (lf 958547))) (node (node (lf 1252017190627065862) (lf 102263641554996) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1387172460461703204) (lf 1035937872303685672) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 121510330785989) (lf 114361021407280) (lf 121510330785989) (lf 121510330785989)) (node (lf 3293449) (lf 6272631660065350516762) (lf 3293449) (lf 3293449))) (node (node (lf 6936696433977169445004) (lf 1035930175722176523) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12953559217) (lf 9150620983040286703660) (lf 12953559217) (lf 12953559217)) (node (lf 15101321435) (lf 936845488643506184) (lf 15101321435) (lf 15101321435)) (node (lf 3473717) (lf 7453232293481722200100) (lf 3473717) (lf 3473717)))) (node (node (node (lf 9740205152082650513412) (lf 3375473) (lf 7453376415266868084784) (lf 9740205152082650513412)) (node (lf 127005875364007) (lf 900805692213231644) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107132035271) (lf 9150539923744552026166) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257865) (lf 1044931879968833548) (lf 15638257865) (lf 15638257865))) (node (node (lf 3288473613) (lf 94567328481320) (lf 3288473613) (lf 3288473613)) (node (lf 3288719399) (lf 9150593952646429409308) (lf 3288719399) (lf 3288719399)) (node (lf 6375989319) (lf 9150539933640156676168) (lf 6375989319) (lf 6375989319)) (node (lf 8121147495) (lf 127555698065428) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416458901) (lf 128651921014836) (lf 12416458901) (lf 12416458901)) (node (lf 12282388631) (lf 1117019159478976552) (lf 12282388631) (lf 12282388631)) (node (lf 122059885166742) (lf 6051198663690790535176) (lf 122059885166742) (lf 122059885166742)) (node (lf 3277077) (lf 765696604954247194) (lf 3277077) (lf 3277077))) (node (node (lf 10671579287) (lf 1053947875249963072) (lf 10671579287) (lf 10671579287)) (node (lf 5033730115) (lf 1008908577555300404) (lf 5033730115) (lf 5033730115)) (node (lf 193520556769312) (lf 8781559980984648679432) (lf 193520556769312) (lf 193520556769312)) (node (lf 3440961) (lf 127555698196516) (lf 3440961) (lf 3440961)))))))
set_option maxRecDepth 524288 in
private def p39849 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49864088821914a208292fc097061203da25fc099097d1db603180d90eda228c3ab807d000a4692261c09909854976037830b01ed496e07180f5067949661548011032d495e01c80a6a4ab038c1a05253a3fa1f023b8c0d90ee247f403e47778eee0362928c2c70679057e031815ea49f04940ac524d81be03c419e524b8d1212aa90cc76d01b146968d28274911f22ac44786ee8f67028c90c87b2a493018c146803d00f1491e8fe87d4a3bf018c03d91c7a38e1d5a8d7c4e10a512166080828f05fe018c8ef88590f6609cc0088005235d477e031875f0f12477a922c0df01e20d02921c3d3058e0ce2920d1cd067148fe3c28790a37b005c06c91bd0e851f1642c87c4a37f025c8df523d81ea14ba91dc24705e920663fc8818a4730f8c1a051d7a3ae036291bc05705be48d6123826a8edf1dbc06c523382160ce2918c1b3042948be8ff8214a3a309148e8522d80c603ec051807b245747f43b3519980de4662151c08f054548a614987bb1139489e18682f0a44b0c9c1ed47ef91561fba911c063020207bc10a815d24431e143d2521f90fa1f0a90ec1150681486e3e2921990b21daa90bc0f90681485608582e30671484e1858340a3e7024c08582e323e5484611a8618a41f22643ff520d85c60cf2905c30b0501482638488a98e32225c45588a8a40f1f7c3ddc8870f7546661859198a36346c43e048479156211a3f6c33107a91d563aa87ec9133226c44c47758eea0362419c8ab10651f4e37e834906c11ef63de87d3066548161a4835ea33b04248ce477b8ef622943ac52038a1603da3a5c1070e9547e637e834923f11efe15280d9237a1efa900c8a30f7947fe3d291fd91261d6a8fac067051e47d28fdc06502bd05960328164a3f30d7c8b98394a3ef22d43f651838dfa0d7c8c18708a3eb00ec03c4765914a1d9287dc6ef0e3243ec44651f380ae02f28f8c08f00ce090c8f182a523df1ebc8f6c8a50f7d47ae03391e2a3d307b40db80d9014a475e3b688a30ec51d2e049804d01791d063d687b30e821d2c3ab881723ad479e3b880d8a3af475c03e48139126204a8f2c7b310b2205a8f1c24304e947862018458a3bf01e4001815ca3bb014489051db8132476628280f68e8f1d1c06c478591261e123a3c78511261dc20b2c0d90ee21d1c3c281648faf1d2c3eb51d7800e114a8cec09303aa46728eac8a30f0146d603291b4a3a701e48cfc0d9233e1d5a8e8c31700de0ddc14051cf90fa1e4a8e6c3d3042946ae8d587aca39707cc0ae51c9862e0e0a8e3c7410f02057a8e2c8a30f59470e452878ea383025c18991bf848e0b12407c8a3101d46f6452876ea3771e8410b51b987a613dc10a80d9233e1e820d6c095035946de06f8338a36b048c8d9c0d90ee246c63a3878502bd1e1e3c3887d0f6146be0ae8079235b1e048d5c8a30ead46a6452877aa347025c8d1512b813244aa8d3c74b0f6521ce4558872a34b1ecc06c874b0ee9468e18982c0836302540d851a1848609ca0d8c12d0361467e451876ca33b015405e519b80de0c5c8ccc2450501465e0378317048a0a0a442c6d30ea31d444425195804200cc135510f80a6443a453c8a70e31464e04a81b0a323161c8a5518f88721fae2e385648ea71d4c3f55173a2e61fb28c6c24f04a21bda340c6810e21462e0b68382a31302c427a5187832606f28c2c5cf0bf1457e8af87eca307225c3edc8ab0fb51d3e44c874f0ffe0f528bdc7190bfa45ec45451818e760e1c389517f90060f5a3fdd12d00691d563aa87fb07ad45f63fd87e5916a1f928bdc8ab10b945e610883d6a2ef14fc8bac5c902a6159a3eec7dd07ae1d3c3ff5173916a1f628b8c361225f1c6489787dca2df0f5c8b6c7fd0e9b1d344548718a2d70d1c8b4c26f06d9224644886ee906b226c41a4845908a22d43cb516782661bda8b2c84d10c61fd28b1c83122c322d4422515f916a22528aec22f0c31456e3a787e906dd45663cc915791361f728aac3b10e4d454e18982bca2a30c4415f514f8b8e1acc22184eaa29b005c40488a30e7d452e38391498bf214c644c889b10bd149e29380e30a61451e00e8031089545161248247074d450e1d38097048e0c4c15f5113881a444a8a0c0990a1a103426147178e721c5a3e9c8a30fa544fe1d583a6a27b1cdc89dc3af0e4d44e640a913790fa1e1a89ac4692267199437b513181d203bc01a512f913622b2896c24904961bda895c50f098544a628b80f6a24f1bc42bc485191462142892c0dd01d608e2891cbb50756326a890c06b0916021a88fc607223b1424297511b868244660788238a22f01ac0888086a22b01ac2448086a227026428684ba8c1b183430587268c0b18143008726a2170264203910aa223141c0388479080a11a2884c5072211443e0358113090e021a886c06b0a0e1204234510b89a2141425d5109890214ba883c71907aa22a445587fca20b172c1d98726a207172c3935101893e43fe2ca90fd8e32211487dc8b5114d1a5e34b8315058143e612682bca1ef127c34750f585a643ce38c87cf110e22ba878c6b721df170c39350ed893e166a875c51d0a4a03da874c1350355439e37c85870e191c2e37c87010e1543962a185450069438e37c870b0dce0d7a870c32d0db1437e1a68392a1bb09341888288a1b70cb416950d984de0a4a383c6f90e0d) (ReplayFast.packedGroup 6 0x1e0496b52d9a59e3f7c96a875725af01e401f90390c8e412a96ac12325a747540af52d1821a138406052cf847e00f4966c2a524a601e26aac063020a07b46aa82fd011e06d4090803b00f21d5c3ac875d251a207c8d487a70332052410b85352597174487f52bf89d23eb495f8e6d036e40ac0c081df117a1ef40899044a5931ac417a52c7808608fc960c0a324360a9295fcfad0126041c81587bd820a07b417e808f02f63c840328123257e3f7c93e87bd23654afe17e82c9047e4a6694982a48f7b1ef410492992091499604782c9047e1eb2274c4e91cda0b2c07f92651b8e00e4815817902fe3c8477281f3024606e40518767226b1e148fd44e989d24afc89a8ee520564b047ef836706f2060c7908dc7020600ec8e5904b226e1d7403d9047258b11cc961c64720714b06148902b0306371a95fc4e9257e40aa205c40b08121bda95fc36706f205fc7908ee50306371c081803b257b01e495ad1ad239513a608492651b8e4ad41488fdf2056412c1f2817f257e075c0ec92bd208e3b9402b82ed018213a435790390ada0ca42aa8bcca57f0f9402b810903f602f405f823905da0bac2e192bd8e4e4aee387838ca56b4ad481552b98e661c4a95ad2651b8e040c95a817f1dc94ad60bc92b51e414ade39a85e30e614ad601d812103e64ace03c92b18eae4aa68ea91faa4f30db493bc7e50fb149960c1902aa4af22b443085f8a49705ec793522d8992486641688aca3e314d42108556a3d305fc95651e18a5e078429551d7a41646c63d89137239546968f28452a26b05fc815478f83da1e3a88dc1f723611eb617e87ac8f67022c3d948b58116475a459c067234922c607e91e8915f01c489a474180d21d02455c0912495229627d91e09147022c916489b822a446a449c07124f12246038927682bf07bc0af485983de2162443c08b24ad21f618191f090ef016c135407d80c601f203cc06300f101fe031807e80f7018c03d408180c602020cbc08d032d09ce0338272814f022c05340ab811602aa152c08f054906660468198833702340cd445580d21152229c06908a5028e04580a2894f0244253445180d2114222cc06908b1115e034845684f3019c13c427580ce09d213bc06704ed0586032816082c701940b1415d80ca0572252c091094912a604884a8814b022c05240a9811602a21b1c6fd06c50d8637e836086cb1bf41b2455d8df615722adc6fb0ab5156637d855886bf1bf41af42a9811e0aa2255c09109551c2637c87088e1b1be438645578df6155a153c08f054d21ae44d889090c7226c43547e991361fa23dcc89b0f7120a645588288f9722ac3e5474591261d1241fc893107d1eae44987aa8efb224c3be481f9146486239fc8a30e7d201e451881e900b201c40247f7900e1fda3f1c8070fc51f4640387d08f3f201c3cf486190c62182426c863109920e64318838905b218c416481d90c620723cec8630f3921c6443887690db221c436482b910e20aa377c8b50ddd219e45a887090b722d443347f98ff2216a421c7f9108520363fc880c90af21f442b484190fa21023d3c87d0f4d1d0e45287429017229440547a9914a1ea238cc8b30e3122b64588718911b22bc38c4749915a1c62377c88d0ddd005e3a480168e8b1d1400b47438e86005a39fc73f002d48be0808063245d482e0339264a397048c03291caa40b07b495451f580de482a8f1c6fd2409454604b9150a2a7025c8a951dd80be4452884c1132211447e08b911e8977026425d40c581260312060c09301810a060378280897b026425e44c181321302144c06f05110a160378284850701bc141428780de0a1a162c09705890af604b82bc857f025c15f42c1812e0b0287cc09721f10b0e04b82c28d2f025c34b446980e211a205fc093017d02f604980bc8187024c061408780d6021a874c09521d106ae04a81aa835302540d441af812a06ba88bc051222d468608991dca1bb01bc86e504d8e6a1c9a81fc31b24051ef603584f701ee0c6c8268501207d1eb63de82a48f1b0a3c08281ed0486023417f8067024206d401d91f50eae228c39f878d0f5a005c954819923c6468430f853b07221c0c87d52af8d661c9a917d22f00f11d6e3e088930eb64a82956cd85037235da955c08f1cda3b94165812103720a9c3c98196a553023409081b5032d4a9e31a8034a54b1f7c3e7c8870f9d1e3e0da878f04294a8e77d92a1820647d20f0c4e50c19077e0f0872503bd4a7e35b82f0a53b4a740db81b51c414a7672d81b91da1496635784ea8f1f023c3d387a310fa22943e1878f24b14a6e39e83af21e14a6627f903fa08a120481f52978306417294ac1811d794a4e03291b08f03048c0f9875711461e040af521f8246471e0f9810300ce471c8fa4793a43e1e4a948c1170a554a3e837828f1bcd20963fc8824a51b228c3c647b385fe03fc8d082cb0f654a2e04580ff059e010c051528985ee4a1e0858340a50b02541019274a507049c01a528182e615ea93fc167026d1dce230857a81b303643b9887d10ae175293ec06b00a2021a2c9c59321f549ee3b980d8a4f3120c04352778232141c07b5275823249ce28480f6a3af475c0535271861e0d023bfc87d0efd49be4078756a4db222c935c807100a0f6a934d1c31021499e262852aa497100c925526586064682931c11924bd)) (q (ReplayFast.packedGroup 6 0x90c8e2920104e60aa41b38f0b871e0f42768c75b053a040c004824305fa3b440bf8e85059600e4966485790ae1762768c75b053a002476881791e0a0b2c710921f1c5d3c1612182fd10fa0a9432a87c123fa3c12768c24305fa3a1477d82cb2542494c152475b8eb60a740048ed11f7e353c7d1805702060bf40ba8f1b03e6048c78582c7235605d478d80c1024607cc7e684e11f8a00fc9594f0b84864a623c9c1970f260aa2768c75b053a353c7d180571a9a0024121806705fa023c7688121254200ec3ab8759238a480439f91a904e647ac15282a90c3e1c0c16383911e1606cc05e91ab821a3f323adc29d0eb600228ced1ab24151f5628a840508d11d6e0fd810324ca015c1b5875b235e46740ea82c70faa0f4c08481e1214546be3ad91af234e1d7c95151af8eb6499402b8d4f0212090c17e827323d61c0c121806705fa023c6b18efb02424a8401d87570eb21cfc90091a90c3e0a9415482c7072202f40d98f0b828e46bc0a4475ba4ca015c084824305fa05fc0bc875b0f5e469c8f6875f054a4a8492c82c701821384784475b9a9e0424121806705fa023c13991eb0e06195478287570eb248048d482a505520b1c1c880bd03663c2c090803b028e1cfc0a486fd23c6187c3ad4f0ba3aa41247544f0582064a8404092591e1611c478491111e0949966a78ff91a9e05fc0bc8edd243e3c7292cc103254201e401f8f00a4471acc32384ea9a9f040c17e82c9259d1006121806705fa023c20082c91dba353c09092a100761d5c3ac91c524021cfc8d4827323d60aa430f814702921c0c1c891afa3c61d6e29b86ef0fb11006081824305fa4b3c152875b1db90cbe1e882f386361cc214ec29d01fe0bcc72d8d7701fe060c74242f3853a0324004832f1b523f341798fa323423f42179c24305fa0b2415287c11f7e1e140c0817b1da20bcc78d432f81f200241978df70802015c1b591af058e0cac8ce80bd0182076427284e10e4e0fb46f78d851bf215b42aa8cdf0e561a9a8d7c009065e032412182fd054a1f043c291af1bcd078605f81e1047146be0bf8d85024246ba200c243244610046c2522385fa36dc16482a50f821e1406481211bce46be0bc91fb1b1913a61c780f507a10cbe0be832f09d200227efc4e501813eb639590aa89d3090c17e82a50f821e14064817703063bec79882f3824247ea14ec00904860bf414e84e91cb636a416582a50f8a1dac7ef8e5b253a0bcc76844e984860bf42748d7705960a943e087c50f0a1dac7d681711b1a41260f99047824647ea7d6cd77255a0bcc6c244e982fa060c0bb8e850596090c17e82a50f821e1427442f38082028a177c2f30e460bba14ec29d1f5a36a47efc1811f7d3eb60be840182fe379a14ec009053a10046d44d558b96078c3918d3ba4fa09ac125843b0c96468427544018486100402681071a9a024c17e8d3b1f463eb43a580c10b96078c3918d551fbe47b481c82a49aab355481cc32d16aa3c86135824b0d513556035824300ce0bf4047887d054a35543e28f209f5b353469d8fa30486041c035809300ce0bf404782c710fa0a948f687c51f5a3f7e033808f03d608243b78fcf09fe3f347e4848124f93eb66aa8f218eea07cc78d817b1f7d355627b86bf01ee0c6c7e94d3ba2de49923dec24305fa0b243de82a488030134083808f07a61eb4163874b0182172c1d881e2853b00246aa829d1bcd0dae02b810905d6075c05e429d9b0a048469d81090486019c17e808f07ca0a7416382c91b6e015c05e80c10366075c0ec81791b1a37e48eb836b06d237dc27284e10e4e37bc2b6872b00921554353814919be1de41eb91c50e7e1ff48f5861f0802223a772d13723f5371e3578726853b048412182fd054a1f043c28179053a36323dec2430f821eac3de4d559aaa060c163874b044e0b240268109018207647fc832d215246848ee925916a93556004824305fa0a943e0878503063bec0908177053a3cc23dec04704c913a677d8f3102420a760f991fa801313a47d68d550f7a371c8158105053a39b400482cb036e00e40ba80a31e421d9c20ec12325bd0a763de8dc7209640ac1488fdf020a0bf402b9039058e0c9c14e8ee502ea21dc790802f0246191420e81b303b60774911878f8e4e0d9c1f3c3e72575107605e8159018a04348a7429d80c607b404781b5024200ec3c78215053a1e943d0873f23fa1df403d8149083a4b0a81cd02b1fbe4b749628ee502ea3c8482381ed25aa1d5c3d082170bea17dc8229049021a1424970807b007e40e424291aea5c3043423584730a52138481c52c59fbe4b7482392c50076048403d875923520524323855520714b7681581b3036a3b940ba8f210246411c96e8005054a1f0496fc78502bd4b768228057021a02f405f82ed05d6138427190390e4e11cc1f3870f00f60e343ab836723aa472a96dc12b0ded1ef681587bd0302002296cc12303da1d9c3b187690f0a4a343d3815d032e08541b392bf871e4aae1e983d080130bf40828e6d059606dc96381ed011e3b9495581210082028c3b387630ed21df494692010f4e05240a38199054a085c29a91e300121f6440f91610ba216523dec093020e1ef26aac4e91f5a4afc6e38d5520551f5617e808f06661eb43ea800525af47f403c4d55820a0bf46aa8ee502ea3c8496c82c91fbe) (q (ReplayFast.packedGroup 6 0x1d6c73a8fb50306374414780ff0f1e05e4793478f80724962200c75706d3475482440099ede002480b429d812634ec14e901f1f0241646ee806704860c0c04683691f7207b40809085021a1eb41468ff121161e3c2008f2b00da08140ba8ef3024206d43c983911d7a207c27b80f7063642342818501211215d483f4401824604040f691df1fe210048434ebd8ef21e840a382151bfb0d7c6f7c7db1b6f1ff41ea440188e610023d6c10d020207b404683030486019c04987ad00f21d5c3ac928d238a480440f91a9241647ac15484f7069a1c0c6db8f2b06de01b410281750fce03dc7798847063604840da8149211a1cfc0cc85370a0616526dbc12325651eb608683030486019c01b803f20f2138406082c7054a21f43e091ed0caa47f43b791110102113c83f478f807e1006323907886d70b1c94c43699f02023482c83030486019c0fd810907ca05e40bf8f2b1de607cc091803b210a10041468ff12116015c1b581e103661e4c1c784e906d203d4283850b07a241fc84683670cb61e1e8fd878704f113a623f848520fe41e41fe91fb226e005a200c1f3210a048c181824323ae0d9c20092b100fd10061f281fb08d610040d981d70f2613a41b444018f1e0164200478f821202fc2708401a10e11cc83c43e78a0e14a21b4c10923c10a7669d829d202e3dec6e8810306d23bbc02a81751e4e07cc091817f1f6a21641b39065021a10742008fe920d20f9c17580bd0c8a076c3934401a56249221b4c1031ef6023417f8067024200ec1b48fb503da06d495087570eb21d74946881f23521e9c9028199028e052410b8349072614d42e887f5109a16521b4cf7b024205e48e38f26853b34ec04782fd2016019c121829d021a0da4145828f1b6e36746fe80570eb60414200841d06520a946ce81751b1a048c02b87c10f0a472c1b383e705d602f40d98df285d70bb41758726883b04340ee84e3017d100617e8d9d1b0a06d40908105011e37cc3d64369853a0434805824305fa34ec83181050802352c6ce90c91d7a01540ba8f1910b207bc1b48f05058e03042708f8f007e01e43ab92011e760aa2200c29d021a418c8058def080205d402a81ed021a107478282c7017a03040d981db03ba1384272878f1e6a00fc196922e8f1f1e3c42c4f05820a0434121806705fa023c15287c123da47f43c2876f00f2020427b8003007e11ac29584e102be3cd220ec17500aa043420e82c70182138479e810524ca42fa20ec24305fa0a943e0841d1e791006105810d0802015c78282c7017a030427184e503c60ec481c521f8416061a14ed00b1a76488414e8f92a0130d3479dc3951e4347dc453429d9e42042414e80f9201637bc90f81751a9e402479d90d10c8e42f4932c03f24b31e0403c5253a5a61d5a91fc6410ded488e202844a853b0a747aa4f21a01634ec7909221851e37da790cf9320c6402c6f78f2100aa015c2004f21a43e05d491082c7017a03040ee8f2124464342910c24305fa0a943e0841d1e75487e6b3878d1e11418e805824305fa34ec14e8d9d1eaa353c0bf81791eca3af478c8f0500ae00ec950811f058e1d5c3ac80bd240246a40d99062a193090c17e803b2542353c3ab87591eca471490091a900ae09cc8f582a505521c0c16391f9069a02f41ca81b30fe2051c3f4811f06dd3c866a790089dbb1abc79044019a9e10040da8edca0c70aa46aad1f9028d34ee083804d1a76355480f8f8120b2019c121808d03063ee40c08ef3210e06d4090910f010e41e424080490aaa353483f4d559a7601340838d551ef6060c7da81ed030205ec77790671e4e06d40908ed1010d40362fb8217244247ea768c48724b2418a6aac2fd2016090c76881831eaa06040bd8ebd1aaa3c6408f82a503de4a4a768d00b0486019c0478d3b009a041c3ad910f010e060424584811e1a434c85f90c9036a3b42805c0091edd34ee8428d3b20c9400e40f91ba9a7734ec7c94d55809a041c16382c9017a03046aa8f649a770bf4026810700e600243ad8def0486082c1458087030205ec80182a5058e02f406085cb03c61c8c2758d3b09124032801c7c10f0a487a6fdc555029137be6fd8dee9fa345141354def80121d6c6f78175020a07b403382fd011e06046c681231bee46cc0ba8d8d024601546ff82c7017a03040ed81dd09ca1c9c395872d1fa137fe12182fd253137be6f78dfb820e04346fb4def820a090c03382fd011e400c6c281b502421ef46db80571bee37cc15282c7017a03042e584e109ca3c846f74df9a3f648fc0cc4def9bde36146fc856d0aaa2dc26f9c1ed0f821f0c8f68785239e1e9c3b78199042e17446fd872f1bfe14048fd8df30aea3632801c1ed0416090c17e804d02f6494c15282c7059202f406081b30b96078c3918d3b1dba3c748058121201213848019259809215540a492a90ef1494e0f687c10f0a487c92981210f7a47ec78e91a11e79494e8238ea8a43f07b4784812123f63cea8d7c36725553f466fd85031bfd3b460248555024235361fe81490eff1dfc00b475b80120a74147828b0eb636a47d18fd123423f323adc75b05164a3c7fc90a92342428a3adc17f051e090c0c181791b1a361409082fd0eb61eb619482a48eb707cc949429d8012090c047829d02061d6c7688d4d1cb60b2c8b787aca35701e401c8e849f8b) (ReplayFast.packedGroup 6 0x1abc35447bfa2fa0f5239fc3030486023c0338121007606d403c87570eba4a3439f87a70332085c29d8f2a85cb3ee400482e51b3a044418687bf068140fe7d68f548f7f0f8c7c342e585ca044408c8df685cb0b943df500d9b1a379c69dc175203e36141c782a90f86473c90281791b511efe75e8de68f2747a4822476ba07e0ce2172c30d0f7e026c7d6876b040a05ec3c9817303be0b940f68fbe85cb0c0c69d806b0486023c0338ff91f7e40343d0821507a60ce416382e5054a23cc8f680f709ee1dba806d20121091e4e0bd8f008ed73eb4181824320f21dac780879304123cc40918fbf214a40348534d4fa3aa46ea3c9cfad04860c0c83c876b1e0234ec03590471e62006c015830d0606090c0918793071e3fe47df826b058e0a943e087c30f0a1e9c6a75047a0f20c341818243011e019c07b84f7103e1dbc3d091ed05520a941c782c7208e0ce48e68f1aa0c718a43254f01836e3efa3b5c09b061a0f8c0c08339253a0b1c15287c50ed6028c02080451e02443c7844e9d837205f477d47bf8606090c8318e9d0f7e396c0f68173253a38840908793071e3a1480fc205061a0f8c1bc83d08f7f0814035830d0606090c0478067012605ec07b84f71f7e07b43df877524f606cc3e287a7042a490c1524e9d8606090c0339079203e38bc7428123061a0f8c19c82c7054a1f043c291cb06ce060494e879320fe0e3c79a8e9ca03f41e475e901f1e62024c035830d0606090c03381230f260e3c8238209214e41fc842d2510549411e181808f00ce03dc27b91e70f0a472c1b390851f7d407e75e90790606090c80f82c7054a1f043c290471e61421607b91b907a141fe091911aa0f307b40f98f1aa0c705dc83181b3208a060c798504583f60fa41868303048607cc0918793071e0f441b390452395418e0fd830d03063cc4181824300ce07cc3df8e84a08b1e0c19c91ed207f0b1c15247bf80d6023c049874b01ee0b1c27b87bea0730c3c19c501f83661d2c05e8da900aa06d46c24fb980123ee408c90449f733ee4004500b823214aa7f8c30523cd3ee6186923920553eb61868f8f87d20d0279ac20907a13cae03192cb103d3c162e387269de70fa418692149d7b0f8c74fc30d06810eee1dd80f685cb0b941c84e8f861a082493a4e7d841213a26ffc62f0d51377629f918e9a9f08548d791ca853b0ff42284009853a00248374d4580be112a43ec20500da40fa3c7c217014a1e363b287a280130a74004905c8eb7005422846bf86fe1bda274c31b22510e4631486a885d71df43b340a9a3520522004c29d1f0e002412182ff05d60b2c15287c50ed61f0c3d380ff011e019c14e875b03da06dc79a82170eea1ef405480450bea13dc26290951bce428c08984870a510bae14e8f87053a3a143ad8009053a0e446f381ed09d21e34798878f040a0a3c6a78ff900aa041404782ff00ce428c20e82eb017a03040d984e1212a00fc917807907a61d5c3ae881f1f8a1e9c27b831b042e42a485585f50a0214bc23f909c85d7090c04782ff00ce0b1c17582a510fa47b43b786bf1f591e363c6878f821a428a3c6c28f024613a402a81ed020a37fc16380c10f0201e401f909509c2428a274cd630f1a3bea1c8c04d020e0a7404390a90916428a14ec29d0f1e407c7c090591aba39f418184e91f7207b40db80fd1a763fc41c88ddd0072422c3239079210e11cc6a2807a9ccf4a340cc4d4581fa1d743d3910704290e460c08e7d203e0c0c7c08fb9036e03f469d8ef30082407c18181ed048604843c983911d7a47540bd91fb1e5534ee16692c689d341647c08e7d03063774274817f1de513a6181824300ce422c27481791e5513a60dc8121011a07cc01c80fb226a1d9c8f380a509ee1314842811709d214aa3dec03901f64b023c7c29d00120bfc3c781050f7a3dec722824305960a943e091fd1a760bfc7bd8e4504864a5408281bb00823c123dec7bd1a8a39d401c81b71ab60a3c0f6810500f21d5c3ac928d23521c643fb8e671dde05d4793812310b2437c0cb4e67824248140a38df386920e4a6a2c2ff0486351401c8f349a8b0a3c0828d450f1a38840ba8e2f0246353c7338df3007e3a3c3238e9e9be7494c03c47bd8f7a374492587bd1ba237cc1458fe920d246848324e9ba3c645cc1c94df38f7a39d40db8dd10416060477781df20ce37cc7f48e9b24fa044c8324e9b824607b476890649be7096416782ef14e935360ba8e208f7b090c17f87bd05163a6c01b8df31f1e353402081811e123c3479ec113224137ce03382ff04860a2c74d800303da37cc79e82cb25313cf674f8e670302388402486471d1d3c662e385669d373cd46bb8e9f1cce468474c47bd8f7a3c647c78e9b1e793e3e6bb8d8d008205d46c24f3d83023c240208d4c9e331ef412182ff1e6a35dc6a6c17b1c5d1ef612182ff00ce1ef46f98d4d1d370604089803722423a6c0208f0c9d373884024910f1d1d37ce091808d020a35dc16581b71be60a926a6c1811e12010474c47bd8246090c046820b05fe019c79a8d7703024a7478c8e2102261ef4733927d221e12047478e9b1d2a15546a64f35820a06dc7824f198486041410582ff253a3a64782c2cb25811e3e00482ff053a1e3c7bd8e451eaa090c16580ff054a1f048fe81831a77367414787ad807201e23c7c009053a)))) (q (q (ReplayFast.packedGroup 6 0x248c3998a6d0df21cd452d873713f61c740468091011e22b4453879d10ce403434888eb0dd60e644ef9085834a25ee2a385b092a31ae4398492392f6423442787f710961f3c84286b5124625424bdd08d109a25ec52d85c1147e1bec4565085811a022c0478727210a254416a832d211627ea842c08d011e0eac8424923a11a212c3e7808b011e0b541948922a3570eac393422da41e0f5a10fc22d043e03da855c32d05a9427618d86cea11b25ec52d908d213a293c8558a3f0df625ec52d85df22531cc4890c6b92229446e0a181c0a22b1d34869c8810da14326285860ea17f21c444650ab92f6296c2ef85410b6216bc046808b011e1cc4100831b0a221b3c34d86950d3e1bdc39383a10266277c0d4839703a21fdc6a08718a13b25ec52d908d011a02447e785990b3628fc2e785330aee183c8888564a11b023404885b90b82293c7e78a3ea07f0ad4352497ba07e423485f89fb213a277c4bd87269ff31e7c38c497b8116023c7fc83ab0f3625444bd87cf05ae097c491509da13a023404790aaa17f023404783bd13be25ec852c6fd214942ae4bd90a5914e0d248fb8398a13b1bf44bd508da11a4294475508da11a27ec0468091201a1e6c3cb879f1056458484e8a4f0b361b7c38c508da11a0ef44ef50a7a432419a852c08d012217242df85cb147e293c5158fcf20ce20ac425508d811a023c8468396a13b419c2de8a2aa11b023404887f50fee213438c86fb0dbe28fc2cd85bb149d422e1d4908593be25ec83cc3490731419612382bea07f40fc83290670d6628aa833c0910116132a832c091011e20ac3568a690d221b74446503f8122022c43c882d0d6640fa823c89910e941164548706a07f132c515500d811a022c7ef4ff9811a022c1d688eb1fbf08440df4fd38a221b3a7e7c5350b353f36415879a9f93019c40b8813234e479c00682749f8b024427e881e9f7f024c08480f69f7300741354fb58b7a16d27d6c059017d3e8e229926f00f93e660fe811724e53e3e03288a522720572798d1d50ec53c760dd80a29e0318bc3514ef381fe131c02288b49ddf17140f44ed1a4de01ea750cea1210611cc83b4ea188de11c483e4e959d42196c74a4ebd809a02fa754c5470b5d3a760ff812d03513a6635b84f28c2f16a487446118c2e1c743084e5b861a0cf23c6c0a30f1a085a717c1111ba3014c88a4da98a8e16e42ee85ae9b3b049c0fc81c503510e4635683909b1b06a40d681350b5d361619e80f50a5535de08c833c9ac744b443b4d3b8c6e4a9a3c9c5c90e4d0b962f1860e8433104420786f68013002417282191a7637440808fb50f26419269dc21905ca032407c8d3b1f6a03f473a90651ac6060482e4d639f6a3dec7778121036a4174026817b010e3c9c76890669a77086494b479387d20c343de421985ca086400481010f263f347df87c3861a0f8c3de479381f23eb23b5c40b08951cfe0ec873f07e30fdc1f887268e7f075c3068341068603d405d852c86d7141c234421985ca03e400482191b3a0dac72280fd207d0dae7c9804d01f244847cc421985ca03e47dc800904320dac39f8d7701fa36a46f381750f26363239fc18102fa34ea1f5c53f0ac90dae10c836b1bce05d46c68123061a0f8c12180c90ed50dae0b980f90196060406490a30302015420e82e907be0c341218f3102460daa1efc3df07d61c9a174c2e91fbd086612180cb01f2086439f92ad1aee03f46d4904520191cfe39f87c31a773a1407e8fbe8f871cfc0bb80f91d0a3a748228f30843308646c28de7019603240908243061a0f8c69d8d8d0ed744d406580f90f821daa1b5c36b06710866049830d0486032406580f900d601347d6873f1f7e021c8518e8f1ac6122c8538efb058e0d040da82a507a61f0c3d382190bee434a6b1c04d061a1d2c06085cb03c60f7c19f473f87c60c3490b42e580120b9439f905c9a9b14d42ca473f861a0f8c3de906485cb3ee400482e5061a1cfc7c383e31f261ef608c83408e7f0c3439f81ed0f7a3efc08a8f8e8f7b1cfc0f681f31a9a0a346b1830d0606090c1f187bd1cb63c0484547bd87c61cfc0f681f31a9a0a346b1830d022a0ce4163817904860c0c71790470f7a06e47544d639d323fe47798fbe9a9b1cfc0fa81ed06063af46a690791cb63f3c01c80790eae47148f5872f1fa6196c2ba8fc89a9b3af46a6873f03d60c3418183e91ac53af66a6873f1d7a421404981f503da41e47e7806d1d1e3f3275ec1ed03d60c3418192490eae3f141f48fbe9a9b1cfc0f981ed03d60c3418183e31f8a1d5c9248079007200ec74c8d4d1c5d3a661f1830d242a3c740bc8fa28e7f0c0c121873f1d323a1475e81192145422623d84689d7b0c341a0830d07d23efc0db92510f793a6675e811907c60c3474c9089036e422e3de82c70675422608c81151f99358e7e2875723551cfe186908921161d743d3873f051a4a1c1e983e31ff23efc91891f28e7f0c0c84587570486480415282c70eba1e9c8468fbf213a3bec6b1873ea13b0c340858055017a06cc920509580da081407b508da1161d5c181824324020a94163810b061a0f8c19c508b82160c34924928707c648347fc508987d2421e1869286a10b3bcc7fc43ef87de1c9a83fc07b1e3748ac0524f01a53a3c0471781b71e353c060ba8f011d09411e0bf8f309e57) (q (ReplayFast.packedGroup 6 0x198e33186f6a6e7064c7c58a56a6e31bf44c5536f812e02541cc8d491e414db615083990d1a4dae43887f2a6d3024c04b80951c763d340dd8eb2a6cf0bd407380db06814d9631386f6a6c73d6c4665361912e1c229afd0bf0d194d7652d89db02b64d7c4668701069a0dbc9ae8708910b2214446535fa6be276a528c19314a14d7e9af8f8b02b61be43a687190fce1fdc1ca819326c226b27c5c099012a3e2a9b0c70106dd4d7e1a6834912b9456e0c9815b22b54d763a988a0a2b70e548ad87f0a6b7064c9acc3491e754d5e014801b02b14d5629a855910724d4e44f870aa6a3064c79d53458bc6184a93bc52f09e148ae1a491709d0b026404a85470b69297e1a486f922e1221e01c807b2456221a52dca5b0df203948bb89db02b6039c049809507a20ec41138de703be079409c85bf14be269c4d993451359297e37c8a5f12eb25bc4bb934512e9297e380834d06c249dc1b74a45948a160c52f4e4b934e160c4d94de7812602542e2822903c9296e07280e726a645dc4ed8093012a296c105822702e205e40f3871d0e26293450286fb22dd296e8bb81b3012602540ef81e5027205d40b9871d0b9616fc3898a3314ae29344c585350132024c04b87d30fc220e42ad8421084a0e44539849f1d0a379c82e82a11145276e04980951c96234c9a8817502e2276c4f487130e3a1c7c0f249db9c96234c9a88171027245dc4eb899101260254380935503ca16fc2e289db13ba14d42c18a5aa6ab392c46980e501ce4d4e1d883d0a6a3392c469917713ae1bec4c88093012a077c0bc822913ba4d4c38f871326a227a29a9c093012a079c38e93530e2627a29a9c6fb26a3160c983534f828625829a6c1bb036a391a9a5c2c72693039c06d833ca68f1d4444653458b0614d451fca3f0e914d0e9108556a6831be48224e4b9c964cdc730933d93d226447adc7012671398639d87129c9703940738e4b13d20e2c1e84e4b93221c044b0834702ea05ec0bc80e70056025448582811c96398499e81430372275c6c98f4b241a0a347a486471eb539864858961012638446b78e5102860a344eb8e4f1cc24cfe323920c9c97258472581b52679392e48589610126025499e81430376275c71c8d6d241a0a3471b86471c954cf61b0933b8fc622843844e5f8372397a99cc6f924114cde07280e707a13e2e2a385eb0b6d3a267c581b91d114cd6188824d05054cce02c80c0a66305b429f85650af215ec2899088a65f0a8445391f707254cb612982550ded4cae38f83590dee09541d35329848a0a0a993d241076602fa255c4f90806116493084aaa64b04642965089880a4222991c4fd0806196c22c5321812213ec40f531f82160b74060531d84020e8c0d4531b822a4c660fd80f6a62f045498ac1fd01ed4c4e283852aa623091c15e530f83f60c341f483d0a61b14d42cb530b88ba00d297dc06d25f54c2697580f7012a0e9a983c8a90e154c161969106a6071b4c980c75111393b4620184f908e23b4422852ff8d561abc25d52fd8b1a210c3b052fb80e215f297cc5150e614bde08b81091c454bd62c884a4a4370b2c051921b05454bce34484a6a5e30c341e852ef8df6441a976c861115937ee0248dfaa5d7025c18980f6a5d3450488992e78d5e1a92972c31705014b8e23985550b111dee23985550ef601ea970c133074217ac8c952df823e048c707477b8ef6052296ec4e50a594b562f18578a5a7180c0ec8238a59f04cc8c952cd8ffa0f5a8d9c065236544d60f991350f22065a965c05f00694b1e11f82cd05454b1639a8730a58718c437b52c1866e0ebc35b80b305e94aee17e823f05920a92932c0f501c60a0c00f80868e8f1434932416383de1d1c0b152b384020e8c18983d0a5630e8c8a943438216030219dc34301c20cea956d1570ffd4aae2e580bb03d14aa61fc8e8f0c314a9e2e28612a54717042b2529d824e06a294cc6830e214a5e2b286f10c954a562a08564a5271bec446528f821a14b293ac73b24df0e2c3895265881a11a292cc79f0381494e37e888c904f209c2665251911a492e3a886d8a4871f2c4405241821a030291cc05909b648c6203844aa45f0d1c3f1835ea44320e445652198b7615042b352178a8215aa90ac16d0afd483e21e920d8a7e15a28f4c88d10e21a428f0c6f10c9a192c02f84090895477e29f8566a3af110c32851cd8fe2455c3e951c7856a44fa52dca5b0ab146ee31486a2a37316f425a85aea35f16fc536482790ce209a846c85d0bf13e1e0b6857894db06942d84a698c5a00d252dc839113e1c1a527c849147f20d42ac485f90ba217c4198a1991321564372870692470cc436c48eb924623ac8fb873314da1be445349b78c5a18ac01a48eb91d626dc2f58a4e936f248c47585cf0e6629b437c808d012243f42cc48eb92461ccc536873514b6023404888eb149e286451f8fcf0b06212444c89b6943323ac5278a6912461ccc536873514b61c740468091211a225c4db85870aca159c50c814d0af215dc8bb843902d605d488981ab1f0d4236491873314da277e37c874c936f248c3998a6d0e1626dc84683c713bd4236046808f0732422e373870694d3248c3998a6d0df20234048853321fa166a515c20b0bfd23ae4758a690a8e248c3998a6d0df21c74048808b0b5e12d45159219099527ee2a085ae91d7) (ReplayFast.packedGroup 6 0x22f637e93368f773704813846f20510d4645e8e6101ce0d4404e83af117a03a404c8093012e0e4435a86cf05ea0bdc18e82590f75246e80a902b0d1240d23ddc0e700560a043dd8a6f138e24ac539826f0d7640d23ddc9b90e12225c44e87db0f76478c4ae897d21b22412460c6271173118433c44a38dfa3e2a04ec09d06a30d4499e409f8df222a204ec8bd09461cf438984a31b7e027c04e88bd12ae23ec45c85c311823e7c52b48c192ae36fc47d834d032624cc9b48a729173024c04a8a3301423d7c4608a568947027c1a6809d117a026404b835112ae128c9b98a57117228cc499892f14e523060c98e3e917303a406d80990126171c45c8a730d5e251a45cc95726e24cba251c09d06a2255c04f834d149a1bec25188b911824cbc53948f38cfe192a466c7030c3a43ea460c099012e1abc354861b0c5e43ec3818a6e9173026404a85330a6a3ed452b44a381d2036c29684a28d7b0b3c73944a3917a02741a889570132025c251839114e5128e150905e86a31cec45e8712869f026404a85bf0b65027e04e88bd1cc2271a04ec8bd0db6026446088f312363d6c46689b313423fa44d386f9032614d4453916110ce3f3c2cb84fb032622e40498089012e025449989bf0542128c71d8f1726de027404f81f70dd60d441a7868d0e861af43b749a1a6e626b40c980990126006c04b80951eee38fc15080a1059a26fc4d08edd1ec5266e11a818892eb14fc96a494f8a3e1862499c099012e0e4248dcdbf1366246c499492f8542127c82e491b8e0236fc1d88093012a17240f3813912ee4cec3e948f381260254479892f129e0ec448d494f91e64d8a4a3c4f31d0a13c2497c92f128e17d4499494b8b9613c24a3c92f0e021be46e788de92670d3437c8093012a0ec411381e503be16fc09c917112e924be2fa86f90126025446683b1125e392c4d388ad1072089c0f281df0b7e04e49bc492f8762024c04a891b8b924d72479c8c10df222f436d8097012a24bc47989a70e324dcc3cf89ad032614fc48d89331efe0a844df49338a7e024c04b80951c923dfc05082cb059a26847c18f670b8e463c35783f1222e063248dc5871336463c4d080a1038206fc09c820b031123ce45e88c10e0217d437c8099012e1d3444b87070b0e246c1c888f292370d3499748f38366024c04a8a4514364dcc29f88f3231e246c71f492f917a160c04980951d122862460c8bd1266252c4a38a5b11821c04049802900360254731894f125e05640a182351d6f3b2c75b81b71c353d7e2dc8f9e9cc71be46e7c5832089296e38083b11b7e253c2c18707112e227c41988611456398a4a5c933012602549b9894b1b9e296c4998a51869a1c040c98a509b9f4dcc4a5834d0df217249a888c094b723041d8815303cd22f61c58a5b117a373c7ad89329d0b10e4297485f90be17ea731c093012a07940ef85bf02724dec4a54dcf87c60ebc4c8c093012e1ad417a490b868e0d8245ec38b14b622f448589909b7f0ec40498095271936be38087089217242c380896104be297e1a39182945f17048ef491b814228ba489cec5036e384a45ec38b14b6024c04b809514be3a149a58daf117a0f94764935726e6171c48d89130326028471d4daf80560b1c00d826b1b7e039c0158281012e02547af8fd907c636bc7f24dbf81ce00ac14082c701b6025c12f8e631b9e36fc148833d2025373e04b83e31b9d398e0c181811d92231a6d7c28f1b5e060c7315259a4b21c629a5c2a11d0a0e2c52d8099012e4d2c1c889bf0e020d34528ca5107294d2e52f82a10e42026404b934b0d4e1b0499c89b98e021bfc4dc534b8df226fc47987010b7616e452290449b9f0a341458dcea66f44bc8f14e858716296c52f8e852695398e04b8fe51cc60ca445e4e859d0a4ce4380933711994d2e163801b00564e449a5938f04d64df29c8c0e7058e036c0498097012a38ec8ad8f5f059e0cf47ba538f8126025416682c91c794da6150936e9f3f026404a85df0b653b2604b93691f3e06dc0dc8ec89f3f4da404980971c2e06d47294e638126025c73181b71f3d29463f888990e1123ce52888f2a71b171411781e494331be42c188ad0e9220e450c4a5f8762024c04a82271bce077c0f2813902a616fc52f89758df225d29c5c347270f4e1c1b05389893e1a2a9c3c6fd225d4e1624f8594a6f714d42ac53798ab214d44d65373813202542dd937aa66f064c4d64fe99b5226b252dc9e914b63fa49b988fa9fd3271c7f4937907620d340498097012a1c842e48a4d0df64cdc4ab82f507e6077c09c917113154cde049802b012a0b1c43b83e503bd3fa699b895712564de42e585bf1466295c04c80970722262c539825f0542127c7f453838ab24e061b0937f8fc620ea9bec093012e025471b8f5f05963d829bdc5410b694de61d88093012a4d7611381e4a66f0ec40498097012a0bbc17b83f30e42079252dca5b1256262c12f91f8a2b7006c80fc02b04d5296e52d89569f1744bc1af4a5b875e024c04b898b23f209644edc6b505ed1b6e049809713b6296c9ae93371f161b6c80f838b1256262c47d8a57032647e412c825f05de255a36dd33713b6296c9ae8f8b1cc223ec4e38a57069a064c1ca87f722b61b6c38c515b93b6296c9ae93371cc223ec4e3834d1f16456c52b53778b9e165a9bac34105dd))) (q (ReplayFast.packedGroup 6 0x16744c48091134e23ac33e86b50e2a0e1c496459d8e36023404886ad130216a443a887910e6226442688810e121b4c37286b90e6217ac2e7859d12e516a6048808b011e1a4437186b50e1216a449643878122022c047838713120b543e687c91132219c38486e30d2116a644b87cb05a90e1e163808b011e51441c385a910f61f4416a45a98d0e1c6c0468091011e1a3c4d386910d7223ac30d867d0e624e5c33b8209077a0f048a88281231a3dd401785a8a8a3022c047896505aa1f3c40083d4a89f0c2c143544d86ea0a12a25c2450509512610c836aa08f411c38354478c521ab432652ffa5fe1a92980c6d926021c32a22c6f5070546b68d6807aa88704340614fa38a220c5434f86ce8e833e8c3a0513b848644eaa20c5470bd615daa1fc5eb12f53d6602d81589cbf42a485c868920c139267248e5f1eb150f62e08566a877189c33a543982220d02a1bc1350b5113a6035810709d150d6026848b20bd3af60838ebca8671bdc20594318c6600d2a17c66726e145461269150a7f704d42d69192935f26bc14793faa85b1abc31a84b30d4550ae15a82f0a853016405e537d8cb64df2a13c5cb03d1500e0dd9402a84b1d9c3d5c7ab04c9508e0e380bea843071c0d5541f8a6a155aa0ec8610bfd4fb602093eca72708f49c9541b827228ba976d2ed0bfd50662d581aaa82707bca09541784d61942724c1bb036a3922a0ac7350c31504e08291b285cb1cd4172541187b617fc4308802a81f07bca06c11f23f5502e0fb91faa81313448859407a432112aa02c529145e112aa01c2cf014550062e4856ca7ff0cb41ed41d783ae1c9a9fec5df0a5d23862e588e0a7f70a347f753f9837603f40524a6381da298a9fbc06b00da4fd609c8186a7e717248ef53f1808206e40a453ef8efa1e429f6c1bb0f1d0bae02080fd05d54fae378856aa7d3171c2b653e7859e029a9f2c6270c950fd642b881487df0fd41f753e391421c329f0c2a121bd4f7e038806d0de215fa40ec81d08e94f763f18364a7b71bd42bf491d923a4f662e792faa7af040c14782ff103e46cc3ab800300f14f2612188b2a3d70c0c8f553c788da376a9c9c28b27254f0e29f92a2a7834cec485491d923a28e62f192fa923b4ebc9e180ed14c611ac07780dd00d628e42c293c9278603b45318a390b0a4f1c23580ef01ba4f5c9e080ef01ba01bc323852f209e247480753d788de11ac07780dd0a5e43029e3d3c301da298c23580ef01ba01c49d78a390b0a4f1a9eac5c707d54f4e3738360a7a31f6c485491d851a24729e7c815102644dc8f3800b23f54f0e2fa93c2a79314bc70053c3a78611ac07780dd0a5e4f229e6c6270c994f2e378857a9bc7378c6e6481d903a227a9e4c0ed00d64f2470053c58d0a189c32848b1811a22c29e1d3c508e24efc9e2847108de4f0c23580ed01de0374037852f209e4304323900f051a249a9e2c46b01da4f149e4c5870b024ebc52453c581de037403893c6a7874f0c9e253c78a5e432a9e2c46b01de0374038852f21994f0e238846b01de03749e0c52f21a94efe8a4870c9ea711bc84b42eb83760baa72cd3bf1ea606e472c53bf837606d472153bd8a7e3c628dac4b50d45364e35b80bb09e935f620184a49af707cc8da4d6f912e1f6c1af4d6d9ada35f46b581b71af535b66b68d6f0372364a6b6c1bb036a35b2175c0a505d605227d1c015000a3e8a9ddc03f00f64ee6214880b0eb14ede3ab880f08a14ed635a8726a7670e2495c53ad868e37f29d1c33107b54e661988fdda2da0f6a4d7cfdd05224072076d2b924ea1ccc388838927324e8c4d780ec93d70d1c87d40ed81da0374038806f00d64eb43418dc920820d042389021066227aa9d1c7330e2224749d18683121d4e8e2c093af122926be9d193b30cfa26bc2c093af14794ece32a826f135e16049d789a2a74719f434193a2a7334bec399871124ea1a0c9cc53b185160a346f053998e661c4407780ed01ba01c4037806b068214bc700904f2196423c147872f21ae196c9cc53ad81de03749d653af80e201b429f857a935f26bc1378a58a75b1a0c2974de38516378a955c3b325554eae3998710a75316fc39353a7a6fe1f4a9d2c28f051a3fb29d1c99704de285a9d0c01508b14e7e35a8652a73b01c4037939b8c4e19e29ccc67d12414e5e1f18714a72b1a7c3508674a7270bfc45947418e8209d29c8d17d07ad4e3e2df81e8a71b0ff42368450a70708f49bec30704e94de68988468a6e31454234536f8c5e1aaa9b4c66b26513ece7de828f1f654d8e361862f0ce94d7626d9357880e12ea9a5c1210372066299ec30101fe479a2d4c5a923254cde8c68280a2070eb488152318b22066a90dc2fd2435463e2a484150ded45c62d59112a2770c0c13c505f820e021a809c44900b619427f4c22d0e193f9611b85230c293f661d981e51dde3e7e09391929f07144434d8415097925d639a8a2f268a05c44ba4f6790e2212a7b1c235030d3b7642281be9d970ea43934e898a7e1bda742c73d2275398637286e72705392e2e286149bff1b9c3844a6f83f64baa52dc7230e4207940f18055018123ce31388f2948b1934325805f2461286631482af0d49271e05089b3911a20ac26749a78d76187434549a187661adc05d82f492bb10c42208034928f0164062492f8132025c6ff492b84b2) (q (ReplayFast.packedGroup 6 0x337c5ed8211065a49ac4174fd3877a1acc7e98dcf2ac22c0c0a194aa9b9f2f345778cdf065a5562699cd2115fa050c6998dcea6574eb436782590cfa193a6e7d4ef288254cc2604d338dfa1acc7e98d3728e63424a5a8d33191b1bfc9044bdb8142132a536d553075a2f6c2df81a50b621bc437a91430ca21acc5364bdb877a1bf48a08bdb265612fc26080f50a2200cc20a94ad078e55546468be1260a33ca646c6fd2aba373c37f870119194cae2e583ad0d661c9c7e98bdb077a1bf424b955f1a62349c3a488a722ae45847e781912ab64cacaa386f306a61944a7f8c90aabf557cab0c5830dfa51baaafc6fd2abb2f349828cde97b70ef437e8bdb260a33b2aadc6f10dea104c8a184c10d661942aacc2110dfa3f72aa9d5530b761504a7892950886101c22484bd2262555e1ac862d0ded4a562dd9294a7cb101c2604fd3a7ca3f4aaaac7330e613f4e399873107923f4aaa9d1412aa314fc2bb554f80aa02f22fdc2110bf5553609c91deaa9704e490c55498c661bdaaa3c3a706260afaaa2d02d051e37a2aa1c3531d11550615882f6aa7f1b9c6b7517f8f3a45faa9ec5bb0a82017c02d856aaa771bf49175539864e441aa9bc6fd0e991d3e3a78708aa6b0c9c9d65533882615da8c4c5cb231154ae3f1952aaa631bec87e552f8a6a4d0aa96d1572a571b9c1af5529852e0bda266c1b90999549e05081c2a8ab0d141d34a6d8e425154536851113a14e069c0855ca3eb007c8fa552584be2dc2a91c85b11290e761ce943eaa430d1c38186eeaa3f113432e551d8dfe2fc2a8dc7090e1a1bfca8bc583187129a6329864d088e29a2256c3ad0b7a12b40d294530b621bc437a91430ca20c4c26d82bf03ca545c0128a6eaa3316b437b53438df64d0aa8bc0b1044a0792a8ac20b07b5544e2c2870aaa231bfc384550f80ae0312a86c2350c25542e1a3835ea8a716fc1d69452a7bb4f7438c550981421332917d22f0e3143ce87982d6aa0f0284456882d099954162c19503828651caa80c057017d53fe1a394f2a9fb08448b754fb863a0bc2a7cc58328e73984a3954f7915a44bc1b088390dda156aa7ac09b05ed53ce12c835ea9e3153c0d385b0a8e351c42ad50458dfa4112910d2210ab94b0e1a992c2a9df103428684bca9db44fc10081aaa9d7141429754ab960633cc10894aaa9d30cc483854e78986141427a45318bf614c43835283813215942b384072505539601884c2943f247450f54e3a78a194aa70c6f90dfa261aa6fc309058953760178031058a03d426154bf81e203cca5f508d908e4232a6dc113010d53660c89078a9af10ec6c954cd8a4203da013c0272999535639c8726a9a7152401a54d1843a03daa67cfcf027206440f354cd81de130aa65c7370e614d8630e86ff111e4d82a64c6270cf545ce8b98df2a4571bf491554c78a220c54a5f5459a8b21b7436f86911ece166aa2cc8a723d24584a2c54c5a1fa3f3aa61c415080e192aa60c255048e1932a5fc2c50066130a823c6ff208e269aa5ec54b006952ee0b6857c9a13160c2c28d08a97305a401a54b78fda2e02a5ac43b11e552ce0ff812d035552c612c8650a8e71c1c44b87db106651caa57c1170a5d52b633d83c7050135be6b7870ca9570f1c64887dd121552a644b870ca7a71d343a4889722ae4f4c38454a7a31e130a9f2c67d27c9434e43990d290eb1c0c43a54a58c3a47a2a4fc143293d528e01a835b2943152c37b51638a6a3f3c8b18556a93f0844a4ec90b255a0f6aa4dc4612881526619b82f8a92f0d1c46654958bfe14c43865493a0f245cc8f154918a3e183aa47c43b0ca108b6116870aa91b111ca45c2690ca121d64358874a9131be437d8c2ea90f07e407b5485a2ae242aa41c44709e9520602f82f882c701940b14969923a25a2a3fc5810b063432a3ec33124a151ee1848340941324745045479842206f2a3bc24d06220b12a3ac1f9047151ce2ac94718dda0d8292cc6fb02864962a37c8a90e1951b674e857ea8d716042c18c1ea8d308449764fd98b8a3f623c6c0fd0f191ece03387b2a8070414a0153ed81fa4fb290dc0ff2435519e2a38f86a67b022c99e54658202085a970c20925c13e3e0fb8f8e89d3024c274542b8d6250aa9f8c12127e14f9e02193e6a46307d491852dd821a4b72953c229254d4b4e0fe92d2a6370c3498d54638e6a4d1289ac12322693c760208f1c915713e445548a580d22292451c0391145515e2df9456a89b093ca265461840650629fcc04127f1364e2e58d9294331ac450c5327821a4c9a842c5bf21090ba608682e891270444449545f8cb623aa8ddc6ad237550de1019436a8bb1ce4389505f809a417a30bc2030c2d107602a841ca1f30c4487c4a6d897e12f4019841314da0b0aa2dc0f509791d0632d8740a8b31ba42cd5457834a16caa2ac7230e42514e0d294518b624e5e37a83a6a0cf023404790789f9b145c2cec31501ed0e1e2ce83869c97419c7e6900c93a31c6c3984903845e392a2cec9030b39260633e87109283091414049038dfa429a2cec6fd0122022c04786ad0d6a1acc5168941217e1a44375859d0b5343cc16a459d865a27b499783bd13a10e1e1c386b5125a0ca44814387870e1ab44c043878b3a0e1c475459d8b5221cc44086bb0da50e1e1c386b512590e1e2ce8989070e1a3e33e87148b53) (ReplayFast.packedGroup 6 0x33d442a4a118dfa1c643f188ad109a20e43a687fd036614d45088a1d28fe16048808bbd0bee0ef49ff8cce943b14d437e838f0ab254bc09f81450842107c6358a21143a2ef4686910121da174c0cb879119eb1d1412e950a94231bf43a68881178a0ef48708cd6932b1bf42c18a11132a1d3444b870b0b061bf463288ad084220e42ab86e52089265650885350b061bf41c7874d2a5e22b438c8d33112e1094210841f107221343f18999132a31a45cb855921da440409f85d3032e1e448718b9984ba1d12508c5830dfa22346998751173243841de8c528847342c37e87190fc622b442691f10b0a3424ab88cf51a022eec5088a15093e0d1c38085351f9e4e1c1af910121f604840a2825d03ea188ca37441ba2ee527437e88ad105a49ac63f8d1d19fe349c5238bcf149634441a3849f0992132c211841b0dfa1c643f1938706be0974166945902421dfc9f8526b8dfa1d3444b926b0b0e36bc631526b9a662e6c1de926b18a9527637e8d2318f248263809208a8df065c8e78016a3e31bf445688391a6631c463391f1190151ae87e930ca28755e48a195470ca2007c39093dea82f3454a358d2d21da34da9efc1e303ce04240604d0b9a2a342c69b84212939460e29a90eca10b007c019844a9f17127ca2c4d6f998e10846684a6d8dca4d0a256c6850c95009601280278bd64212012c6b3004e10eca0b8aef0e6e0eb42e591772b0e539c04980b1078e460c328825906763f441c6826b0322067401283c901ee14642758497095a29b459494e9182529b6ac69534895b1acc013843b0b962bbca0b958729ce024c8c1865104d6009405883ad1fa206741e480f70a3213ac39681cb03220f1c57b82590e6e45dc37c8f8b095a22a4a8d44ad8df2125c1c684ad212e29b42c18555114e4e1c43394ce94db35bc3868347112e226442388731f9e55645368b9c9f170e3419d958b1f162c7ca748c08a30718b4ab1872d27bd3e2e32882592b12460a013caef0e6e3e2c37d802728de304ca39d3051725009e7c585cb004e50fc1e3946f28e61064ab75473875a1bec3a491572af21acca398650aaef0cb43a74f8b878e3e2a013c1a5004e0f1c20c91771f1651bcab78c192a5e30daab7c6fb0e92455cab793432a5e1bb45bb916317ad55be37d874922ae55fc1a3958506be16045b0825f177951be1e38f8b078e45dca3785831eb655c2a37c6fb28dd3e2e577873722ee560c7c58c1918122c7c5f583310e0255ba7c5d5890df25594abb8f8aab131b9c99c4027834a1acc2e580272b11563637d8749114e455c8b08fcf2a163212ac5c7010dfe31eaac4c1a52b0e1accac4864b0ca618b41355589834a561c0ce83ad0b962bbc3598685278a09ac0198359048a0f2439594e7299202c42339308a907172c35980b72905560eac18c2eab0f172c3598021016e111ca7354978dfa322c69a946b292e34daac2c3470dfa2df45ee825f1f15560e37e8b73179e56061949250aafb0ca41695577aaee161cabe557f99161604635557d96b2097c5db557b868e1c041b655798de618b4aa35573aae6336aabbcb6d04be2f22abac32707a954d663f8ce116e654d45e7546b9a5a14d46914c199832307c61e8581185d306660c946b0b0e305260ccc190b0a30a2ab9c587198955c663c858518cd49de049809901b603a493b556f8e0e492e925889c804f037407780270a5e13aaa0bc033004218aca0b556d897e55ae28785112aa955a630e86bb0d19559e6188c2321da30eaab2c6f928dd558e1d6955f006a0684aa3549da93a34b2aafc35906b600d2aaec0950126079aaadc62d04ad556662e89a718b5554e6798ce92202335aa73d4e709e554fe279810d0a5d545618482bea9e3229c8b090eca99f1bac1a3868b0d76321aa5ac443295b101c25e549d8dfa527468a54ab9bba14baa4ec88d093e20ac264547384b2450c1a2835ea6570d7c12f8b74a6030d1c5b3916384be0d7a6e7c19121d9343ea79864e98e717241f54afd8c4e550a57bc6b329692bbe359910295cf53cc3284ae3a25a09aa536c32d075a1f343ff82d9013654540f448ef82864f72417d53f268112b6aa986fd092e29b420c8407095a0ef457e88ef097a20bc288955515c648b45734ae3aa0a31cc67948ef877a101c20c84d90876111c6e783bd0dfa026457b94f111de050c8978ae315de3332571c1430dfa242c57183c718d12b8e2c0946891df23bc54c8ae315ae00d42c0832d06b218b49808b032aaa1bdc35c85330daa155c41a888295ef130c288955528fe54bc698950515ed2bf637e8d2115fa050c897890b078e3222577c581244112b653684072aa62bbc2568d0e9fa732445c08bd584be542a256c3bd075a106424b86b309b210ec26d9103095a1ccc1e38fd328fe2f54a978d3097ab51cc09c81e70322458c5ea8ce724d70cb49804fd399fa349c63e85871a671c048224aef94da101caa986fd15de343e84284c095df34841d68419092e1acc26c84db095a34ac29a8749114e20d48b094cf0ab529b6aa9849714da0ef46998fd329de20bc577950518e6343c6794c73828653bc24b8c7317c2343eaaa85112a6612f2639c211065a52741e38c7307b22f6c41487fc95df0ef46998fd3092e20bc54c8ad7065a2bbc5819555078e0f242888f8326562af2577c583260120be5e68d0f15de))))) (q (q (q (ReplayFast.packedGroup 6 0x179c10f526f8452518a936c6b9256d49ae39c85e3254d293e29a8a4f0b2d47c639c926ea29b148c28d80f69ecf3d9c87651438dee18c6318943092a3173c4a850fd8b06559287dcdaf17dd438e9828ce8a08f45849865045900e1d8a7e9c5f10e61373e14b90da9a674dfc2ad4d0faa9a4e1a685c19103c533d63a687fd27fd31b61c4871298470cb42d44c218dfa4c12603d26d0db12f4e19690e1178714f41ea4bbf8c3a1c0c35d8ba984de197a22dc45b082d2e662f8845f0af9146628c94cc9713127c2644b5584de408a3dbc64b00be09aa012c0270049065e34193aa804b065c5778733004914f63a88800832f45dc3db81970a7a30a437d9275171e4c14606453da4ea14f45c88c2d18220cb42abc6fb24a114f6ab68557184e30245c58c21065a127c29e8d671aba2d2e992811901ea0cfa2abc7330df6155c5c68c0b132a1aec4c08c328aaf1bec2ab8c07260a2e222abc5350df61ccc2ab8b5516964a645c34b558e664a646024b4b932a4404588c6b90b9e5552535c331174d29862a4845d082d294e1968329169d291e28784be94430ca43694a1d88324f12508c5490ded27ae28284be938346a44084995865a22123dbc3bd004e1eda4a1c3311615233602c81e68f6f065c1e3873315de4eac33e86fd119a1d3444087b712861bbc67249438da2438435d8bd28f6f1bf445388670e9a1edc4a18995093e269c9288bb106522d4a4cacba918a633545a5825f065243624a1c8a710ce1d344408943093e269c870925106622c3a4a1d0e10dde2f0a466c6fd119a2eccac08b54919b1d3444090e124a20cc4588487f92ba192a435c3890e2920de1a294f28ddf1aec3684625865a1b4a311c4410c9d0cae42d887e863f0cac18f927a8ba7174c5d783311619174e196832916a1108e1948b288837151c37b42618a1e12f20cbc027004b45dc0cb9489004a0ef45c69305181500968bb8197004a5224a3983bd18250096012819722ee522420d83bd04c245dc211853d0ba643f41d6849f0b0614d47e785950322173c1e39047106e4c1c5f845d38b064c1c1e38be88a7b2e2c9828c0886e3189c1b84423a2ee30b42c19307078e2fca130d177075a30a429a8c3b1846127c45688a72202213443385cf2ace0644abc83c708461bbc41b8c38832f009420d8261032e1bf45eb874922ae0f1c642950b04be2dda29dc675084b0c64140441f88c2124a0cbc6fd075a22b4416884d0a7614d40cb853d083e0f1c2e990ed093e44040c885cf0992132c2aa883727162e84212849f0dfa1d248ab886b191e0d2ca5282cd06c5174e37e874922ae2f1463a834722c62da220fd1770a7614f429a86fd115a21341d68d15282e44040c885cf078e20dca4b41978a7614d437e88ad109a20e41d6952f0ab2106409c813f028a14f431183c70c4a065c5e28ba121da440446681910b9e20dc5ef41978dfa22b44268535083218943a49157075a06cc1c7886b119a250c876841f2202064404685cf0ba6065c3c889950cfe4e74479871b0e421cc40f181e70d961b341e58fbe932b29ac67a49439a2e189c33f8d0e90d714d4456884d075a06cc1c78c7513822714876841f093e44040c885cf0ba620dc0cb8c8f0f22529414f87448c4b0d141a386251b9e31d2311c4190a6a1bf48bb874922ae22b442681b3071e34545328a6117ba505c20f9101032207d43128197068a0d7c5cc87908a7b1bf43a4915717c20f1c7e9453ba2ee1bf4456882d08d60eb41e38c7f1a4e291c5e78a4b1a220d1c24f84c90996011431186e90a7614f48f4842b053e4532311cd27115a21348769101119a06442e788371a49098613086232ac221aa45cc2472a2921ae8bb86fd178e1d248ab83c718ee0d1c1af825f16d5188e37e8bd10e92455c1e38c81068e4caa130c0250836188cab082608eff189c3274625875a450a130c86b0a6a1bf41d688ad114e2134433877f093e440487685cf032255e41e384230dde098441b8bd888471b8c38086ff0d16321c35c867f06e3118433a42618dfa22b4426853521da02340c891010b9e127c3a49157114e1f941d681b3071e44d437788b9068e43ec1af938706e218941308067084522e641b8c868ddf1874a5286ef052e51523bfc6fd0e92455c5e083c70efd21ae37e874911320f1c6d78c88906f55e433f84610cf215dc8a893968eff4c046384623a2ee06cc31183c7106e0ef424f86fd0e92455c1c7886b128a250c5cd83470e02542c9c3804711721ba429d853d23d2052411f877e91731bf43a491572a16011c1a388ad109a27ac312842290d71bf43a488991b5e1bf4446875121c2315242ac6270cfe22e241bc6fd179a31f41a3874922ae54941af4623a2ee1bf45df874922ae0f1c636834706be097c5b14423a20221ac87681f50c460484a37441b804a106c8bb8c19106e309460f8c2f186e310429a849f084520de20d802522ee0f1c60c9489106e21549838bec90ab522442a8995260e2f9a4cac5350842108ca0f849f10724d4c5f94855a60e2fa241bc41b22ee0f1c60c948911521c2c5f5441b878e009420d45578a6a127c2c084238842155c264882b106d106e1c781b322ee106c21186fd132a1d34456871910ba20b441c87e31422341c6428d3114a629545eb8d130b0210849a1855d25da17e426485370a7205140f8849b0bb6) (ReplayFast.packedGroup 6 0x9acb2ac6b50c95594e089848b0a5e417c293850509e5594639c8618ac9f189c33e864c862309341888280a4270444909564d8902021ab25c00f002a22cab24c53f0af1105620a85b50b62193c2038260ac8f1ab4b065645896a3ed2b21c319050d59062dd943eabeb08d42f195f50c2158fe0b6818c882b1bc42d885b5082a0982b1ec7312c7717acb1cc50f097558de37a8578903b17540cc91c310a51c1e40e8706ac6b12e42d756338a9615eab18d0d30d154a3e26b928eac5f1ce4388562d8bd655fa8b2d1650b2d58ae32d90a0ac530ae41568024a3b307e404a811723b1075e0ec81d6ac4f0ffc0258016ac4b072c0d5477180c61dc247fc09701260bbc47f47178e2e14bab11c03b024206d408081992ba201eab10c1f72819587e27f938ca4e7044c035820924e5587627c840308a1586e09081ed033141fe23984c720fd586616082bd04aa1a8ab0bc5f703e25192b0ac12d28c11dee01d877aac270fb41f08726ac230ff42368555084d583e086850509ae02fc01084baac1b18a43525605ac0a1ff2b05c10300f9582621e86b511e5581e317903ea57b03ec01c92bcac0b1fbcb0056038286242ab00c349072957fe2e49154abfb1fbc1ca45318b0614c29cec07100da151c2f5857e9bcb1bcc1c14a639b82196c6f24a59869a0db2509ca59123a284c33f939d14b3298c52c95fb8dfe4ce2afcc6b52bef4fac328503f8d6240faaf9c6ff0e9d57c621e88f2a923170ca4854038082500a74cc0bb1d31240e39e8902a91b1adca4654c78d3e531a8ebc6b323ad13a610484e8a8570eaca1553e781fe4f9a969c10925a53c7607e8f1c85e71ccc17955c18b725702a28c5bf28a1572e35a95caa79f1ce463641e1821a078239fc10d0e7d13be03293ce89db13bc39084eca34b196c8d2937cabd71ec43ae8079000a09d2910c6fb24410cd619b833501ed25d62e08974a193178c30849bbabd626ec55ec50b256d26ee4dd8abd18b931a60c98596957b2fcc59d89bf8dfa51f24ddd5f121920e2c5f98c91137631a4a3195f30b82171463e9503157926eeaf589bf1376149469055f1abd643244df89bb2be257d639a92b728c60f0c1e0850b0e4a03dc08c83f8abe743242c28c7d0b82518aaf8d45d1922579e37c934718ba579c36c55ef82861f4aaf5d5eb256d57b602e844aabd743243978610abd3045c90155e786622cea864c5e303f61cd4398831b2bce26fc4dd8233219203da8acd1590fa5579e11a85c118fa1bec105916f18b934861e183c101ed34266848cfd0b0e3482af2c2f905ee0cd41625499815e5262af1c6a521f219eaaf0c093013213caaefc16f2bbb15ec7eb8578abb75614a50416782ce0e0aaecc1070181575e31584370c95575636d818cab6f037c11295b6aba7194c326862b089557468e18758ab9f0ec41178eeeaab314d42ad4c6398c65562ae6c5c902a65572ae5c62d04ce1932a60d4c1058957260fc9192ab8f068c0a581e6ab8b07ec0ef55c386a6462a93fc14b24fd2826504891d0b06284a169c2a105a557062ee897aab7f3ffc74582cd20c156f622184f4963b2c7c58d8421163956ee21b85430ad556e614b8df2a0af025404b83a69fcf1c7c0f446bda0ae1af47f355b7a3260792ad5c0992b5556d6ac2841aa8a3068ca2855b386120c3c35255b185420e4aac6c6290c9a5634ad7c05f0c9546de07891b68f6f1bcc12487b6ab5b08048c94fb9805e3ee2ad5c4070069327e64f8ca30b0a32ba64fc583193d56a65b6826f1a3d52e60c3806d2971569e18982c4ab4b56445c955a38d120a92ab8c413097504c6036813129a5318eab8858718c556863ee835ea9131bf4a44559f98262d5c12f8bb4a1270c5c1414fd78a2611a2704cfd71c12424c7a2885920a1533e2df854f0346533c13085b4a99f16fca6785b1097a068c8984c67833e16c2631cc6318ce160c635559d96c22dcc2c08b7cab37561437b53a5807601ea6ebc11f03de46ca6d8cdd71b624e947ed532f86924cbaaccc25f0525327e2c38c9eab2f097c8f1559582621bdaac9c2090af9564660182a11881563e5dd8583176d563631486a9246a1932ac2c3552b094b4602c92d0ab172ef45ee8581179d56260b48184a6c31be49b0557f8a8e533a6ebd57f1bad56161ab80348a531424294558386320a0a9ebc06727ad55fe148828b1b8155e66f59075051e40caab9c95d2adf152c1ab86f6aacf17248728035029e159aab1c1e903ce08748c955618176252aaacd57f18fd54d6a9a8ccf19c216046775535aae616142c18cc89baf40649d28dd6aa4b0d74205551b8b8a535296dc12925b553a609a86f6a9a30894a684e998b963a62a67c5bf0b5d53362a48416a94b0d241a38c4ca93b17b42d854978dee04bc2bd4d3596fa09bc69a4d5f9abe4942a3fc0af03c93f6610f80f7015e3f6229ec53d0dad51462a785b0a82f0ecc31486b1056a1a94a0b81a50b7e1cbca2854178c521ac415a86a50d521444a0b84bb22261cbca995473a40e4362a37c6fd110951561d99396a863304c1988b28a82f0ef431486b1056a1aa404c86a5076602ec2e5948d134212cc17b830f04ce0d0406e8115006a06840f253978b8a41321ddc3b907754d4e35885c51d094d161d980af066e0bd2995c73d045e4d12983c02524df1714937530189aa1c9a953c60f0c32)) (q (ReplayFast.packedGroup 6 0x343c351b1a36209e295fce2b01ea0384280850309fa388c70f8e271c42119423092bf0c5e4ff497f52bf88c245042ee911ca48f0bf41649247257e0a8a9c1c6691c514696711881788fe38a2001c3070226469440b8e1f0a0e000c9c18655221a5cdc714400380d61ebc3d891ed0f5244dc8fd800302464b7c04a927d04024bac70980f71c2e0c34b988e18a7074e0c93e8e12902f469408983070cb6140440b93232e6611647108e1d07f6141426880532809205e40a8817226e469c8fd801104e946962358481090e387c70e83fd0a025ccc8d2881500223b92bb0d75f091638a2bafc11324fa384c1458e1b0f863862baec0511c260a2cbadce191c361f0c7115759890619ac9328468aeaf006c06d8e29010e122c711575580d6044407b575386ce0e048e58e0ca4c70bfc1818e1924c6385a965c40b2595093617d82fd05fe0c0470b8e15049a38aaba8c3e31c355d3eba7801f2ea2021aba7c0e32e9e5d462418e28ae9f00cc234974d8cd638a2939c4ff24e6389aba5c1831c3547d68fa8086ae932504709574786ee386aba2c47d22bd4f2604793c8ae874684714574185160a3c7148e131ad6468471154ad89a252b2939c4f91c42388c04c9272ae7f16ac8a05427875a509ab9ec17b2e7735acb9cc4711c495cde0108f3cae6b05ec70d57338cb60ff42808458ae6308fc164826305465cbe8e69600ae5b0b8c968572b88f650bab94c3b3015e07a2b93d575255a458a94ec15325393d3e860846f1c012f665ec858317953ade7a78eb6ae4b160c606858302862b4ab91cce115b2050c609572197562ebc2c18bb4ae3f05ac0c54c678b7e319ab8ecf09098e388ab8dc02108d1221e07d8886ae3301540ac513f80ba05627d9d1b309de004c2284ef99ffe40cc1468dea9ce3080489f4d799cfe39c46bc4dad9f6636b2775cef91b160a3c7755717826606a2b8ac6fd138d5c46088915f80a6021a760c211230d24e623c864a91af235c49c49ff82864e1a4f7c6b32e21272e385915f21bd235e46b89ff13ee27bc4f189ca9c6b064c71a49e3854202640498097012a028473a8e3b093e064c4f14e499c923b02b89c72107d55c462e384432bc15c3e196970d8df23f72b85c093012e4b22b84c43d07d55c1e16682cb1db5415e1d49056ae0b1adc882536f8132025c9b74f498142133a762d4fd11f53abe1d783a90139244e4898eae9c9f393c7a481b91d895c0e1088fdcae031acc93b843b2bc15bfe1a990569d77025c04a8353227d39460dc8e509cb3396475d56fd92824f32b7dc0e701ca02741e85269836e085a918c65508b12296452926924615abe31796aeadf3151c2db4a698d6629a2b7bc74706d613c2b7ac03300620d72b79c6b30c955bc631396b6addf05340b4818aa7d7171c22193eb23ad5bb63148031056a0d6c81f8391227e14440d384baa9171ad4224948aa8570ad41d5942b2dd70bdcb74c10b017d5b9e316826723ad5b962f58730adc71be444256e185ba1d2ab6fc45f0af55b7608f816094bf1c0452f56db9eb62fba437c16d030d1d4e3a9886eacd759ac03d56d9820201eab6bc80f10795b5626b810d0a0a14aab69c22f0c255b4617f8274ad9f07c49f64adf99f6050c56f56cd8bea14b2b65c4e11f595b260a18c24ad8f1d940524221844217943094aff95fe050c69156c5821a041c249561180925842b61c34907330a841cc56c18d62566631786a497531c0c5d45207a40e566242dc85b0fb15afe31796bd8d821a92b5dc12728c153ee86f83d5052e53eab5cc3b30f253a6e1a48e9aa8db51b42db56b7862219eab5ac25921b50df637b867b231a0df2b59c2b1227d5ac635c86d0ad5f1b0433a56ad8e4215921bec31706fa0a02b55c05501895a0eb4191dead531ad432656a78e662602b52c5c708861592aedd5db0069515e25a94569fc71b0433b4de38a8e55c26decfe31bc636f27f1cfe3051e0a347fb4fe39fc60a448124f4783e607d47a356a386622c226e6c28b1b995a86031810305fa49eab4fc7210e460792923c03d0522491ab4ec53f2d3705b42bd56998b761c9ab4bc5b90b8a06aab4ac7210e4a0bd2aecc04d2bb15a4e02b9240ad2305d48ef568f8a7e3e1ab44ca2f0b825a0e02e8564aa3354641d34f4fad123d3cb414007859e005400387af04cb1ea4132568d8d66194ab45c5c90ad557a604b83152bd15a260dd9682ad0f06ec0da8e388e8314043a043f387e649c29dcc03f07fe131c9dc807d81f601f2b42c31505894d3e3818f5184de296276ac60f022e184a72bc6fb0e99390672081b9036a395a720ce4103763d4275dcebb1c3d3ac67588e1493af4d3c4eb4ec19c4a3b040db8ed49d8f3ae40db8ecc9d773b3c0db8eba9d633ac40db8ec6ad0739540da8e3ead0311b42aa8ada9e9f06e47a7566d80a22b8aa12c043059e50949f34e71851e39c201ec03d2cd959fe01e807aacfb0a3caf5567ba31a0a0ab3cc039014559de1d881e4aceb4cb415e4d8d84020e8c6c6424d849a19a414156738b1e06aab38d32d22a5491e9238332acdf082ca31566d852201e2b35c75d10821622229c40309f2114ab34c03900f5599e06f80f30a5552b628294acaccb170430c5663869a0e52b30c2030351597e02f843700695976047808d1c75596e8e187a2aa4b00cc0189524acb3443c30c565780a2) (q (ReplayFast.packedGroup 6 0x48c4344831723aa48040ae815f289e0a0c11d82a9071e464cba98e0e8edf464c70744ab83e24c821eec11924050c1e0ae802b003600b404c8e211c5213e470f866708fe4de20aec03102ba387c1ee8e0f026604d418384f70a0213fc27c8e2b1c4e38842d592df09850c1e1838e2b27ae3c2a183d3d71c4e12ac1ee8e0f00460c1c70c92851c450c1e0ae8e1f234a385432d93d71c4e12ac6bd81691c1a0c1c01180292e821dbc0f78e111f32388a255d1a51c2a057470f84ab063638ac32d830d0626386470b974123d6388c3da881926465ccc710910b1c3912ae45283dd1c1e4f5c71385ab1c42163c8d28e1502ba387c32d84ab0d120c4c70b4d7b804600a40af80f901ee14247114775a9964aca3b7cfc92c9611621eec3dd0eea38ac011802902be0c3c3b780f70eef0464711476f8eea498c71543dd8eea38ac9318e192ec605a470681f3060e02340328f8f0eee1fe43b791ed1dca386c1b38d7b0eea38ac3978e27235a385c8d28e15048605a470687751c5607cc183803102be1cac2ed858f0b22388426184bb0d0e1a54154838f07a20f7439384d31c4546b60b48e0d0eea38ac70c872f1c4e5d8c0f98307011a01947c787770ff200c42ed858f0b22388434f84c29f1f1dd4715815d1c3e13fc785c72f1c4d3b9670c8d7b234a38540ae8e1f02d23834011802902be3b9427b927301ee4bdc6b588591c213b9670c97631dc935ee3ba88a5863638aa3bad1a51c2a05a470681f3011a057470f83070cb614043ba88a51c324df49e48d6a914b0c343bac15d1c3e469470a865b023a008c014815f1f1e1dd407c976301ee388c70c85090a0a386c7138e2107c63c2c452477582ba387c28091a51c2a196c0b48e0d03e6023403283070eea1ddc8d38819235a3864ba08d7aa35b386c1f187bd1c453e3e0ae8e1f0a02469470a865b02d238340f9808d060e04741b3816502ba387c0b48e0d023a008c014815f01f203dc71185090a0a389c7c78e20a34b00bc18b974705013b960b48e0d011a07cc08e830702c91dc6201845882bb46b46b591a50caa05741b381691c1a0c1c018802300524e8470a8e1b1dca03240fb81ef03e6389c7088e0f0a260f94099813525664c6c70b8e1904860a3c13a91c50eae1dc40404ee5a74238548d68d6b243e469432a83070052057c9e48ee51c32536e4488e229dcb05a470691ad1ad6469432a8307023a5d8c1478ee52bd54f2618683131c32385cbb1828f27914e86ba691a4a35b46942308169235a152c2bc521fa43e35ac27b91a5004600a40af93a101ee4bac18d92bea743044c711521fa43e4694714866b1c2a0a3cbad521f819a035c8d2865502d23834183811d23f644dcaf5921ea34b00c49d091a508d14f5e2a581690b9e15e20aec15d2743141c711415d803a4694711815d29b635aa0aec15d1c325d8c01891a508d2195418393a1226e59f490f415d9c4600c48d28469004600a40af815d02322244901925f257d4e860b48e0d023a05820aec30d02d23834183811d0062008c014815f01ee5d5407c81151ad638440f7815d02ca44dc04680010eba383c03d8133026a1dc29c9c36705094df6bb1865b2726384cba18e229af74e849be477188d622bc714476d8eda1dc432a803f1af54b7e34d86f6a4c7142c7114307860e0bec01782812e8e0c1a337c66f0ded0c1e70a80231c460c1c715815f0a16498a909c69d0ded47961df834090af0a3cb0547b1ae96384424581191f66389c0f8815f00d65d5c9018e2b0a06021c7178e1d2342384c32a92131c2a08f418391e51c3e4424bae85f504ea215c3d851e5aebe47949be52138232122c90991f5070a386a901c30f240547968f29732a4930c14ad14fb39c4a38a40358fb31c325d5c7474fb3a21e46840898509235a387c035815f1c3a0ff42368fb31c42026407b8e1b049a5d2c7088105063a384c0bd8e0d03de4b7c2808e2b06320c5470a8e1705de0a2c92452df89de11427d9d1ad1c3e3874236824d2e963844082809109f2386c0bd8e0d03de3eca924c2c9160d46b68d680211c523cf471151ad9fae46b490fd74d1c2946b67118575000638aca178e2880075d2c7088e0d03de5d84001415f82be388a6bdce1d211238a20afce2902be35acba58e11243e38548d68e1905fe04146bd51ad891603cc06f80f1067a1ef4297929b2ccd35ee0af8d6b0916082471391ad1af602341008e0ea35b13fcbb48e1e9af7057c6b5921f1c2a019c0f5927b226e5cd47068d7b04024b7a6bdc1eb23f5057e0fd82050402384470692df1af644dc0af4d7b9c52082471382051c1a080496f81fb1c2204048d68d7b1c3e5da4707808d243e385403381eb0eba492470993d724f55da628184fb1c565db471053d7a43e3854078830305fe5daa6bdc2011c1e02340fd8e110202082471382051c1a4b7c90f8e1503d603c427f940b27ae35ec89b8e1906061d7470b92492ed2384a8d6c46b090a387401f91ad28155db6206942eaed7385c70c976985b635dabb3d32d05895d96268852aaec704140818e112e9635aa90fc205243d5d3e3358282a43f5d3c90f81fb1c215d3eba5818906ee082407882812e9e05ac2be5593840a564a1fac3f52c3d058e2778163011e003c70b84590caa4cd2b9bc2db06795cc61ff84a6a80b0c6428a86cea7fb086423447878016) (ReplayFast.packedGroup 6 0x160c5e6901b06622c4a810c5eb28cd406e80d83310d062c1a80ec5eb0a8e46e280dd2750d062e9a5d4c8831737218c5d44b8bad462eac93a8b0920362f2c5c5901d077e2e6a80ecbcf0dfe1c2444a87e504de55ea80dcbcd0cfe2eda5e6c5f508d616042c3958b24ea2eacb5185810bea161c235958b257249d41c4833b0cfa2c245cd846b17961c0c13790910d721aec5e686ad0c52591c8dd95550bd64084188874722164074236901aa1231b5c44187b910c60a542388660a0432c245e58b9b04de408418896430d4a424435d8bcca57f31b4670528583de085a334c6692c8549ce2f392658d961cc2931c43b2d19491e2bc857702de4c2a13ac4fd04e948c604d82cb0d7948a618b8f34a43f00bc0198a6921093b2e08480c2907f1cf476540cd8b1220f441f880f0f4a114406b80cd042d480e27f85f708a25b5c2c451ed90221d6422880cd00f547ae27d85f70ba946d6239961723fe5b628d6c1210ef5469627d92f483c7079402a81e2a333016c02b81e6a1e7018c14782ff23a541560fd823901c20f42808c0db01ca08e27fcc2a12ad13fde09594d29fd70ad4b76941729d93f9e346936b07253f267fc91869f67049c0d54fa9824e07e40d54fa182123e7602a80be9f1f026c14b82f49b4f1aa417b851126b9369635791b49b47368c6d28da7051a3ea26d2c291051636926d1cfa11b460a3c7ce4f0b874650da772c9b70c9d39de35882b507560bda715c6fd220d382e82a9011051a382a714c709066248a2311c6270cfe188a713c53f23be5a742b28155029a1194ac294329c47387c7118b749c4b0a5c1c94e239c3e1c0464083bf19c6388637c947c9c3f385495b4e1d8a9211942bd4e1b8e3e1c941104e1997861b4a70bc4f509e2101c26142338466184270ac6b90df24452709c50509ae12fa708c0990a1e4c52255c4ab1cfe39a41648e769c1f080c8c94e0dab061a926fcc6351421020603780809ad714fcb524d3d814243ca168c2d1254a0d7a21cc43927d122ce35a865091571ae4b234415a88e1052449d12f17a9215e0918df8902f1ac415a86a88f2712d47954777821a02f23b8c3ad0f251dbe37d946a8edb1adcab0474186364c622ebc1272c4912ae255905b059a3fda255c2cf05963faa183c71d1fcd0aa610095c484eb0ffc979403d89b64cca002c3a3263a4ac48c985bf2e51000e01e8003000a061a0afc7110719001697b800482bb03841404081848a4b2a01ec0050eee000c6b58e1902be385414782751c3e15cc71282a90eae38a4711800501f2037406d80031ad60574040803d00f2383c709803708ca1fea154ce2310a209d470f85751c4e389470c815f1c2a0bfc0018d6b000a03e403181171c2207c42fb84ab1c4217642eb8503102e163c71587470d82450213ace1902be385417f80031ad60a3c1548757101e471470688ab04ea005422a42a9800635ac70c815f1c2a0a3c00280f91c4a11c4040415f800a03840b6815f1c3e15cc99b415f82da386400280f901c2000c6b5815f0eae00f4ba4415f82da386400280f901c2000c6b5880f1c365cf44a08e13007a3b9432a84570a024e0c71540059c4634f43a08e1f000635ac44987711c2a0a3cbb180050caa444470e803f02be4b5c411415f9e161d0470f8507000a195423483fb10ae3884715815f00e24bac70b8689060e499c253400590ae388471587411c3e141c0af80711e1600149758e170d121dc470a8243060e224c17f80031ad60a3c0ae91eb0f5e47b441082a9071e14ac26284a90b1e06543b7400590ae3884048800511261dc470a82ff2ec6215c7108091000635ac18387411c3e141c147876d1c5219547078e24800b0c1c44987711c2a0bfc0018d6b051e5d8c03188b3000a474a785c741102e387a42bc7411c3e141c03880031ad6224c3b88e15051e057c9758e171c5211fc3a386551f1e47ac70e91c5007e1d5c7858856860f1d0470f8e23060e3ecc71584fd1c42205c3a34fb382be1d0470f8071060e38ac27e8e2123b613dc97592be860f3ecc71387411c3e01c41838e7c9f671d0470f807102be140c27d8e231c56388418d91da9f3314147c748ab8cb622aa3a0c0031ad65ce444987711c2a0bfc0018d6b051e5d8c3a088aa8ee30c5c0378893000635ac0af8e2323b638847cc8e1f0ee20a4470991d11c353e66711806f02be141c07b802d1c5219ac23f836a8ee3000c6b5973911265d8c7148d3d1c560c040018d6b0ee21d5c0404893912638627c7c4852ec93836001973a91275d4474f47b18622466417b4003800638a2126c08724ca5c6a0b1c3092e6d000e711973509163ecc0018e190f6215f2001c1631a7a38acb9a848b0226021c01097590005058e12697631a7a38ac24597351c1a5d2c7088fb31c4e140c0f78e1f1e7a007c02984ef1c3a5ccc1fe8e1508b219549c981628f63141c24587b12e36224a785c4731c493b963ab920101c24ca470980f902be0ddc14490dd0476491c70b4e0f88e211cc70f8e1d0a0e4222001c0031c2935ee31486509a7b1ae4455cd3d22292296202972a8f6b14ac2e1852e8ee348040af83170ee2385c34487b51c3e19ac9b48e1325763864141802b29b51dc627e9335101e195433587711c3d1ed618b8403101e480427e86890f6a4aec709923126511ed627e8807080622ac2c7880f1c32)))) (q (q (ReplayFast.packedGroup 6 0x199c230944507e6021c17782591e5e05848fc8da11ee60a3c48241619e8e04842ea81611b2238cc7948f2500760a3c0dc87b28bab1e243c59137234e1fe43ae85d5254244ec6ea45d5a0a617548254f2fa04a3e14797905b06065972756c3311511362e0c98d1d028630da561c5e3075619b41d98e1b035a05b438f83af0e4a1c8c3078ed50c264bec7c3857d224e141ca48854b02da0d9c95b83cd26fa4bac7df801b0d52056436794050006118433380871d86362c75683411dd64af2469c71f18da234a4ebd2991585234e1d983ab1e9a234c4f489610dfa1d2444c870912ea1b9c4eb93869e9b178c7a6571b806200840ac4f4d9e9a1c9438f860f1daa184c97d97212e3615f27a6c3b30e4a05b47a694112d130064011806b2d11504684592b69e9b05b429f9411145e4f0c9d7814d2e6618c47a657339d125ca4ac2572b9fae4f2ab94c4052d395c860bc8612ae37141c9be51598326050c8ac487fab9621fa49cc47f127145960c9853522c959e6b3c87a4a2cb4594b314c439886580c5fb56d3a22655c42bd56cba57e304c6749723274d5a8e2bd831728894726073958523915a860a18cb295632f8c558814318915a260ac818aacfb178c197567b88fe50ba2eac59109f61752a48c71f0e46476c20691132282524415786a50d8a0daab3cc785209159a68a3913e8f5b03ec3d6416589fa0592b2ec2432361422e172935128c520c69bd8193106220e48fb889f21160e529d3d3a726f5589604d831d05dd579607e80a69eeb151cae085dd2bd53326669842119913dae566858115a53d363798f669b331bec37e8b1e8cdb0ecc1d5866d2c492166379835710fd1a6e7ba8f4d1ed63c5c42c8d988cdb151c392871f0bd65b94a1f95e5079a16bc2888e9d0d3619b42bf562587560ebc392871f0bd65894a1f549d8a8e51d4a4e8238a2b345640de564b82d24f2ab21c65108f61932a42d4850f3125ee2a385eb12f519b633686ceac4b080419756238e265a442bd561ba3be582e9d7956092f725ecaf5ce9d0af157962a3943f0dee0804b8b55c58dea5d9aad1c58717cd4be62f892f8aac305340aa8034988307b4620536b8c5e4daa9a8c11726a12e4680d8b90aa6707b4b1151b5807e46d26e6c2911b99536e04796a087e7045c1f950bb805e42eaa4cc3b1293135f627c8d7c8277046409d47a98e7a1ea2894c73d225108ce2928232a80b19cca0251f5822247d281cc11920713f8e3178fe2a99f03ecb34407d807201f2947c505251d50ce0da961a9e9f170c7a752738e6a49ca4fdc5bb13f53e860ea8fa09f5307147d450638d5a418aa11c08b2cb9504629f9688836307fc0d85379821a5b2a9a5c6fb24594d061d795e4a4d31034a9951058df644ba85dc01d299d253e2e1894e9fcb0d54aa44f4f8e7a3f922cec6a30d5214542ce4e6382123eb270ac6f90dfa30da6fac47907cd35a69a593ef27e1358608494228ff7016c3fd4c4181fa49a261dc2cb2cf130b62829764982308049754b27964e3d3c238846d1be12c9e86590bb08e637d2556c317050d29b65368e6292ff2c9c620897f18762ab487e8c2c98031bfc9a04bf384225042556cb2718821be44bf8c3b1802304429f9177155a08443a4917b1132173c7c38daf17e530762f585bb288253bc4fd4b278e662c9c61686fb180230449bc9250964f2c9ca198d61253230726b0c97f18763004608846b0a4e35a4a34917715592e4670a8024964f2c9c3599105180230445c8832d2866494419d8d60a8d716f4a1f4b27980230444bf8c3b155a0844a198b2728cf0cc4a08543392fe30ec6008c11164e1ccc1989299183a1604616917725be2ab270ac6b7220530d63a6885d222a25442fc4c01a8ce310470a94db286630b4a338c4122ee2ab437c87372dca300461a5467a8d6519c60e873b253150cea35897f1876160ca1954ed84560fe2a69d6b1299551aea3594d2a9b70efc5f9546ba8d6395c616546b9ad651aaa69c897077e2fcc93a870b188151ae39b897f187651ac42e88810bf2173cb588730a8d725fc3a686f918824a642938d68a8cf25fc61d8587286749d462053d78f9e0b6221fc155087e15a29e4c27d04ad4aa639e85c507624aa29d0c5c3209925fe2f1897ea6074c0c384515d8b8a4572685c1391a154e4e31391d692ff1cd44bf51298b8a5b4a4c1c6b7235525fe4c1897f22523b54309860f0e624d462858740a253170461686fb225130061de8c01069a4d429c1c80507ad4df63a092b6a6f30cc459347a98b825432258ced50a56183a1a5c1430ab906f60a181bc84c716f435984b1086a13ca09dc50b0a5d001e145823d00ce0b3c021808b0f5e001c3b287a90e864a2c131834b02764e1a2f6c5ed18cd4dae3608f010d561ac487c53698c5e18cc1625323825e0d72990cfb91eb14c66b7a8218a62b5104b7288a525294c2e15d8256a5ef0eb40d29546a5eb171430c4f6787060c5cb3d4bcd893e3d9c3454b8b8df628fa2abcb8b0aae2f32979d17d06d9406e3579102979b406c5e68683176d424612c90d8a037424437c901aa5bf08446035091979e1bec80dcb8b24a135ee3568d7a97172f345c5901b0b0617d4848972125be0efc5d052df979a2e2c80d85f50b06562c5898b93068e1bec3a491570fd20d7c145867f17be4b5e381836c9c4b389435250919716) (q (ReplayFast.packedGroup 6 0x1c943fc819318da2acc56a8a7d04de1c0c1a486fd0e9a1f9c1b647f998da1fe23aac5510e4a1c7c3aa87e7118631b4b6591229187230c3fccac10ff2310c9bf937a91874e9c0a18ad515661c0c7a88a7c8eab1fbc419937b2c021fe21f9c3d902c219b41d983ab075e1c9438f83f312be1d546048c0b181a2b146369299180a1604461908d2619230e5f28c0f163209bc56285cf11863dc417982868eab1c7c39283ab07b20fcc4af81610cda1d545fe495f92be1c423aac71f162231b458a8b2316422c5c10881930ea92c4638f8c6d1621257e636853f07d6588c4af95251b152c461988bfb1b6e1fbc5888c3117de064cb314b11866208441ed880110061d4443086d7162217f25fdc33117fe2fec10883db1cae1ff26ffc58128cd362e23d8fd697fb0eac1d98a9f07b22aac1f9871f14ee0cc46368a9d0f7f1efc9a74be3a7224d3a562cc0b1542064c5fb495f8a7e2f8a461c1af035a52cc09a803101e611a42bf46e18e4a1c8c70b43f3875e05840e1866d186e30f41d98aaf1826084496683ab18060ecc55781930fde0e54370874c87b3070c0b0866d07560ebc461895f07e630f46098c37180608440c98ac51fba0f6437095fd0ff92b161d79430837b1fc43fa88350f3a21349bd81bd0bee4c3251fc53503261dbc51f85f71f910fce1d781c312be0b1c1f99123118619b4674819306921bf479d4a3ba716313a1f9c3f302c2070c4af88c3075648ac65e82112a6e1ff41ed8331168d0fce37e816103860ecc336895f11860eac392813902862ff451d83f31b162b125fed1df1a452f8e38996910af11d563aa966294a31bf4a7e4a4fab661ef24b7c187010e0444089908e91871c7c1d981c31186260455748c38e3e0ebc1d981c31186257c37e89619d5a441a4afc71f1301230e4c08ad88aa714fc2a948a9880a20c697c84688aa71594b4e85fb2d1d070e0e185530c631be49e945fb880a3f5a116c53f23be5a74ab084050ac9070e2a986f902c219b41d583af0e4a230c3188bff17ee257c5fe8961042220c45fd853f23be05342b2822d0b0e2fe421795610e9a1c643fe879f07b6070c3fd932d2c4908b610883d7045a200c5f188612d1e173c2fd48318422231c9c1883a8c631be4453866d02c2230c4188631186230a429a81930df245848fb85972cc6173c5f788a9149e25bca5d4a4f8e0a3064386496f88c2293a318c8c302c219b44188c31032625dc50987250a7e477c0a6856502aa25bc44b86312e6643ea318c977142618c4527d511187125be3f788472cc60e545f786ed26ee3e1a4b1d17f230d20c6461866d075e20c460582110df245ba418c8c3075e154c1d5871f032625bc108883112c630242c18a4e92c7154c461896f042214fc392856523be05340aa83af12ce258c5288be5136e5cca528ca51118520c610885cf0bee20c4604853f2d1e15e4554c16b065d25be37c8fc8918f160c9bd48c382c20ecc3928aa91186161c2c18aa32e122a92461d4a90e4a0ebc1d9855307562a7c3368aa712de230c463883326f62a947138c01155525be5508a770e0a2a741c687010e16225c44a88a110661f94402937b14b20f54552828b0a7e3ff485a86470ac9237e3608f0091a7443cb29465d821e49f22a9ca3b02c20ecc46f83af0aa625dc4b3896f1e4a231a2a9c55302c21c1451d88df183255922a9c13902c20ecc1d7855300d601b489281868aa73ca451d81610cda0ecc46f83af11a61c7cab28f2f1bfe30a4554855303261974a888e331871197644b889d0fde211c43685970b9e52ec398844d08c21ae461c83950dfe1bac32e4dff8b063024552821103260f5c3fe87ff0fde22646ff83949e5f30c42c18c269e53237c7ad83b3153a28ec5f583af02c22f945f78f258422160c7f44ac3ab0a00d431b8e8891bf04e439291df075e237c1d98ac311a619b466c8acf0df24d6a56dc1932c012b0e1d7866d0766237c0a18ad10a6a0584b9288d306922b0c12c870d112e20cca0f8419116635ec3138ad726c22b52561c8bd11a528ee09c8ac291bf237c0a181610e4a04e456d91df1eb61be43a688971e4a28ec63c4f258e462b6c469866d0e4a04e48ef88bd04b223a446f86f90e9a225c0a18ac50326544468d4a3b82c2284c51d8e332a22347a646c211274523a633f93cc91bf0ecc392813915b6477c7ad86f911d22adc46f8c8d15d9237e1d988db11be38ca474c16107662b6c7ad90fd14262aec47489df112e1c2437f8afb1c6719fc7194ed59ffa41cc145902e9c671c8cae588f30c4e55ca70dc685288d375631388b295bf08447f44adbaaca1c9409c91df11a6058433683b315b62b7c2c28d1915d6064cb0087ef0ffa36861ea833116d92b6e392813923be19b41d988d30df2160c2c38adb19f2064c5624d91ac0a0f5a562d703117a1c64852831d04b21e7c14b82ef01363f7a561c72523bd234eab28725075e0eac1d987f902c204e48ef88d3195e2b141088b41120b0cc4b8648d38b062b240a18bfe8ff304e45608bf70286477c64a47b3887635ea3c4c38d031117562f0861287e7300cb508aca82c305841d583af0e4a1c7c2f1946303f60cba0b0c975075619b41d98e1b035a05b446983670bea1c9438f87231586178c95b82e528c60f3476a92fb1f0e15f489395e90a2a4d447df91db0d52006c36794050caa) (ReplayFast.packedGroup 6 0x160c9df4f25947203b2756c07100de39fe3178e658d8219ea72fc2911b9508ae115947e9c9f1bd42a78e4585760e9a466c05d119938de37b83a52ce938ce37f87011671385e035806d031537fe35186a9062a59d26dbc3132b89364609a93de9b171a0c21e87110e361c7494b46d3977e0cac3694d1baaae528a68cd2db0ac21fea687c8a90af5336631682450c99244e02780868ce719cc4894cc9999206e40db8ed29993000c0da8e5c92a70254a4346739c9e06ec0da8e3685133a2c0dd8fc284a3028400141a7834e09340ae877e834f09340ae805308fa10140d3808701c6060466c8468834f11f4202824d02ba01ac0d3867308d203a407a8289049e0944744921e85930b24732467388fa069c8fa8053049a05740358405199219cc29f8cd9029a463401a95ab012e024c9b782ef0956397c4a94cd99992477c39093cc9993112c35993cc8ce3532c1e841a780a611f4043840508fa014c03580db01c65614234827d0ce22d020aec06b00a209140d3808702ba036c0709329199209343388b15080a576a664c24500a2069c0ae808701b601ac6228051034e09140b6815c9963022c0488e449927169c287957098933ef473f81b71f0931162bd93cb0dea2d02621c08f0116024473a4a7586620cb453a4c318b8215b25fed0e50ad52d0650895da834f09148498b41034d2fee9e5965697c715549014bbbaac215a25a0cb41048a19fc14180e728960934028806b0c765a8ca26857b142252f25a0c67f02da512a215c555009210aa58bc6f70a9f153c58b4b2b8ee61524a5e4b178a9a00d20d3c1a7048a2c563139656834f12240d3466f96260cb45ab41a7a21e069c7a0910f02f642c20d3d19b162a11f4887846b00a2091403583671e224334b6e878b0862192421d88192c3a434404c95ab10b2069c337943b2c8e516c1414b15a21e060485847dd8f7a03d43ee4b1182563d62307c61903fa183a57acf59227e1942579c4e71f592bae40b8511207d090e121830305492b86a1995d1111d2b3e358863705661a92560c3ab056a4b22477c6fd11dd19be288958326ae153c33741a781320c4499a9585272a51dc2608381034e153c09b424d89065d643358033049a03841414677a24e19da55ac0971f9929ee10083a12e2d29e60818063060214048e94a5981be03cc29749d78c6a18dcab04961ae56449a4afc5850b062eea0aec15d010d239e0a581de91cb151c2bc48c3ae0e000a447c03b020201e23fcc33b20e11f7608c852e8cdb155c5e446219afa4984b0e461f856a591a2ecc6f30ced174605d86b729cd0fce288935684e30acc12b41c3ad4a1bc48eb41bd84b256820b0c2710766070c0b083f30dfa25840de43d98d7644521ebd44708761a120b0c161038619b413883f307560f6465e87250ba20f5c69145d19a5a064caf787d923ee58022adc0ff23650f660de8a5107e50f5e1a48d0e84e306f41f983d907561c9438f895f0ab6176413882110ba2187c6588b4118da31241a3870304de4bcc1eb461f87e606f42ad85d904e208440c98d908ba308448ac86fd225e050c108890b18da2cac94c8dff188909c60de83b30e3e0eac1ec8c6d04e2174494c8ab48ba31744310861f13ad188694c8ae08ba34a6453f42718e3e31b42ec81bd0ab60ecc39283ab07b2257c1f987dd14f622ec5408a8714f20d242c086210e064e9c3f387fd10ba29641b7813f07aa0f5c13894130ba217e23eec1bd0c421d563fe87ec8c4354dc1f945d9837a19b41d9871f07560f642ec8ac715ea2a0c6368ab90c3f4d3c3f487ff0fd917662ad871f0e4a0eac1ec895f037a19b42ec8cad1a362dac108871f18da2f8c63b45d98ab606f4108866d0e3e0eac1f98c6d0bb21f74af745d998962d0c198949e8ab719b40b083b30e3e1c941d583d912be06f41f982c70ab634a465a8b7515e63464af787d90fca4d3c6368c808ab71c7c392895f0ab62b246578cb9028631b4a528c4d06c21c0c3ec8b450fca45a22adc71f0ab62bac57d85350bb231b455d87d3150a1f643f2934e8bb3239c47283490dfa051409f8c6d15761c0c542934f0fce1fa43ed87ef111e1ffca8590df0c42187c30e87450f824aec1ea455b8e3e064c2ad8d1f18da31e4b0087f116da1fa49a7455b832614d40a191592bde08343ec87e122c21e7441c8fcf0b2e446c2ad84fb098e0114af285d910a21d8a0dec3f307b2070c0b0866d07660eac1d787250e3e1c8c0de8c9919c62b4c677819312be336c94c95ef028614d43ec87e122c21e7441c8fcf2236156c24b809b083213cc66441bd837a19b41d7871f0e4a0eac1d983d9038633a44af8cd9192e339456883f3169e31b462b87032bde1f643f28f50837b1c7c39283af07560ecc0e183d9037a1d5416387f92246064c67883f30dfa429488a82970d721aecb238cf28ff31c7c39283af0756070c1ec81bd12be4afc38f8725075e0eac1d981c307b206f43aa895f192a064c66e83f318aa1c0cb0087f10fd23d445a6475595b2257c56741bd82c20ebc1d983f307561c7c3aa8581037a230c3fc92991ed5230e94c8c928ff3064c8ac95ef0bee411c3ec41bd875e070c163912307e60ecc56c81930aa25c8c0de96008eab0fcc1ec81c30cda0ecc1d583af058e1d543fc912303262b623fcc2c7075e0eac1d9866d03860f641f987550e3e))) (q (ReplayFast.packedGroup 6 0x48322a9ce270aa53f667ec8730a097038488c50478be203da4fdd43713f5409608d8d20a0273a1c85184c7212d3ff61df96fb1a4137be2f8926493f727ecad645e78bce17a41e08dee9fef3f64aaa4fe9876602ecab149cf8766273a154c30705520cba7efd28905e1285e2e28a169c9f042c06140198032393a68cc0191a312ff600c8bfc956b006455a49538032254a622c01918892c5e00c8b168a9f00642a74fd98032422a5a0c01916812eee00c8bba9657006459549d78032275a68dc0191a3508b600c822c9587006456147fb80321fea7e6c0192391167600c859c90ff006443f485980322162608c01918213f2600c92a89c4f00647134ee580323b92708c0191c213efe00c8ff69f7b00648a14f858032491a7b9c01923b53dc600c92ca87bb00641ee474180321d027b5c0192b3526de00c89b69ebf0064a514f518032597a19ac0190669348600c8d209e9b0064afa4f2f80324762794c01929a13b8600c95aa9db70064ada43bb80320eea756c0192acd3a3e00c914c9cfb0064ac24def80323f6228cc0190a31373600c955e94d300645344dad80324a0a4aec01912b929be00c8a6e9b1b006492f4d7980324c5a69dc01925d531a600c93089803006498d4a4980323efa10fc019043d290600c8e7c947b006474740f7803203da51cc01921d500d600c8034946b00648724a2b90e621a2512c5c3143f0064a0844b191b640fa172d2b70bc61cd4172850b0961285e00c8735254d284e35b913c941322646d749f1845259424f2c56f2ce9274e31795e293a31abcb5e49cf8d6e02ec17b49c3a37e0bd24dac0190786348419a94ec9353026c0ef49a3826a56b24ced6af1fc6444c9b549978c5e1b04355456b8892404c2b5498d818a251c02b8d7a930f56cc919497192e20e8cb2249718d5e12d439786a692d746e4a2b86f10b7a12d43c98d8d0b652566342864c923b1a1452248f78032153cb1a80348bbf16e42ef48e18dee236e00c8d3a8bbf00647af908b0bbd233e2dc9462919317ac47248c7865a2c1a455c6c12c0d177e2ef92c48fd70a5c455470b8d821cc2298c6b10e4d03be00c9453235e0ac42a740ed8e621ae41c986eb0d1903ae31786c113a21a92038c4330fd501be08a947a80db046492e4019947203b400c8a1f14724ebc00c806f123a01b41df899680db282497d8a130e02173c8a5406b8bf21b442e786b9299500669ce8a3901d601bc1c28a13275e00644c3896b12b225c42c1870b112e227c4198861118e04e4036806b14550066a70912f00de006403887d3077a2792038c01901d601bc1c289c31492580c47b822727ed0066075806f070a006451c8a1327b226340778daf00e228d451285832a062382077c9a3133a160ca8185cb119101c651c801901d601bc1c293d9131a1c8450988970fb603bc29891e300e2096438086ff11d226d2298c9d3139e160ca8185cb119d01c644b88470fb601bc9ec8a1300e201b403587d30272061c2bd820b044e14cc2988c6911b526360378a3901d60e14509898d135228d43808583229526360378019147213142e6822701d60e14a708a1300de01c4036806b030e15ec09c8533077a27c44e9898d0b064d524f8c7d329f244043f18a4111423ab4a888a3c81d74ebc037806d1e5e089cb444019a75e0062011cdc91b720a2c6ef401981d601bc036806b004600644f8815907ca061a4f8c06d2d1203ae037822701d525e612f88bc81df0ef403740eb80de0ef40378a390e6e0ec407780eb00e201ac011939d23261c9cb3b92dd091e190c24949698d621a9249dcee11b060a3476d49278b824132492c5cd0e4d24862dd9216921336b40dd8d7892031a0cb17485f8b1e12ea3a7c58f0331037635a96b880df27c448083311bde01bc3a780dd10be0e244c38349078e27923a7c9f101ba217c1c4806f130e2404a70806d00d60d8409c818704164e62037c90100de217c4f8806d00d624244bc83310e9e248444b88a1100a4e8c10587db27ea0d82490c07100da1c342be969d0bc624ec51e49158dfe3d32487c6bb12fd24264f88901066257ca480c90f00de037442f8389124e240449086ff0e12225c3ed891504b2478c1e38908922b1bfc384889d0ea225a448a843d1af61bbc4924969980201c403685831e52284a49dc583142501be038806f00da15f49e5872f0cf5243e48e89f100e201bc487893b0c4e19ec19886b91c3227c249dc0dd10be0e2450f891d121e25a47a88685123a097c49d86b504b227c4037806b1b9a4f34af98a169ea327c406e885f12d20e2450f891d121e37f61988dfd0e9f1b9c3a74f4d8d764c0a7a3c3b301761adc17c4f2587661ad4a8d4a2b9456061a42fcf2510bd3cee064807a9e53178c2be4e178802533a42fc38d01bb3ca406e8f3b10be01c4037806d1c2e04e44b5857b288a268c7a0c7012781037607580dd00da01ac70b818d02a608e2794d3af1e513cee42f92b9149201ac036818d1c2e054c4ba912490bf4ae479d898710be284c2a88f2890bf3d042c1807100da15f470b85cf0272217a7a0c20b1e5d3cee036806b1e7604e40c54f2980da01ac7944f3ba57201c4037806d1e7615eca22938b13853cee97d94f90bc6284a794cf2903193cbe036806b03193ca61149688940337649e38de093e33c9450093d925f6178c50993af13e2) (q (ReplayFast.packedGroup 6 0x3b32484c9091dd5360672c8d6d08de39040018d81036e3ae2766d4a121ca00d272fc74726e246ea72ad71d1e053606766846f1d9d35fe6bf828b1b01381686a90c508e63812728c5650e4219426e1c515299519ce339828d1ca136ee18886692c8d286e6e2846d1b85283e6bd8ee10721281e18a82bc93c71a94353809911b527364e693b11b760a3c7fa49cda046397c7f0493f81f6040472a48d99436281c4e6893f11b2278c50750439fb639ac16690149c0f372423890409b97381c6e5503d884202847484e07a07a11bc82148b985b622e251fc6fb147d37de01d80390005374e7038df70d12374a800c47308e23a8414890009b0b04646c24f53a13e3d4c6f454bd8886149aa58cb69093e2dda919c2a126bd453e18786ce97532ea436850fd8b7e4ed2644c9b723b12ff64f78443246527eea918708817b02f49f545458a8a27ea05ec9ef0886171c35995bb29ce015c5fe96e7017a038c08684c3229d31f60d18034899b3d6c26695e6937731f42668f5b137531f67ad84cd191245dc87e8c7c8bdb009c2f654a98c3652c2266ce1f0999529628f94d6a8f71064a8352f384b20b5a266d2f3099a3d6c382956518c62bdcafd8c7aa5e735ac2664c71a8f657e2266c4cd2aca3d6c37c888d0ea21c1463193390dfe31ecb588370899b3d6c8bb84cd2aca52a4a5281392432483c906841925e63186630858718e14bce37c94e115762e7c9798c80a94b1be4456879d0c622fbc5f48a9d294a2e0a266cf5b22ee5594a6884cd18e2161c9078c60899b486437c88ad267252f441686e5241e483420c94e11576320424f84cd29e1538637c88ad105a161c5c48c64a9a304e4a5ed3390c621bfc5f78bf10b0e14ec5f354a998b22f942c3863118a204e490754a58422549aa51c09726cf024c9b35491887a19443788568a90f1ad49cb547fa7d6110cb73947b84d22ff2a33c6b702c24e82a31c09701260bdaa2dc25914bd515e2c18cdca8a716f44bd544d82f615f2460c67f11815116098857c80c3020c0304b178c4e2c5aa1dc7250e4657daa15d05f1c5e0be2a08c9ef2dce11129ffc3ab27fd50162218920a7ff0d6415883a71ce23eca9fbc6b3278a5a329fac1390c614f660b093b4a7a7189c74453c78c8e364a9e0cf4700de273a29dc67f0a75055e17b94df05f1053e0ab814f136d4efe1378c0ea75f364c770876ca74f287c074937aa08f17cc82351b9815e03da83fc0fb20fd3ff631391b8869f0ef47fe40ef869e03ba115c3af045530ee07d8c3a8f0f03443c34a69a5ba29a21b8c67f06e1457639e915c93e317144f850bb806242ea96ec62b25b932c60468cb09b6f0e7c6db4a6d8b0629b26d3cda70d49474e03191d2a1e7040c87940058402001283fc04520fd20760fa881ca69710849a55231863a48c28f5c1f123d51e1e067878687eb13fc1fa539d8d6250aa9ccc6fd2a414e560489626a7231ab4ac6495fab16563c4af858717914e3e359864ca70b1b2c690440b8dee102c2b095ec8c2b3a3c30a4c6987960f246345383845e1714ae781272ced364639086f725b63642460c8c1084a0dc27a5d37b1e96117c5cc849302ee43221a1c2e306852c26584832d16990f962f183e50c214e0658493ff1699484639e92109e9714747a5937aa6ff08d40c7537d8a3a149469046718a12142c338537ba13a4ada7a5c52508c2178c95b887d0af914ee23095cb0c4e14ec46045d98dea4cdc2ec4eb181ee42542f985789ca33ac4b438e511e954db61a6936c8bdb17b42f5832ea6ef1c04a8e52338de248cc4db536b8a6a4e12643d517185531ee643858318f54d6e1d986b526b54d8e0b491b8a3b7476c178536182864e029adcf4705f202d4ae95355868e27fa742c5c11d094d4608482f4a6531adc782531b821a540298bc49f0542028473a530d8d664e82984c5c5143d4beea92844a9e9f178c7a78d20a5e7127ca8352eb87664ed296ec4352de54b2e0858f9ca58b591c1c892bf8d8e12ea185d335061546368c6939aa57b015c02d81e8a55326dc50852a78a96577a892c43722494a8622196f29d5317ac75451558b8a1cf48aa51238e36448a94cc6b51d094a5e3098a3d0c314a2628d8614a507193c32986f12d59499601295b690ff1ad443f52618c822d0292fce7d23150c2e141830b05e1491e07080f50a5944963138449224948ce0a7968aa43f18a4ab74e0da66a3832639c43d18e5485e23e815d273547d696d818aa3b7540417a51d99cfa3a228e4c6f10c5a2eea3dbc6f30f6e193232ec18b0cba06228dcc62b12c146be3a3836b09d9469e07180f3047146360ae8490a30f050c5c551698b721c9a2f6c5470bd94566b0c86a6a29b55fc74e96f8a2970ec49c751438a821bda89dd6830069449651a8f6a9b5b0f3407b456d82c20bda2b3d6831b5911162e384450ace1594219960a888b171c2a18a352c1611142b651238e42186233cc6f10ae619e288cc20901ed440609381aea1f705bc622416786ae059a7ecc7351fb1285e39a85c5142e184c2f48a3884431cd42e28a17044228e2875c27d0cf11b3636686cb01ed43962a48fbca1bf0964a9450978a6a34cc3e950938b861862846c3b31f9302ec2e581e48d8b08bc6df8fc922511b0e36186c501ed422e36193630a1a3c0276ecedd0b3541ce97c8576a0a71abc7824e278832) (ReplayFast.packedGroup 6 0x1c142a64a0f8032283c3568e3727ea563271bc019077a511c382838d1b761534b508e651c6515366dd96048033283c6bd94471eb6287438280190a9a54a438295e718c5153671b8a1c803316fc3148d7b12660eb40d2854d119a373400c4a0f8d5a2874a2a8a1d1eb61ab48aa85c50e0a283c5968b05065a59bcb8656598d6a44f2afac3c105814cae50e85c52cb24cac4dd515da2524574284852b021a57d2b2cca1d2b771714add55f98c525aba0a7c5c91166053cafc56059cca1a12affc95d08f6525a657ccb5283e32baaf3c47b288154a63148d7b2d1a5812a43c3b3290d38de1d886ad0e6e4ea2507c629288e36ec6bd89330d5a17148aa838d06765a846d89147210a014c887905f22be043c01a8a0f01c21864204871f1c6e0792a48c43d171d50ee39b95fea7eb23a4af44da7846a1842699c53517d1287670f8f5b143a1c1437c91152bd2559435c837118c501ae2c1806a98c31ad44744bf1828618c25f4c1431a66580a50eca1d087a369c5f483af0d6a22cc378862b0c5a31825f4ca1d087a35ec7ad8b8f252a2fa46d38bf12e2610f46bd865129221bcc315862d2a520274b054bf1a7ea50ea5f4cbe917e225fcaf38bec98c310fcb2c8bba971f19fc3bf4a1dae0e2e3c35a89751b4e55947ad8c61075e1c1437c888d24a220ac18e82f905e2026c82f8311099e28746de53d7a7ae1f7a5c7cb8f063a3fce37c9250971f5c1c4ba8b8f2aca3fccb8b85871eb62e5ab8bcf5b173d3fce4ba85270652097c7f94b8f8df255949288329170e161c5c7570792ea55947ad8b370b0e2cbaac4c6b505f14f460a193d0a70349b488a4ed5877a0d726d3c705099a3b549c0838d1af6511c356843b02c250ac21a8629291a24cc2a78da72a8e0abc01a92db0d0a237c26d82f906820454ac44fb587560ad46d3454f896a1e4c15980350a9e459c7da5381899a35ec76a96fb12f613346bd9447270211ec76a86291266566c159895d292f152ca4b57038e4a0be29c0c4cd1af63b54b7d897b099a35ec76a93812df74e7402c8e76ad1b511c6bd8485071a42b2b02d085228e0d7420d55f3840603da9c0d4470e0a1a1435686292be53b56266968d288e36ec76a96530a8e17ac899839f2c093b562668d7b2e0e5a349c99447067636ec382838d0cfe106436092b727025be476a53818e0a5be43868897114220cc40296fb2e062db49c0821116995c1eb4684cd288e36ec732c6292dc63992b57c3592d5d5c0ea0f834b16415bee541941f15015bae8af810f03115a36b75968cadf33d6c63156eb899a511c382838d1b765a84719ce3326715a363828e1b099956363568d7b0c5242148a3968d0d92563415e8a0ead97125cb6556e7a66a09ec7ef56e38cce444c8dd56cb8d7246eab60d51d1f3a038416256afa88e36ec98556ad8d0a193ab51c73d22d15a86a238d7b09120cec6d856919a2202845e7568dac8e46ec15e80f526ad1db63de85ad0ed9551e1598da68cdf551c337568b8a3213d2b44c3312dc53fd63588ff4aceb19949e5565f9956127c65b565d82fa124a9bac0970126036c0739374acb3025ca8e56538d82591ab28c6fb28f9591649995fca4170f3c6d651efa48e1ef2121d20b23de090ab1ac1832cb158c646f8684ac4f43a4a598578a88b51142bb55e595122da40508b129b8b26bc6e2828b1bb5551e19895e4a26718bc3608fe3226619ea15fd547057e43a2b12ce710355588e38d8650ac33335c679849f19d1581e21a93f68eeb03ac3608774ac0b59c407555fd8d921b1c07b55f7906657da1ccc34d0731548ea918cb8abef2174440806aaa47548c65d434380ae0d0aafac22f270656b4b4f55e78c3a579aaf9c6c118f6237c889867aabd357a4ab2546da65a569a80ed01d28d957a65549338abcf1aec24f96309457127c515546d8a8e17acb72831b0d9e4be4288946cabcb0ca45da4c7b8d820c44b608c7aabc70a5caefc4970721167e35886c111be167c89e4bcd8c3a064c5e64a2b934e28ac5df55239b5e548c5df52df86624b7a6d2c4b50b7a59142d986f10e5236921ebc3d71af550164ae8684817b501405e55db8d5a0a146dd8cd8aba3511c6bd843d0d09573e53a8a7ca6070ca4981459f8b3e532a2e8c5cb0ba117a639a86c12d821c2c15785e8a6bf1aec9af55bb9266287aadbc3cf01ed56d62238650ab570bcc36755a18d521a8c3649310ab374b142038390a57f4afc3544ec7979e34440508af09c83390476380028bd317a41e8558fac721cc2ac6c021003e1b2436382bd09761aa2ac5c3132b0b1a9435386350975560e10081acaae712dcab3c6c70d4555869ce80551ced3b664618ed898f743e491480ea95531bfc3808c7a92f717ac4bd88c90e3a2aa2aafc5bb12f500660d280190ded54a6a9482552a8e0afc7d95529874e549c7d942bf81e20afca9345a9814216a2a93c201074d54863a387d50d453f867f08612a9d7469ca5750cda9d613ca2a6c1a50b7e153425c85b4a18b4354862846d21995476b7582f0aa2f255c15089e8aa0f3f5cb1b4fd38d8e3f4aa76c52d0919538628794caa9af17c42bf54d185de0be43589766a76308642bd4abd957a14aa872c4b307213fd64978e589fc314242954d6d840615f216cc0a105b119ce3398d6c9dd70a348274ecf8c521ab42ce4eb9a56e142c9bd4e598c5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12cc74c477780ae1dda8c6c63512c14626996951c8ee71c1460c8773190d457628c848ea2531b0c9735125812e024c17a50fd82da58fc489818889eb417c93e811309e9416eb75818a9fd3171c872843309660b7c2794fe58dea2d027bac2b3139d369635785cb075a1c9c0d28da4829f16fca28814e9ecf1ae497f4ecf8a4246226dfd4e52325233ea1692e7057600d22f3c22f1b7e44a446783bd0bcd342e3e98d0b2c0139deb5f83111fc531a635783ab056a39dc05c80b321ca024c6e6952718d257f425786a69d0b161cab24e1b8c5e1b04b5f84612d6d21ce4998a24896b12d440b86f110e5364635c829725cd285e1ac8a1697df05841da4bd99eea055a595c6f922d92c963178f6a95fb163c88945e9915617a252dc89f0b0e507250bc637261527464998ece936b00c495349778c66296a4b8c62f13a125ae31a957280e3150c0384959875e26d247fc67f231923de2e58fe891b3122490b48d78c4e4d8a0a7c14f11ed21ce4b8896a90b30d5442c486f9a4217c4a65468d8e6e3f4a2a6d3772671151619a82f088f721cc346440b8d824ada204c2b5273a5becab0801d0042248420486f32c4a471a204c81715d612ea161d18312fd0afe3588e8484ff1b9c44087db22c509c6b7a918e829f025404c85b280df1cf4a86406187624ea2002d15d00c2053c9ba862711660064002948b17dd00160308627029e22cc8ae86b511d20064138827f0d6a23a431388b3210a451c36096bd11be286420392392bda058400282f924aa4d5a002c6c12dca05842a385eb0e3a0be42d8834100de001213fc161210a055c02c8409089654741788405015e0d04938827f0cf50aae1d990fc84e30184313814f11661ad447496a9003245741a983ab0ed6102ca15805905ee0be4037886e829f01840a7862723b200640308627029e524470d95650556468c52d827122ba1be489280db22be25d43a4933922ae1b9c8bb816d202223640c3858702720d844bb42ab80c2053c57e801884e34dcc2a092951fca44920a7c2ab00320184313814f04e22e3c33f862311d21c8439182bf2346296c6c880950126036c0748de72aba5a7c29684612cb909c6ab28061029e006415587050df20b0c1388d091832257c9978c9e858709c401242bf804a5bfc1e482208557018415f8b8f0032457415542bf928e01840a7915d0032189c0b682ab088219fc474837110aa1dcc39186b904fa454419d8547057e2cac25588d72d1223fa155c7050df255941389535260a257a138c5e3256e0b94a5d8f870e42199c8f0414f9af6018435688e90032421435686272d7a0f1c8a9406192b20b0c2a283b300c210f4ae6814e80c325642a282c322ba00642a68061003225642a283b30d6a45742a68271055600bc50b42ab803225642a283b30d6a457461c82c3088210c49ba8e7d2aca2c944ae89b72b96095c15592c308f612140b694bb1732411c79480af02360c7437c9107279109c61618441086245744ac854507661ad400c89330c5239f461c82711681018645986f126ea0184975872d1f0d285e1e695a705ee0bc4057834080c322cc31686f30de235ec1d986b500c226dc93f81d302ad15361e380188a8b0b0c4ac8c73164a457437c956527921d3499c88810dfe43845ec42c392b245dc16186b50e0a538c4ac82c30a9a00643829085078e0ecc35a8685142e4d6ca6f82f685870b0c2a68b2512b2009400c87050d0a4a0c7b393e5250611242e4815322ea1bc432687230a8a4f7a7b3c43708924dcc73e90bb136e450a161c2c30e0a0064b56862b02da2582161c54d164a25640129085058645743828685067655944af8d09193e54d4150832d20b538de0b78f66964b25642e28b25274d018605a815100c130e6b73830a964b56ec4acc95922ba006437c89751c6e483c09c86310e9a4ce43fe86ff1872303c5558c8d16493dd602a96c09c3724cc6bd8bf1a43e32225e5c53f177525665e580190e0a386c5f881610d6a05b481085cd276a25641e38f750ca21cb48934f7582da058435a84412a3a0f3439694c108f615f24acc16d0d6a3ff44ac4bf182c21ad4a2389331af618a490f8f7517e1386e5e580190e0a4dec0b086b5288e24cc6bd86292df6487c70d4f75a43e18a449985eb0a8e106c1aa895d2a4215da70dcf7517e3551ca024bcb9c36457400c937b2aca4f2437c888d26721d4437f8c8717e243845e54bf18b062fc457d53c9a6721bfca2b8ceaa6f71cd49bd85e325f252ea70dc6291af624cca2386ad00321c1470d847b088210c473e86f7297636d63978c930d4526be4d78dc51b6936462188e7d1b222572995c5e322514b0e32884890c99476629f8e50a2bb0efc00c4c89889210dc6444e378a7e5a3cb4e816d1fae3ff421b8e509adb4b6c57a4409a10a112c2048405258651dcb42867a97df10dc8ec4a5b86aa4f2250ec6852d51285e34294e300b2574a15fc353057e1bda507c16d031126ee6b691928a9b1c1470d40199eb6287400c85c9265655942a6954d0c6115365f78c732b4500667ad854d00321ad438295e92aca23a463140198a9a3d6c50e801913761c1401295e92aca189c631949b11d219fc23094972b5a089cb4f96c514b515362ef8a1d003226ec6df822f22aa0ef48ae83c1142d00666bd8019143a283c35683b30c52551c49994472bfe) (ReplayFast.packedGroup 6 0x442c2ee852691ef07bc20280f901b6474ca098db1023a4c9c4cb48a38226370408b8fab205e046480c830100c60434735808b01f2037c81885f70a0607c480180d9036606dc2c796271ed9109666c84248edb3cd4aaa45d18e662e420f3c1e7052e5362278cda5004910d69b995cb0d0642121d2c0b505f10e7605b844709e50c261ce8bee84c7382ca948dbc844b18749af41a3ac8a1b3a036c1a325560ecc7e4812709e202545bf80bb036613141638225139e26841348267264626dc9d7924524aa0fec96e843504c61ef403683dd2326468474c92e90cf60f1426683090fba11ac341838d160233c4531893f2776228c740430996fe08944d089cf24aa0ecc0d18fc9012a491413492ab024e099c9d7806d136e4c8c21a8e990176098c1ee92e90cf64b74a528f250d0908960d192ab07663f2409384f1012a02ec1129323086a098c74c918f074a52fc967422583464aac1d98fc9024e13c404a8b7f1e8e0c24ac389b7116610d401a82b104490c267a383090766068c7e492ab024e13c45bf81a50eda5d9a112d2452325068e0d1822509e218a496d44f189e218a4a46893326463dd401a44f1886a4762112c1a3282e23dc11242ada59e53a2112c3b30b9602ec0f381a3126618a463e813522cd068e5bf80bb0b960ecc35a821d044a520c6c9894b09e210d415681e72782099c99181a1034630fca6e80f5243a2682156c6b5044a364c21a85cb09e2052c63e4225844a0ab411485cb2e0202ec1d986b52b9629a40a581e70346068409981350ba248fc0ab42ad96fe08a42e59701044a4f0405d85cb0766191c99195c70ba10896112821d04522dfc05d85cb076606cc35a82c7005a4b7421a862b04c63a6445991411ee614148d084b3191e11ac57b8cbf055a26841e3925d24e20e342668b0119e2298c4518e830cb639aa678cded11463a3265fc413228200c4ab181710af5323e5bf8683295e4f1c9e04c7d96fe4c8c9e04c3f9b7e098c63e4b7f8b96284a580cc3f160233c4715833116fd2f7e37d94f696032c041de8cbe960330fc39b8bdf2c0a1ad41d7960716020efc647834d2c4a34e44568749105a455c4ff890b1a4a04e499496991a2e34bc7138b88ac4b30fcb038b01077e323c1a689ff117a349412c95d0ac0f30fc1df8c8f17be1ad4a1d8d25075e089caae8d170dfa0d3445692930e3222f49c3882d0ea21fdc12c81392c0237cc0c8829703be0bc404d831d09961b5424b8689072234e29ebc32917aa097c9eb56058dfa30fa5efcbdf187e1bf41df8c8f0e92455c5ea8b7eabbf0a5caef859aaafb097cabe55ff8202400a78ec7390c224eac78e92b92bcf05e42be55d3a09e423c1478e00ab7733e460b814315b9446655f814318fd3c76a1787130a9205e42bc431f96d2309412f8bc4853316acb1c425d8ed213ec04880fd1e3a49ec10a825d05320c7c87a5045a08a029276cc509223104de37886f3026d116e22d8ed89fe3023c7f84e079c0e413a84dc9b72de5115e14e84572136196c81355ab8b222072ad1c8c31725563695e826aaae71c14b038004aac31be4a95555d87621cdc941554d888e35ecac3552b8e3254ac99c5173a2e61f4a7dac25927ed1e4e35a8629282e0ad46bd8fb50f265beaa94d255229d545e39980dca40f0ca4137920717a90c9e19382d2a6070f1c266427fa60609fc510538f86520b4a999d38f00090b4e12f82d3254a565a905d273241535d61e480f69ae7043c6e84d719ae235d41458d72a64709a413380349bef37dc03d414f84924c8a02fc05f26665404133814eaa1b0424a804007847a001c14596d091b3236447954e58cfa5aa2914c6692451537e02f805902ad13c6049809909e153062b788ae9b234abc6c890f4a937471c37988169fd3099c35985c71fd2582ca3f548f8d66523a738c53f086e112468d44b5896a18a415a948d21ca37348e38e7121d21bdaa2bc73d1fdd4f7637e93dc90b72efc42d890a9283250442a53278ade44b2176c057264e5a4c1768604a8ab038406f83d0a85b45dc9de8fac87430e84967530189a64c02a0ec33106522eaaa02d24525e14fd61988a8ea10f055c84382f0a45348a4aaa4dc5a00237142368dd8a4ab03d492a4a9784de2a5a9e4d18f097543be51a85689fdf1acc8774dc59b8a3fba9d3c50b1d7d4e762859554a6f740a427f9030a69b545c5395341931629cc4ab932f8dfa4cba7e6c2b112ed05be220843102de257247bc0310176098c47b4f57a6e63f3275fd5ab2aa933266648f5719924d3475f4fcd8d6a35ec0ab4e378de218ac71b4a69ab9600d41348a6881731ad400f8269088e02e46bd93409c6f39f471b803482df05bc0b38fcd05054dd622494e2a6e71ad431682670ca14d8e378948b14694d469a891daa6b744b48c45347ad3a1174b05454f8c5252342a7530b8e665c1282dd13f20b5452e35691549d971d2c765914a9cff070c00245418a8239fa97fc44327ed39fea9e8ae2932f017c01a40eb8d8239fc97380eb132e1194b1d52afa68e2882953c6fb0dfa30522cec50d0b3938361228e0ca507172c957527f886a111c73e521799360b4c679514bad56063a866c09b22953bb60a18b7291872f3c0a18a9a896f02cc08d44b3a19a149a22dc00311860b3c7764433832630da217c4b7085e116a20bc62f08ca12cc2198416a3b3)) (q (ReplayFast.packedGroup 6 0x11467b68045023a17d42398c7d20fe533c262902d20561d7428287a718823eac3038de32b820716889857681af054c78f8419036604742fa81c5039a3eac228902908da115426284c7205a40ac0b98dc1236a533c81887570eba18142d5880f0f4e27ac10b869501ae115a22ac04518fa323a228c1c51f56054c78f8045036604742fa8451098a02943b487a7042e07c43474451838a3eac04a8045036604742fa820d08a202943b18769100e1e9c10b80d703e240c4289917118222904815891b2e611146263902d08aa40aa0a9c11d0d8a01140d98451102a1da40a980a5205240b426284c72056444c2c784551eda07cc42b44558a0e06cc1069171038a40c47d591b519b214aa228c1b3023a17d489b87a720924a147b681c51f55054e1fe846d008a17d4b0f845508a2587481690310caa035c280902b0c0e40d47d5878d058e40e480c82cb1f46405208ec11d08d640b4259902709ee054c0d98af5098a135c7358045122631f6a6780fb1e352bd68168c7d09ed054e27b902d041a054c26b8f9c82a740b408e81531227265c6e0475f8a024e320a9ce6b02a6049c7b6811d08d6533c3ab91d5024a1d7a0a9d02d09ee141408e81531eb211ac73594cf0eb21d941068fdb0a5a131444393e7058e410c80c924d1b1913de27b902e8d1f15d481845d7824a5c6227bd0330bae05cc6e0902b205a0474235847f205213dc815811d205a11fc81484f90966409c10685d702e6370401f8063012211ac049868f036607540e58fab1eda0404b6c91b503da1d5c818881f0a12081c47bc2fb01ed1a3e02a8153249e175e81584b3204e40b408e846b041a3c7c819847f091640bc8148dc1007e1a3c531961d1cd6205440c8f9d226e1d8426290492db218847b68fab0b1e07e42eb47d59b8201fca6795791df247cc735468f8966409c01f811d08d606cc83f8e6b03aa072c7d58f6d08025b6227bca631cd512ce08e902d090a40ca009c80f23aa114400991fa8953120c81941e180e6063208ec153023a40bc60c813902a60474817938727160d148c58c62823b0474106911d20590476382820d0e261c6c38e871f0e7604740cdc9131b810476818902f023a409c106803f08e6066c7d5902d0966296402a81d503c1066e2fb92fd2db1047608e9029205e066c6e084a9205a13842688e6b187e40aa254c11d205211c40a9820d2bda101c8158c3f2c3a39ac40a8fa11f5a1e9c7d581b32c2e40c4294902c833701741068086823b01740a98405089613143478f6d11ee44fc017811d0252049478f819b0c4e52820cdc1f3080a1d1c2348fd70faa397c81580f509ee40c482485910f06470c410819b09520e3c162891a91ef054c02e84050896172cb80814b02a60174202844b041a00d4043806d11ee08ec57a820d1cb52bd67ed84c5203236c4a128e6b09c240b2347d02f02a60174202844b0d66025409389b715ea08340a9805d080a112c3598095024e26dc6788d17006a172c0e5806d2dee15cc347932d0ff6410c4af4d17a2be0632678c127038a2bd20a9c1532059323e0b98dc08ebf412478f415382a6149c3af8c8f205611ac81383ff0aa20fac20e8e6b008a131c2138809101a203c3b0961d299e40a466cc4811b81323e0a98c7d841a31f23afc153041a1d7c63ec5050a591d7e3af84871b8211ac0a9820d1bea40a48178551205631f481885090a5931f62019203187e3eac7d08e6a916b5b5c2c5475f8a4e054e10681532052141ca554153a7aa40bc27084d11cd640ac0a9817318f9054e268902b09f213847358c8f00d213148198fab1e3e07bc07e820d029a054c0c691dd1c5e3f6c80c804327ce0b3c3b388b50f0a0bf4824875f202932fe8248f6c991f40bc9ea84e109a239ac815817d18fb370461fc47114c7100c27c93b7299d265e2459032929705f47d54315862a405249fc1231e3d0cce0dd833291ef191c819433386663b8a106c20d2059228e0dd8d4f281d1d7e98e8f6c8d3311cc2389027206622948144333836606dc7b68127283108361068d532229083681788a3204e046480c830102263704031810d1cd600e404581171f5603e423996d90eae0834818850303e2207a106c0f90232044c0868e6b022e3eac45190271b8200e423996d9041a1d643b291fd00c6406407180e106663db40db81ed20fe30ec05280a3267a40ac80a84c5058e1404649931120ca40a41cf86a10d32103449c88af0c950cce3ac87650eae228c813811920320c040898dc100c6043473580390116045c7d580f90666207c0f78f1f025a1d7c263902b0b5658540d881b318761f5e1d190148ebf029c05282cb03664c7480a433381f20464089810d1cd6045c7d588a3204e08343ac876501b6140427e9029205610348b8973f098a14849fc87471dc615bc7f1866525b61fea106c75f0fae1d643b291fd20320c046e080631b623f6ca0193e725160b3c77184c7036606dc199902b1eda0834093933d28c2140c81848a38232406418081131b82018c0868e6b0072022c08b8fab01f2228c8148501205e11c4b6c87570eb21d7c407881f0eca1f5c0f881ed03de40c47b68f1f11ee3f6c94582cf041a36c419948f78226045c0c7812d01b615c422883fb0ff5228e23c811920320c040898dc1021a39ac01c808b022e3eac45185751e3e23dc27e902b09a2) (q (ReplayFast.packedGroup 6 0xfc7718dc10076035c03c875d10820364971902681b308347cc903281af370410682cb1f3230b4abc8ef908f20d0c8148e6b01b2035c7b642cb8bea40bc01f8ee30076409c23985552cd5097601f8ee300761414283902b1da240a20f0c407280e444a02fc20d007e40b40f084db0a0a442ca568485288e14b4176805e83c3136c7d693f324710526045803f1dc6083408f81f72366503417d878312a61d949fc8faa80cb00fc77181b902421d5c3ac928d0eca066401f8ee3037208340fa90310a1e29bc600850080a752cca1381b0802f07bc01f8ee3023e01940dd80fd008202441068d53281e228c3c18785226e17d43b291a90f4a4fe40a48147098a131c2a8902700a6121c225852907f640c412e8016831b00fc77181b5024240bc0c68dfb1b82066c8134105841a3dcc082830d2031041601f8ee3024207b43c881990b1e08347b9831b206a041410b902f2216409c01f8ee30242054c6fd85f70ef240c440785750ebe40a20cdc40700a6121ca04418d807e3b8c81681530202585c8d69031204e15d488590290b1e11c4a99417d8b1e442a0a9c20b007e0622095cdfb023b0da43bc40d989fe14142fa8099007e3b8c106809b008204747d581f912a640bc17d80d9019207dc78f83130e823004096901520320b2c09580a3036606a41c781771b8211c46fb87572402203c3ad82a2825740bc3b388132c3e04aa06cd02f0116141404c820d01b203fc80c83dd1b1a0fd4095d0272c8e52b206cc4ff00d2479c06c88130b1e587c8859026823b022c27f8069007e3b8c10681f101fa06ec801821705f61e947b9878503fe503478f40d7807e3b8c2fa81b9205e012e01f8ee3024213fc40e858f2216409c022d61f138237ea01fd02d02a6047402293c3007e3c7c0928153204e40bc0b98dc108e60632022c0452052141c01f8f1f02a6409c817811d0bea1d7442080d7025605cc6e084730b1a40cc0a9804b007e3c7c08e804520524f0c2ba8469024a19947ac80050b8605c4b1186128257011481481530096047420792a32e35035e022902900ab11fc819403f808a40a40a990270096015401881290256049c7b680d702fa370401f902d033610043ea419b8a0e11fc457417d833604740be90c8833701540948031003a00a40178045205244343138ecc81af04ac0948031008a40a423580d680ab054c813902f041a01542358473033501560ad81530096047402a81e11b82013c9e1815880ab01547b6902f023a17d4824878b226e210c3ae85890aa206340be8dc0831b012ca6797191cd501560328333206207dc0c6902d009636740a98fa9252a05f46e0838f0b1e0114814820d0a0e254c0ac82fb023a17d402a805b1cd63f6c04594cf01f61d5c06c92010a064b1c18a9034831b0ccc0ad8045205204741068611031a013cb26433382b60114814820d0666063402784a9010d0cce08e86072059075601f96d8808b047402281532785011602581d51cd601142eb8f1e808b056c022820d00960754735954f0d6e113408e857d02c2181481641d5889a012c08e85f5205a075478f857d0bba17943038fb31f5611447b641d5808a04740a9809b0b860ccc35984f2808b075481584f9041a012c7ce8e6b02a6409c263804507fa40bc236829d1022202c21441d5841a012c7ce8e6b205a113408e85f506663c7c0ea937b0c0e3eac22896bb1ed91146b3c8c40866740b48178153204e11b4025811d02e63704a678757101e587c8188607040e58547d5833308a10756025902f02a6409c236811d0bea0a7440a9137108241242c68f6d000a049c7ac41cb987e40ba0a9d02d02a640a4817910f1b8211c4816910f1b82012c9bc8e6b00ba533c3ab875d23aa21040e5855102b204940938cbf1e3d072e817811d0bea16220a9c153009640b489f85612d4a11e4283820d0a55054e0a98e6b00964de48164153824a3c7c0938f6d080a054c235847d1c2e37020a9c12b0252035e81690330a0e22ba025c11d01ae39ac02581d50b8a5052025c153204e035c73581d51f56072c7b681ed023a06cc2fa804b1b8200fc08082170f4a47f403d84b388e640ba025c0d71cd6072c7b681db03660474106804b0a0e12040b98f1f0a56048c2fa84d709ca40ac30290310b2213ec40e404b81ae39ac0ed811d2052012c272860505c705cc2be404b82a6409c1fe902f00d2035c73581d51f56072c7b681ed011a076c02a81b3023a083406084b305d20b8c98f86051fb64054818804b047e587c408874302e624fa259c5f5041a406408282170f4a204cb0f90310a12265c295415381ae39ac0ea8fab03963db40f681b3023a083481684e109ee054c22bd10f1b81054e81485f50202085c3d287a723fa054c7ed967f08ab11c48174153a5a21384b9682df05da406480a937b29b5035e81684571eda073422a8fab02a6370406b9027023a40bc04a81b3041a12cc27b902908e2533c3ac875d0eca1e9cb0b90310a12304451e8501a02a30ec80c44f788f24c4a259c03901f6131426f80a50c0a1da481887a72c2d115e22a8fab02a6370401c80fb013604742e281b30bea08340c88c4103ca1e943d1871f23fa1d94a6780a508d613147f092f488ab08a408e4153a05a035c813820d090e05cc0be8d1681af035c07d80fd1296370206bd02f0366054c78f80d7191e) (ReplayFast.packedGroup 6 0x32c17d803f1dc6018c8138049002207c4106807300f6223c3dd846b0a0e14bc2fa80cd0435018e00881f1007e3b8c06080631e3e503c3c291370f4a1d7406182fb019608541e9910f1b82032444740c38022018c78f803f1dc6047c061846b009640ac27d81f1012246cca09810120325c446e040638182443c6e080d71eda02540ff8063205d036604a820d05f603dc2859035060a1f5a031c10100c6012c815801109f607c4048820d0bee097447b95fe81af3704080803f1dc6018c060804b2056004427d81f1012216445709433239e4a3493d87a105f60854066c3d301930c8c3de9018818740bc060801103e200fc77185f708ae00ecb6c91ff28c9030601f8ee3036606ec9bc8e6a802340c4025902b002213e4814857502a501e603184730202467c0ea4011841600fc0c7803f1dc640bc00890270aaa40c4025902b041a01e481a84e9148239ac04a84c705d604847b64079807e3b8c0089027009240c4104820d205a142469d90150416012c815830500f228f404a80931eda077c75b8e6b116e131c4584079809640ac80a8689204e083480c9033091646847ed92bb0f8e20949338274802340b422b90310412083481685091a764054817804b2056024401f8ee3020200442388699205240d42ba83051bae3c7a008c101007e3b8c01d90310412083481685091a764054b6c87590eca004473581bb014630ec1639019061a35da008c75923521d5c90091fd020200fc771803b00c6082410685091a764054025902b01264b449bc8a411db228f416381b3206a246c17d901924923fc415392bb002207b46aa4065a0be39aa02fc58f0985014ea05878b10320a72025c03f00a639ac025804d00be019481384db08fa0782032c0790366017c206850d00ca3db4060903103ea00fc771812100a639ac8178dfb0ef24a340cc858f018612ea03cc0531cd6012c026820d00f1017e0298e6b00960134106805f00f3030c05f405f818240c48179029007e3b8c0328f6d0242014c73581b3008a017c813404b818240c40328f6d00a639ac8178497041a370403c8103205a406428284d701ae0d0c8148471019206ccb66804a819300fc7719379000a409c2aa88b52c3d03060298e6b0182030e26b902c8183143c01f8ee300ca3db409080531cd640bc10680cd204e036406180c12bb206cc0108dc11bf646b425d87790192163c73340d9807e3b8c06690270092143c0328f6d024202340298e6b205e083416380d90042013402b84bb04c237047ed858f0d0e018c23995331f56384417d82af202a08fc15287c10e8a0ff481680d72051036606690270a1e00fc77180651eda04840298e6b205e083405f81b31bf61de494680d91f56076408284bf0b1e066406481f30ef63c7c0bb8dc081b300fc771902f00ca3db40908dfb0efa40b406c820702a504161d9872d0a610336029805f1cd5019681680531cd6125c106850509ae019481881050b4a03340d98ebd017e510c6e080790042040c08084bd20323eac35883f105ce1834a3a40cd820a16b410680531cd6019481884d7205e033463381f91d7a4de47d58dc1236a409a066c1050b4a00fc90c820d00a639ac032903109ae141481784971dc63dcc0668ebd017e510c9bc95011b8201e400e8021204e001408181a9097a1554578901907561ac4a6a9324819b041410680531cd6019481884d70a0a40bc04c8497038e51447d580cd097a04cc6e0810100f104ce02695d9006a0c6c56740cd8bee00fc77183fb080e103481390290aaa11b40664105841a014c73580652062135c282902f007e3b8cb07935d222612ec0e3902720520fec7d5855508da480a032c4d7013216ac10182991c2600c4010863523260304afe903e80a740bc01f8ee3041a026c0328fab062a40b48188505020a3db42d5820322163dcc813855500a63c7c08f82eb098a5b4a029c5ab2c2a014c0d883ad1dde491a082c0651f560c54818803f1dc606ec816902f024207b40a9820701b21df46fd818d204e1e8c88591c30e9d03663d2810480cb40bc04c803f1dc603646e080fb026640a423894cf03363db40dc91ad00ca40b40be9026833703646e0902f026640a423894cf0eb2202c24b82ed206200fc77185ab205a442c81383fd085504ce24b80d905da40c408ec03f0aea062a06cd02f007e3b8c106819b081a0da48138555205a120488680d9059605dc78f81331eda04749f84133a28218bc04c81f91e5e04cc89482b92b910fd6099946111ca06aa099c747013200bc00e8135026615e472c973e86d30834ba2419b807e0da4813819b20590da6814902f06d205dc78f803f1dc60ccc81683dda23e40c21b4c99720590cceb1091392c3d0c5624b82ed007e3b8c020902f041a03f40f881bb0bee1e3c8168217098a066c3d290271026587c814848101b10b2e01f8ee3205e083406c84d1204e1554262850d092e0b2c81888e50a5e17d417681772d9e3eaa176cdc101f601e2165c58f007e3b8c2ba85ab1e3e3db40f98d6881b3143429540d780aa5b5203cd02b205a40bc6e0820d0a0a01e4296803f1dc600ec10684c509ae134c26884d51cd6409c2398c7d036606ec0dc8fab1eda584ca3a4079a05e00fc7718dc1007601e4262851f09ae13449f48e6b204e11cc2aa8c7d110e06ec9bf8cc5065a301a03cc5f5205e)))) (q (q (ReplayFast.packedGroup 6 0x193c5c7862d1c6e0a1203fc1612b11014e04c838d099a42a452b8a73093e28ca024c15d10aa014402986490092025c80f816126ce01ee1df83bd06a1012602986490c8210c423e808500924eac4ae9323048e01ec352886f00c652ec1e6904680f7014c21e93ab00cb52248904063867613341c680558cde41d2029c15d10aa418c02a8053213a1454285848c80ab01440ae802b012e407c0b086b513224d9cb2b83e30de6462c82b835080a7418c042804902ba215402889b7213621fc325871b1e961cc413585f1264e53b2024c04908fa1904a4b404d805200bc87d404bac5642e2024c04902d258cc24090b08093152c014802f00a2012422f804b1f0a08240428dac8097012422f802927560e340428d20809300bc0b48bfa808f2efc673403f81ca080c09b80348027528c73e40118022004c02a902c8023011c6e08049204e12cc0249027002600447d5804b205600fc771820d205e48342aa804d098a131c735805307ce40b2029c4c528ba08a467f950d0009013601f80491dc6409c8178555008e062c0b4971f009640ac026903109f60ffc6e0803b00223eac2138809101a201c3b084a5234a533c2c78f6d284239aa026c047023a004a024d02d00260834283852b041a004c0248e6b0a0e012c8159033114a40d427e80111f5600fc77184c509ba137c0268f1f0aea15cc81885af0a5e17d430680531eda0724a594053824206e4ad5404d841a004c0248e6b0a0e012c8159033114a40d427e804d00a640c2026c0471b8203ec01f8ee3007607dc0a4940d1eda1e0c0dc96c6809313849894047a05a443c0088fab008e05dc78f4047a05e409c009848100ca012c81583ff098e00fc7718555009210b401f8ee300223eac40491d52c420f72009c0111f56004c0bb90291b82115401f8ee3007640b402381b3009640ac814840300d200447d5809114c658748f68e6b103246a40e387611eda01fc9d2812102061d0c0a3901904b61cfc7ed805705d1011e81680111f56004c025902b2052100c01f8ee3041a05dc6e0803b205e30fc2388e6b2c3a47b49bc88151016409c42096110aaa13142c595010009004e0268013007e3b8c78f811f009640ac814840309f201a40088fab0122018c3c188210eca35f4253858f0d0e011c81885911eda01ec0d981c71cd6010405280ff01561d0c80c82c704760a7ca8a901480f700447d581f903ee00fc771811f009640ac27c8091035a40bc1999027205a40cc717937901b240642ad8e6a808f1cbc814804b2056100c27c8f1f002601ec22c80630f062084253861d1afa5874235804d007e3b8c08f8069012208346a990351236196493e8fdb008e1d0c12080c30b263db2061c069009640ac048803f1dc6047c20180470e8608ec27c8821094e1a1c060c3a32b4d018e025902b20523c7c009807b2c3a11ac20184f9009a00fc771811f00d200447d58091041a5034b6e940b209207ac1b390311eda49f47ed804700c6129c4118745047608fc80a8f0b256629bc18983a325620fa41f083ed0bde06b4a6882e103ad018e10680951482012c343806280f700fc771811f009640ac20184f9041a204440a8821226e129ca0590490d0e40c47b680951482018e48d8f0b074651b2026cf1f2052012c815803f1dc6370401d8063009a5872031cdc108aa40a2029c011223e3eaa009c03f1dc63c7c025902b205213e42628053204e131c73580131b821eec024829d009b205440c91370ec23ceca064013807e3b8c08f804b205613e40088fab009a3af46b081b31eda40bc0f9846d1bf6004c3bc4053a05a131481480111f5608340298e6b00c63704243857d00f3181c29440638096072c81540539e3e40b4025902b205213e40088fab007e3b8c9bc81c71eda07cc0299019221e370401d8103205e11c403d80130ead014e9bc805905d21cfa022c24906b90046008902c802f131c9f64011802e012c8158063204e0ffc00884fb03e2024401f8ee3205e155403c8dc1008a3db4029858f0182054c0ff94b303625004061846d205244248178063204e012c815803f1dc600440228f6d012213ec0f8801700f237040a980530b1e52cc0d89033075a082ca1a8eee8187004481785f7009608349018cfb2b8640a4a2e86c519fe274426640c1809640ac0488063204e004427d81f1002e01e46e0803f1dc615541ff846b0902480c814405380c6409c008902f007e3b8c2aa85f700a620f4060846b0b1103068178053107a00fc771804b20560044031902709f615542fb83ff041a47ac2c4885308da208481484a50a0e499a029c04b2056004442891ea808b04840da85911bf64fbca194017802e082c01f818e802f012c8158063204e0ffc008803f1dc6005c235848120522f8c8174017802e3c7c00885cf009600fc771804502423db40ff80d9036255fc74e4045802e3c7c0299019222e3f6c06a80cb00c6409c00881f1009640ac01f8ee3041a011480a8305047e40d49ca887d02761e9c04a80930bea5a1c10b4045802e3c7c029901905f6018c8138011007e3b8c04b8205112240a40608045205d030601f8ee3036606ecb708e6a80a7083417e8301202a40d404b887c802f012c8158063204e00fc7718011281e03046e080171cd6417c01f8ee3023e012c81584fb08d612040299028818344dc3ae87850f4a) (q (ReplayFast.packedGroup 6 0x6662689dd0e0a36bc14f889719721f6c419862717aa2e8c35a853b054e1334149801929c609dcab9854f0832327c65742a78e0a0a7c65c8c4d1b5e225c41987db17aa2e8c29d862710520a9ca2d8276854f328c0528c9f2c062b241138b7f195210842ae8caf099e04e4866429f997a313432a952328b6054a14ac2af0ed90a4e12c950b17fd01ce65480a519723134137846b08421b642938881110620a43dc8863099e0a4c14a8bbf013609640398cbb0d6a0be43d88d7b0c525484703429da716322a14cd5fd096109ee1d7853084ef475c0024275898a0012139c5131b85098e2f1955484c3170c4c1425dab664a1a12dc6d1222a220c36e8b9a84830cac5df421b8c521e4ca468267056a43947af42178622466c178420daaaa4e9c78e41f78afa58dc333944883eb1ce463691f12cf907ce21081d883d75a4405096c883cf00ac00d899104d507660a18bde83ab56bc32641cb8b82184a0e3c1431de106360c6919506d5071688c8bf4833725f445e89e08333597c660418d86d64444208865082fb18ac328407180e244ea0b7c06d0d66440c39a84f082cb08dc11183c124e603da0afc733204217b208ec7370d820f0408e870a82a71c141eb800482931ecc002413b8c52205c13382692dda12e401a41339d124b6c1df8ed4824709bc008411d8d5a594c4f289d2820b15048eb41038b960ecc05d81e7139d040637f89fb0cbd03ee6f181c4814b30a45b686fd014a51f466d40d5866251ba052c3bf18f2040cad480a5179204041d780d501f60e2c008828521ba513c94f843482070354080873b1301040663c8b6d19b60cc461480a517921ad406a93ad068e09641ea964f0ffe347cad487e925ad03ee63c95a9289603541c5801081b31ac4ab340d59a46035406bc3bf19b6348c5958da0819b24ac00240a5819a348c05280d59eb631e2052c0a5077e336a066c0a519b6460463c8b6d1852032e37e889281931bf412f92af01871fac87a40a5865a38ac614407d8d760cc436940638b86001202acb7d19de34dc5ee8cbd064e30f2025c3cd065d00e66ca8f5d051e3d8200ac03900aa00441b3803f08d637ac06180151d1602948304039807e0154024806302ce015c4db887f232a09ac73e912d070615cc24992d109210056061803f1bd6015442a804900c600441b3846b048e48dc0b78e8b20c6426401c807d11724ee43ab875920ea42a48e2880b05fe09dc139801508521314a778fa30095030e0648055007e55e403180490186572c896925b0ae60c3484a81190925030e031805502ce215402480c304d238dc43f40c380aa00fc06195788193015401f957900c6059c6f2887f01870efc19d406380aa00441b3803f012a025c044809301323a2c6f5906121523e3407d830302da018c79990b903e6048c0b240a5a33a01f2031c0e901ce039406d805510aa068a02ac04908d6091402a865508c223041b38063012a026485490a11f1a114c40a913723960e04799406380aa189c0248245118255bc230895d11fd01568cb8049a4c60014a2393ab00aa2e040528b0100c6194c390970916e60124a5889a710e24a4a024d263000a4eac02a80630ca61c84b848b730df6193c31686f30de2511c5c080a516021aec30e8049162610540c880c325ee48cc5a340c3800a579454492591651018e9d59263000a511c02a8b81014a2c0435d861d00922c4c5b480630832110421e843116e61bec06180c9138e2a22064c547000a511c5c090bb0b7e26dc20a8edb0322069459e936d168d030e5b48419170252c44d38879105a1322052d3ab24c60014a23805517022da40318371171e188ca48862710aa0c6420c843116e61bec0528547296248b202ad3ab24c60014031805506e22e3c311862710aa0c6421880a50a8e015442a88e90c46189c9d59263000a018c1b88319171e10c40529447009245443918721292200fc3658a1f0186032408c841e8193152c20c841f248249942a581590192116c5c98bdf179d032625595a2818714b420f40a59ed64cda02ac049007e02949d59263000a012401f8dbd155a0ddc1df8054814b0cec18683bf07c60a1c77c4049a756498c0028063288e00fcae58161273e5aa435a8419088210f44ae861b0c4e2c04185804901360294178951d021642ec06180c90d7221bc74f40c99df20f8c13140c397022da4a5886bb104e1a2a052c09b052e0b746de8b8116d255a443c882d099d012635a95cb02c25aa4313830b000a186ca2382f702ae0a5c0248b730df62e049af8b0080933be40248737078e0e32024c3bd078e057a01fd3ab0092498c002803f00c7025c04980630d6a15b2031c093012e4d242558956807f0124a238063007e11f4042817b0afa4f2cb5493cb292e411c2bd895d07921bd48d1831704ad00fe02493ab014a193c316862b0de2018c041808502f6060c0c085792dbe00fc6d68788814b01249cf864f0de2018c042817b2dbe0d3a031c0490106018c329864d08fa592c4db4063810601249318005288e4eac35a95d900c6193c77286f10c5605a4b6f9633097a1204809831f1ffd018e9d58049014a1ad4391871b0106511c218925f010a018c6908b9924b605dc1fc40a58092021404180a508fa18f406186752b261b32061c0490106029423e808501862ab4a5d827b208d030e0b78284814b) (ReplayFast.packedGroup 6 0x4abc59443f18e3a1c7c8cc43d780063a9c75a8d83256a533a0ccc441086239f4230867f0c4e0fc47664081888210c473e843b0a5a3b6c37b8b4101024b1435682472c860f5ca5d40818a860f1c2968441086239f45a08edb077e065c21e9489087602040b086b504ce01fc178800501360a5c44688a7105647dc2ad9107286237cc0cc84cb1955156eb0c84cb19ad02061e38441086214b476d843b27ca150c73e8b41077e065c21e948923460204002955b0cde0ddc883961920dd02061df83c7088210c4296956f1cfa065c21e948904b2020442a855b0a9f19bc2a7455b887a1064ab082fd14da4ce437f8c2a8aa3558464345438a5a55bc22084311cfa2d0476d83bf032e150c991833a8a9f223488387cf242e2ed22a1c31d087a522421d8419000a0cec0b08381220e58649168cd68a5b190431c8048883f11840fa867f15ee0134218844107e200fc898895d083e036c29645418fc6522438c452f8d1a3482294d5a705e9147e188944f05e11456070923c8a031404599450da7162cc2281d38b16650f969be83e48a0344bc48544ffa93221ba27bc54721d113c629f920d0af617ec2bc44e9a92e4c8a272c62f0cce444c35143a58d6a15242a59323074a00d2270c12512c24b6a26fc82d1e91135686590d70cb6413a261cdcb143611cc238903685b30ca416c44bd8fa60062259c7350c1d12c649d8d7f05220a3c76b40398072366c1458d968957057c1948a6a89533c8c32d8f38894f562c3b64491a5f24ff2244cfd51b5611cc7e34485851636ca240d1e3003111f67508a0088f3024c2228ebc8343068480d88db0d5e1cac352445b868e49e44854457a92e0e0401a4455ad6246ea229c6f9098a1d240028451a2ae53fa225c2592ac110be37e8e2b117a1c6418e82590fee56e4178442d8b8a4baa215c25902724fac002442996a6084454344278c7239c2212d551114a555209dc9330275013600e804c873b172c1ce44178cd2109220ac8d911d103ae31780ea8807150c21744018a7e105a1fdc62f23190cae079832a80f3045c03c43f18c6643aa1f6c62729c90ae64f782b8874308041d043e782322af21eed29707f10f5e3788db48717039c1dd4383abc25a2a1c0c6b12a8d0db6244942a86d315249d8434f8e6e25621a1ce651fc50cae07a8670864f4dcc63841f591fe2e3a0afc16724ea2c6c0fa917716b21bf4399815f18da5a9c5ad8b2f16be14d43a488a7068e1c0c9cc91150fd2195c1b643238b920fac3b886430e210c6638e855283eb059c93a8b1b0dfa07d45ae8a7f29fa2d220fac32702ce0c644888b4912ea58bc2f18a25256e2d6433e820d1e3a1ae437d89951af6599c0fa96fb160d0c6612c8b1b06460c62193d1f102cd0c8e191953b165d0c8e1c4816686334ae40b34317a3be1c7438842db9b9e591a0b3c16716c20b6c58d956116c1059e0b38b1b16c20c5c5ae83192aba29fa18cd5051ad62d6218bc16716361acc2e1883f167e0d24aae8a7f13fe2d6445e84431f69059e18b8b5d261a05845b086f902cd0c5e2fa831716c21be4036816782ce494218bcb5d16c22d2453f821116365414b878b5928222c1a18acd3519150c2e30e938885fb0bf461e830b2db50bf693a82fc86170efc17e42958d825afc455829486030d1437b42fd981a2c8c17dc33117861b62176c38d02450ba63848897113a1f2c3a890db0fd6189208ec3bd02390b9e21888f282030a2c08042cb83265cba157c6290d5a0084224948b258a35ec98895a101ea12ea115d3450e4208aa149d6f51bf104ee09d879282cf231c5a440c3a5ba29a2039d255201500660398019032e32f200cc0c300322ffa061c0c3197a065c03940c382ce32640618293055e0b2c16dc25900090b2eab08bfe855f01cc57b806d19722e8c37f9576852704e45ff86fd00e62b240a182930149059e5ff86fd00e6059c0618139052710e400282592a55071ea96933882cf2ffc0528167070a071c0a18ac9044e283a0e3c38500e63bfc0b6818b09163bf20b3c139018718c45ff4073852601cc0618cbd193e20bc5ff401980322d12061d6a71972059c5d18b45065201cc14980a50df649d464c82e7255e030c65d4167ad4e0abc5a2833107a632e403982cb02ce3fb43ee8ffa82cf01cc5a28cb906620b2c35a82e907a60a4c05286470c762ffc1738cbb1c1a00441378c4d02ce0b6c29387dd00da2b247ac81c685b7328c838911705b63d4c3a3839085d32d141988cb900e61c54165c38917fe3134a39950a80e72ffc0398b4504b2097c5d1806d000a32f415782932ca20292039cbff04b22b241658cbd0526328c174964f24ea32645a2825f17460bb420c8073136a0e240b6905a85db593c65c8d7b05ce32ea174c293014a2b240a18ca30d6a1acc1748ba3195259a4b55852720790ba65648293014a328c35a86b3174632a429380a10842000c4a38f0285cf0a4c05286fb168a0cc4170c6bb11090b2e14980a5193e540c5ff42b98b8e51fa153d5db209d0a4e5ff8293197a1bf415382afa4ea3262153d47d16890a4e1498c4d1ad6001412c8a5f17fd0a7e29f803111ae05a437b95072c650a4e6b5800504b214fc4ee816d2d3a3ff4744912d2ade2ffc1a28c8906be2f2c3f184651142544465c4073989a05840528c992d4e0cc4039873300da40745648d331969))) (q (ReplayFast.packedGroup 6 0x262c37e814a80a700b41de801300e20c740298119071a3594928405380a614fc22f816b087e5a0c38e83c9208e41cc07b445f8a7e15e41e49046887f05ac0b480350792411c07b84630aed01c60168071087e014c219816902c21ad44db82f5073e3a2221fc071005a014c219807b0a7e15ec21f84051b9a3d7c9b28960887f14fc016805300e215945dd9695073e0da2219c1610a7e0084b418bcb0e425202038c093005a014c2228c1d00e202fc07184bf00f610cc01888d71ebd10ce35a809300a601c403d8035086e0dfcaeb841d88ca1a12038c093004201645e540538a7e555a016c1610a7e1ad4016801f1ad64d6a016c403002625ec20e807101261ad40b0853f088a10cc9068053005910ce049844508f2549402c8e632c1652e220ec53f28d901c635a807b0026058429f856d05ea44b488b8071241a19041c68e892dde0d72038c14d0a7e44b403880538a7e004c0a6912d06ba1bdc0aa83f70c76014a201c07b002614fca3686b5227a100c2b69695225a10740aa814d06ba0fdc9b28350883b445c90686411d12053c1f481868807058439b93290d6a100c19b92cb285a4832201c1610e6e4ca475e8093002614fc9a891db05e202b489683f702d205340c343f7806a0d7495442e38866300a099d23b05f101ee6ee8161087a0fac90692950e4204cc171807b224a0fdc9b98bca87ef11741bf407b87ee118422f813308060cdc8a7807b10dd100e29f843f1bba45dcb74843d07d61c8400981610f62100c1fb8461241a4a5409982e3099a065c1c68b0120262da40918c7487ef0fdc201cddd087a4f0c99291ef0a161424a6543f78a7e10f49069281091d0b8e4f59113148e0b8c2474133887a4a546ee813306ab00cc1aa4133887a48341fb893313ae04ca1fbc43d2786004c0b083f70806025404c80e72e161254a4d94392ba9100e21e92951bba14fc20183551775100e21e920d0a7e1174940843d2786377422e920d13ae100c1f5814d0a7e10fc009848f083a4c9456096f511c10fde009819707190d5e0b494b3006a3b84a4d86da86ab1ac431b8354846308c42974355856613aa18cc0351b9a5aca016c02d17b1004e0098e89045a05b47fe422d8a7e10f49518080805b007c8c44013805a004c1f5871d18d9004e11686f3005a1ad4325948b00265a740b0868508ca39f406d94a3070a43f2116c355241e08b49a3402d805a0d541ab822d2e5200d2116c0e701b605848f2899080e314fc2e389ef00e100b61aa8353063200b2009c35506a60c64009802d8042006c0b0853f2d061c84a6f8bca802725d41aa802d00261c841164013877e00b40b0801326520d4c18c96b92096469cb4795c51af24d42016c161005a12541f48990805b058400985c12769004e0b0853f0e3600b49e1873d0c1215dc2028012805b1c6c0b0802d1cfa44941fb8494805b1c741aa802d04591256ae690108633107c1aa835709da0c6404c8035081a5a7218cc41f0de60d541ab849509da1ac40b0853f0d461aa404b80350632158c20285310e5215da18cc4ed083e0d541ab86b10de61aa404b8035299a2984232831918da12b2276c155092b107c24a86f3291513ae95f86a4892b24cc20f835517e243ba23fc3571911107e3148e8887af49fc930437f8c56533215ec28d2009092ead6962d0351062e0b085cd276902060cb8015078e0efc499818b010228144c589e9268205840cdc6b5085d062e57b89ef2e02172ca44814b16564ce437f8a5d13fa45e4476414b940a3b145334081883e001412c93390dfe066a00ac3bf0029016e38c93870fc60d241b28b4704be2e9200ac16d1732020400a8b8f1af6065c1e683cf01ee1b3c042805b091e11740a591272c461cc20a5cd7b204245041e3816d0ade51b40c5814b02c21ad49b9908683174724728414b9af652240a580050d6613b427592d3030e04e499c95650c621bfc3b9414b8cde153c883959e80b7020400a816d17320f3c1e680f7009240846bd819708fe14648f7810d0af615f4b4e800500fe14cc2e794890cde441caa94015878e0efc12c8081032e0d9c2a1948900b64dcc1228247067621540c59063007e00541bc854f029657ec0bf85511c11062e0b6864500b6091442a83c7077e02049b9801f049600cc76d8247032e150ca4483cf079a09645cc80f7010a062c7948ecf030e4b1409c854f2aca18c4afd8c8683170efc02d8197048a0f341e78b9901ee02141e3802f003e092c0198edb2b5a215404093730676091c896854304b211ac588814b030e591c08483d680b7150c1df8197079e0f341e38259010211ac02d855b0c521ab490f88f3092a56b41bf8b9901ee02140c5818706e604540848f291bf22d04991855d057a4b9c1ebc6b907ae558417e95fb190e2aac56f8c0e87af52241b3866f0a5a0f5c46193052e450dfe3148495079e0f341e3837f0d7e2d042b9805122ba15760108269057a4b122adc05b078e569c0a544958a8e17ac35f85788297065c2a19489077e0f3c1e683c704b202040b688c91732107c07b80850316061c1b9820b022a04247948117294e2fbc24a84ed0c8a4d442a7916f2bf65584607405b8a860f3c1e683c7077e020402d8fbf02da3e1cb4d88c9208e11740428e7d0ff61bdc0a5863b092a1464396863f17de24922a1d20f0a7e44b49a3452d9726) (q (ReplayFast.packedGroup 6 0x135c7be40c1aad6023404590f923461a8434f82092ce234ec64980b11c7239342b7867b28be390a005c0bb0062002c8d1869f2aaa3c2cb38400b817604d4ab58733006206cc063800b0002033c046808b011e350406085ab040606c470792cf1b7e4f2471681270b96371c00181c91ca6503c3c1878523521e940a38215260a429449a40c185e6080419183d081771ccc01880bb018200c40468091011e3dec8d1831303a60e1c8ac41d3812202340478f7b0062454c1238f6504aa43e47b78733234602ec39786971f2e075c4c38f551f020a2c7ca85f7123d04d639980c183a2074c20440bb811602440478e751962454c100802f049500c6048808b011e02ec14c80c105be00c473a8cb12aaa0bccad683a1005e04d490982c4806355ac16f80c1053202ec1ad84250766508c2198435134249140184435887e508a018d1930062049c90e92ab097510ce078830f259236fa212c2df2aa90d6e16f80c10532531caaa42df853202ec16f80f3040607f41038cb1211a5b4a16fc299018202ec046808b26160b7c52396390062463c1498e0f06e638fa16fc0910116023c73a8cb123264b3ca1b802f0dee0b7c39995a7070e1a7463684a685bf022c048808f1cea03d428b851326d20b7c47540c18ba202ec045809106b6023c73a82b1056a0304658435b85320d6c15a842486b70a6405d835b28451096523843286b70e84ab593c88647022c04783891ce50b7e74a82831cd90a661d980ef8e660c8a05dc3b30e660c8c0778425015e02ec04680912a2e10d414c835b05be35eca2386830a4e48e47c9435b886a0a6431486b501120e442758969231e55ac36495b72de90a660468091011e55b4ad38f7a81df109405780b5017602240468091011e0a64077956d1ef6352c16f83ed11d608948538a2c81df02bc05a83cb01de17bc6ba4299a38e0d6c1e5829888bf27248338964884b1ccc212443f8362444c9ed857f279203cc9fd4433a4d21302212c1d3076610261c387268807022c04790ab065a490c36c438181124c221abc08b011e308a1aac7cf21550afe93a835711f20afc5258989011a022c92c42bf86ae23e42018955057e29c41aa8387011a0244045808f0b8220fc4c489e72d861fcc3e7882b10e20e0416b94a90d21100e1c38355011a02441d796a314aa100c42684250b32292c2e787a888071fd42048402857f0afc4c44429aa623f3a15fc35711f20afc4aa808d0116023c1c384290752279c83387f30fea1f3c415879d2236292c1c092f31af510a61ab88f906aa1cf4046809101161c9cb5185c114aa292c213cfcf108a446a15fc35706aa1cf41d782bf0d62292c8b488f9011a02440458a551f9e213c3cf841e884b0d5c47c808d01161e7420fd11b13110d5e1aa8357083e4d4c538441f86ae0d5439e808d0122023c155945914a90d5e4aa835714e224a44c4808b011e097c20f87c905ad107e04691f72d86100a1abd14b06ab49d42018091011a0d5c93a8a5506aa292c7e7884f0fee1026833898886ab49d4046808b13120e1ca1d88f906aa06fc3cb91f720ce100e1de89e686ab0d541ab927514aa0e1ca1d808d0122023c201859b0b3214cc2fb80ad077a560cb388f7e880749d439b838713120244045884b109e20ac3fb906713ce0ea478284cb14610fee5ea892887ef47348334357811a022c93a8989077a279c83387f30fea20ac3ce835711f2446c0e08387149604e449083810b7644f44aa438188320244a84844314610d5e1d8873706450d5693a8a6486470e1c9d442af897a0bf214ec29d05f9052e5748cd704223452038d1770a7e05840388323053e0d54aaf8381055e004c149807b029613841ab4381a25a18dc1c0435785260d741ab83fb0ded052e157801300e20a7c358807b02c214fc78c935b1266052a1aac323055e004c038829f05261ac403d86c126de3c043178acf006a4b6c22281e1292d0c8e009829f00e20a4c19186c126de2b3c5e54323802601ec038829f05260c8c74482af0d62058429f93d5241a4d6c270835c864718bc31b8bcb0db62582157c07100260a7c00f801d06ba107a056c0710d62058439b90532d320d54499852f066e0abc0568432855f004c038829f05261ac40b087372d32414c962807102c21ac4499873720a65a641aa868d097600d48dd853f0e5e484c0979648853f01c4358897500f614fc14f85c718d244b493b8444853f45dc29f8071081244b414f85bb2c82159c754429f80e20ad429f82950e3a566c2b24295856a1ac47e9958507961cbcb1380fb2935014e03886b102c21ccc02990531fa65a6414a82b50e5e561214ac16100e21ccc82986b12d320d540099275052a01eca5182af02970a7c1fb40718026058429f802d24ea1ccc99480530be64f6439080710b920584a3683d101c24bc48ed4071805a1ccc9ec8721275649d40b094a3084e483429f802d0e664eac98a816126520c8c95c81750af606040bf815527fe04e4038863b1d120d141cf807b12ea058401687332652014c93a872f13024eac98a956d270e149c17e897f1ba6052c0af8c0525be2a8a0a5c48902961aec2148aab25be303a0a5d0c708e6435a038c53f0aca1c840b094632a3a2f2c6db821880a74eac95c853f084a15e40ba920c805b00b40099177099a0ef4201402da2ee25d401683bd00a6) (ReplayFast.packedGroup 6 0x1be4048808f0e121c3437186ff11d603bc810800106a602049e991e91a110006005803107a6133438486ff11d6031c00780d3019e0344046808f024e00044bb8147001a056c09a8f771ef20dec22c84ef1e2d04d6005803107a604d4266415b8122023c8a0974f20d10036005803107a6133438486ff06ce0244047800d036204d48a08f270f0e405a006c08d0122022c0478e3b1ef6384c7be4001801600c41e984cd00020f34162802f2b590006a3b8127001600c41e984cd0e121bfc4758367028e0b049b480012282531c33d4001858e003400080d1011a02446588f651ede0b7413c8f810f5e0a2c1324147801600c41e983cd0999049e8e080ef001600c41e984cd0e121bfc47580890122023c09381b1026a11948a09069188659d402b89a31ed504d60d8804d1375049e04680910116023c71d81471ef503be005803107a6133438486ff11d602242ef83cf143e17141e383cd24e606b403191c1024d00c600580c10e12002c018870101de0efc4ad40ef80161c04018813501de0ef44c7413581de419c3fa884d00161c043728135011a02442cd89aa826b00c4005808f01de04d437186e70e021bfc47585eb29961cdc1de870b0d72263c7f389bc826b002c060870881df0efc01840c1912e02ee4ef800a806300c41e380bb01822354018808d0116259492c801313e5030606088970fde00c41e3845e8183002c01880890e1a4c2400989f90b0627ca018c9651326002c266808d0122022c0478031126e18a450487990f9a1fc442482d708be0964002827713e6446c7e788d502de27d2018c99300161334044803114121fc422f84b508a627b2018c00b011a023ca0b806d139204d4002400b80160afc486800b057e2594018899301de24dc04593d680634ecc018400b81de100c49680ef080623f400580ef080603040e4894c818300c4201800b01de4f3c2ef81bf12ea2512005c0ef00160afc45f88d50182237437d835681f7097c16840c1857e002c01880c111c616ec399838706125a62060c2bf0016235407780c1117d03be018805301de056c00582bf011a024404580fb12e6259446282fd12da14d41088edc81f700c43998c6d01f603bc0ad82bf03a606fe046808b223606fc3cc89ab22ae580a0e9c0a513e6245c0e4d00d04221e7440193a2837f0234048808b084d03ee37e815b0016023404888e3298a2372077c0310e66056c0058089011a0244045838701f617048d58fd90b9e0724427859911c625cc4ec906707ee1fd409c879d037e082c07741c9870e03ec01887330b8246ac0ad800b011a1e7c3fb81c920ce598c9e7895a8393023404588d1037e070410581c881f700c4399815b001602240468091011e03ec3cc879b0f2e455c438916123ee074c7e785990b3625b42e786e920ce55544ea86b9144a0a543498a4283a7056c00588e312e628dc833814313b2242c1e389aa81f7056c005808d011603ec4718973223628da07dc3870062002c0468091011e4f3c07d88c511ba232c37e8fcf1092213c8ab87f72a16419c12c88d10f26593c0e988f081f700c49d593cf0e66056c00582bf01120234048808b037e082c10485990b36173c299955505e61844309850b1d62170c2bb92d501f6515429286672966526c106420980624f3c1c3808f1092213c8ab87f72a6225b44d286fd2a16419c12c89d50f26593c52181d3844a23aa0e4c13901dd056e0ad800b057e177c462896504aa0bf20adc1c900620afc046808b02b60824399824b13920eac0e989f32236050ca42424b82b6092c12ad00d042245fa125c5df0412056c046808b04961f843ce911b014a552c0e0424b8bbe242cb01954b014908260e485df041200641e389b0841300c439981c9041231b44c7420982b60e1c0188733057e46ac2de83c71326392c4cf415b8392002c468815b078e232a0e9c3872d31056e1a380310e66002c2f596e50e22239435c94411176056c226866711d61c0c137836f0ea619820e4c03100160afc1c7873312f631b4018413584b2524a018c031057e280c00588f9026a22b43ce900d0bbe299209ac6fd13110306045808f018242aa018c00b11f20afc501808d01162954018900d14ca070409c8135145e292a09ac00b11f20234045841f00630afc501808d0122022c047879b0f2e1f3c8b090ab1f9e00c44aa40ef8b825994618943d26f2442c3098617196103063e49161011a02441ab86df0b3500c60388a4a8017002c01889c501820f1c4f340c18016262437e8f2120cd00c60058989001600c44aa800b0dfa01b48538a308063002c15f8a030116023c1fd83550fbd002e15f8091070200c400580c101de1ccc2e88135129226ac4b98a27070e1dc451b934b141a1a0448c920711d504d6005873301de023404883870ee2072437e8135298a26920e4c08d012210a44b6413580161ccc01883870ee204d44a280cb122d04d637e808d01225312077c3c70015030600583ad01dd02ee49b89c9011a023c4b2949304be2432005c0310176002c0609555026a508c046808f028f4a3c7be4127879e049a09ac69f2345049e04480f706ce023404794231eee2924083810b06f20ddc34d40c1801600c405d80c1284655ac0448209024e17acab694a7225602c46d696f4824f02ec018800b0e5e0304a11956b011a023c2f583872b0a))))) (q (q (q (ReplayFast.packedGroup 6 0x518c1788209866e34820fec3af28c61bcc33d94cb1b6e0f0c289854483f344f439b88df0b3e3f4c26c93568003000453c41f7800243ca0e9c00123790726000927a837f000440f41b98002479a0d8c0010e8904ee09d964683530bf474d8018834f1bf488a418ba3ee45840c995df20f10626a25851e82ef2654446808f0d721f3c12c82da82df1d24228808e82b74dcc6bd95a6826b15242bd412b8dfa5602090c25f05b10376089910f0a5649f49fb40cd84821bba055c733092101e6a2e85e3256e58bc1bc81f71e3901ae09080cd0256051c03c83ab0d6a01aca51821b260501e670f806b024202ac03680791a022b74a82807119f102ae090806b1c3e02ac70a80dd198e51f40b340dd800a096406e8709112e22743ed875123c6325c4918b4281bb1c0409a867f133a056a03cc0790e3a056c0a4825901ba297c09a8af70cfe267203cc0790e0204d4b048af7031501e635a8709112e1f6c9ec87252946056c314814904b2099c03c835f26c60c020adc0810999037638488970fb60524499825900f20d9421e8139064d01e638488970fb6478c03c406b9c3e0ef4090815b003201aca828071195901ae39b8ac701ba32b42c1806b0e19056e0908e1f02b624ac35a8737075e23a40029329077e57a20adc1210e6e387c1d78d0102b6096400293292aba33e4add94f882b722f40904079958e01e4656412b819a02ac095815b077a32da0adc0ab0242341c0ad8d31117a096470a874910c60efc6428b77177e3184580415b8d620ebc52b862902b635ecb2184310882115a0adc3bd125632da095c0ab024233a44df8b76819b02ac70a80cd0256438c5eb41478896001209dc2972af904d637f8e1f0102320a095c0cd018e3fca066c121015604ac683813519420d240668add13fe33e445e82591cfd0336aae80cc826b02ac6838e15076e4824632412b9c2a04ac1df83bd028e2bdcaae81350276097c7194147800a096409dd12f23c6297c6254135973a2a4c52f8f410286096409c8bc708720012095c3bf16ee2f5c1948a57190a034c9eb8b01023a0f0457b8d311a260b4c0508cb715f208840124121815630dc59081211c42302a093c2111209048661b8e15077e48245f6406b913e218444e875100d502ae0cb873318da057c09080ab0e66319409389811a05049e60b834706621efc03e9207194234145dc94172b764e1a090d275198d031e5298943175902ae03880ab1b162ee2055cd8b182e1bf493a8a5324a101e60a1950506ca388c99d404f84e212ea01bc0052a9a2ff413b401d842233d200bc6bd24620b347f640118022044c8584011810e457c02790991dfe01e485b8011214242d41fe855508da0ccc9018f3302ee3f0a008c079216e021c0278037003a457c93e905f002e06cc0084017a1323bfc85a85551d16005c0bb8f332c421e0c41091a927e23e340fc81ab07ea163c85484c707fe13ec2524017a1323bfc85a85551d163f0c14481f10bee4fb43c68017098a42c413a82c72152444c283871712423b1a008c079010e013c93e80370042006c82f80ab08d2069c85a8fff1d161954008800720ea42dc0638fc3031207c42fb816b0f1a3634adf40c79e5205dc187867680f3021c8af927d0042031c93e905f22be021c00d801d009e048403c8eff21323ffc85a855508da50040af8c1504be4e7c5db41219dfe426474581b3051206e40fe8f8d216a06a40d594610b1e168485484c7024242842368620824307f428980f71b520ee4a4e4079810e457c93e802100f2031e850877f1fad01e6043804f1dfe457c84c8037003a006c00f905f1d160ff485880791f8603f40638f8d040606aca30858f215213e426390450949031e82f8e8b010e007c00d915f2132013c77f90b100f23f0c063927d024242d42aa846d0e2e0bac13a8ae480f301e485a84452d01031e28490b08157021c0278eff22be426482f81b301563e340ef812102ee42d40958f32815706cc07a8087009e3bfc8af909924fa3ffc01b801b20be3a2c09390a12162031c28290b72152131c09a876727f202ac9f38fc3058e41d41138338826b204cb0f90b4824f141c858410387861ac419b89331a4257f4a7086a681f71a14323848e81df523c34240d7957e2a249038a9a81a732145bb920717ad03467768b28819f523c00240c78a1257ca060c3af13b502ee20c955881230d2437e874922ae53cc047cd7b083248b4b659114811b24ac8eb408b8272040a044c3291b2100c66128aaf01422e4a005c97f184a2abc61b8c03262e2e4a000c03101761ff41ea8031065a023400086ad001602ec44b808b0e121bfc475862f0112594c46f82b3011e19fc42c8af703aa422c58b93c8811f002c05d889701161c2437f88eb011e1c3400080130816282c2c18a14811f000400580bb112e1c2437f88eb0d824adc005808b0176225c38685870b0a1c1400980d6811b002c05d88970e121bfc47580010d82102c1b8894d21ce24f2045c0bb112e002c6d789070062002c05d88972a2223ac04680010116023c45583311b5e1c244ad89310dce03ea046c0bb112e002c04880bb112e002c6d780bb112e0004005808d011e256ca4982590e121c3437f88eb081626c42c38149133102466d7898e801f1e4c12c836506be04e41a282b9001b04ec7f540018182002c01883d3099a) (q (ReplayFast.packedGroup 6 0x2e61de803f013a596400585c125361ad40c787050d0a0efc05c8eb9219102e68f0862920c62914acd822705c900fe01f804f00160ef42f183bf02ca3ae4308404f813a1cdc005842d25360ebc35a8237077e0ef495b930f017d00fe0058933007e08dc297403f801624cc1f2809d2cb2002c0318737075e0fe419b81630205002e04e83bf077a002c0278241007e0d4424180b90c52036414984e8809f002c1de809d075e1ad4382905f009e030434295cb04fe14a2060c04f013a002c82f83bd075e1ad41e0862704ca021c19b89c305f1013e04e800b077e03041de96590c5224cc06c829304b2013c991829706b6152c0d485790e1a173c8a440efacb64812060c0c101b20964499800b077a0274b2c870500e214bc19b81072d2a021414b8c191d36327a06cc09d0d6a054c0fc8d7a8183002c1de83bf013a0ebc35a80d9017214ec09993cc81730ef404e80d9000a02e435a83af28c603bc378862d28da030494f40d980160ef41df809d2cb2099c134815d2b4e013c42a803f09060d4431d949706ba284401a404fa0be445cb4a400b877a0efc04e804f07c60fa4005826704d25754060c33707860f0419a904704e65112005c3bf077a013c04e83c30d6a0ebca318335065609cc0058705091e538a005c0052aba027419b9659031e2bcc21d80c1001603bc0a9862d2b4d013e1de809d2cb20ebc35a804f000a4a7c17c84e702b5013e04e83af0d6a449439b9659031e1c14118804f01b203ec2e6852f096e137429093012c62418a07dc0ad01390366027809d075e099c35a9125077a59640c795a705ea036469080b3015a173206cc09d075e1ad41338269224a0ce2027c705077e02741d7826904ce1ad410b912507860f041de804f2b4e0c8c9a280f704e60dbc06c8131029e03ec24986f711ae0b7206cd4d70d6a44941d2404f8e6e0274aae83bf075e08c413482670d6a44941e183bd031e18a406c8d21015e40942938939009e0ab401a895d06fd0ab615688e681b31b1c4b5958f01b10dbe36594c8846302741d786b5224a08c404e826904ce0ebc35a912507860f041de95a705ea292419cc2730be25112077c705000a03bcb54409d877e0ce41de809d06f635ac1be836f2ac90df619c83bd013a0dec57b8ddd2bd10dee39b8fef0b863d3c2f183e125110dbe38296f886b7053caca43399c3e0ce21abc6272736488c325433986ae001412c82c1067257a41e0894086af00141aacfb922b614fc8968d631ea215a219cc7052aca558460c4333a46a13aa193c1e51f3e07a2191c3c1065646fc9a28d208627120417e41658bc611842be86db0bc64df40b286108613142c94843018e42287a175d31b21910b9e93985231a41063e39b83bf077a5b9446485eb229a063c0028f83029e106a0c7d55d031d0b9690991ba85bf542c8f18c4685bb18ac31495cb0d6a4c8c01a94df0ca50a5614a8b1885b72fd41378b2882671ad41b6905f1ead02fe8ed9685003e02fc09942d98b0e160468e42d78df21d2444c801526ee1c22169cbd5255a4892168c24b0c4e0d4c75d826516810b3607582b919c20b0604f8014857f09641f6420d875a5352026c629009904363999555041a0cbc08696448293178c080cf1d256d03ae07582b919c103ae62a8c09068e05240758cdd0e0a0402075d6a719c231543808709112a1f9444b87ef0fb6133460483472af609b407582971be632544558bab22c62d320a4c149032e33820a4c4cd0292096462a8a5f181104360868ac082032d3432a8ce10d0a544444b87db06be096499994470c36337c35d810112290ae69d592b918120e245a68c550cfa3374066920719be2eac15986b904b50ace314903f14321db214cd3870dda2e2a14ad3bf17c90a26aeb960b0c5a192c68c864c84ff445cb88865284eb56d40024255a6c6092e1338fcc809b0eac15a8aeb102e086ca8c93c8802b01344ba83bf009a004c38686f90102092c17e8587002a4c145c3424b809a112c73f404d84fe09d41258161077e1c34382816d1c3a1ad4313804d04ca0954a51956f183200d49918fcd085e327a13fc275049605842f192b70e6a52ec7c384610cce43c4172872123c109e62c380a484eb092c1df87051c3e02040b68ffd04ca09d4342933284eb3ff44da86b502c2099ca518685188a00d4202965484cb09a4a468004809b11841258161077e1ad431380cf009a0b9ca51932283330664479424b8df24e043868705049602044af424b8e1a0efc12582558e0a0204a9a424b8df24c12120c67f007d071e35995bc827709fc0e386b90f9a04ea00ac967002a3012110c22119c2522498242218a8230bc1108cb32b2e2dca110cc2f076e31fc0658b72831f0ef4a29415795964e3c544400b8e42189c328864d1c5e0fa400594cb07c6055c2b1855f030a15d41be41579ada063a005c7210c4e0fa412080050ca2560cb2783c10d820fcc0ab82c1001608846b6824b15962c0c544938f15350886390862707d2194418e964f0ac6092c11041578d82189c39086510c9a1c940fe81570cc6157c84242418c4e1c848eb8d6d0ca219341f1824084970f8c75b42419c5e063a110ca9b155e2b2c58182d3151107f693a81fd0441089e8a3908506b908863798a1c83fb0efc37986b5116607e46db86b50de622cc0fc86f507824cdc0fe86cb075e) (ReplayFast.packedGroup 6 0x1ccc0268c0b01d60ae4b0181430b0239843ef87e110da20e443085f90ab2173c38885330dd2555433e85770d72547c67240eb81a6003c0268b4f181600749d5867d19ca481c14f8bac809b068452892df164100760d083c701a62fb462b8c81166a1bf40ae400f83420f1c06980eb001e315c64081271909003e00e80eb0342003c098804d05f904c66d788a1100a034c0268c8d1815003e00e80eb01a606846748c371a5a08441988c8d05a6527c3fe8bd71a3a1f6c007401d81a638540d083c7099a321461b801d068e2f5c4ff802d1a3903ae0d083c701a6071c6058ce918ae338ca82813101d5071e03581c71902321410885872929071e03581c7186e0bf438087090422296a0e3cb77035304c407d404d826201320d0c0d315a22a0c4df8aa6803b33a400e8d2c831f24cc90f86290a7e171c2b58ac281a70efc93a800b186e321457c818f17ae2ddc0698bd527ae0ca458087df0136028431387cf0ea2344cabe829703424d5468e41a18d66171c22181c3038e13cc8ca850529ce3d9c36b419d85b230d20c7d2750016063c689806b08d6596435a83af186e321457c8a5716ee02b468e85cd2c0610843ef8be9046a20ac29990c9099e0ef495b8f4d0bc615e42bb83e70136085c0ba817b263259ec484418fa4ea002c61b8af9253634b435a83af190a0d1c035873708d64ca468e82d926c21064a71825911dd06166b6800282cf0c44acc4165a81e3cc49fc40d181f603420b1c5552455056ea9d8b3c82a7045411c412f8b8a0832046c12f2d4e0232097c15b1836054c66586fd025d057e29390b282b7056c9d9808c82b702340b1805302a6059c0ad816702a619540af8aad09560cec1378d5102c9059e0a98be718a230845cb416382a64a9c0b1816718a24c145cb416782a6058c953815b02be05960b29539170d05960a9810302b7056c602416382a60234399815f02ce01b4155806b02ca505c0b18185198628ac6664185866201f49778cfc82cb02343998167055601ac036815f254e054c0b18185066201f43df8165194a05bc64e418582a630146618a2b02de33320b3c08d02be054c0b18167180a0ae49aa8acc82cf4a9c081816586621efc03e8bf912fe1d243c987b92121058e953947d18a105768b68c8c82b72e9c065815e82a749d4046413194be10ac7a0408d826203040464131811a0b04098413b84be04ea098c08d0c5204c45f380fb089609da099c07101f504c67ad808d983e1bf40468ccf025f22343a8892302bd023660f813315ca023467f814324564e2c65383b718d502360988629025e329c60f808d025e329c0a98bbd02662b9460f8cf702be565c95281208263307c0978ca702a62ef40988d0c825f054c5de8c1f076e04bc6354153983e04cc57286fd0e321f8c1de8ca72bde02b467f413382660ef46534133983e288c0af8133028f1ad40d388bd0d72096427f413392f22ef2098d38f02cd04be065816682071c0c3f6917d22d503ee060804d809a03660a982592ac20b5a026c0b7009a002c382862701821b049b786ad2ca646ec6b680fb01b20b04b78840d025e0aec7af827503aa09646dd838d02060d1489985730cb904be06086c12ca60b04b7880fb025e02dc31386ad1ada01340059153003e094caa4857320aa51540438186825f0b0406086c1159e189c132861f01f6002c05b80d90e0a01343568d6d23764dbc149838d1cee05847fa8035068a04bc0818259000a194409984db00fe226c0c241038e0a0d7c52f87e318c64f8a07dc6c106e1036638280c1009a0bf400580b70c4e1ab46b686c12ca6306406c96f1089a03ec386889f10c22b7c5f28c050e02464438385ff0b9e106410587751af60e3491b8eb681f701343828c190182594c14b80b700162a945508aa3153a544c4e5889d153e1d4445590e11515036617e9653052e002c00a8897113e228490f87ef10c220142ff85f90b9e1c2c1e3871d263a50fc06c82110fda29da06ccbf7158a0e5a060c2c1013902fe04b80991e5502e61ac8e44816f0b0402680b9017e0eb404e8933079203646d28b910182067405b83a3034102de2e586ad073a111caa680b729064af42578383295d030604e8da501820eb407d83f12a9903ee04e8dbb126618a47e88a17019e55cc7af40d98582027405c80bf12660eb400291951f7203642df81a5228a466401a40d98582013405c80bf013a03046dd83432bd1030635689330c520eb4831944703aa1edc9c88fb9246a278c1d395190d8e06849ab40bfa82e027205cc2c12aca4ce404e804d00161c143808aa918c631ec42a409f8b0a09e2026c04d0582027c04e840b0e1226e4984404d8016013405c80bf078e0ed498640bf813a21cc05cc1470582027499c840b26ed0136160800b013a17a47ad854d001602742f4815304b21be4897893323c60d941af8ab1068a013204ec00b0999018e59e8b8102de2da2027d54520e100fe2548f4280532abc9158aca802f1af400b82c91cf1002e39b8705013a1ad4b2c800b2536170401f80290c06088c11b804f2c8a18a4385891d237500a604e96590016018c133929b031e02e41df92e5068602e404e96590016189c939803f00c609a413380290bc63b3406d87b50c2100a604e96590e6e002c03183bd01720f048df929b24e60efc133842d06ba00a410482eb2d29))) (q (ReplayFast.packedGroup 6 0x205cab883ab102e0ad4a8c40058182102c06086ad1266002c0cc808d002a225c423921f06ce18bc32a8005288e418c0ea8c89013e003c96e80c307ae2c9476d9391246a08ec13e85330cf2000424b8f4520da41442cd83032361003e007876b06ea0d5a002c0cf000a011c0c6953d01f506360678005008e09a4010801f01821ab4005862f2dc613ac07d9543140e274a023c0cf000a03043568933001606643178047031e06341994047800a096435689330332023400a889f10c2225c3ed921f05a2004c13393230626027c0238465230a15da067c0c10016033c07d418fa32a55ca067c6ad0802063a005c00b0c4e033c460824510a9063631d915b232a3b6a0b3c6b105e2097417b406180c200020aec497029b16bc0004149864a0f52098d273079a0f3c2ef85c52416087c7478130827706c43e0413788420232099cb932b4a2abc61284230b5102f65578c03172656444bf80012bea0b8c1cc94590fee127c38c8c252912352488080bc807300e4961413181621b84193412781c20e2a086c6fd114d040651f946b000103be35a83ab06a6099c158955b076e30e2069cebb06a609549b240799d2e4204167900680af016497d4039826e26da00dd2b7120202349d593cf003619a403c927506761ae406980572572177c39c85f512ea178c93795e70afa564c19781012c4e05ec0ba838f25a204344e689af0962368c2388d71007203bc62040d380364eac4528262816f14f43f6401b832e034c0a493ab00f21ce400d92b70e5e199c30987210319006e0a492b90f86178c069808d279e006c02b93ab0e7255540e586b90cd202dc086cd992229034e0a486070c1655547fb83090d66578200dd2b903064eac864848b1e7a044c00d8a1f0c024e743da40579202052402b807927564ae4480808d24ea0cec32386450e7226048ca8fb90bbe46841b5847d01a6249c9d0860d2a36599c0d5932123a236040c384c306f2573c081c32901d72a5c54640d380f2456c3928a1e80af4eac03c864712021ce44c091951f72456c02b905f006a092405580cd144a490203cd2b70bc603ac39c86130b86034c95c87c324ea2604480966700f20432075c0d30a161ce40fd8607022e0bcc4c081a281a724040a440cd964e123c04640c7a5f64214a6f40b7898627344d78dc5200211b4242409d8e425c0a045d1e30fa6096404540538bbe0002023c6f11fc900361a9800c801703ec029804700a2027405b826b126628d4005870500221a143238fe90d5a4a5487784e52501002e382800b071902de04e8053048e18b401980470d5a02dc27584430b8e13d205bc053049218b48a140479ad6002c266893300a602dc21b864100d61c1429f838d008d02de9e18705011a149c05b84cd0d5a418c593929509ca1a1205bc0b70e0a149c0468e05083a2c9a05bc52700d6014c382808d0a7e48340a68e050aca1c9405b915b04d61a141248fbc816f4a5459391132646024c0f383e3215a404c2c38a2880d7007c00d802108922f2a029c09d0c5209dc07d404d8b7a0002023c6f7225a37341ae814f23e900de356841702cd003e29390b0800302dc000800f009a338a007c0b70002003c2fa806b006e149c0368bad169e04ac605403780d6023401b80b70002014c15c8581008e315c5a790d50cfa3394066826f054e339a05bd275006d0006035808d000200dc023800f24d60bf43998bed07a645dc6138b21130216041988c33155a01f4137897f2046413c31486ad149d01ae0cb803680a745dc0074001801e45dc02689bf0dfa0f4c00080c7220d00060358b6b16ea160401b800f26162d942108bdf1cae051440d8881259a11d423b86d90da2083c000404d806e49ac0074047a76600de01b8047009a0b042664037808e014c01b8b3503522c8201bc04700a6013401b8c571b5e225c3ed804d008e003c6058bd5175a01b4a0b800504b203aa01bc04700a6003c05b803704b2034c3808a5f05d238a45c6826d04de01b41a18c3281a7003c02380b7006e09646fe8bec80a7003c0298047002a225c3ed806d282e001412c80d301d7013460591e3192d034e0238015112e1f6c007806d000a0964075833101a503ae59091e31685034e023924b0029014e02380151142201402680c700a60f545d64053808e00544508805009a031c1ea804d008e302c09d8b4e809b002c023cb771c2a1d34440892319d2011c35a800f076601ac9cb8737287606746964047986e2f5c0958b76803b0e343fc400f803a003c5bb804d0dfa51f4023400f809a003c9e78053157226b40358975144a31dc0f98c6e80a7003c0268047256e1ae470c8bd30da20cc4029888127a22a0a026c047001e2c8419892b70d723862023c06b01a611ac00e8ce913ee2b44605800f12ea289415c8d6f03b1007670f800f803a003c069804d18162b4464b834900d63a14674804713fe0ae2023c0d300d63a14674873318161bf43a6922b117a21a409c825927d631b45a78cd11302315c048804719c90136026801c80a72dac0298b0a803b0bf4069800f0032338c37e801d190203ac9828bd081d74ecc0998d2c803b0d240d48d2d16ea0cc40819727275a34a415f8bd0801f003c00e80eb16ea034c67182fd024e542c5ea825917a21e4c1f68d2b00fa34a2093c0d319c61f6c3aa40eb803a003c0d080d300d6) (q (ReplayFast.packedGroup 6 0x1ea412483bd07820f0c29a873104ba064c8b2966303e21fcc3fa87cf0f3a21347e784fb048609e401890ed093a04740e0897f052e281c0a0813d2bfa0b5411d80f90642074a121c5c30c2904767e784970a6a43b41c8897e817b00b498281a8805b0684163802704ba09ec13187490e9a218c3fe811d017a00b434388a723ee1cd4029870b03260c0cb3187310d721fb41ca839704861bac373865e817b068413d82630b9e02f42f182fc823b06841f2827912fe0fb4013825d114e47dc8b081932cc6460c08e43ed834209ec131874d0ffa014c016c02d05f909ee13d888d0ea20cdca6943e986062efc0ce42c3877e095439b870b0606009c1f4825c84f70f9413c802704ba06840c9827b25321c842e08249058625fc1df83e706060efc12a802704ba598c3f887e907d34d3c0ce43e7a4e6237c138c27110bd0b0e013825d2306213c3fb83bf2cc6095213dc02704ba06840c9873707ca09e4453916100e20ee4124827b05850f96013825d03420f94509804d03260efc804825487cb519c0d0874d0ffa0bf4131802d842200b21f0c21b066e0002046c44f01190f76237808c87af11c4046407580ea023203bc07701190f56239808c879f11b404643cd8b0202321dcc58f0b990e962c784be8743163c26041ad8b1e06b21cec58f232506be2c781ae800316c400043998b6600021c5c5b500010e1e2db8000833f067c00043838b4e00021c0c4b900010dfe2d180008657177400041a5834a0002187c5bf00010bd62dd8000849716e4000421b8a8e000210cc219298107ae00f94de833303f445140ef849603ba01bc0372bb5057e16381ea81e31cf41ee404b81e2012a05fc0bf119d034e499821a805b4e8c0ce4027804e01b41d5802706560bf40169489077a0684131821105ae3f7205ec21122f5009e01386b9017a4adc17e40bd86fe0c0c1de86b50bea057caf880d30a4e0e346b280bc82bf092472b83bd04c61d540ce4027a1a6067435a83ab004e0bf41de892704c65224a3e4027877a09e42fa837f0606067431386b5033202b41d582d70daa22044458829100a0e040138001093e43dc5c484cb052e106404d83c711e6595417a838d011a057c2938667061e50e47a9438184c632340d0437f833a066405686bb0c3a0f1c5d48254805b00b40ccc8ab078e0c0c12a861f0d72066436e8ba9033906661de83c704aa22ac18187490f721e4c12c819d05ae436208ec2490026095205ec2d724a1027e35a81990a7502261c080bd0112027ca44408985fa1d34440808921c2098c08e873706fd022605e8629291e0964044819c87032bdc05e8971052e0e04131832d21c2494444094890f965ad49c9438185fa047439b948906ff306461a411d817a0b1c08e809f8c52027a082c329033902f6163825d015a0e0435d830306fe0efc12a834d2b6247dc45394892aba189c08280bc86ff098c19682c705d2468c1bf925087030b1c17480ad222a1b4436e847b11010dfe19d8d5882a746dc0d0803104c6084472781531696397200ec67f0a4e0b8c00e437d8dfa00c46a34379853a001417e43758dfa1d343fe82d9191a03421b8c25f04710dbe9c5829e86d71234862808c86bb4c64234435ba6323f5a1abc17f02f213c21a1d12d06b90ce61a4834704110cde2f580008667088411b42df85be09e200bc0171b62068a195c6b727410c9e8838276864b53f406c414b829645bc13b43238fde1f6c8f190df1be500160028afe8267001409940bd800a02f218fc0051475056e002815a85b7001416d4029800a00a20abc00502ad0c56002959c80c700140314221800a0882018c0050061035e00280d6838b00140e2414b800a052a02dc00500b50a76002829c8627001418a41eb800a07aa02ac00500a90c4600295a28613001488c4303800a2c02179c005063d0bae002934c85d30014ad242e5800a230a171c0050cdd0b66002972285af0014a1842d3800a28ca168c00513150b2600289848583001447a42bf800a23ea15cc00514cd0ad60028a4c855b001464d42ab800a33ba153c0051a210a7e0028c7484fb00145e24279800a309213bc00519ad09d60028d1484db0014544426b800a2ba2132c0051535098e0028c1284bb00146014255800a2fd2124c005185d09160028c5e8483001463f4239800a2df211bc005179d08c60028bdc844f00145da4223800a255a10fc0051915085e0028caa841b00145d24209800a313a0fdc005196507e600289e883e700145d041d5800a2b620e5c0051595071e0028b46835700145b441a9800a2e4a0d1c005162506860028aae833b0014594418f800a2d5a0c6c0051679051e0028abe81f700145b940d9800a2bc2045c749114e455c8fb808a815b00140c68cf301f600140c68cf312fe051c64880d9015a06745f040d9800a03644bf8d27069227fc5814147800a06341df8cf281f70ef466040d9800a03ec679897f031e036207dc00501f625fc0c78cc114e6051a07dc005031e03ea0cec0cb1701063e002818d077a33ca0c6c00512fe1bf43a687fd296d03ee660897f17c225e45c040d9800a330437e930522de043438c8be1041647dc3f183b3085e1c8468540cf812e3ab2061d451000103061a986f6800b001406c80c0813f377434292a0808f0ca41988bb0802b0cc45ca400f8b8620fa005c6f715d6) (ReplayFast.packedGroup 6 0x44c496d93de81cf14d4199401d80020eb49cb80252d7e0aecb1486c111be0ef41e396f101ce0074b7e8fe281cf1034012862f01d224bc1d685cb15ee3d7c22394831af652bcac640dd82de09f206dc24502ee0a7a067c1a5061e0f82049c093237102d61e6952e815f036c1934099893e1bf43a488a722ae219c34590f70dd60a5c1af8259244e3f7a027c511074900061de83c7071a013c1d680990d6a009ca0b80ad0002038c079925505e20be414b82b1016a033c057830281b709dc19881aa8187149c06140cf80da1ad46ea86cd11d25bc420280cf244502be37e82248003013c1d686b5015e000417c40af87920eb404c80af079603da061c243214500061d686b50002505c03683a5272e009c056831d264a1bf4193849f2145013e00083ad0d6a4e5c0369417015a009c02780f5078a0e9406d404f84d2099c1d6800101321ad49cb8027282e02b4036804f01c60e94061862701b60d4c5a040db84b20e340ad953b053e091424f833121464c9483740c384ce0964a0b80ad004e0c0c14183c7071a056c09182450d760352027c26704b2000435a806d282e02b4013804f06060a0c1e3838d02b6030c091829e809f0eb49cb83c7068209641c6815b0502013c20a867f2af1013e293927d009d030e07f830281331ad406d80e7224a0ef41a04001875a0c3c9da872d061e06941d680dd0186000404c86f1082603c207fc6fd0d7642fc18540f18d6a0c6499188cd0ca103760d2830f0731020e1de80830d6a0ebc30280dc81d303cc07180e90b39037606e86850e7a0efc1a8873106360f0c51c8da681bb4a6c35a85e7001e1cf402980f10bc60ef439883c3035a037428894c310bd03c62f186b50bce0ebc4938d6d0c521cf41df83bd0e620d441e082dd0d9e049413993ca81bb3c3478a85911d85028624f80ac810b179c016827b291101be19c836080af051c56d8208807303fc77a400fa836003c93a8039046a0ad403780570c02020e11a90c880af00e4a0d800f24ea092439e8235129e0a9c07d932b01b2015c94c83108073506c995927501a203741db81c501420c4401c81a1220a2f5201cd32b0df6050c09080f12656003c37d80a124ea03740a1812105a208d41d481391ec60214041812d2246178409382031fa200e2096c00f24ea02140a182d101ba14741dd4127824e03da090d275023903c6007927502860b4405080dd01e208d40909211040e04e40b496971991048628e8525077503c639e8235129e4cac09c80f081bb4cac007873d046a253c050813901ba03c63a59443128e3d8c308857501990376995800f014249d4a0d80dd02861cf411a894f01e20e140e2815704ba04e4090812d1ec5055e10081ad00a504b609c8e490aaa3904b1a8487049618442e7916482434caca0d800f24ea028439e8235129e034406e80f102860974188815f1d3a014c0c9832907c638f2078c235265604e44cd8ecb1d3a3ada06ed41b265649d406880a1062206844bc81ca81431bec93a932b005a003c0a1932b24ea08d415f937d219101be30882330a3a348202cd36b0159015e050814302424f5c3e681c522ae0edcacb81fa802304dc9a1400fa8364cac8f880d1046a04e400782bf01b206840a28011070a071402c806f0e42170c125826b026e0ef40e580dd00ae0c4406b815706060f9c05640578496170c2fa83e3058e015c12c82692a1647e497d87df032a3edc415878d099d03760d080d904d604dc0e58721063a0ca4132805704b2542c3ef87d9105647dc2678f8f1be5015e39094e300ae0272037d299001e4cac8f881a1283604e406882bf00220e140e280cb06210166a0d932b23e2034400781a107520ebc0e58979062100468f882350e7a4dfc00880590e4a175406e861880b31cf41fc80f1222e5c4439093c4801f4cac11a8139001e266c9bf905f1d6e02540968e9d03fe0ea4b4b80f0801f506c99591f101a208d409c838500de1a1400781b506560ebc94c8dd50d6a0db4125908525ca0ef48a39085075e06bc3398fad00b248e4070951d11be0b12195d41b265647c40689489065506d68f8806f0d0a0e1411a873d28ae424c75782e6801f47c40378685070a08d409c873d0c8e19140da85c309ea003c3098f63029e15c49b241b584b24caca0d91f1038a522406881b5072e050c01682790062543c09b8e911b0a39ea1cbd32b28360714124950b0fbe1d4493686d6836b506ca44932b06520e5c188406fa656506c8f88385038a52240da806f072f48bc016406f870a06d4037932b283647c40e280d1046a0c447dc919506520e5c0af950f1a8a3a4c9eb8ea50aaa09221cbc73d0b86515c35990930c260fbc1d487772cc231220dad32b283647c41c281c501a2522412c81b50657560418841b5a88e02b4a0d948926564a6c94c802d2d52092c0a18627054e28ac181401180224dfa037d32b046a04e47d381b503763da4734905f1ec607fc09696972ce60cac03740d181a209b21c8c50f07490c86124823704be03ea13dc5c12531090e85785911f11074e19c835e8383271c11841418356068c0ce971504d904f621e94bc823b02f4131813d023a146c1688f4e823b04f408e80bd04c600b40d080312886014c11a83c3077a09740d68e34827b02f46d38262823b00b405e8263077e0954029820b0e7a06a40d082d10592)))) (q (q (ReplayFast.packedGroup 6 0x38c19e8016818304b4221813d00261b6c0938449086e04940b591772d5605cc0ba8035049e05c4060811b01c201ac221841900260f441ef86431df20502060c06b025a004c36d8449086e04940b5803504a60304356960d0d865742060c06b025a110c09e801302d645dcb55803706fa05cc0ba929d027252d406185cf0aea0a7406092568187049c29f838b006e110c061412d87d6049e09385c902ea04942b185c705ea170401b81730a4e05ac066967315fa15d406141278ac61c8401b806b1ffa19443258071024e1a14009853f27a64b6c1a14127806e3ff42e4872505ea1c842b1865110ee01ee0178359228a091ca939672806f00dc230843d03e900de0358303241e04e403d8ddd002631ccb558037018b1bf48978365121607cc12f818c806f067412a81a905b600c4194825b24a2243c01b8d3e8183427c1eb8de880d749d403589810cfa189c38d871f062e0a2432694a322b501ae03583eb086e14fc8ef8d8b2bba05d495c406b8a7e45d46b58d8b24ea004c390871d0e4a170417a87130e22149c1ab806b089210dc323856309e205a40b596730182031466481238676048c53e8aa11566032c54741238a4e29d46af40c1a8c64d6c01a406b8e3a362c389853f241a05d42bc857b1ffa3f5c72880712329004e009806b0cfa31b438e933080d721ac009c3bf00d6048c29f822d02da3ff4060969d1ad645dc0098a2f23be483474481e10e4211fc6ff82bf05d640447644123a2ee14fc116816d1ffa03040098d6b018a04e44ba8e890a4e0d14091837d270e154c05d813282474e1c16841218a4e3a1a08ec737270a1cc2082c105035102260d4838f01121cd435981230b9e0484a4487310d7204748aa899504c5048e0d4838f011225d40d4838f0112049c18186b30e6a3fbc02982d12912039c091849711be02b417491a3025a0ed4098871904aa1fdc9f0412d8c4e1acc02985c3071e0b44173955d001e12cc0d08d6d035a064c759412783520e3c04481212912049c05682e90449049e02980e7291206a41688123092e46ec35c899506f6098a091d0ff00a504860d4838f12ea0222008c24918320042072d489009602f412583672912012c390834701760394056827705b20b3424f8535021a0c0c31392731ada0e941c68efa821b187443a89a681cb012ca4487190fc6242c44687511246034205dc04b0176075413b82630dfa1c6404780e50fc6089c005892b05590396446808f105609645ed95e31a7902ee006804b017609e417e80e5131a06a40188153065a350c0bb40e5805a01c4a4440bb801a012c072810d024202ec0e583c7028d048600c83c7043d02ee10880bb0dfa1c6440282e307b50436025800d01761bf4086953b04b235ec20c804b29fa07040a5410d8dfa05bc13540e5821a47dc1a4804b024627fc0728adb05e902ee025872501760d244958121052e429409189ff01ca064c17a40bb801a18a4499804b00e20ee405d96ed0f26205c1c093228177012c0068071077218a4392871d03960064093821104360cdc37b8731070e0d1434f81bd024100362e0812d01761c84314804b1ada075416c8277055a00344c68251044d0036314800d207e22ac20b824506060bb40c740bb82ae04b42e0824b02b6522402587190fc602ec005815f8396050c0fd400b8c52002c41b8792817752243a488350e321f8c314938706ca0d1412c800b1af602ec0fd415b82ae04b42e094890e321f8c982804b04ca08dc1069603078e07ca0abc5c12912012c05e412d8b825224025812d017b02f4131412d8b82522402587250e4204b40ea842f02a34c14132412d84961704a4487250326229c85288bd03160a5c12c812101cd049e1bf8a7b0ded048e048826a824318a40b340f18fda09b2072c091054d012e2e494890e32201402582cd0fda03ea025c5c50b920c3c07280e92912012c390800901e20aaca3e823881e31dbc0c8888d0ea2495c8bd820b01e2071c49182ac81e348ac0b18139135226ca074c24904c60b5c97740e58e4200242e5872504f2085c13b842f0b9609e43908009042e037617988bc80971c8400485c90b961c94a44804b04f2085c13b9305085e09f2025c5cf009603942e285c9061e037407480b5826e02d2074c7210012172439281fb049210bc16640dd803a037419940e58b9252242e2872100121c94155801905fa4c14217823080971c84004871d00961cc42e285cb01020cbca2a80e501e60814ac9821d1d62378c3c4912708ba11842a581512c8600d436782672b41037609b952e81b715bc06640cf83c6171411796772482240a05cc0010d5e4c1a032c6ad00130024067401d879a08844af4009877a00041d69397004a002424b917729120f1c446875123761ae43959103003a02e40328995017303740d440659442063a00ec0db03e50026032800122ee039c00e83ad272e52241e380250d0e1c6445687e3109a0ef42cd819101720e9c14283450de6002435286c70e56440c42f80e90352098c0bb827881d3101c5734065875a4e5c8bb800101ce5224456884d0b36064487f85cf01d20094078871d00ca1cc207fd489222903de09b84c881e31c9c39591ba81d3007400083ad272e009415d9629012e3e8c350873107960e7c38e918f01e2217c0749199119a35ea078c4af01ee02c479481e481d3) (q (ReplayFast.packedGroup 6 0x13c006800b01061ad41d789270bce003c0298001077e14ec3e9972f0fc2064c41c826b01b204dcaac400b809e00c4000800d06921bf400580ad04ea01541818013014a00dc24f8535021a0efc10f40378d6a003439b80ad00c200141df8037043d01560098031009e0ebc15c8001071e0034b2c8275014a0efc35a8737001602b404f8def0a4e04dc02a8005061e127c1d280c7217901561c79097066e086c0358579029e07f2027c0310016013c39a8001085a015413c922b002600d202ac735085a014c00080ad093e01541819273074a01cc01686270d6a2234495882b01ca1942039c6fd29120b5cb048d5d00e6359a02ac053093e000435d89a710e2494c44681a10dbe2f32027c2fd0556494c3a88923047100c60058001071e00c402a8001015a013c042827d24a648ac41580130272014c24f86fd01ce0b94a7882290322077c04d84ca810b013c056932f0001013e1318053015a09e424f8001071e0ba40d4873523464c146ad804f07221cc2018c00b015a000401882fd04624e3c11c4031800202b402980310542021413c80930342064c7c54093815a021400082a100a60e3c2e2822f07860674194809310f61f4416a809b0131024e02980ad010a09e424f800105420e3c7fc830324e6468c1d2905d07c64162042c0010542003c8b94031801e014c00081a904fa49b43e9849f0fbe1f64165887122c2099434583b10b8a08bc37485950b36173c0c880ce801700c40058085001600c4049800105560bf4358871f085d024e39a800b006202160b080bb0a6100c60058001001a02140188082810b1cdc00586b100020e3c04286c1077e237c149963c810b002c0068933075e1ac400080130a5e1a3407080df077e0c0c10f870304720c4c9a7845b0fce00140498322801b021417e400b801a002c0618001001e1f4c3ec803106060efc8a591f700a6000456d80d68063003c029838f0d8249cc31783bf22e60a5c13886aa80170bf4007914b0062004c005400d81820b4417e800d143d030606080c384620dc445e80008183000406080c3019725e40c740c398420306113926d01aa068a005c6290d5a26340c240018002009400540a18196051a005c00100150266b3b93830739002e12e820d0256071a000c00b0002097437e80a10016000412e81f9042e02b404c8053001e127c0419273077e34842f1806f04661ea43ef81fb105603da04cc00b000202b404c83030c3a1aec1df82091752071a04cc00b0002085c04c8019002607ec0fc83af0e6e4ed404f830f079a57dc062409984ba1bf4456871910721f8c00981fb02be51c418f8081026d00061de8000806f216c11c400180260f1c01b800129de086c032c3370aed009e4858146800300040298379004e1bf438c87e3115a1e74032837505b20c2406c83372a76096410d814d070e0eac39092ef063a0e8c17840658002009c1d5809900ca0754122834704360cdc1b1814d070e09643908191074653d488d40659216051ca3c821b066e019204cc90b048100de0138001015a00dc060849f078e0262060c001004e0ee41d593b5078e0264395800106f2009c37e888d10e20eac1e480c10852064405a80c321ee0c2c14b8303074e19fc2ec40c3804e1bf4456882d016a030c072c4191711030e35a88f30d760c0a060c0a5064a0b3201bc6b5006d026601a836e806f0f1c1d580ad209a00dc01383ab256e1ae404c4037806e0a7a005c0c1004e1bf438c87e30015030610b80c30181031609b83cd283d030e12e86fd0e92455c0478259077e074a060c25d0dfa0286156947d038d025e0268a1280e30f5c7e5406b84364d92032c191070d016ea468b4080532e3c18140258052019401283ad1bce0c040044029878e00a201bc5c301c900a601480c5002d00d6153814304d500a600b8013038a0b9406580d0802f0ef400994890179004e01b806b002628bc9de8527002e477c906872105ea112421b8029288e193405683a111ae43444db849f05a500a60388354802f004c8ef8013267e1c8403580370052005ca71402980d6004c9de82790dfa01c413e95810355005e014841900d600dc00982f50b9228bc9de852700e20df40478016805301ac01b872129c6004c2e493bd00e2251a00bc0a12459004e038812700260fac32486410c8e1edc7444013806e01ac97f8017068a00a48bb8013024e04e44ba815507d658dc21b938700d60bf416881a104c63734108825d12c60cda00bc013006e005a014c97500d600dc09383eb22ee04e42938071077a10644a3837d00b622b4014827909be06a200bcffd1d11004e8bb8017024a049c009815507d610dc04b89332bf200d204bc1551ad60494093806b015a030431689b7012a025a060c127002e0fac21b81550a7e030404a8d1a818301ac0568127002e05546b581250a7e555c04bc3eb086e01ac29f961b1dc2025c16982bf0716127c06082230d6a0584a8e40c185a21bf4a3d4017838605d48bb80170182004c36d81250e4626dc328816102e204e401b806b1d3a5aac4ba813d024200a47c481b71f81030600b8723006e01ac9ba401780261b6c092812d089226dc744853f025a110c22480130db6049421b803522ee03044ba801681831ad49ad401780d604b422180130db6112421b812522ee05cc0ba8035049e094cb5580c101ea) (ReplayFast.packedGroup 6 0x11a2010c00100623bd400d8f111e1e3c0c1ea8d8720be000c1e78f07049a3b9c387802100a23b7c0038655106100c60058f031e1e0f546c381111d3d00b60cb80008053005c5404027802e2ada012c63b25b6011437b864701b5007600b8aa480374ae40004017802e002c00082cd06621ccc00d80a50422323440088030ea2218436b89510bf9005e00582cd00220294108800b059a36648b7401180360002007d3b30001003631c8d6c801749d40004009aa7e149a002c001025e440c293400180260014005800101120022002c00b000a000450994890b960f92005c6fd225e0014005800f001a057c1df806e801f0ef4002400b801a1bf438c87e3071e00140008011001e0ebc35b800b0be617c419a801d04b20be417880b3156a21ba007c00d001e003437e87190fc60d241c7801d13fe0c82008c005001a1bf43a687e7114e47dc00883bf0e321f8c1a4838f003a0c844ff8265014209b2008cdf3052e58041df8001071e025c960819300ae0afc136934f023a0c0a006c0052aba0002004c02504b900160188009001a03a437e815100020014069800d001200040b080e9000a1abc21781ca801b0014074800d0286076420c93dd04b235ea006c0e91c560cc407d400580120004a448005005a022400b825c800b0024a4480310e9a1ff400286eb270e1fb406840058012001406c800d00220dd40524011a9124e02006c00901b25224018874d0ffa00049ee922b03f603ec1908c8d00520292002c0ad000a14cc37685350a6e14e49c38001009a0024a44888d10e2050c0a282c10946003419b838f004a0534163849723d21a2c1828010800b0024a448031000a050c3a687fd01e1004611f813b05450016a4480090e321f8c5c58005004e0024a44938101020042002d489001200c438c87e30f3e1d343fe9381006a00140068c8d1d82071a01ad48900124e0401887190fc6242c3a687fd078e0de4646818c8063002413181d5059a00c437589fe806300c4004826303aa0b3401a86ed13fd00d6a44800904c64e0445381d5059a00048c3801115ee0c0c1e39399048900c6004826305b248ac15640098002002401882ad00da5224982820c806300c4036808880635224045803129124c14a44874d0ffa022c3f681a28063032c113400981720022014c73504c100768f1815f06c9004660c948900021c643f1801105720de4002816d06a600940778ffd00b50046a44874d0ffa54d41e680d9191a0c52002c005055d0036000804d066e086caf583e080171bf49c08001012a0afc15c82b503f2050c08040018022004ca448001003a229c8fb95370fce0d2400686b500160efc14f8031015a18a471281ab0d8200a2018c00b001a0ebc1698001002600741df829f0d6a52243a491572a6e21a41c7868703560b7c5df82590606027c0638dd480171ad400696590016004ca4480010bea007445391f722c200c435c94cb0b9e0cdc6f983b9052e4d14b23886f015a4dac15a4031802603fa00ec013291200b412482d104f2002c00680010e92229c3f49161003a173c19b85f1016a4dac1a780ad070a1ac412a819d1c3600a69a78302803b004ca448001114e47dc3a487e9111a21b401682d1001a0efc1618255015a0d341ca83e90726064408e8297045500460099489001a00440d4888d0ea20074a6586b9020a1b5200ec00d05a209e400982490002002ca44888d10e2229c8fb801d015a14bc07c88ad109a0b241e985cf066e1dbc8bd8d4d032a064c10a8499077e1e8412a81bf069a0a6c1c9401d8026522400088ad109a003439b82a101da173c9b583368023000406e80132912229c8b0800d002208dc1df81f3034e1ae4a65816f0b9e016419b4011801a0efc000800b002625e411094890e92455c929887123c6096403180311ff2012433f8302801f09944bc826c801b004ca4480af000252243a4915701d2478c12c800f001a2234438882b002202b45c4849f0832269c014401180020244074400f800203a4a4488a723ee003c008804b07c20644b00401181d20004a44874922ae0b643e9400f800203a41a4800b29121c64402800f002203649c38c8d01a10046007800101d20d24a44800b0e32201445391f70e92455c446882b002237cc14b801d0422084c10782c1270e478c0a48e2b260a051409f943304b208fc18e82e50f221e548e782ef03621f140e4809b054a1284265401da91245ba008c00101d252249ac400f866e0004074804b071e522445391f7111a1d44415821b07c23e1c0a68191033e125c8529663065e4384265829703e61c6c38f809b12560bda006c00b0bea52240068279017a0924008804b016a04dc299833702ba48b2006c00129120e3c00585f50e92455c00680ad001e00c48f18259056a0b3438c8805114e47dc01a801d02c21ad4a7d824102da3ff4328908503d6488c6224035859a5224a3480d9006a08dc1d9819a806b52243a4915723c60b1c1904031914e47dc3a48835111a20ac05a83cd026e4bb492b9221069648b4267934303e203f42e78145092e126c2ed853310a60e1c3b281912d86028a007d489015d0036000834929121d248ab888d0ea20034153938723c604e401a825908aa002c000838f29120f34976820b24ae173c6bd841924724d0c15483070a66485438588a8801b0244000400b8062))) (q (ReplayFast.packedGroup 6 0x1c9403d804c80f3028c017801f014e421403c852317220564003864701c6039401380e1016101e60038647210a02ac05380e301ca009c070802f023601e4b8c80b18036555c01a8187050e15c450b80ca8157001c05380e300660394234811902160334323864300b20eacaa040a7801e035a052c3dd210501e603680b100b2046a03bc0110a4d01d61e68bea80e30f3c1ea8dda80bb376483b83d720f9009e0038063004d008607180e1006600ac00f8021285e036c05c8dcd0431009e00d8035022e043c071803308d2033420c80070c8e006c00880a30212045410580e100562ab40bc8f2902fe004c687807f0a66009403886fd00ba4bb41e6802680e300741e6934280bb001c00886fd25da0f343368029240e010e00b8aec804b0bf4052802517d22a1457d92071529009659b8abb028612c2011d5d3135e0f5c01140218cce02e42338373043100666d580711fa900369b880b8801700440518045004a190c01080250146011400580190026003200cc30f0e4e07341f0400b805a00840518045004a017420c800b05fa004c052800d212e556400c883b17221f8c3b5834501f5009600582fd003600b40108181014601140ba8035019a03fc00980a500c602ac1a296372a0e0cdc082817d0b9e0d6c29a81b304b20e3c1b187d90fc2458441c85972ab244d4086400b81460114005802d003600840c080a3008a010c0668075004a0f540bf8dab0bee380c0538013012208440ba810d00c6006c01a8fd706b65c6c1c783ad0239010e0538013005a01d400d80210146011402181750c8e01dc00680e5115203dc00d818100da4a0c3368059019e076c03c83d71bbd01de051864300890096051804500160084016801b0302028c02280cd00ea05fc7e385f72186144c0538013043204a4048821102ea3cdc02180350be60cdc012838f020244d4b398f90804b037401280fc80eb006c01081810146011402180351c0201d406090c080eb006c01081810146011402180350832033403b8021003600b40c08419019a028c022804302ea00d40318747219e01d418684c701b23a8a053c02d003600840c080a3008a010c0ba8035079a380406090c1026e01d600d81811c020304066807500ef574c3358aac80eb006c0c08e010182033403a80771e7e0c3402c80d9058e3a8c05387670f0a018c055963725c241247cd40c18c8e403c148828d211e413c031944e8087048c009804300425c6c00d802d0302028c022800d019a50bc06041238042006c0bf912301fd030605c80b31fad010e0098021003605d401a802d0302030405180ff02462cdc05282fd12161f8441c80432ab2106409b80cd16ce4be4059910306b9048e0608021003603fc05181750302048c7008f3f024e1c9c0ed81cd0249049e00d81751e7e07740e781259d463e6c3c087ac824700b400d80131b3200d41e68501163d03fe38d80450017018c016871b008a03fc09181250026002c58f41258026048c07f802d00361c6c02280350a06002e32186b5218201641e6800b20f5048e07f802d00361acc01a80130d6a016458e850d026e04860748d5e81ff006c010802d030200d438d8045155a1914091812101fe0bf47008dc900260f34615826f17d5048e00d81810e360114322864301f9048637e802d003600840c0871b008a1acc322803500262ab407f81211b9236e4048828b220d048609b80ff1c0236e41e6825f0d6a2f0208ec727226a073c6cf410d9b1e0f5479f41059ffa35b2080c38f03660eb489a8727039e3e4207fc3d51dd6403a07ecdf1057a40ea07dc36105f903de02e9223026a57b207ac1810035002e00585d281e3002c091401580160052023c00b008d03be00593f48003002c159800081db002c14a40ab81560002074c00b1611039e00594ea81cb5a9c00040dd8002002c91440db80161db400040d980164a1a06bc00b28a90356005925481a3002ca0240cf80165072065cebf0001031e00587dc8187002c5f740c193e2000205ec00b065d02ee00587bc8173555400040b393020002057c00b256502b6387800081471ccc00040a180162cb204fc00b1565026e0058ad28133002c675409780162b5204ac00b18b9024e0058c528123002c166408d8016334a045c00b19a902260058aa0810b002c547408380160d02040c00b067d01ce00583d080df002c607406b80162c62034c00b19d9019e0058ad680c719f400040618016316a02dc00b17290166005833a80af002c5a8405580162d4a029c00b170901460058bb0809f002c5d7404b80162eca024c00b18b10116388800080870cdc10d857880731a0c000403587120002010c001032e000a003d3ab0001000e000801b1e223c3c01a8f0707ae361c010817b1d5635cc76981ef1ba203e482f8003071238bc77a8069006e3b9c17f86471dbe010c14582cf047a001c04687ab037100de0008dd101c219f414340358002008401a801b1e221c3c4544035800219f4788403180023744071867d21110086000801b1e223c3c78183cf1e0e0f546c3824d1dce00c477a82ff20be000c01c80670042060c043838902f63b4c07080e31d5607bc01a93190822103c2068f091caa00dc78986670d9e205c5718d7a806f3f1427e87631de64f9c163966d1dbd00d60008f111e1e3c0c1ea8d87010e038c1e78f070cfa) (q (ReplayFast.packedGroup 6 0x549758013000200b400e8009002a01b400580930122171418780b50091002e0518013000e01b435a802d0766024432a836704de0624a4392eb0a4e0c3c005904f0aaa0f3481d808d0c8e18e41b68a2b1b9201a41eb952120810056009865500420d9c556801100020024016826f003a024400286fd002a026c1e6904f0a2a149c52c83d900ce034c0394021802600740488005005a00840a18011001e01241e6829880430074007809e803b001400dc9bf0001005e19880b6802b004c00b81430e0609bc22d400980020014004800f0029002600780130012009c002801b010a050c003805b04de216c02586ad0c5236ec6b68ee90aae0044027401b8026001c02c80090caa006c077800f151a03ac03e8a991b76004481185571529006e0078013000e0044198801b173e155c5f9401b8caa0cc402c826f155a0082004c00f000200140048015a40e001419486fd260a0b8406480948013000400286fd0012016c00a91068013004c000826f0caa2ab4008805900120244027802d014619545568011079a413c28a852714b22e44039400984de0cc401040058002004c002800700c630ac37d947d00350016002801105f9001632a801d003617d40168007000a1ae419886bb12fe1ab4b2391bb266a1d1c26a8527018e134c26888d300110016002802d001e001c01585f5003a006c19886d7111221842fc85cf017a034452c908e800b003c00d801d06621b5c4458889100a21842fc801b0caa00745569575000a01645aa8b82800b173c1e580b9000e00ac01685f50caa1ad48d580250046149c28584e3000900962e780b90caa2ab400d801d17e6413c847826f003e505c54e401d805a004c003801105fa028c0318029004a155c0078aad00360cc41e68161003a2fac941826f0a4e355c92840298026004417e8c2b005a0f32012c013058e016400882fd00360cc40078655155a0084137802d00e900866a89106803700b4009806b0036014c048800700c601641948011001e2ab417e80ed079a408a00dc01300220bf400780a300d6024401680b3079a01bc55680ed209e008c81181610026001c015831d0caa024401c86b50022003c55693b505fa03b41e6904f0a4e01b4271808901ce02747378fb10c7646840dd8d6d0049000600780131b32001c00080390026366400d8033005d006e00980208003004400d8259000e00e4031802900021d3488a885d0d7202e42e7803116f20f645bd40358bf2173c01a40298026018c0148b6f00da0f645b1808f16e100ce1e6911524ae1ae42e780b88037006c01980112a760bf201ad6b1017100ce00d800700263664a9d8b1f115a445443086b90172173c01c8031879a17e200dc0130036003c6cc80a1260a2c1200dc0131b32001c007806316720f6459d8001a2420002001c003003500ae056801a804f005c54840259b123bdc1478ee880470c3405d401f81aa453a00cc013012100360238b0f065a0152001c003008a0034018944c801b003400180b3002200d40c0905f030605ecb1b857d0af20da44b091af08d2194445980f30e421c8c0f484f7199203c2006c003016649f4071817b008a18ecb1b857d142211a2002c0bd1582032a001c0030e3602b4002927d01c6003458a836b0c9618ac234400d8e3e1c6c056827f000600140f3817b0c8258dca508f70800b1c6c056817b1ffa1932001c003006603947eb800c8007028c00d80b3000600d40024003800e006c001837701b9000e001801f010e03348428027000e191c20c80230056006403680248033000c00f8087019a42140038647004e008c01580a30d66131411d800b209e3804865908f201e00eca128ea3007a50a40eb90cf2506006427c81d103ee07b47cd402b9b32009c32380a3005600bc1e68120805f0044586930500ad00ae03680c300fe2bcc9da4027861a020a012c0292a5e4d0c2998064804302440749106800b001c001801f010e03343238643210a10645568011014618b4019802f00563734aab8aef04ae14cc0ac82b7056202040118025073600a439383cd2a5e0132001c00f000e004c00281110226009c11d802100f2000c7ea8fcb1f760f3c7e390850c8e00dc2628fa500be3eba001c0050226035c03880030042010400f80e101be009c03b838f01f208ec0dd803f12de3cfc90d906b048e02bc8078f9b25b2500a01fc021000a044c00980d700e2000c0dd80790082001c07080770222038c01f805d03de047ca0781990f060f34054403f8376006c0568033003e00ac6e6802f210a191c01b89b700c613145778a1704ae059436782b1007e3c8c7968103150d008600d8033000e038c03d802108d101ee0028113020e009c72e80d7071e01c4001802f0066007c0158dcd1d4601dc718940f0f06470c9028e47000e3a5c1e78e910c8e00dc4db80af04ad01e606b8033003e00ac6e6800701c650bc10c80b880ef05ec00d407181ea001202fc28b2849017679f8f39079e3cda002c0130009002602e8071014a3782002c0e300660394234802f0056007c4db8079019a001432886b300ed001600880a701ca001c03c80e3006611a406680a30c8a001402f802f003e00ac4db85270012448405f405f8df61bf400e400980f2038c01980e508d203340038645014e028c002852700f600249b9801f00be032c1c18ae280f7) (ReplayFast.packedGroup 3 0x2d00220014000801b002500060018009000e018c0028001137e0262001c00f003a001c0318005000200240108bd50006173c2fc885d10ca20cc402800b0fda0064b01809700da005404580c5061d002e00487ed00a1000e0028001003a2f540038063001202e435c800b0006003405b8050800702e40038063155a000403685270006574c00f941701a1002e00480050016580c00b809680431f7c3f0875110c200d200ec00700c6000400482fb00c1004e0038063001200641e680988007004c001401581464baa005c0130085002600780a30012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39849 : (runProg 6 (evenMask 217) (s39849,get4 s39849 0) p39849).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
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
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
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
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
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
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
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
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h46 h52 h54 h56 h61 h64 h76 h84 h90 h95 h107 h108 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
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
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u31 := (R u95 Z1553 95)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s39849 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3617,Z7539,(R u1 Z4 1)⟩,⟨(R u95 (R u71 Z745 71) 95),Z4462,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u1 Z1668 1),(R Z5336 u90 90),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2482,(R (R Z6874 u40 40) u108 108),Z2482,Z2482⟩⟩,⟨⟨(R Z166 u12 12),Z3827,(R Z7713 u40 40),(R Z166 u12 12)⟩,⟨(R Z964 u84 84),(R Z4911 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1851,Z5481,Z1851,Z1851⟩,⟨Z2700,(R Z6993 u28 28),Z2700,Z2700⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4126 u84 84) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1139 7),Z5049,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1996 7),Z5680,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3022 57),Z7146,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z586 76),(R Z4299 u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u95 Z1384 95),(R Z5188 u84 84),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2253,Z6735,Z2253,Z2253⟩,⟨Z3422,Z7347,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3663,(R Z7583 u40 40),(R u65 Z23 65)⟩,⟨(R u76 Z791 76),Z4507,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1723,(R Z5363 u90 90),Z1723,Z1723⟩,⟨(R u57 Z2522 57),Z6895,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z267,Z3864,(R (R Z7752 u28 28) u52 52),Z267⟩,⟨Z1032,(R Z4939 u90 90),Z1032,Z1032⟩,⟨Z1883,Z5524,Z1883,Z1883⟩,⟨Z2764,Z7026,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z392 1),(R Z4170 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u56 Z1186 56),(R (R Z5080 u84 84) u90 90),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2069,Z5770,Z2069,Z2069⟩,⟨(R u126 Z3207 126),Z7221,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z631,Z4328,Z631,Z631⟩,⟨(R u95 Z1485 95),Z5220,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2325,(R Z6777 u52 52),Z2325,Z2325⟩,⟨Z3469,Z7400,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3729,(R Z7613 u40 40),(R u1 Z40 1)⟩,⟨(R u1 Z819 1),Z4574,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u114 Z1754 114),(R Z5413 u90 90),(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨(R u114 Z2596 114),Z6924,(R u114 Z2596 114),(R u114 Z2596 114)⟩⟩,⟨⟨Z296,Z4056,(R (R Z7808 u40 40) u108 108),Z296⟩,⟨Z1073,Z4966,Z1073,Z1073⟩,⟨Z1922,Z5582,Z1922,Z1922⟩,⟨(R u127 Z2862 127),(R Z7064 u108 108),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z458,Z4211,Z458,Z458⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5105 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 Z2115 121),Z6053,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3318,(R (R Z7285 u40 40) u52 52),Z3318,Z3318⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4361,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u127 (R u95 Z1588 95) 127),Z5261,(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨(R u126 Z2386 126),(R Z6808 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3521,(R (R Z7448 u28 28) u40 40),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z87,Z3762,(R (R Z7650 u28 28) u52 52),Z87⟩,⟨Z881,Z4665,Z881,Z881⟩,⟨(R u107 Z1799 107),Z5443,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2638 u52 52),(R Z6944 u52 52),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u71 Z321 71),Z4090,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1112,Z4997,Z1112,Z1112⟩,⟨Z1963,Z5615,Z1963,Z1963⟩,⟨(R u57 Z2937 57),Z7096,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R Z4260 u90 90),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5136 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2171,(R Z6517 u108 108),Z2171,Z2171⟩,⟨Z3359,Z7309,Z3359,Z3359⟩⟩,⟨⟨Z700,Z4404,Z700,Z700⟩,⟨(R u95 Z1635 95),Z5308,(R u95 Z1635 95),(R u95 Z1635 95)⟩,⟨(R u107 Z2432 107),(R Z6835 u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3569,(R Z7497 u108 108),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3632,(R Z7552 u40 40),(R u1 Z10 1)⟩,⟨(R u95 (R u71 Z751 71) 95),Z4474,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u65 Z1694 65),(R Z5342 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2490,(R (R Z6879 u52 52) u108 108),Z2490,Z2490⟩⟩,⟨⟨Z194,Z3831,Z7720,Z194⟩,⟨Z969,(R Z4919 u84 84),Z969,Z969⟩,⟨Z1860,Z5490,Z1860,Z1860⟩,⟨Z2735,(R (R Z6997 u28 28) u108 108),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z362 71),(R Z4134 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1158 71),(R Z5063 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2012 71),Z5689,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7158 u40 40),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R Z4307 u90 90),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R u76 Z1430 76),(R Z5197 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z6744 u108 108),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3428,(R (R Z7357 u28 28) u40 40),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3672,(R Z7590 u28 28),(R u65 Z28 65)⟩,⟨(R u76 Z797 76),Z4528,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1735 u50 50),(R Z5375 u90 90),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u121 (R u114 Z2538 114) 121),(R Z6899 u52 52),(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩⟩,⟨⟨Z271,Z3874,(R (R Z7757 u28 28) u52 52),Z271⟩,⟨Z1049,(R Z4945 u90 90),Z1049,Z1049⟩,⟨Z1895,Z5535,Z1895,Z1895⟩,⟨(R Z2770 u125 125),Z7047,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4183 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u56 Z1195 56),(R (R Z5086 u84 84) u90 90),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2078,Z5818,Z2078,Z2078⟩,⟨(R u127 Z3245 127),(R Z7236 u52 52),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z646,Z4338,Z646,Z646⟩,⟨(R u126 Z1530 126),Z5236,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2334,Z6787,Z2334,Z2334⟩,⟨Z3489,Z7412,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3737,Z7620,(R u1 Z44 1)⟩,⟨(R u65 Z845 65),Z4582,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u114 Z1758 114),Z5421,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u114 Z2605 114),(R Z6928 u108 108),(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨(R u7 Z304 7),Z4062,(R Z7821 u52 52),(R u7 Z304 7)⟩,⟨Z1077,Z4972,Z1077,Z1077⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5591,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u127 Z2866 127),Z7070,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R Z462 u12 12),Z4223,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u57 Z1242 57),(R Z5115 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6245,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3323,Z7293,Z3323,Z3323⟩⟩,⟨⟨Z681,Z4371,Z681,Z681⟩,⟨(R u127 (R u95 Z1594 95) 127),Z5270,(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R u126 Z2393 126),(R Z6813 u40 40),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3527,Z7468,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3786,(R Z7676 u52 52),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u114 Z909 114),Z4695,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1814,Z5450,Z1814,Z1814⟩,⟨Z2646,(R Z6957 u52 52),Z2646,Z2646⟩⟩,⟨⟨(R u71 Z326 71),Z4096,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1118,Z5010,Z1118,Z1118⟩,⟨Z1969,Z5630,Z1969,Z1969⟩,⟨(R u57 Z2945 57),(R Z7103 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R Z4266 u90 90),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨Z1355,(R Z5146 u84 84),Z1355,Z1355⟩,⟨(R (R Z2186 u108 108) u122 122),(R (R Z6673 u40 40) u108 108),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3376,(R Z7318 u52 52),Z3376,Z3376⟩⟩,⟨⟨Z704,Z4416,Z704,Z704⟩,⟨(R u95 Z1640 95),(R Z5316 u90 90),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R u127 Z2437 127),(R (R Z6843 u28 28) u40 40),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3575,Z7506,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3644,(R Z7566 u52 52),(R u1 Z15 1)⟩,⟨Z774,Z4485,Z774,Z774⟩,⟨(R u65 Z1701 65),(R Z5348 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2502 u108 108),Z6886,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3837,(R Z7726 u40 40),(R u7 (R u1 Z207 1) 7)⟩,⟨Z982,Z4927,Z982,Z982⟩,⟨(R Z1868 u108 108),Z5504,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7011 u40 40),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4144 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1167 71),(R Z5069 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2019 71),Z5715,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3118 u108 108) u122 122) u123 123),(R (R Z7165 u40 40) u52 52),(R (R (R Z3118 u108 108) u122 122) u123 123),(R (R (R Z3118 u108 108) u122 122) u123 123)⟩⟩,⟨⟨Z599,Z4316,Z599,Z599⟩,⟨Z1464,(R Z5204 u90 90),Z1464,Z1464⟩,⟨Z2310,(R Z6762 u52 52),Z2310,Z2310⟩,⟨Z3445,(R Z7372 u40 40),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3707,(R Z7594 u28 28),(R u65 Z32 65)⟩,⟨(R u76 Z801 76),Z4547,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u114 Z1741 114),(R Z5390 u90 90),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R u121 Z2547 121),(R Z6912 u40 40),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z288,Z3878,(R (R (R Z7761 u28 28) u40 40) u52 52),Z288⟩,⟨Z1054,Z4952,Z1054,Z1054⟩,⟨Z1902,Z5546,Z1902,Z1902⟩,⟨(R u126 Z2807 126),Z7055,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4195,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u56 Z1200 56),(R Z5091 u84 84),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R Z2082 u120 120),Z5833,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),(R Z7251 u28 28),(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨Z651,Z4343,Z651,Z651⟩,⟨(R u126 Z1542 126),Z5242,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2344 u125 125),(R Z6796 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3503,(R Z7419 u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3750,(R (R Z7628 u52 52) u108 108),(R u65 Z64 65)⟩,⟨(R u65 Z853 65),Z4636,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1787 u43 43),Z5431,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R u114 Z2611 114) u122 122),Z6933,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩⟩,⟨⟨(R u7 Z309 7),Z4067,(R (R Z7835 u40 40) u52 52),(R u7 Z309 7)⟩,⟨(R Z1097 u30 30),Z4983,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1951,Z5600,Z1951,Z1951⟩,⟨(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64),Z7076,(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u76 Z477 76),Z4235,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u57 Z1254 57),(R Z5120 u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2136,Z6405,Z2136,Z2136⟩,⟨Z3335,Z7299,Z3335,Z3335⟩⟩,⟨⟨Z686,Z4379,Z686,Z686⟩,⟨(R u95 Z1600 95),Z5285,(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨Z2403,Z6823,Z2403,Z2403⟩,⟨Z3534,(R Z7477 u52 52),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3801,(R (R Z7692 u28 28) u40 40),(R u71 (R u65 Z127 65) 71)⟩,⟨Z935,Z4715,Z935,Z935⟩,⟨Z1827,Z5457,Z1827,Z1827⟩,⟨Z2655,(R Z6969 u52 52),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z330 71),Z4107,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1124,Z5019,Z1124,Z1124⟩,⟨Z1974,Z5645,Z1974,Z1974⟩,⟨(R u121 Z2961 121),(R Z7118 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4282 u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1365 u28 28),(R Z5153 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2228 107),Z6717,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3385,(R Z7328 u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z714 7),Z4430,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1646,(R Z5322 u90 90),Z1646,Z1646⟩,⟨(R u127 (R u107 Z2444 107) 127),(R Z6858 u40 40),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,⟨Z3593,Z7516,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,(R Z7578 u28 28),(R u65 Z19 65)⟩,⟨(R Z781 u12 12),Z4495,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1712,(R Z5356 u90 90),Z1712,Z1712⟩,⟨(R Z2506 u108 108),Z6890,(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3860,(R (R Z7746 u28 28) u52 52),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1024,Z4933,Z1024,Z1024⟩,⟨Z1873,Z5514,Z1873,Z1873⟩,⟨Z2755,(R Z7022 u40 40),Z2755,Z2755⟩⟩,⟨⟨(R u71 Z370 71),(R Z4159 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1174 71),(R (R Z5075 u84 84) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2057,Z5761,Z2057,Z2057⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z7182,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z621,Z4323,Z621,Z621⟩,⟨(R (R Z1472 u30 30) u61 61),Z5211,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6767,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3454,(R Z7386 u52 52),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3713,Z7606,(R u1 Z36 1)⟩,⟨Z808,Z4562,Z808,Z808⟩,⟨Z1749,(R Z5398 u90 90),Z1749,Z1749⟩,⟨(R u114 Z2589 114),Z6919,(R u114 Z2589 114),(R u114 Z2589 114)⟩⟩,⟨⟨Z292,Z3914,(R (R Z7768 u28 28) u52 52),Z292⟩,⟨Z1064,Z4958,Z1064,Z1064⟩,⟨Z1914,Z5567,Z1914,Z1914⟩,⟨Z2825,Z7060,Z2825,Z2825⟩⟩,⟨⟨Z440,Z4204,Z440,Z440⟩,⟨(R Z1229 u84 84),(R Z5097 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2093 57),Z5864,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3302 126),(R Z7273 u40 40),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z657,Z4352,Z657,Z657⟩,⟨(R u95 Z1581 95),Z5250,(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R u126 Z2377 126),(R Z6801 u40 40),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3510,Z7438,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,Z7637,(R u65 Z68 65)⟩,⟨Z864,Z4654,Z864,Z864⟩,⟨(R Z1791 u43 43),Z5436,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2630,Z6939,Z2630,Z2630⟩⟩,⟨⟨(R u7 Z317 7),Z4076,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4989,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1955,Z5609,Z1955,Z1955⟩,⟨(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64),Z7083,(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4254 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u121 Z1279 121),(R Z5128 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2159 u46 46),Z6449,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3352,(R Z7303 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z693,Z4391,Z693,Z693⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),Z5293,(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨(R (R Z2426 u43 43) u63 63),Z6831,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3563,Z7489,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3808,Z7706,(R Z162 u12 12)⟩,⟨Z943,(R Z4906 u84 84),Z943,Z943⟩,⟨Z1845,Z5466,Z1845,Z1845⟩,⟨(R Z2663 u123 123),(R Z6982 u28 28),(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨Z334,Z4115,Z334,Z334⟩,⟨Z1128,Z5034,Z1128,Z1128⟩,⟨(R u7 Z1990 7),Z5664,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7126 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4294 u90 90),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u95 Z1373 95),(R Z5173 u84 84),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),(R Z6729 u52 52),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨Z3412,Z7336,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z733 71),Z4443,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1658,(R Z5328 u90 90),Z1658,Z1658⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z6870 u108 108),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3613,(R Z7525 u28 28),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3618,Z7540,(R u1 Z5 1)⟩,⟨(R u71 Z746 71),Z4463,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1672 1),(R Z5338 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2484,(R Z6875 u40 40),Z2484,Z2484⟩⟩,⟨⟨(R u76 Z182 76),Z3828,(R Z7714 u108 108),(R u76 Z182 76)⟩,⟨(R Z966 u84 84),(R Z4913 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1854,Z5483,Z1854,Z1854⟩,⟨(R u114 Z2706 114),(R Z6994 u28 28),(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4127 u84 84) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1141 7),Z5052,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1997 7),Z5682,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3033 57),(R Z7147 u40 40),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4300 u90 90),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R Z1391 u123 123),(R Z5193 u90 90),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2254,Z6737,Z2254,Z2254⟩,⟨Z3424,(R Z7349 u108 108),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3665,(R Z7584 u108 108),(R u65 Z25 65)⟩,⟨Z794,Z4508,Z794,Z794⟩,⟨Z1725,(R Z5366 u90 90),Z1725,Z1725⟩,⟨(R u57 Z2524 57),(R Z6896 u40 40),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z268,Z3866,(R (R Z7754 u28 28) u40 40),Z268⟩,⟨Z1044,(R Z4940 u90 90),Z1044,Z1044⟩,⟨Z1888,Z5525,Z1888,Z1888⟩,⟨(R Z2766 u125 125),(R (R Z7027 u40 40) u108 108),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4171 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1187,(R (R Z5081 u84 84) u90 90),Z1187,Z1187⟩,⟨Z2071,Z5772,Z2071,Z2071⟩,⟨(R u126 Z3208 126),(R Z7222 u40 40),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z632,Z4330,Z632,Z632⟩,⟨(R u95 Z1487 95),Z5228,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2328,Z6779,Z2328,Z2328⟩,⟨Z3470,Z7405,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3732,(R Z7614 u108 108),(R u1 Z41 1)⟩,⟨(R u1 Z823 1),Z4575,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u114 Z1755 114),Z5418,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u114 Z2598 114),Z6925,(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨Z297,(R Z4058 u90 90),(R Z7809 u40 40),Z297⟩,⟨Z1074,Z4967,Z1074,Z1074⟩,⟨Z1923,Z5587,Z1923,Z1923⟩,⟨Z2863,(R Z7066 u52 52),Z2863,Z2863⟩⟩,⟨⟨Z459,Z4213,Z459,Z459⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5107 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 Z2117 121),Z6057,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3319,(R Z7286 u40 40),Z3319,Z3319⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4362,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u127 (R u95 Z1589 95) 127),Z5263,(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨(R u126 Z2388 126),Z6810,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3522,(R (R Z7451 u28 28) u52 52),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3763,Z7661,(R u7 (R u1 Z89 1) 7)⟩,⟨Z885,Z4666,Z885,Z885⟩,⟨(R u107 Z1802 107),Z5444,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2640,Z6947,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z322 71),Z4091,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1114,Z4998,Z1114,Z1114⟩,⟨Z1965,Z5625,Z1965,Z1965⟩,⟨(R u57 Z2939 57),(R Z7097 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z4262 u90 90),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R Z1312 u28 28),(R Z5138 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2180,(R Z6545 u28 28),Z2180,Z2180⟩,⟨Z3372,(R Z7310 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z701,Z4408,Z701,Z701⟩,⟨(R u95 Z1637 95),(R Z5313 u90 90),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R u127 (R u107 Z2433 107) 127),(R Z6837 u52 52),(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,⟨Z3570,(R Z7499 u52 52),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3633,(R Z7553 u108 108),(R u1 Z12 1)⟩,⟨Z758,Z4475,Z758,Z758⟩,⟨(R u65 Z1695 65),(R Z5344 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2495,(R Z6883 u52 52),Z2495,Z2495⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3832,(R Z7721 u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨Z971,(R Z4921 u90 90),Z971,Z971⟩,⟨Z1863,Z5492,Z1863,Z1863⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z6999 u28 28) u52 52),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4136 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1161 71),(R Z5065 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2013 71),Z5691,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7159 u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z4308 u90 90),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R u76 Z1439 76),(R Z5198 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2266 u12 12) u43 43),(R Z6746 u52 52),(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨Z3430,(R (R Z7358 u28 28) u108 108),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3675,(R Z7591 u28 28),(R u65 Z29 65)⟩,⟨Z798,Z4535,Z798,Z798⟩,⟨(R Z1736 u50 50),(R Z5377 u90 90),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6900,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩⟩,⟨⟨Z272,Z3875,(R Z7758 u28 28),Z272⟩,⟨Z1050,(R Z4947 u90 90),Z1050,Z1050⟩,⟨Z1897,Z5540,Z1897,Z1897⟩,⟨(R Z2771 u125 125),(R Z7048 u40 40),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4184 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1196,(R Z5088 u84 84),Z1196,Z1196⟩,⟨(R Z2079 u120 120),Z5819,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u127 (R u95 Z3246 95) 127),Z7242,(R u127 (R u95 Z3246 95) 127),(R u127 (R u95 Z3246 95) 127)⟩⟩,⟨⟨Z647,Z4339,Z647,Z647⟩,⟨(R u126 Z1535 126),Z5237,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2336,(R Z6788 u40 40),Z2336,Z2336⟩,⟨Z3491,(R Z7413 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3738,(R Z7621 u52 52),(R u1 Z45 1)⟩,⟨(R u65 Z847 65),Z4583,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1760,Z5423,Z1760,Z1760⟩,⟨(R (R u114 Z2607 114) u122 122),(R Z6930 u52 52),(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩⟩,⟨⟨(R u7 Z305 7),Z4063,(R (R Z7823 u40 40) u108 108),(R u7 Z305 7)⟩,⟨Z1079,Z4977,Z1079,Z1079⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5593,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u127 Z2868 127),(R Z7072 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u76 Z467 76),Z4224,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u57 Z1245 57),(R Z5116 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6269,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3326,Z7294,Z3326,Z3326⟩⟩,⟨⟨Z683,Z4372,Z683,Z683⟩,⟨(R u127 (R u95 Z1595 95) 127),Z5272,(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨(R u126 Z2394 126),(R Z6814 u108 108),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3528,(R Z7469 u40 40),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3787,(R (R Z7678 u40 40) u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z911 u84 84) u90 90),Z4701,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1818,Z5452,Z1818,Z1818⟩,⟨Z2649,(R Z6961 u28 28),Z2649,Z2649⟩⟩,⟨⟨(R u71 Z327 71),Z4103,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1119,Z5014,Z1119,Z1119⟩,⟨Z1971,Z5633,Z1971,Z1971⟩,⟨(R u57 Z2946 57),(R Z7105 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R Z4274 u90 90),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨Z1361,(R Z5149 u84 84),Z1361,Z1361⟩,⟨(R Z2187 u122 122),Z6713,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3378,Z7320,Z3378,Z3378⟩⟩,⟨⟨Z705,Z4422,Z705,Z705⟩,⟨(R u95 Z1641 95),(R Z5317 u90 90),(R u95 Z1641 95),(R u95 Z1641 95)⟩,⟨(R u127 (R u107 Z2439 107) 127),(R (R Z6846 u28 28) u52 52),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3579,(R Z7510 u52 52),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3645,Z7567,(R u1 Z16 1)⟩,⟨Z778,Z4486,Z778,Z778⟩,⟨(R u65 Z1703 65),(R Z5350 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2503 u108 108),Z6887,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3854,(R (R Z7728 u52 52) u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z992 u28 28) u52 52),Z4929,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z1869 u108 108),Z5509,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2745 u61 61),(R Z7014 u52 52),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4148 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z5071 u84 84),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u71 Z2021 71),Z5730,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u123 123),(R Z7166 u40 40),(R (R (R Z3120 u108 108) u122 122) u123 123),(R (R (R Z3120 u108 108) u122 122) u123 123)⟩⟩,⟨⟨Z609,Z4319,Z609,Z609⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5206 u90 90),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨Z2313,Z6764,Z2313,Z2313⟩,⟨Z3446,(R Z7383 u40 40),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3708,(R (R Z7595 u28 28) u52 52),(R u65 Z33 65)⟩,⟨(R u76 Z802 76),Z4548,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1743,(R Z5392 u90 90),Z1743,Z1743⟩,⟨(R u121 Z2548 121),(R Z6915 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z289,Z3879,(R (R Z7762 u28 28) u40 40),Z289⟩,⟨Z1056,Z4953,Z1056,Z1056⟩,⟨Z1903,Z5549,Z1903,Z1903⟩,⟨(R u126 (R u114 Z2815 114) 126),Z7056,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4196,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1203,(R Z5092 u84 84),Z1203,Z1203⟩,⟨Z2083,Z5843,Z2083,Z2083⟩,⟨(R u127 (R u126 Z3291 126) 127),(R (R Z7255 u28 28) u52 52),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z652,Z4344,Z652,Z652⟩,⟨(R u126 Z1546 126),Z5243,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2345 u125 125),Z6798,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3505,(R Z7421 u52 52),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3752,(R Z7630 u52 52),(R u65 Z65 65)⟩,⟨(R u65 Z854 65),Z4641,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1788,Z5432,Z1788,Z1788⟩,⟨(R (R u114 Z2612 114) u122 122),Z6934,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩⟩,⟨⟨(R u7 Z310 7),Z4068,(R (R Z7838 u52 52) u108 108),(R u7 Z310 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4984,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1952,Z5601,Z1952,Z1952⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z7077 u40 40),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u76 Z479 76),Z4240,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1274 121),(R Z5122 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2140,(R Z6409 u28 28),Z2140,Z2140⟩,⟨Z3339,Z7300,Z3339,Z3339⟩⟩,⟨⟨Z687,Z4382,Z687,Z687⟩,⟨Z1606,Z5287,Z1606,Z1606⟩,⟨Z2405,(R Z6824 u40 40),Z2405,Z2405⟩,⟨Z3545,Z7478,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z141,Z3803,(R (R Z7693 u28 28) u108 108),Z141⟩,⟨Z938,Z4716,Z938,Z938⟩,⟨Z1833,Z5460,Z1833,Z1833⟩,⟨Z2658,(R Z6972 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z331 71),Z4108,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1125,Z5029,Z1125,Z1125⟩,⟨Z1975,Z5648,Z1975,Z1975⟩,⟨(R u121 Z2962 121),Z7122,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4283 u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u95 Z1368 95),(R Z5155 u84 84),(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨(R u107 Z2230 107),Z6718,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3386,(R Z7330 u52 52),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z716 7),Z4431,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1649,(R Z5323 u90 90),Z1649,Z1649⟩,⟨(R u127 (R u107 Z2446 107) 127),Z6863,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,⟨Z3594,(R Z7517 u40 40),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3653,Z7580,(R u65 Z20 65)⟩,⟨(R Z783 u12 12),Z4500,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1713,(R Z5358 u90 90),Z1713,Z1713⟩,⟨Z2507,(R Z6891 u28 28),Z2507,Z2507⟩⟩,⟨⟨Z247,Z3861,(R Z7747 u28 28),Z247⟩,⟨Z1025,Z4935,Z1025,Z1025⟩,⟨Z1874,Z5519,Z1874,Z1874⟩,⟨Z2757,(R Z7023 u108 108),Z2757,Z2757⟩⟩,⟨⟨Z386,(R Z4160 u84 84),Z386,Z386⟩,⟨(R u95 (R u71 Z1175 71) 95),(R (R Z5076 u84 84) u90 90),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2058,Z5763,Z2058,Z2058⟩,⟨(R u126 Z3201 126),Z7196,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z625,Z4324,Z625,Z625⟩,⟨(R u95 Z1475 95),Z5212,(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6768,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3455,(R (R Z7388 u40 40) u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3715,(R Z7607 u40 40),(R u1 Z37 1)⟩,⟨Z811,Z4564,Z811,Z811⟩,⟨(R u114 Z1750 114),(R Z5399 u90 90),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u114 Z2590 114),Z6920,(R u114 Z2590 114),(R u114 Z2590 114)⟩⟩,⟨⟨Z293,(R Z4051 u84 84),(R Z7798 u40 40),Z293⟩,⟨Z1067,Z4959,Z1067,Z1067⟩,⟨Z1919,Z5568,Z1919,Z1919⟩,⟨(R u56 Z2826 56),Z7061,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z446,Z4206,Z446,Z446⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5098 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u57 Z2100 57),Z6005,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3303 126),(R Z7278 u40 40),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z663,Z4354,Z663,Z663⟩,⟨(R u95 Z1582 95),Z5251,(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨(R u126 Z2380 126),(R Z6802 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3512,(R Z7439 u40 40),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3757,(R Z7641 u52 52),(R u65 Z69 65)⟩,⟨Z866,Z4655,Z866,Z866⟩,⟨Z1792,Z5438,Z1792,Z1792⟩,⟨Z2632,Z6940,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z318 71),Z4082,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1103,Z4992,Z1103,Z1103⟩,⟨Z1957,Z5610,Z1957,Z1957⟩,⟨(R u57 Z2933 57),Z7084,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z493,(R Z4255 u90 90),Z493,Z493⟩,⟨(R u121 Z1280 121),(R Z5130 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2161 u46 46),Z6469,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3353,(R Z7305 u52 52),Z3353,Z3353⟩⟩,⟨⟨Z695,Z4392,Z695,Z695⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5294,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2427 u43 43) u63 63),Z6832,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3564,(R Z7491 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3809,(R Z7707 u40 40),(R Z163 u12 12)⟩,⟨Z954,(R Z4907 u84 84),Z954,Z954⟩,⟨Z1847,Z5468,Z1847,Z1847⟩,⟨(R Z2665 u123 123),Z6984,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u7 Z335 7),Z4116,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1129,Z5037,Z1129,Z1129⟩,⟨(R u7 Z1992 7),Z5665,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7131 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4295 u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1375,(R Z5174 u84 84),Z1375,Z1375⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),Z6732,(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,⟨Z3413,Z7337,Z3413,Z3413⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),Z4451,(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1659,(R Z5330 u90 90),Z1659,Z1659⟩,⟨(R (R Z2477 u46 46) u64 64),Z6871,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3614,(R (R Z7526 u28 28) u40 40),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3619,(R Z7541 u40 40),(R u1 Z6 1)⟩,⟨(R u95 (R u71 Z748 71) 95),Z4464,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u65 Z1689 65),(R Z5340 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2488,(R (R Z6876 u40 40) u52 52),Z2488,Z2488⟩⟩,⟨⟨(R u76 Z185 76),Z3829,(R Z7718 u40 40),(R u76 Z185 76)⟩,⟨(R Z967 u84 84),(R Z4914 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1856,Z5486,Z1856,Z1856⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6995 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4128 u84 84) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1145 7),(R Z5058 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2007 71),Z5683,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3071,Z7152,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z593 76),(R Z4305 u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u76 Z1426 76),(R Z5195 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2256,Z6742,Z2256,Z2256⟩,⟨Z3425,(R Z7351 u52 52),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3670,(R Z7586 u52 52),(R u65 Z26 65)⟩,⟨(R u76 Z795 76),Z4522,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1730,(R Z5371 u90 90),Z1730,Z1730⟩,⟨(R u57 Z2525 57),(R Z6897 u108 108),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨Z269,Z3868,(R (R Z7755 u28 28) u108 108),Z269⟩,⟨Z1046,(R Z4942 u90 90),Z1046,Z1046⟩,⟨Z1893,Z5528,Z1893,Z1893⟩,⟨(R Z2767 u125 125),(R (R Z7032 u52 52) u108 108),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4174 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u56 Z1191 56),(R (R Z5083 u84 84) u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2074,Z5781,Z2074,Z2074⟩,⟨(R u126 Z3209 126),(R Z7225 u52 52),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z635,Z4331,Z635,Z635⟩,⟨Z1490,Z5233,Z1490,Z1490⟩,⟨Z2330,Z6780,Z2330,Z2330⟩,⟨Z3471,(R Z7406 u40 40),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,(R Z7618 u40 40),(R u1 Z42 1)⟩,⟨(R u65 Z840 65),Z4576,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1756,Z5419,Z1756,Z1756⟩,⟨(R u114 Z2599 114),Z6926,(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨Z298,(R Z4059 u90 90),(R (R Z7810 u40 40) u52 52),Z298⟩,⟨Z1075,Z4969,Z1075,Z1075⟩,⟨Z1924,Z5588,Z1924,Z1924⟩,⟨Z2864,Z7068,Z2864,Z2864⟩⟩,⟨⟨Z460,Z4215,Z460,Z460⟩,⟨Z1235,(R Z5108 u84 84),Z1235,Z1235⟩,⟨(R u121 Z2119 121),Z6077,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3321,(R (R Z7288 u52 52) u108 108),Z3321,Z3321⟩⟩,⟨⟨Z679,Z4363,Z679,Z679⟩,⟨(R u95 Z1590 95),Z5266,(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨(R u126 Z2390 126),Z6811,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3524,Z7462,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3764,(R Z7673 u40 40),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z887 u50 50),Z4667,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u107 Z1805 107),Z5446,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2642,(R Z6949 u28 28),Z2642,Z2642⟩⟩,⟨⟨(R u71 Z324 71),Z4093,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1115,Z5000,Z1115,Z1115⟩,⟨Z1966,Z5627,Z1966,Z1966⟩,⟨(R u57 Z2940 57),Z7101,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4263 u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5140 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R Z6549 u28 28) u40 40),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3373,Z7314,Z3373,Z3373⟩⟩,⟨⟨Z702,Z4414,Z702,Z702⟩,⟨(R u95 Z1638 95),(R Z5314 u90 90),(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R u107 Z2434 107),(R Z6841 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3572,Z7501,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3641,(R Z7555 u52 52),(R u1 Z13 1)⟩,⟨Z761,Z4483,Z761,Z761⟩,⟨(R u65 Z1698 65),(R Z5345 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2500,Z6884,Z2500,Z2500⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3833,Z7722,(R u7 (R u1 Z205 1) 7)⟩,⟨Z973,Z4922,Z973,Z973⟩,⟨(R Z1865 u108 108),Z5499,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7000 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4139 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z5066 u84 84),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R u71 Z2016 71),Z5703,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7161 u52 52),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z4314,(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5200 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2267 u12 12) u43 43),Z6758,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3441,(R (R Z7360 u28 28) u52 52),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3677,(R (R Z7592 u28 28) u40 40),(R u65 Z30 65)⟩,⟨Z799,Z4539,Z799,Z799⟩,⟨(R Z1737 u50 50),(R Z5378 u90 90),(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6905,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩⟩,⟨⟨Z285,Z3876,(R (R (R Z7759 u28 28) u40 40) u108 108),Z285⟩,⟨Z1051,(R Z4948 u90 90),Z1051,Z1051⟩,⟨Z1899,Z5543,Z1899,Z1899⟩,⟨(R u126 (R u114 Z2803 114) 126),(R Z7051 u52 52),(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4191 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u56 Z1197 56),(R Z5089 u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2080 u120 120),Z5821,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u127 (R u95 Z3247 95) 127),(R Z7243 u40 40),(R u127 (R u95 Z3247 95) 127),(R u127 (R u95 Z3247 95) 127)⟩⟩,⟨⟨Z649,Z4340,Z649,Z649⟩,⟨(R u126 Z1536 126),Z5239,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2339,(R Z6791 u52 52),Z2339,Z2339⟩,⟨Z3498,Z7417,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3739,Z7622,(R u65 Z62 65)⟩,⟨(R u65 Z849 65),Z4584,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,Z5424,Z1765,Z1765⟩,⟨(R (R u114 Z2608 114) u122 122),Z6931,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩⟩,⟨⟨(R u7 Z306 7),Z4064,(R (R Z7825 u40 40) u52 52),(R u7 Z306 7)⟩,⟨Z1082,Z4979,Z1082,Z1082⟩,⟨(R (R Z1949 u46 46) u54 54),Z5594,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u127 Z2869 127),Z7074,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u76 Z470 76),Z4227,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u57 Z1248 57),(R Z5117 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2126 121),Z6325,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3331,Z7295,Z3331,Z3331⟩⟩,⟨⟨Z684,Z4376,Z684,Z684⟩,⟨(R u127 (R u95 Z1597 95) 127),Z5273,(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨Z2396,(R Z6816 u52 52),Z2396,Z2396⟩,⟨Z3530,(R Z7474 u40 40),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3789,(R (R Z7683 u52 52) u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨Z917,Z4703,Z917,Z917⟩,⟨Z1820,Z5454,Z1820,Z1820⟩,⟨Z2651,Z6965,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z328 71),Z4104,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1121,Z5016,Z1121,Z1121⟩,⟨Z1972,Z5634,Z1972,Z1972⟩,⟨(R u57 Z2947 57),Z7107,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R Z4275 u90 90),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5150 u84 84),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R (R Z2188 u108 108) u122 122),Z6715,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3382,(R Z7322 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z707 7),Z4427,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u95 Z1642 95),(R Z5319 u90 90),(R u95 Z1642 95),(R u95 Z1642 95)⟩,⟨(R u107 Z2440 107),(R Z6847 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3589,(R Z7512 u28 28),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3647,(R Z7568 u28 28),(R u1 Z17 1)⟩,⟨(R Z779 u12 12),Z4487,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1704 65),(R Z5353 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2504,Z6888,Z2504,Z2504⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3858,(R Z7742 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z995 u28 28) u52 52),Z4930,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R Z1870 u108 108),Z5511,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2748,Z7016,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z368 71),(R Z4150 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1171 71),(R (R Z5073 u84 84) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2022 71),Z5736,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3121 u108 108) u122 122) u123 123),(R Z7170 u52 52),(R (R (R Z3121 u108 108) u122 122) u123 123),(R (R (R Z3121 u108 108) u122 122) u123 123)⟩⟩,⟨⟨Z615,Z4321,Z615,Z615⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z5209,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6765,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3447,(R Z7384 u108 108),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3710,(R Z7596 u28 28),(R u65 Z34 65)⟩,⟨(R u76 Z803 76),Z4558,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u114 Z1744 114),(R Z5393 u90 90),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u121 Z2550 121),Z6917,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z290,Z3881,(R (R (R Z7764 u28 28) u52 52) u108 108),Z290⟩,⟨Z1058,Z4954,Z1058,Z1058⟩,⟨Z1905,Z5559,Z1905,Z1905⟩,⟨(R u126 (R u114 Z2816 114) 126),Z7057,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4199,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1210,(R Z5094 u84 84),Z1210,Z1210⟩,⟨(R u57 Z2089 57),Z5845,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7266,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z653,Z4350,Z653,Z653⟩,⟨(R Z1547 u90 90),Z5245,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2346 u125 125),Z6799,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3506,Z7428,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3753,(R Z7632 u52 52),(R u65 Z66 65)⟩,⟨(R u65 Z856 65),Z4643,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1789 u43 43),Z5433,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2613,(R Z6936 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z312 7),Z4071,(R (R (R Z7844 u40 40) u52 52) u108 108),(R u7 Z312 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4986,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1953,Z5603,Z1953,Z1953⟩,⟨(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),(R Z7078 u108 108),(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u76 Z481 76),Z4247,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1276 121),(R Z5123 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2151,Z6425,Z2151,Z2151⟩,⟨Z3341,Z7301,Z3341,Z3341⟩⟩,⟨⟨Z689,Z4383,Z689,Z689⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z5288,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R Z2423 u43 43),(R Z6827 u52 52),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3547,(R (R Z7479 u40 40) u108 108),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z157,Z3805,(R (R Z7695 u28 28) u52 52),Z157⟩,⟨Z940,(R Z4904 u84 84),Z940,Z940⟩,⟨(R (R Z1839 u40 40) u52 52),Z5462,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R Z2660 u123 123),Z6976,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u71 Z332 71),Z4113,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1126,Z5031,Z1126,Z1126⟩,⟨Z1976,Z5656,Z1976,Z1976⟩,⟨(R u121 Z2963 121),(R Z7123 u40 40),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4284 u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1369,(R Z5165 u84 84),Z1369,Z1369⟩,⟨(R u107 Z2233 107),Z6720,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3388,Z7332,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z720 7),Z4439,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1650,(R Z5325 u90 90),Z1650,Z1650⟩,⟨Z2454,(R Z6864 u40 40),Z2454,Z2454⟩,⟨Z3595,(R Z7518 u108 108),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3658,Z7581,(R u65 Z21 65)⟩,⟨(R u76 Z785 76),Z4505,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1714,(R Z5359 u90 90),Z1714,Z1714⟩,⟨(R u57 Z2518 57),Z6893,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z261,Z3862,(R Z7748 u28 28),Z261⟩,⟨Z1028,(R Z4937 u90 90),Z1028,Z1028⟩,⟨Z1876,Z5521,Z1876,Z1876⟩,⟨Z2758,Z7024,Z2758,Z2758⟩⟩,⟨⟨Z387,(R Z4162 u84 84),Z387,Z387⟩,⟨Z1182,(R (R Z5077 u84 84) u90 90),Z1182,Z1182⟩,⟨Z2061,Z5766,Z2061,Z2061⟩,⟨(R u126 Z3202 126),Z7209,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z628,Z4326,Z628,Z628⟩,⟨(R u95 Z1476 95),Z5214,(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R Z2321 u61 61),Z6773,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3456,Z7398,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3725,(R Z7608 u108 108),(R u1 Z38 1)⟩,⟨(R u1 Z814 1),Z4570,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u114 Z1752 114),(R Z5401 u90 90),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R u114 Z2592 114),Z6921,(R u114 Z2592 114),(R u114 Z2592 114)⟩⟩,⟨⟨Z294,(R Z4052 u84 84),(R Z7803 u40 40),Z294⟩,⟨Z1070,Z4962,Z1070,Z1070⟩,⟨Z1920,Z5570,Z1920,Z1920⟩,⟨(R u56 Z2829 56),Z7062,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨Z447,Z4207,Z447,Z447⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5100 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u57 Z2102 57),Z6029,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3306 126),(R Z7281 u52 52),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4355,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u127 (R u95 Z1583 95) 127),Z5256,(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨(R u126 Z2382 126),(R Z6804 u52 52),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3517,(R Z7442 u52 52),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3759,(R Z7646 u28 28),(R u65 Z70 65)⟩,⟨Z869,Z4656,Z869,Z869⟩,⟨(R u107 Z1793 107),Z5439,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R Z2634 u52 52),(R Z6941 u40 40),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z319 71),Z4083,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1105,Z4994,Z1105,Z1105⟩,⟨Z1961,Z5612,Z1961,Z1961⟩,⟨(R u57 Z2935 57),Z7089,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4256 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1282 u90 90),(R Z5131 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2162 u46 46),Z6509,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3355,Z7307,Z3355,Z3355⟩⟩,⟨⟨Z696,Z4396,Z696,Z696⟩,⟨(R u95 Z1633 95),Z5296,(R u95 Z1633 95),(R u95 Z1633 95)⟩,⟨(R u107 Z2428 107),Z6833,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3566,Z7494,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z164,Z3823,(R Z7708 u108 108),Z164⟩,⟨Z958,(R Z4908 u84 84),Z958,Z958⟩,⟨Z1848,Z5469,Z1848,Z1848⟩,⟨(R u114 Z2694 114),Z6986,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4123 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1132 7),Z5038,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1993 7),Z5668,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z7132 u28 28) u40 40),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4296 u90 90),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u95 Z1378 95),(R Z5176 u84 84),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),Z6733,(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,⟨Z3415,(R Z7338 u40 40),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z740 71),Z4452,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1663 1),(R Z5332 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z6872 u52 52),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3615,(R (R Z7527 u28 28) u108 108),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3620,(R Z7547 u40 40),(R u1 Z7 1)⟩,⟨(R u71 Z749 71),Z4472,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1692 65),(R Z5341 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2489,(R Z6877 u40 40),Z2489,Z2489⟩⟩,⟨⟨(R Z190 u84 84),Z3830,(R Z7719 u108 108),(R Z190 u84 84)⟩,⟨(R Z968 u84 84),(R Z4916 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1857,Z5489,Z1857,Z1857⟩,⟨Z2719,(R (R Z6996 u28 28) u40 40),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z361 71),(R Z4131 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1148 7),(R Z5061 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2010 71),Z5685,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7153 u40 40),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R Z4306 u90 90),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨Z1427,(R Z5196 u90 90),Z1427,Z1427⟩,⟨Z2259,(R Z6743 u40 40),Z2259,Z2259⟩,⟨Z3427,(R Z7356 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3671,(R Z7589 u28 28),(R u65 Z27 65)⟩,⟨(R u76 Z796 76),Z4523,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1734,(R Z5374 u90 90),Z1734,Z1734⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6898,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩⟩,⟨⟨Z270,Z3873,(R Z7756 u28 28),Z270⟩,⟨Z1047,(R Z4944 u90 90),Z1047,Z1047⟩,⟨Z1894,Z5530,Z1894,Z1894⟩,⟨(R Z2769 u125 125),Z7042,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4182 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1193,(R (R Z5084 u84 84) u90 90),Z1193,Z1193⟩,⟨(R Z2077 u120 120),Z5784,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 (R (R Z3210 u122 122) u125 125) 126),Z7232,(R u126 (R (R Z3210 u122 122) u125 125) 126),(R u126 (R (R Z3210 u122 122) u125 125) 126)⟩⟩,⟨⟨Z644,Z4332,Z644,Z644⟩,⟨(R Z1498 u125 125),Z5235,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2332,Z6782,Z2332,Z2332⟩,⟨Z3472,(R Z7409 u52 52),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3735,(R Z7619 u108 108),(R u1 Z43 1)⟩,⟨(R u65 Z843 65),Z4581,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u114 Z1757 114),Z5420,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u114 Z2602 114),(R Z6927 u40 40),(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4060 u90 90),(R Z7811 u40 40),(R u7 Z302 7)⟩,⟨Z1076,Z4971,Z1076,Z1076⟩,⟨Z1931,Z5590,Z1931,Z1931⟩,⟨(R u127 Z2865 127),Z7069,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R Z461 u12 12),Z4216,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u57 Z1239 57),(R Z5113 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6081 u40 40),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3322,(R Z7290 u52 52),Z3322,Z3322⟩⟩,⟨⟨Z680,Z4364,Z680,Z680⟩,⟨(R u127 (R u95 Z1592 95) 127),Z5269,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R u126 Z2391 126),Z6812,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3525,(R Z7463 u40 40),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3784,(R Z7674 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u114 Z897 114),Z4668,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u107 Z1808 107),Z5447,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2645,Z6953,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z325 71),Z4095,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1116,Z5008,Z1116,Z1116⟩,⟨Z1968,Z5628,Z1968,Z1968⟩,⟨(R u57 Z2941 57),(R Z7102 u40 40),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4264 u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1341,(R Z5141 u84 84),Z1341,Z1341⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z6653 u40 40),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3375,(R Z7316 u108 108),Z3375,Z3375⟩⟩,⟨⟨Z703,Z4415,Z703,Z703⟩,⟨(R u95 Z1639 95),(R Z5315 u90 90),(R u95 Z1639 95),(R u95 Z1639 95)⟩,⟨(R u127 Z2435 127),(R Z6842 u28 28),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3574,(R Z7502 u28 28),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3642,(R (R Z7557 u40 40) u108 108),(R u1 Z14 1)⟩,⟨Z768,Z4484,Z768,Z768⟩,⟨(R u65 Z1700 65),(R Z5347 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2501 u108 108),Z6885,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3835,(R (R Z7723 u40 40) u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨Z976,Z4924,Z976,Z976⟩,⟨(R Z1866 u108 108),Z5501,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7010,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4142 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1165 71),(R Z5068 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2018 71),Z5713,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3115,(R (R Z7163 u40 40) u108 108),Z3115,Z3115⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z4315,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨Z1447,(R Z5201 u90 90),Z1447,Z1447⟩,⟨Z2295,(R Z6759 u40 40),Z2295,Z2295⟩,⟨Z3443,Z7371,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3679,(R (R Z7593 u28 28) u108 108),(R u65 Z31 65)⟩,⟨Z800,Z4540,Z800,Z800⟩,⟨Z1740,(R Z5380 u90 90),Z1740,Z1740⟩,⟨(R u121 Z2544 121),Z6911,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z287,Z3877,(R (R Z7760 u28 28) u40 40),Z287⟩,⟨Z1053,(R Z4950 u90 90),Z1053,Z1053⟩,⟨Z1900,Z5544,Z1900,Z1900⟩,⟨(R u126 Z2806 126),Z7054,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4192 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u56 Z1198 56),(R Z5090 u84 84),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R Z2081 u120 120),Z5830,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u127 (R u95 Z3257 95) 127),(R Z7246 u52 52),(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩⟩,⟨⟨Z650,Z4342,Z650,Z650⟩,⟨(R u126 Z1541 126),Z5240,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2342 u125 125),Z6794,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3500,(R Z7418 u40 40),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3741,(R (R Z7623 u40 40) u108 108),(R u65 Z63 65)⟩,⟨(R u65 Z851 65),Z4631,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1771,Z5429,Z1771,Z1771⟩,⟨(R (R u114 Z2610 114) u122 122),Z6932,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩⟩,⟨⟨(R u7 Z308 7),Z4066,(R (R Z7833 u40 40) u108 108),(R u7 Z308 7)⟩,⟨Z1088,Z4981,Z1088,Z1088⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5596,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R Z2874 u120 120),Z7075,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z473,Z4228,Z473,Z473⟩,⟨(R u57 Z1253 57),(R Z5119 u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2128 121),Z6377,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3333,(R Z7297 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z685,Z4378,Z685,Z685⟩,⟨(R u127 (R u95 Z1598 95) 127),Z5275,(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨Z2401,Z6818,Z2401,Z2401⟩,⟨Z3531,Z7476,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3792,(R Z7691 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z926,Z4704,Z926,Z926⟩,⟨Z1822,Z5456,Z1822,Z1822⟩,⟨Z2652,(R Z6967 u108 108),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z329 71),Z4106,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1123,Z5017,Z1123,Z1123⟩,⟨Z1973,Z5636,Z1973,Z1973⟩,⟨(R (R u57 Z2948 57) u61 61),Z7112,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4276 u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5152 u84 84),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u107 Z2226 107),Z6716,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3384,Z7326,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z710 7),Z4428,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1643,(R Z5320 u90 90),Z1643,Z1643⟩,⟨(R u127 Z2441 127),Z6857,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3591,Z7515,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,Z7572,(R u1 Z18 1)⟩,⟨(R Z780 u12 12),Z4494,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1706,(R Z5355 u90 90),Z1706,Z1706⟩,⟨(R Z2505 u108 108),Z6889,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3859,(R (R Z7743 u28 28) u40 40),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,Z4932,Z1023,Z1023⟩,⟨Z1871,Z5513,Z1871,Z1871⟩,⟨Z2749,(R Z7017 u40 40),Z2749,Z2749⟩⟩,⟨⟨(R u71 Z369 71),(R Z4151 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R (R Z5074 u84 84) u90 90),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R u71 Z2023 71),Z5745,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3123 u108 108) u122 122),Z7176,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨Z620,Z4322,Z620,Z620⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z5210,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6766,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3451,Z7385,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z35,Z3712,Z7605,Z35⟩,⟨Z804,Z4559,Z804,Z804⟩,⟨(R u114 Z1746 114),(R Z5395 u90 90),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u121 Z2551 121),Z6918,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z291,Z3898,(R (R Z7766 u28 28) u52 52),Z291⟩,⟨Z1060,Z4956,Z1060,Z1060⟩,⟨Z1909,Z5564,Z1909,Z1909⟩,⟨(R u126 Z2818 126),(R Z7058 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z436,Z4203,Z436,Z436⟩,⟨Z1222,(R Z5095 u84 84),Z1222,Z1222⟩,⟨(R u57 Z2091 57),Z5848,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7267 u40 40),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z654,Z4351,Z654,Z654⟩,⟨(R u95 Z1580 95),Z5248,(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨(R Z2347 u125 125),Z6800,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3509,Z7436,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3754,(R Z7633 u28 28),(R u65 Z67 65)⟩,⟨Z859,Z4644,Z859,Z859⟩,⟨(R Z1790 u43 43),Z5435,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2626,Z6938,Z2626,Z2626⟩⟩,⟨⟨(R u7 Z315 7),Z4072,(R (R Z7845 u40 40) u108 108),(R u7 Z315 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4987,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1954,Z5606,Z1954,Z1954⟩,⟨(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64),Z7082,(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64),(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64)⟩⟩,⟨⟨Z484,Z4248,Z484,Z484⟩,⟨(R u121 Z1277 121),(R Z5125 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2157 u46 46),(R Z6429 u40 40),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3351,(R Z7302 u40 40),Z3351,Z3351⟩⟩,⟨⟨Z692,Z4384,Z692,Z692⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z5290,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R (R Z2424 u43 43) u63 63),(R Z6829 u28 28),(R (R Z2424 u43 43) u63 63),(R (R Z2424 u43 43) u63 63)⟩,⟨Z3550,(R (R Z7484 u52 52) u108 108),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z160,Z3806,Z7705,Z160⟩,⟨Z942,(R (R Z4905 u84 84) u90 90),Z942,Z942⟩,⟨(R (R Z1844 u40 40) u52 52),Z5465,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R Z2661 u123 123),(R Z6980 u52 52),(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u71 Z333 71),Z4114,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1127,Z5032,Z1127,Z1127⟩,⟨Z1977,Z5661,Z1977,Z1977⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R Z7124 u108 108),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4288 u90 90),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u95 Z1372 95),(R Z5170 u84 84),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z6725,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨Z3390,(R Z7333 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z723 7),Z4440,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1652,(R Z5327 u90 90),Z1652,Z1652⟩,⟨Z2461,(R Z6869 u40 40),Z2461,Z2461⟩,⟨Z3596,(R Z7520 u52 52),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3661,Z7582,(R u65 Z22 65)⟩,⟨Z788,Z4506,Z788,Z788⟩,⟨Z1717,(R Z5361 u90 90),Z1717,Z1717⟩,⟨(R u57 Z2521 57),Z6894,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z264,Z3863,(R (R Z7749 u28 28) u40 40),Z264⟩,⟨Z1030,(R Z4938 u90 90),Z1030,Z1030⟩,⟨Z1879,Z5522,Z1879,Z1879⟩,⟨Z2761,(R Z7025 u52 52),Z2761,Z2761⟩⟩,⟨⟨(R u1 Z389 1),(R Z4163 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1184,(R (R Z5078 u84 84) u90 90),Z1184,Z1184⟩,⟨Z2067,Z5769,Z2067,Z2067⟩,⟨(R u126 Z3203 126),(R Z7217 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z629,Z4327,Z629,Z629⟩,⟨(R u95 Z1484 95),Z5215,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2323,(R Z6774 u40 40),Z2323,Z2323⟩,⟨Z3458,Z7399,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3727,Z7612,(R u1 Z39 1)⟩,⟨(R u1 Z817 1),Z4571,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1753,(R Z5410 u90 90),Z1753,Z1753⟩,⟨(R u114 Z2593 114),(R Z6922 u28 28),(R u114 Z2593 114),(R u114 Z2593 114)⟩⟩,⟨⟨Z295,Z4055,(R Z7806 u52 52),Z295⟩,⟨Z1072,Z4964,Z1072,Z1072⟩,⟨Z1921,Z5579,Z1921,Z1921⟩,⟨(R u56 Z2831 56),(R Z7063 u40 40),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨Z450,Z4208,Z450,Z450⟩,⟨(R Z1232 u120 120),(R Z5103 u84 84),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6049,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3317,(R (R Z7283 u40 40) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4356,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u127 (R u95 Z1586 95) 127),Z5258,(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨(R u126 Z2384 126),Z6806,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3519,(R Z7447 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3760,(R (R Z7647 u28 28) u40 40),(R u65 Z71 65)⟩,⟨Z875,Z4660,Z875,Z875⟩,⟨(R u107 Z1796 107),Z5441,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2635 u52 52),(R Z6942 u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z320 71),Z4084,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1108,Z4995,Z1108,Z1108⟩,⟨Z1962,Z5613,Z1962,Z1962⟩,⟨(R u57 Z2936 57),(R Z7090 u40 40),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4258 u90 90),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5133 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2167,(R Z6513 u40 40),Z2167,Z2167⟩,⟨Z3357,Z7308,Z3357,Z3357⟩⟩,⟨⟨Z699,Z4403,Z699,Z699⟩,⟨(R u95 Z1634 95),Z5305,(R u95 Z1634 95),(R u95 Z1634 95)⟩,⟨(R u127 Z2430 127),(R Z6834 u40 40),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3568,Z7495,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3826,Z7712,(R Z165 u12 12)⟩,⟨Z961,(R Z4909 u84 84),Z961,Z961⟩,⟨Z1850,Z5471,Z1850,Z1850⟩,⟨(R u114 Z2695 114),(R Z6990 u52 52),(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4124 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1135 7),Z5040,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1995 7),Z5670,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3020 57),(R (R Z7135 u28 28) u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4298 u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u95 Z1379 95),(R Z5185 u84 84),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R (R u107 Z2241 107) u123 123),Z6734,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3417,(R Z7339 u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u71 Z742 71),Z4456,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1666 1),(R Z5333 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6873,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3616,(R (R Z7529 u28 28) u52 52),Z3616,Z3616⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39849 ok39849)
