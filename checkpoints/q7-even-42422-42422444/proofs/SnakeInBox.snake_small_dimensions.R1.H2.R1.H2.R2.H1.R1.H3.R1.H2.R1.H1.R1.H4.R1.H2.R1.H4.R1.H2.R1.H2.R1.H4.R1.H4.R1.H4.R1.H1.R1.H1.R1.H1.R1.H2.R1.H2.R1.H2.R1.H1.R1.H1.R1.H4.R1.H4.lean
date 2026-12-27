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
private def s36595 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375445) (lf 57349) (lf 57349)) (node (lf 6375596055) (lf 1117004865827602443) (lf 6375596055) (lf 6375596055)) (node (lf 5570601027) (lf 1117019159478976564) (lf 5570601027) (lf 5570601027)) (node (lf 15504007363) (lf 7453250294686092181516) (lf 15504007363) (lf 15504007363))) (node (node (lf 9731907717) (lf 3383707) (lf 9731907717) (lf 9731907717)) (node (lf 88859811120685952419553286) (lf 7379517370382741323804) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 128106595131529) (lf 8634085135074296856634) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906480301) (lf 127555698081814) (lf 15906480301) (lf 15906480301))) (node (node (lf 1140957193) (lf 900814488306286603) (lf 1140957193) (lf 1140957193)) (node (lf 3288719399) (lf 900822184887795752) (lf 3288719399) (lf 3288719399)) (node (lf 794703) (lf 8634085149367948017748) (lf 794703) (lf 794703)) (node (lf 17249018081) (lf 828759099465662500) (lf 17249018081) (lf 17249018081))) (node (node (lf 12416458903) (lf 1053942375476805643) (lf 12416458903) (lf 12416458903)) (node (lf 828762948696850582) (lf 8043699245025388494892) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 122610245066955) (lf 792708307113869320) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211559) (lf 909834889216999492) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1204357) (lf 3162463) (lf 1204357) (lf 1204357)) (node (lf 10625756967207516225564) (lf 1035947767908483083) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 46734412161093) (lf 9150449851752004452406) (lf 46734412161093) (lf 46734412161093)) (node (lf 129757942939812) (lf 6493929535256949604372) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 42334217805837) (lf 864776894657298443) (lf 42334217805837) (lf 42334217805837)) (node (lf 32438747504683) (lf 8043645193033766928412) (lf 32438747504683) (lf 32438747504683)) (node (lf 129207314784459) (lf 8265096213702441074752) (lf 129207314784459) (lf 129207314784459)) (node (lf 24696963120) (lf 7453223280784909303834) (lf 24696963120) (lf 24696963120))) (node (node (lf 792721505079361672) (lf 1116987274916986924) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 26941189365801) (lf 1117002666804314152) (lf 26941189365801) (lf 26941189365801)) (node (lf 14295916739) (lf 909815093511405600) (lf 14295916739) (lf 14295916739)) (node (lf 3211529) (lf 7231916401692590342182) (lf 3211529) (lf 3211529))) (node (node (lf 85232590831888008332066826) (lf 1008908580441292858) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12550758555) (lf 9150638997438796218412) (lf 12550758555) (lf 12550758555)) (node (lf 14832804045) (lf 8191264170624869285896) (lf 14832804045) (lf 14832804045)) (node (lf 3457325) (lf 127556502880324) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483101701) (lf 3391851) (lf 2483101701) (lf 2483101701)) (node (lf 123708011454609) (lf 1117019160754192486) (lf 123708011454609) (lf 123708011454609)) (node (lf 13490495621) (lf 8634031089679745056822) (lf 13490495621) (lf 13490495621)) (node (lf 1071984270166999238) (lf 828750302298767380) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 7527046280383705464964) (lf 1116978477548142599) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 6862972516324592599178) (lf 9150539909450900865052) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130305886871749) (lf 8633995070778330677320) (lf 130305886871749) (lf 130305886871749)) (node (lf 991349) (lf 101165405241370) (lf 991349) (lf 991349))) (node (node (lf 1220629) (lf 119852807651339) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 1117021358502264872) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 5903624711100845686792) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326223) (lf 8191264187117543702566) (lf 3326223) (lf 3326223))) (node (node (lf 18143888236557) (lf 1008911878976176192) (lf 18143888236557) (lf 18143888236557)) (node (lf 12550856879) (lf 1116994970222805044) (lf 12550856879) (lf 12550856879)) (node (lf 15101321423) (lf 666609716570521612) (lf 15101321423) (lf 15101321423)) (lf 3440955))) (node (node (node (lf 13221798021) (lf 3375481) (lf 13221798021) (lf 13221798021)) (node (lf 1351717) (lf 7084324429206577840156) (lf 1351717) (lf 1351717)) (node (lf 15503843527) (lf 9150449853951027707962) (lf 15503843527) (lf 15503843527)) (node (lf 131407546245323) (lf 8191264177221939052564) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1187979) (lf 119856096297000) (lf 1187979) (lf 1187979)) (node (lf 97318390292621) (lf 100059182432296) (lf 97318390292621) (lf 97318390292621)) (node (lf 909391) (lf 8265096220299510841420) (lf 909391) (lf 909391)) (node (lf 3113076) (lf 909828290536620064) (lf 3113076) (lf 3113076))) (node (node (lf 10256632915856606773254) (lf 900819990360948790) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1387172460461588500) (lf 8264979109117012951084) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 66526963769429) (lf 7453223270889304653832) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326235) (lf 127554758049834) (lf 3326235) (lf 3326235))) (node (node (lf 103914654638221) (lf 1008916274136809479) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953526433) (lf 954875276826345524) (lf 12953526433) (lf 12953526433)) (node (lf 123709958095008) (lf 8781343810401557757964) (lf 123709958095008) (lf 123709958095008)) (lf 3162439)))) (node (node (node (node (lf 548869) (lf 3539285) (lf 548869) (lf 548869)) (node (lf 14966595743) (lf 1008922871206674439) (lf 14966595743) (lf 14966595743)) (node (lf 13624713411) (lf 7527109351664846848054) (lf 13624713411) (lf 13624713411)) (node (lf 15638225093) (lf 882806691430170636) (lf 15638225093) (lf 15638225093))) (node (node (lf 1138699) (lf 85771235426332) (lf 1138699) (lf 1138699)) (node (lf 127005875364007) (lf 8264961085922410414108) (lf 127005875364007) (lf 127005875364007)) (node (lf 127556839325832) (lf 7527172407557188288576) (lf 127556839325832) (lf 127556839325832)) (node (lf 7449927759) (lf 127553415872534) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214731785) (lf 954857684640038919) (lf 2214731785) (lf 2214731785)) (node (lf 7449468967) (lf 1053944574500093992) (lf 7449468967) (lf 7449468967)) (node (lf 794701) (lf 8486511200076538052698) (lf 794701) (lf 794701)) (node (lf 3187075) (lf 101166076330020) (lf 3187075) (lf 3187075))) (node (node (lf 12416360585) (lf 1116992771199516683) (lf 12416360585) (lf 12416360585)) (node (lf 16711688377) (lf 8265096202707324796972) (lf 16711688377) (lf 16711688377)) (node (lf 999920078253867210) (lf 909828288926007304) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326247) (lf 909835988728627270) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (node (lf 10805829789) (lf 1035951068658057312) (lf 10805829789) (lf 10805829789)) (node (lf 11953868501719538221060) (lf 8265042165009354391606) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13208400242012121219142) (lf 6051225691885624573972) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 81000834017453136398098442) (lf 954848891969896476) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 90067113590792198824411146) (lf 9150449837458353291292) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8043708269824413548682) (lf 8265123235300205346880) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 958515) (lf 7453232287984164061210) (lf 958515) (lf 958515))) (node (node (lf 1812127763) (lf 102263641554996) (lf 1812127763) (lf 1812127763)) (node (lf 3288703017) (lf 1117004865827602472) (lf 3288703017) (lf 3288703017)) (node (lf 1728659) (lf 909818392046288934) (lf 1728659) (lf 1728659)) (node (lf 3326217) (lf 1044931881713664038) (lf 3326217) (lf 3326217))) (node (node (lf 102815008792731) (lf 1116994971229945914) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685107373) (lf 918834384642424884) (lf 12685107373) (lf 12685107373)) (node (lf 1826911) (lf 1071984263790706696) (lf 1826911) (lf 1826911)) (node (lf 3375413) (lf 1044957172628963398) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630618117) (lf 3539307) (lf 4630618117) (lf 4630618117)) (node (lf 2885984291) (lf 85765396955164) (lf 2885984291) (lf 2885984291)) (node (lf 14295801989) (lf 9150566945342316298294) (lf 14295801989) (lf 14295801989)) (node (lf 16712016103) (lf 828752501322055700) (lf 16712016103) (lf 16712016103))) (node (node (lf 139271) (lf 94560953106443) (lf 139271) (lf 139271)) (node (lf 8633913991695749628042) (lf 8486511165991677591580) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121509793800333) (lf 8486457146985404858440) (lf 121509793800333) (lf 121509793800333)) (node (lf 8121147447) (lf 1044943975536443418) (lf 8121147447) (lf 8121147447))) (node (node (lf 46732801122309) (lf 126450682724363) (lf 46732801122309) (lf 46732801122309)) (node (lf 3959873587) (lf 918828887084269612) (lf 3959873587) (lf 3959873587)) (node (lf 990909030104334484) (lf 7453160220494521352200) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3277077) (lf 1071984265803972646) (lf 3277077) (lf 3277077))) (node (node (lf 1279039888305635348) (lf 1053947875249963072) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1499311) (lf 981890277923356724) (lf 1499311) (lf 1499311)) (node (lf 14967070927) (lf 6272568601973985820684) (lf 14967070927) (lf 14967070927)) (lf 3350935))) (node (node (node (lf 188423) (lf 3473785) (lf 188423) (lf 188423)) (node (lf 88253503491431971867082756) (lf 9150359765465805717532) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 48933166964805) (lf 8265042167208377647162) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407411765419) (lf 7453178242589612261398) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695889) (lf 126450682626059) (lf 1695889) (lf 1695889)) (node (lf 130304007577765) (lf 119852807651368) (lf 130304007577765) (lf 130304007577765)) (node (lf 6375989319) (lf 8265123241897275113548) (lf 6375989319) (lf 6375989319)) (node (lf 1941725) (lf 909815091565248544) (lf 1941725) (lf 1941725))) (node (node (lf 10256632915856606773254) (lf 954863182198259719) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1396180759362289702) (lf 7527136367765052981292) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1549304248956297288) (lf 7305658325498614562824) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3473693) (lf 999900284157935664) (lf 3473693) (lf 3473693))) (node (node (lf 6936696433977169445004) (lf 1035937872303685643) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 17248559265) (lf 1117004865827602484) (lf 17248559265) (lf 17248559265)) (node (lf 140752589652128) (lf 828750301761896460) (lf 140752589652128) (lf 140752589652128)) (lf 3293511)))) (node (node (node (node (lf 286731) (lf 3277145) (lf 286731) (lf 286731)) (node (lf 1302679) (lf 1035944471588290644) (lf 1302679) (lf 1302679)) (node (lf 14161600707) (lf 9150422830154240180278) (lf 14161600707) (lf 14161600707)) (node (lf 15906709701) (lf 7453367388276404027404) (lf 15906709701) (lf 15906709701))) (node (node (lf 614411) (lf 85765396856843) (lf 614411) (lf 614411)) (node (lf 1035927981531652230) (lf 7084387479601361141788) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 58829979607107) (lf 8486403099391829803072) (lf 58829979607107) (lf 58829979607107)) (node (lf 16040943847) (lf 828750302701420570) (lf 16040943847) (lf 16040943847))) (node (node (lf 270353) (lf 981879282806915083) (lf 270353) (lf 270353)) (node (lf 16040468655) (lf 954868679756480552) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 8634112177562782056544) (lf 1728595) (lf 1728595)) (node (lf 3260675) (lf 8191264186018032074788) (lf 3260675) (lf 3260675))) (node (node (lf 101165808402580) (lf 900822189384204346) (lf 101165808402580) (lf 101165808402580)) (node (lf 172627285393450) (lf 8265123224305089069100) (lf 172627285393450) (lf 172627285393450)) (node (lf 999919527894007962) (lf 7305793433487435923464) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162411) (lf 999910180299456586) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597579) (lf 3490145) (lf 1597579) (lf 1597579)) (node (lf 12953329821) (lf 1053965467436007520) (lf 12953329821) (lf 12953329821)) (node (lf 13490495683) (lf 7822338321638029361206) (lf 13490495683) (lf 13490495683)) (node (lf 128108608643271) (lf 828747003763834900) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 112710479126669) (lf 981870486713761803) (lf 112710479126669) (lf 112710479126669)) (node (lf 96218878664867) (lf 8486403079600620503068) (lf 96218878664867) (lf 96218878664867)) (node (lf 8634058124478159274122) (lf 8634085138372831739968) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 811091) (lf 7305676349792728727578) (lf 811091) (lf 811091))) (node (node (lf 12013707411) (lf 105562444922932) (lf 12013707411) (lf 12013707411)) (node (lf 106114751783085) (lf 1117009263874179112) (lf 106114751783085) (lf 106114751783085)) (node (lf 48933972369429) (lf 111063023394890) (lf 48933972369429) (lf 48933972369429)) (node (lf 3260685) (lf 101166210547750) (lf 3260685) (lf 3260685))) (node (node (lf 120409073868947) (lf 918839882200645643) (lf 120409073868947) (lf 120409073868947)) (node (lf 12684992669) (lf 1035927976698888244) (lf 12684992669) (lf 12684992669)) (node (lf 12913153249393756454942) (lf 6051198665889813790732) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3506485))) (node (node (node (lf 10000343173) (lf 3408241) (lf 10000343173) (lf 10000343173)) (node (lf 12013838499) (lf 900805692213231644) (lf 12013838499) (lf 12013838499)) (node (lf 12027628456416746422278) (lf 8634112154473037873206) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 136355080093896) (lf 7453250299084138692628) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 253963) (lf 100059182333963) (lf 253963) (lf 253963)) (node (lf 24741897609229) (lf 9150638988642703196188) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062962225558880396) (lf 8486484168583169130568) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 206716307161204) (lf 127553684307994) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14295408787) (lf 136347495333899) (lf 14295408787) (lf 14295408787)) (node (lf 12282388643) (lf 1116987273641361452) (lf 12282388643) (lf 12282388643)) (node (lf 14161600663) (lf 7305604282303086018568) (lf 14161600663) (lf 14161600663)) (node (lf 3227927) (lf 909828291207708714) (lf 3227927) (lf 3227927))) (node (node (lf 88521223397525) (lf 918844280247222279) (lf 88521223397525) (lf 88521223397525)) (node (lf 21475369008) (lf 1116998268757737524) (lf 21475369008) (lf 21475369008)) (node (lf 6510338137) (lf 6125012663782550487052) (lf 6510338137) (lf 6510338137)) (lf 3473729))) (node (node (node (lf 1237127) (lf 3219847) (lf 1237127) (lf 1237127)) (node (lf 94569074278532) (lf 900805692213329948) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933166964745) (lf 9150503897146556252218) (lf 48933166964745) (lf 48933166964745)) (node (lf 1071986469458493610) (lf 828753600967917590) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1302663) (lf 94561490010123) (lf 1302663) (lf 1302663)) (node (lf 6936768500368374268044) (lf 136347495333928) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040714443) (lf 8634085144969901506636) (lf 16040714443) (lf 16040714443)) (node (lf 17248936159) (lf 127554086961184) (lf 17248936159) (lf 17248936159))) (node (node (lf 1499287) (lf 981884780365135883) (lf 1499287) (lf 1499287)) (node (lf 101717107957927) (lf 9150449846254446313516) (lf 101717107957927) (lf 101717107957927)) (node (lf 1558297154224275482) (lf 6494019600652427411464) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211553) (lf 7453376415266868084784) (lf 3211553) (lf 3211553))) (node (node (lf 8117414155484147122316) (lf 1117002666804314123) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115288670369) (lf 1053958868151468084) (lf 106115288670369) (lf 106115288670369)) (node (lf 6913024035) (lf 1044923083875680268) (lf 6913024035) (lf 6913024035)) (lf 3375437)))) (node (node (node (node (lf 548899) (lf 3440987) (lf 548899) (lf 548899)) (node (lf 35736342749213) (lf 1117009264881107028) (lf 35736342749213) (lf 35736342749213)) (node (lf 8338874188302428700867) (lf 8043645207327418089526) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 129757943185604) (lf 909804096448970764) (lf 129757943185604) (lf 129757943185604))) (node (node (lf 1663115) (lf 819740903416971292) (lf 1663115) (lf 1663115)) (node (lf 26940786663433) (lf 8264979100320919928860) (lf 26940786663433) (lf 26940786663433)) (node (lf 120410416455883) (lf 8265060184905422045248) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911055) (lf 1044923084815204378) (lf 16040911055) (lf 16040911055))) (node (node (lf 11879456909) (lf 1035922479140667403) (lf 11879456909) (lf 11879456909)) (node (lf 1433767) (lf 1116998268757737512) (lf 1433767) (lf 1433767)) (node (lf 6107586627) (lf 765688910319009804) (lf 6107586627) (lf 6107586627)) (node (lf 3482023) (lf 6494019617145101828134) (lf 3482023) (lf 3482023))) (node (node (lf 1269787) (lf 954865381221548043) (lf 1269787) (lf 1269787)) (node (lf 12685107371) (lf 8486511174787770613804) (lf 12685107371) (lf 12685107371)) (node (lf 14832853149) (lf 891787498916200456) (lf 14832853149) (lf 14832853149)) (node (lf 3309867) (lf 127558248497246) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7158066364012550996100) (lf 3424615) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 123708011454621) (lf 1117015862219309152) (lf 123708011454621) (lf 123708011454621)) (node (lf 117111747322053) (lf 9150503894947532996662) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407143526599) (lf 1044919785877618708) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112711552835717) (lf 1035913683047514123) (lf 112711552835717) (lf 112711552835717)) (node (lf 129204227498147) (lf 9150503880653881835548) (lf 129204227498147) (lf 129204227498147)) (node (lf 42336231399437) (lf 7822338331533634011208) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859795) (lf 1044928582373425178) (lf 1859795) (lf 1859795))) (node (node (lf 14161207443) (lf 116557292929076) (lf 14161207443) (lf 14161207443)) (node (lf 97318457409680) (lf 1117012562409111592) (lf 97318457409680) (lf 97318457409680)) (node (lf 12544308434414017740820) (lf 7305541231908302716936) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3211535) (lf 7453367402570055188518) (lf 3211535) (lf 3211535))) (node (node (lf 8043618171440365453450) (lf 981890280943468608) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581243) (lf 900822184887795764) (lf 1581243) (lf 1581243)) (node (lf 123710025195727) (lf 828743704692031500) (lf 123710025195727) (lf 123710025195727)) (lf 3424567))) (node (node (node (lf 11074117765) (lf 3359091) (lf 11074117765) (lf 11074117765)) (node (lf 15235080355) (lf 1035913683047612444) (lf 15235080355) (lf 15235080355)) (node (lf 13490512067) (lf 7822284280641524072506) (lf 13490512067) (lf 13490512067)) (node (lf 1630363545429098538) (lf 909828289731313684) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 385055) (lf 112159514787880) (lf 385055) (lf 385055)) (node (lf 1351106279510458380) (lf 954857684640038952) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1695823) (lf 8634085142770878251080) (lf 1695823) (lf 1695823)) (node (lf 17181909224) (lf 7453232291282698944544) (lf 17181909224) (lf 17181909224))) (node (node (lf 14295408773) (lf 864791188308672523) (lf 14295408773) (lf 14295408773)) (node (lf 837769598262853778) (lf 8043600165833586163756) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14094483606) (lf 7453205256490795139080) (lf 14094483606) (lf 14094483606)) (node (lf 3162395) (lf 909820589123387434) (lf 3162395) (lf 3162395))) (node (node (lf 86322065875085) (lf 954873077803057163) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953559225) (lf 1008916274136809524) (lf 12953559225) (lf 12953559225)) (node (lf 1585320401457315872) (lf 7305604284502109274124) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3178821))) (node (node (node (lf 9740061023700435124228) (lf 3441021) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 56628540153895) (lf 1035913683047710748) (lf 56628540153895) (lf 56628540153895)) (node (lf 5973286921) (lf 9150539925943575281722) (lf 5973286921) (lf 5973286921)) (node (lf 15906726093) (lf 7453277321781414592534) (lf 15906726093) (lf 15906726093))) (node (node (lf 1695903) (lf 837764092583575563) (lf 1695903) (lf 1695903)) (node (lf 8707709974640019669132) (lf 981884780365135912) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5302231113) (lf 8265123246295321624660) (lf 5302231113) (lf 5302231113)) (node (lf 17181819102) (lf 1044926384021225508) (lf 17181819102) (lf 17181819102))) (node (node (lf 10805764245) (lf 1008906381418037302) (lf 10805764245) (lf 10805764245)) (node (lf 12282388647) (lf 8265042159511796252716) (lf 12282388647) (lf 12282388647)) (node (lf 122610379350219) (lf 765686709349597192) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195173) (lf 1044946176036126768) (lf 3195173) (lf 3195173))) (node (node (lf 2214846487) (lf 1008918476045942860) (lf 2214846487) (lf 2214846487)) (node (lf 9445602263833815416992) (lf 1117012562409111604) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1925347) (lf 6494001588452941152268) (lf 1925347) (lf 1925347)) (lf 3211601))))) (node (node (node (node (node (lf 90117) (lf 3391829) (lf 90117) (lf 90117)) (node (lf 10805829787) (lf 1117004867103031372) (lf 10805829787) (lf 10805829787)) (node (lf 5033746499) (lf 1117021358502264884) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 1044928581433901068) (lf 15504007331) (lf 15504007331))) (node (node (lf 13490004101) (lf 9060024331) (lf 13490004101) (lf 13490004101)) (node (lf 88859811120685952352403462) (lf 7527091322972686172188) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127556839325892) (lf 9150593969139103825978) (lf 127556839325892) (lf 127556839325892)) (node (lf 1957999) (lf 891795195497594902) (lf 1957999) (lf 1957999))) (node (node (lf 2214731789) (lf 900814492802809900) (lf 2214731789) (lf 2214731789)) (node (lf 7449485359) (lf 954865381221548072) (lf 7449485359) (lf 7449485359)) (node (lf 6510190665) (lf 9150593983432754987092) (lf 6510190665) (lf 6510190665)) (node (lf 17249018049) (lf 7453277329477995986980) (lf 17249018049) (lf 17249018049))) (node (node (lf 12416376969) (lf 1053942377691824182) (lf 12416376969) (lf 12416376969)) (node (lf 12953526455) (lf 8265060173910305767468) (lf 12953526455) (lf 12953526455)) (node (lf 122610245066907) (lf 1044931879700398088) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227943) (lf 107764488273988) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335429) (lf 3211615) (lf 1335429) (lf 1335429)) (node (lf 87046201075363972919820304) (lf 1053962168901124186) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 46734412128261) (lf 7527172402059630149686) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892455) (lf 828744804740546580) (lf 1892455) (lf 1892455))) (node (node (lf 80999653353768227677749252) (lf 864776899690758172) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 32438613270563) (lf 8265006121918684200988) (lf 32438613270563) (lf 32438613270563)) (node (lf 129206509461699) (lf 8486457142587358347328) (lf 129206509461699) (lf 129206509461699)) (node (lf 974965) (lf 738675007189975066) (lf 974965) (lf 974965))) (node (node (lf 1204243) (lf 100064618266676) (lf 1204243) (lf 1204243)) (node (lf 35737416622121) (lf 954875276826345512) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295916691) (lf 909817292534661156) (lf 14295916691) (lf 14295916691)) (node (lf 3227913) (lf 7305703377987562766374) (lf 3227913) (lf 3227913))) (node (node (lf 85232590957989897477251082) (lf 1035930175722176523) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 102816351084699) (lf 837769590141796404) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832803997) (lf 8781559980984648679432) (lf 14832803997) (lf 14832803997)) (node (lf 3506477) (lf 1044946177512521798) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4630585349) (lf 3441003) (lf 4630585349) (lf 4630585349)) (node (lf 8265006124671624773776) (lf 1117021358502264843) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14295867589) (lf 9150539923744552026166) (lf 14295867589) (lf 14295867589)) (node (lf 1071984270166999206) (lf 7305631310497920057364) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 7527046286980976582794) (lf 1116978478555529244) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8633859947400709554314) (lf 8265123215508996046876) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 112713566560397) (lf 9150503904843137646664) (lf 112713566560397) (lf 112713566560397)) (node (lf 958549) (lf 999900282681540634) (lf 958549) (lf 958549))) (node (node (lf 29139004465171) (lf 119856096297012) (lf 29139004465171) (lf 29139004465171)) (node (lf 3691421747) (lf 819749693805723692) (lf 3691421747) (lf 3691421747)) (node (lf 120960574963908) (lf 6493920521460625080328) (lf 120960574963908) (lf 120960574963908)) (node (lf 3178773) (lf 1044946175365038118) (lf 3178773) (lf 3178773))) (node (node (lf 15944730714125) (lf 1035933474257109003) (lf 15944730714125) (lf 15944730714125)) (node (lf 1532087) (lf 900825483422728244) (lf 1532087) (lf 1532087)) (node (lf 15101321375) (lf 8191020978444014092300) (lf 15101321375) (lf 15101321375)) (lf 3473723))) (node (node (node (lf 7231862348606289805445) (lf 3408249) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 29140078338083) (lf 8043555121041219354652) (lf 29140078338083) (lf 29140078338083)) (node (lf 8486430125394151096454) (lf 7527172404258653405242) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407546245291) (lf 8781559987581718446100) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1187975) (lf 123154362794024) (lf 1187975) (lf 1187975)) (node (lf 95119232770189) (lf 102258474123304) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302214727) (lf 8486457149184428113996) (lf 5302214727) (lf 5302214727)) (node (lf 2105581) (lf 127555698163744) (lf 2105581) (lf 2105581))) (node (node (lf 1252017190627065862) (lf 918834388602028086) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1499191) (lf 8486340038001930223660) (lf 1499191) (lf 1499191)) (node (lf 66526426865737) (lf 1044925282630533128) (lf 66526426865737) (lf 66526426865737)) (node (lf 3375389) (lf 882806693846089776) (lf 3375389) (lf 3375389))) (node (node (lf 121506840682637) (lf 1008916276754251848) (lf 121506840682637) (lf 121506840682637)) (node (lf 17248559289) (lf 981896874993221684) (lf 17248559289) (lf 17248559289)) (node (lf 1153045214564941984) (lf 6051252709085342334988) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3211591)))) (node (node (node (node (lf 155655) (lf 3178841) (lf 155655) (lf 155655)) (node (lf 10671579287) (lf 1008922873824018516) (lf 10671579287) (lf 10671579287)) (node (lf 14161584323) (lf 7822257256844736544822) (lf 14161584323) (lf 14161584323)) (node (lf 15638225061) (lf 909828289194442764) (lf 15638225061) (lf 15638225061))) (node (node (lf 106507) (lf 774704900767711243) (lf 106507) (lf 106507)) (node (lf 819750800901554310) (lf 8486322014807327686684) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 127556839309448) (lf 7822320312737077985344) (lf 127556839309448) (lf 127556839309448)) (node (lf 7449927727) (lf 6051252716781923729434) (lf 7449927727) (lf 7449927727))) (node (node (lf 3288473609) (lf 954857688062918700) (lf 3288473609) (lf 3288473609)) (node (lf 11879702699) (lf 1116994970222805032) (lf 11879702699) (lf 11879702699)) (node (lf 794697) (lf 8634085152666482901082) (lf 794697) (lf 794697)) (node (lf 3195139) (lf 127555698196516) (lf 3195139) (lf 3195139))) (node (node (lf 12416458889) (lf 1116992772475125814) (lf 12416458889) (lf 12416458889)) (node (lf 136352328261814) (lf 8486457131592242069548) (lf 136352328261814) (lf 136352328261814)) (node (lf 999920078253867162) (lf 101164197281800) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3408169) (lf 108863999901766) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1597575) (lf 3342687) (lf 1597575) (lf 1597575)) (node (lf 123705863954589) (lf 1035951066443415563) (lf 123705863954589) (lf 123705863954589)) (node (lf 11953868503918762827780) (lf 8486403093894271664182) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 13208400242012121219110) (lf 6125012668180596998164) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 81000834017453136196747268) (lf 954848888546885643) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 90068884478223274941366282) (lf 7822320292945868685340) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634004080183119200394) (lf 8486484164185122619456) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 974947) (lf 6494019610548032061466) (lf 974947) (lf 974947))) (node (node (lf 5570256915) (lf 102263909990452) (lf 5570256915) (lf 5570256915)) (node (lf 4362477613) (lf 981901273039798312) (lf 4362477613) (lf 4362477613)) (node (lf 14698569923) (lf 909820591069544490) (lf 14698569923) (lf 14698569923)) (node (lf 3178765) (lf 882806693175001126) (lf 3178765) (lf 3178765))) (node (node (lf 102814874558611) (lf 1116994970222805003) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685107357) (lf 954863182198259764) (lf 12685107357) (lf 12685107357)) (node (lf 53332690034767) (lf 5534689831825006821388) (lf 53332690034767) (lf 53332690034767)) (node (lf 3391797) (lf 999910174259609674) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 2483200005) (lf 2483200005)) (node (lf 2886000675) (lf 819740897712603164) (lf 2886000675) (lf 2886000675)) (node (lf 7822338331541218279556) (lf 8486511180285328752694) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257865) (lf 7453223277486374420500) (lf 15638257865) (lf 15638257865))) (node (node (lf 253969) (lf 94567328481320) (lf 253969) (lf 253969)) (node (lf 1417261) (lf 8634085118581622439964) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 8634031099575349706824) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986798647) (lf 909811793030365210) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182836931262867980292) (lf 126453166161972) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3959840803) (lf 981879282806980652) (lf 3959840803) (lf 3959840803)) (node (lf 120960574849172) (lf 675614716802023432) (lf 120960574849172) (lf 120960574849172)) (node (lf 3326229) (lf 828759099868315690) (lf 3326229) (lf 3326229))) (node (node (lf 1279039888305635340) (lf 1116998269764829248) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1499295) (lf 1008911876090232884) (lf 1499295) (lf 1499295)) (node (lf 1827023) (lf 7453160222693544607756) (lf 1827023) (lf 1827023)) (lf 3375425))) (node (node (node (lf 319495) (lf 3506553) (lf 319495) (lf 319495)) (node (lf 10773096719422698307588) (lf 819740897712701468) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 40136939708425) (lf 9150485882748046737466) (lf 40136939708425) (lf 40136939708425)) (node (lf 129207851638955) (lf 1044919786011836438) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1302667) (lf 136348502523944) (lf 1302667) (lf 1302667)) (node (lf 103915728511117) (lf 123151745187880) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449731143) (lf 8486484170782192386124) (lf 7449731143) (lf 7449731143)) (node (lf 1941693) (lf 8191264183819008819232) (lf 1941693) (lf 1941693))) (node (node (lf 12282159251) (lf 954863185621057590) (lf 12282159251) (lf 12282159251)) (node (lf 1396180759362289686) (lf 7822284272944942678060) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1794139) (lf 7453232278088559411208) (lf 1794139) (lf 1794139)) (node (lf 3490077) (lf 127555698294832) (lf 3490077) (lf 3490077))) (node (node (lf 8117288054694580748428) (lf 1053952273296474184) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115557171377) (lf 981901273039798324) (lf 106115557171377) (lf 106115557171377)) (node (lf 1859683) (lf 7305631306099873546252) (lf 1859683) (lf 1859683)) (lf 3342663)))) (node (node (node (node (lf 548875) (lf 3342681) (lf 548875) (lf 548875)) (node (lf 14966579351) (lf 1035944469373550603) (lf 14966579351) (lf 14966579351)) (node (lf 15235342531) (lf 7379562420672666271798) (lf 15235342531) (lf 15235342531)) (node (lf 15906709669) (lf 7453376395475658784780) (lf 15906709669) (lf 15906709669))) (node (node (lf 1155211) (lf 85771235524636) (lf 1155211) (lf 1155211)) (node (lf 8486322024707295297670) (lf 7379535384781250838556) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99739700883462732043010058) (lf 8633977051981774651456) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407411994831) (lf 7305631313796454940698) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 401425) (lf 981879286095626284) (lf 401425) (lf 401425)) (node (lf 11745452199) (lf 981890277923356712) (lf 11745452199) (lf 11745452199)) (node (lf 6107603027) (lf 9150621011627589025888) (lf 6107603027) (lf 6107603027)) (node (lf 3318163) (lf 1044946175230820388) (lf 3318163) (lf 3318163))) (node (node (lf 101165137297544) (lf 918836587625283642) (lf 101165137297544) (lf 101165137297544)) (node (lf 172627285393434) (lf 8486484153190006341676) (lf 172627285393434) (lf 172627285393434)) (node (lf 15101305051) (lf 882780299661443080) (lf 15101305051) (lf 15101305051)) (node (lf 3195179) (lf 127556906319946) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (node (lf 15100813469) (lf 1117015860944044039) (lf 15100813469) (lf 15100813469)) (node (lf 117111747289283) (lf 8043699250522946633782) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407277777095) (lf 7305604288900155785236) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 112711552868493) (lf 1008892084880637959) (lf 112711552868493) (lf 112711552868493)) (node (lf 102816082665643) (lf 8633977032190565351452) (lf 102816082665643) (lf 102816082665643)) (node (lf 1679437) (lf 9150593972437638709312) (lf 1679437) (lf 1679437)) (node (lf 811059) (lf 7453250302382673575962) (lf 811059) (lf 811059))) (node (node (lf 14161191059) (lf 109960223064116) (lf 14161191059) (lf 14161191059)) (node (lf 106114751766673) (lf 1008926169741606952) (lf 106114751766673) (lf 106114751766673)) (node (lf 48933972254741) (lf 5460866824533992112136) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293453) (lf 999900283486847014) (lf 3293453) (lf 3293453))) (node (node (lf 6862900449933387776138) (lf 918839886428602432) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 864795044787617948) (lf 1053942375476805684) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 12913153249393756454942) (lf 6124985642184786214924) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3522869))) (node (node (node (lf 11074084997) (lf 3441009) (lf 11074084997) (lf 11074084997)) (node (lf 15235063971) (lf 954848888546983964) (lf 15235063971) (lf 15235063971)) (node (lf 98531217785703672605851654) (lf 9150620988537844842550) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925227) (lf 7453277320681902964756) (lf 1925227) (lf 1925227))) (node (node (lf 385035) (lf 102263909990440) (lf 385035) (lf 385035)) (node (lf 26941055082509) (lf 819749693805658152) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062970472097464460) (lf 8634058121173113978952) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1693419988264583256) (lf 6272631663363885400096) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 117108525670547) (lf 136348770959412) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282388627) (lf 7084369473998944649260) (lf 12282388627) (lf 12282388627)) (node (lf 14966907031) (lf 7453178234893030866952) (lf 14966907031) (lf 14966907031)) (node (lf 3277079) (lf 127555698245674) (lf 3277079) (lf 3277079))) (node (node (lf 88521223397517) (lf 918844284206678088) (lf 88521223397517) (lf 88521223397517)) (node (lf 21475368992) (lf 918844280247222324) (lf 21475368992) (lf 21475368992)) (node (lf 53332690018337) (lf 6272586616372495335436) (lf 53332690018337) (lf 53332690018337)) (lf 3506497))) (node (node (node (lf 1368199) (lf 3375485) (lf 1368199) (lf 1368199)) (node (lf 1368103) (lf 954848888547082268) (lf 1368103) (lf 1368103)) (node (lf 5973286981) (lf 8043735281518988918842) (lf 5973286981) (lf 5973286981)) (node (lf 1062978719843958954) (lf 7453232285785140805654) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1433735) (lf 94567328546860) (lf 1433735) (lf 1433735)) (node (lf 8707709976289488486564) (lf 864791188308672552) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966972615) (lf 9150593979034708475980) (lf 14966972615) (lf 14966972615)) (node (lf 2105583) (lf 6272640672762163413028) (lf 2105583) (lf 2105583))) (node (node (lf 10671546515) (lf 981884783653765174) (lf 10671546515) (lf 10671546515)) (node (lf 12416639143) (lf 7527172396562072010796) (lf 12416639143) (lf 12416639143)) (node (lf 1558297154224209946) (lf 828755799051681800) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244321) (lf 891809489148756016) (lf 3244321) (lf 3244321))) (node (node (lf 8117414157133615890572) (lf 981896878013235276) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 141300197695665) (lf 1117009263874179124) (lf 141300197695665) (lf 141300197695665)) (node (lf 7181459523) (lf 6272631652368769122316) (lf 7181459523) (lf 7181459523)) (lf 3457357)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473755) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53330676293661) (lf 1117009263874179083) (lf 53330676293661) (lf 53330676293661)) (node (lf 1613893) (lf 8265006136212335362102) (lf 1613893) (lf 1613893)) (node (lf 129757943185572) (lf 8191264172823892541452) (lf 129757943185572) (lf 129757943185572))) (node (node (lf 1155085) (lf 837755301658050588) (lf 1155085) (lf 1155085)) (node (lf 26940786647049) (lf 9150422815860589019164) (lf 26940786647049) (lf 26940786647049)) (node (lf 129206509478091) (lf 8486421113790339317824) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040911023) (lf 6272631660065350516762) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805715081) (lf 1053936877918584843) (lf 10805715081) (lf 10805715081)) (node (lf 16040452263) (lf 918844280247222312) (lf 16040452263) (lf 16040452263)) (node (lf 6107586579) (lf 909804098395127820) (lf 6107586579) (lf 6107586579)) (node (lf 3547567) (lf 828755801064947750) (lf 3547567) (lf 3547567))) (node (node (lf 32437673631771) (lf 954865384912748602) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107355) (lf 8634085127377715462188) (lf 12685107355) (lf 12685107355)) (node (lf 15101305045) (lf 8191246156226359771144) (lf 15101305045) (lf 15101305045)) (node (lf 3375405) (lf 130857454469230) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1089541) (lf 3457383) (lf 1089541) (lf 1089541)) (node (lf 12953329809) (lf 1053968763756265483) (lf 12953329809) (lf 12953329809)) (node (lf 13758963909) (lf 8043735279319965663286) (lf 13758963909) (lf 13758963909)) (node (lf 131407143526567) (lf 6051252713483388846100) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112711552966797) (lf 1035913685531148316) (lf 112711552966797) (lf 112711552966797)) (node (lf 129205167038635) (lf 8265096193911231774748) (lf 129205167038635) (lf 129205167038635)) (node (lf 5167947789) (lf 8043699260418551283784) (lf 5167947789) (lf 5167947789)) (node (lf 1859763) (lf 7453277323980437848090) (lf 1859763) (lf 1859763))) (node (node (lf 12013756563) (lf 116553870114827) (lf 12013756563) (lf 12013756563)) (node (lf 864788446912544912) (lf 1035951066443415592) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12544308436063486509076) (lf 7453115184498247565320) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3244303) (lf 7453376409769309945894) (lf 3244303) (lf 3244303))) (node (node (lf 8043618172539877081226) (lf 981890277923356683) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1581239) (lf 954865381221548084) (lf 1581239) (lf 1581239)) (node (lf 15101321435) (lf 7231790286609372577804) (lf 15101321435) (lf 15101321435)) (lf 3522871))) (node (node (node (lf 13221601413) (lf 3391859) (lf 13221601413) (lf 13221601413)) (node (lf 12013887651) (lf 1053928081825529884) (lf 12013887651) (lf 12013887651)) (node (lf 13893181639) (lf 8043645209526441345082) (lf 13893181639) (lf 13893181639)) (node (lf 1630363545428901930) (lf 127555698065428) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 647199) (lf 116557292929064) (lf 647199) (lf 647199)) (node (lf 1351104630041640972) (lf 981879282806915112) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 647243) (lf 9150593976835685220424) (lf 647243) (lf 647243)) (node (lf 17181909176) (lf 7453250305681208459296) (lf 17181909176) (lf 17181909176))) (node (node (lf 117108525670533) (lf 900819985864507399) (lf 117108525670533) (lf 117108525670533)) (node (lf 1387172460461703204) (lf 8264961094718503436332) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14899789974) (lf 6272631650169745866760) (lf 14899789974) (lf 14899789974)) (node (lf 3195163) (lf 8191264189316566958122) (lf 3195163) (lf 3195163))) (node (node (lf 103914386186381) (lf 981894678989979720) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953559217) (lf 1035937872303685684) (lf 12953559217) (lf 12953559217)) (node (lf 123710025212065) (lf 7453178237092054122508) (lf 123710025212065) (lf 123710025212065)) (lf 3195205))) (node (node (node (lf 9740205138888510980100) (lf 3473789) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 56628540203047) (lf 1116978477548339228) (lf 56628540203047) (lf 56628540203047)) (node (lf 128106595147973) (lf 8265123232001670463546) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726061) (lf 1044931880639922198) (lf 15906726061) (lf 15906726061))) (node (node (lf 1695919) (lf 864785690750451723) (lf 1695919) (lf 1695919)) (node (lf 8707709976289488437388) (lf 1008906378532012072) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510207053) (lf 8486484175180238897236) (lf 6510207053) (lf 6510207053)) (node (lf 2105593) (lf 6494019616045590200356) (lf 2105593) (lf 2105593))) (node (node (lf 10134659209) (lf 1035927978913873974) (lf 10134659209) (lf 10134659209)) (node (lf 12282388631) (lf 8486403088396713525292) (lf 12282388631) (lf 12282388631)) (node (lf 122610379350171) (lf 828759097586614280) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227941) (lf 8781560002974881234992) (lf 3227941) (lf 3227941))) (node (node (lf 6375612447) (lf 1035940071326973963) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 1035951066443415604) (lf 1597507) (lf 1597507)) (node (lf 1859779) (lf 828753600296828940) (lf 1859779) (lf 1859779)) (lf 3244369))))) (node (node (node (node (node (lf 155653) (lf 3424597) (lf 155653) (lf 155653)) (node (lf 10805829783) (lf 981901276059746388) (lf 10805829783) (lf 10805829783)) (node (lf 5570617411) (lf 7084387493895012302902) (lf 5570617411) (lf 5570617411)) (node (lf 15772442819) (lf 7453277316283856453644) (lf 15772442819) (lf 15772442819))) (node (node (lf 13490069641) (lf 100064886702087) (lf 13490069641) (lf 13490069641)) (node (lf 100617059360931) (lf 7822239228152575868956) (lf 100617059360931) (lf 100617059360931)) (node (lf 110514207752328) (lf 9150620990736868098106) (lf 110514207752328) (lf 110514207752328)) (node (lf 7449960551) (lf 1044943975268007958) (lf 7449960551) (lf 7449960551))) (node (node (lf 3288473613) (lf 918828887084204043) (lf 3288473613) (lf 3288473613)) (node (lf 3154468903) (lf 981886979388424232) (lf 3154468903) (lf 3154468903)) (node (lf 630857) (lf 9150621005030519259220) (lf 630857) (lf 630857)) (node (lf 17248821441) (lf 1044931881579446308) (lf 17248821441) (lf 17248821441))) (node (node (lf 10805747849) (lf 1116992771199516679) (lf 10805747849) (lf 10805747849)) (node (lf 136902151184567) (lf 9150503889449974857772) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245001371) (lf 882806691161735176) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260711) (lf 127556503666756) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597573) (lf 3244383) (lf 1597573) (lf 1597573)) (node (lf 10625756967207516225552) (lf 1117012562409111563) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 97926090784102505085681668) (lf 7822320307239519846454) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 65428391780423) (lf 7453160227091591118868) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 81000833945388945089052676) (lf 900805696441352220) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 58826892337187) (lf 8486367050803601473564) (lf 58826892337187) (lf 58826892337187)) (node (lf 129207314800843) (lf 8634031095177303195712) (lf 129207314800843) (lf 129207314800843)) (node (lf 958563) (lf 6272640667264605274138) (lf 958563) (lf 958563))) (node (node (lf 1543675923) (lf 100059182432267) (lf 1543675923) (lf 1543675923)) (node (lf 4362477615) (lf 1008918473160097832) (lf 4362477615) (lf 4362477615)) (node (lf 1794259) (lf 792724801734443046) (lf 1794259) (lf 1794259)) (node (lf 3260681) (lf 7453277330577507614758) (lf 3260681) (lf 3260681))) (node (node (lf 85232590957989897410068490) (lf 1035930178205564986) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 846779546229620890) (lf 864791188308672564) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14832738461) (lf 999873890375893000) (lf 14832738461) (lf 14832738461)) (node (lf 3522861) (lf 999907975236354118) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1409392645) (lf 3457387) (lf 1409392645) (lf 1409392645)) (node (lf 1335331) (lf 1117021359777448042) (lf 1335331) (lf 1335331)) (node (lf 117111747289221) (lf 8265123229802647207990) (lf 117111747289221) (lf 117111747289221)) (node (lf 1044962122311188646) (lf 7453205263087864905748) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 7527046286980775231620) (lf 1116978477548142603) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8633913991695816810634) (lf 8486484144393913319452) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 121509793849485) (lf 8043735289215570313288) (lf 121509793849485) (lf 121509793849485)) (node (lf 958517) (lf 127555698114586) (lf 958517) (lf 958517))) (node (node (lf 46732801122323) (lf 123154631229492) (lf 46732801122323) (lf 46732801122323)) (node (lf 3959857203) (lf 864785690750517292) (lf 3959857203) (lf 3959857203)) (node (lf 120960574963860) (lf 7453151213295266594824) (lf 120960574963860) (lf 120960574963860)) (node (lf 3195157) (lf 8781559997477323096102) (lf 3195157) (lf 3195157))) (node (node (lf 18143888187405) (lf 1035933476740448320) (lf 18143888187405) (lf 18143888187405)) (node (lf 1532079) (lf 918839882200645684) (lf 1532079) (lf 1532079)) (node (lf 1827035) (lf 1044916486805815308) (lf 1827035) (lf 1827035)) (lf 3506491))) (node (node (node (lf 1105927) (lf 3424633) (lf 1105927) (lf 1105927)) (node (lf 29140078370853) (lf 8486276978811053899804) (lf 29140078370853) (lf 29140078370853)) (node (lf 1646665) (lf 7822320309438543102010) (lf 1646665) (lf 1646665)) (node (lf 131407411962059) (lf 6272586621870053474326) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1302673) (lf 123151745089547) (lf 1302673) (lf 1302673)) (node (lf 103915460059277) (lf 109955995041832) (lf 103915460059277) (lf 103915460059277)) (node (lf 6375989323) (lf 8634031101774372962380) (lf 6375989323) (lf 6375989323)) (node (lf 2105565) (lf 7453367399271520305184) (lf 2105565) (lf 2105565))) (node (node (lf 1252030384766599174) (lf 918834384642424843) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 30239992635415) (lf 9150422824656682041388) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769417) (lf 6272640657369000624136) (lf 66526963769417) (lf 66526963769417)) (node (lf 3391773) (lf 909828291610361904) (lf 3391773) (lf 3391773))) (node (node (lf 103914386137229) (lf 1008916274136809483) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953460897) (lf 1008918473160097844) (lf 12953460897) (lf 12953460897)) (node (lf 1153045214564941984) (lf 6125039685380314759180) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3227975)))) (node (node (node (node (lf 286727) (lf 3211609) (lf 286727) (lf 286727)) (node (lf 1302683) (lf 1008922871206674443) (lf 1302683) (lf 1302683)) (node (lf 15235326147) (lf 8043618185729653817398) (lf 15235326147) (lf 15235326147)) (node (lf 15906660549) (lf 101164465717260) (lf 15906660549) (lf 15906660549))) (node (node (lf 221195) (lf 774704907143184412) (lf 221195) (lf 221195)) (node (lf 1035923583015338118) (lf 8633895967397272535068) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663051) (lf 8043681241621995257920) (lf 1663051) (lf 1663051)) (node (lf 61030076833839) (lf 6125039693076896153626) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 139273) (lf 954857684640038923) (lf 139273) (lf 139273)) (node (lf 11879702695) (lf 900825483422728232) (lf 11879702695) (lf 11879702695)) (node (lf 6510157841) (lf 9150593986731289870426) (lf 6510157841) (lf 6510157841)) (node (lf 3227907) (lf 891802892078989348) (lf 3227907) (lf 3227907))) (node (node (lf 828750302433935496) (lf 864793387331960843) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1531963) (lf 8634031084182186917932) (lf 1531963) (lf 1531963)) (node (lf 999920078253801626) (lf 127555697967112) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3424553) (lf 127556637884486) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1204363) (lf 3408225) (lf 1204363) (lf 1204363)) (node (lf 12953329823) (lf 1035951068926492768) (lf 12953329823) (lf 12953329823)) (node (lf 112713432342723) (lf 8633977046484216512566) (lf 112713432342723) (lf 112713432342723)) (node (lf 13208400242012120989734) (lf 6272586620770541846548) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 95117487743109) (lf 954848892238331932) (lf 95117487743109) (lf 95117487743109)) (node (lf 90068884532267570048622602) (lf 8043681221830785957916) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8634058124478226456714) (lf 9150566950839874437184) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 974931) (lf 828755800259641370) (lf 974931) (lf 974931))) (node (node (lf 10134659219) (lf 105562176487476) (lf 10134659219) (lf 10134659219)) (node (lf 4362477609) (lf 1008922871206674472) (lf 4362477609) (lf 4362477609)) (node (lf 14698569875) (lf 909823889604427824) (lf 14698569875) (lf 14698569875)) (node (lf 3195149) (lf 891813892429758502) (lf 3195149) (lf 3195149))) (node (node (lf 120407060603027) (lf 1116994971498381370) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953559213) (lf 981884780365135924) (lf 12953559213) (lf 12953559213)) (node (lf 53332690034719) (lf 5682263784414951669772) (lf 53332690034719) (lf 53332690034719)) (node (lf 3424565) (lf 127556905533514) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630683653) (lf 3309935) (lf 4630683653) (lf 4630683653)) (node (lf 11208532131) (lf 837755296490520604) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 8634085132875273601078) (lf 1630279) (lf 1630279)) (node (lf 136904835915977) (lf 828753600833699860) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 385041) (lf 3489988619) (lf 385041) (lf 385041)) (node (lf 26941055131685) (lf 9150593952646429409308) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062970472097464516) (lf 9150539933640156676168) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2039929) (lf 8191264180520473935898) (lf 2039929) (lf 2039929))) (node (node (lf 10182981046450943836164) (lf 128649974415371) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3959840787) (lf 1008900880973856812) (lf 3959840787) (lf 3959840787)) (node (lf 14967005383) (lf 5903651732698609958920) (lf 14967005383) (lf 14967005383)) (node (lf 3162391) (lf 7453277332776530870314) (lf 3162391) (lf 3162391))) (node (node (lf 1279038238836817932) (lf 1116998268757737483) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 864793395251757214) (lf 1035933474257109044) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 1826975) (lf 1044917586317459468) (lf 1826975) (lf 1826975)) (lf 3408193))) (node (node (node (lf 581639) (lf 3539321) (lf 581639) (lf 581639)) (node (lf 11611185315) (lf 837755296490618908) (lf 11611185315) (lf 11611185315)) (node (lf 5973286983) (lf 8043699252721969889338) (lf 5973286983) (lf 5973286983)) (node (lf 1071986469458690250) (lf 7453205264187376533526) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1433739) (lf 136347495235595) (lf 1433739) (lf 1433739)) (node (lf 103915460010125) (lf 126450682724392) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893198023) (lf 9150566957436944203852) (lf 13893198023) (lf 13893198023)) (node (lf 1810621) (lf 1044946174962384928) (lf 1810621) (lf 1810621))) (node (node (lf 1237139) (lf 954863182198259723) (lf 1237139) (lf 1237139)) (node (lf 11437512780695877238806) (lf 8043645201829859950636) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909840411) (lf 747672310840082440) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522845) (lf 1071957878195994672) (lf 3522845) (lf 3522845))) (node (node (lf 8117414157133615939732) (lf 1117002666804314119) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115557171361) (lf 1008922871206674484) (lf 106115557171361) (lf 106115557171361)) (node (lf 7181492323) (lf 7453205258689818394636) (lf 7181492323) (lf 7181492323)) (lf 3162443)))) (node (node (node (node (lf 286739) (lf 3359067) (lf 286739) (lf 286739)) (node (lf 1826975) (lf 1053958868151468043) (lf 1826975) (lf 1826975)) (node (lf 14161633475) (lf 7527136373262611120182) (lf 14161633475) (lf 14161633475)) (node (lf 15637979301) (lf 891789697939456012) (lf 15637979301) (lf 15637979301))) (node (node (lf 1269899) (lf 819740903148535836) (lf 1269899) (lf 1269899)) (node (lf 26940786663461) (lf 7822257242551085383708) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291179273090748661770) (lf 9150485886046581620800) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943823) (lf 7453205266386399789082) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731940489) (lf 1008900880973791243) (lf 9731940489) (lf 9731940489)) (node (lf 1433771) (lf 1008911876090232872) (lf 1433771) (lf 1433771)) (node (lf 5704933443) (lf 9150639026026098540640) (lf 5704933443) (lf 5704933443)) (node (lf 3416479) (lf 8781559996377811468324) (lf 3416479) (lf 3416479))) (node (node (lf 101165808402568) (lf 918836583665713163) (lf 101165808402568) (lf 101165808402568)) (node (lf 172627285327898) (lf 8634058105779951190060) (lf 172627285327898) (lf 172627285327898)) (node (lf 14832853205) (lf 1044942874816839688) (lf 14832853205) (lf 14832853205)) (node (lf 3244331) (lf 1071967774337515594) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597587) (lf 3359079) (lf 1597587) (lf 1597587)) (node (lf 106113677893777) (lf 1117015861950873696) (lf 106113677893777) (lf 106113677893777)) (node (lf 13758931139) (lf 8265060179407863906358) (lf 13758931139) (lf 13758931139)) (node (lf 131407277777063) (lf 7453178241490100633620) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 95118293049477) (lf 1008892084880637963) (lf 95118293049477) (lf 95118293049477)) (node (lf 129204361732267) (lf 9150485866255372320796) (lf 129204361732267) (lf 129204361732267)) (node (lf 5167996997) (lf 9150620994035402981440) (lf 5167996997) (lf 5167996997)) (node (lf 679987) (lf 765696604954247194) (lf 679987) (lf 679987))) (node (node (lf 10403111059) (lf 109955995041803) (lf 10403111059) (lf 10403111059)) (node (lf 864788446912544912) (lf 1035947767908483112) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12544308436063486623812) (lf 5682227753418909384712) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3326221) (lf 127555698212902) (lf 3326221) (lf 3326221))) (node (node (lf 8043492070650799079562) (lf 954868683179196480) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953542839) (lf 1116992771199516724) (lf 12953542839) (lf 12953542839)) (node (lf 1576312652513787934) (lf 6272559594774731063308) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3359031))) (node (node (node (lf 13221568645) (lf 3457393) (lf 13221568645) (lf 13221568645)) (node (lf 11476983971) (lf 981870486713860124) (lf 11476983971) (lf 11476983971)) (node (lf 12027736546106405347334) (lf 9150639002936354357302) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 61030076604459) (lf 882806691967041556) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 647179) (lf 105557411561483) (lf 647179) (lf 647179)) (node (lf 11068262641749675245580) (lf 900814488306286632) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8707854107422429315212) (lf 9150566955237920948296) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 206716307144792) (lf 7453223284083444187168) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 10537312389) (lf 837769590141796363) (lf 10537312389) (lf 10537312389)) (node (lf 12550824099) (lf 7379517379178834346028) (lf 12550824099) (lf 12550824099)) (node (lf 14899888326) (lf 693629115311538184) (lf 14899888326) (lf 14899888326)) (node (lf 3293463) (lf 7453367404769078444074) (lf 3293463) (lf 3293463))) (node (node (lf 103914654638235) (lf 918844284475113544) (lf 103914654638235) (lf 103914654638235)) (node (lf 175926222913568) (lf 954873077803057204) (lf 175926222913568) (lf 175926222913568)) (node (lf 6510338081) (lf 6493947545257412608012) (lf 6510338081) (lf 6510338081)) (lf 3522881))) (node (node (node (lf 1630343) (lf 3391869) (lf 1630343) (lf 1630343)) (node (lf 30239724216359) (lf 981870486713958428) (lf 30239724216359) (lf 30239724216359)) (node (lf 4899512329) (lf 8265096210403906191418) (lf 4899512329) (lf 4899512329)) (node (lf 1071985919098699946) (lf 7453250300183650320406) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1695879) (lf 819749693805658123) (lf 1695879) (lf 1695879)) (node (lf 8707655931444491223180) (lf 918834384642424872) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040714439) (lf 9150621000632472748108) (lf 16040714439) (lf 16040714439)) (node (lf 2105567) (lf 828753601907441700) (lf 2105567) (lf 2105567))) (node (node (lf 12282159251) (lf 1008906381149601846) (lf 12282159251) (lf 12282159251)) (node (lf 12416639127) (lf 7822320301741961707564) (lf 12416639127) (lf 12416639127)) (node (lf 1558295504352788506) (lf 7305676339897124077576) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277089) (lf 909823887658270768) (lf 3277089) (lf 3277089))) (node (node (lf 1302559) (lf 981896874993221643) (lf 1302559) (lf 1302559)) (node (lf 141300197695649) (lf 1008926169741606964) (lf 141300197695649) (lf 141300197695649)) (node (lf 7181459491) (lf 7453223273088327909388) (lf 7181459491) (lf 7181459491)) (lf 3490125)))) (node (node (node (node (lf 1106053) (lf 3490139) (lf 1106053) (lf 1106053)) (node (lf 10625612834976808796176) (lf 1117009265149542484) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 46734143692867) (lf 8486367065097252634678) (lf 46734143692867) (lf 46734143692867)) (node (lf 127558517031076) (lf 1044946173620207628) (lf 127558517031076) (lf 127558517031076))) (node (node (lf 24740957921293) (lf 837755296490422283) (lf 24740957921293) (lf 24740957921293)) (node (lf 1333091880732508196) (lf 7379562406379015110684) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 120410282221763) (lf 9150503900445091135552) (lf 120410282221763) (lf 120410282221763)) (node (lf 1076488969238724782) (lf 6493992588950267789338) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 11879456905) (lf 1053936880133685292) (lf 11879456905) (lf 11879456905)) (node (lf 1958063) (lf 954873077803057192) (lf 1958063) (lf 1958063)) (node (lf 1745107) (lf 765696606900404250) (lf 1745107) (lf 1745107)) (node (lf 3383707) (lf 7453250308979743342630) (lf 3383707) (lf 3383707))) (node (node (lf 50031738724379) (lf 981886979388424203) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550824107) (lf 9150593961442522431532) (lf 12550824107) (lf 12550824107)) (node (lf 15101305037) (lf 1044943974328483848) (lf 15101305037) (lf 15101305037)) (node (lf 3391789) (lf 891820484265033796) (lf 3391789) (lf 3391789)))) (node (node (node (lf 872488965) (lf 3539303) (lf 872488965) (lf 872488965)) (node (lf 15100813457) (lf 1117019159478976519) (lf 15100813457) (lf 15100813457)) (node (lf 14295834821) (lf 8265096208204882935862) (lf 14295834821) (lf 14295834821)) (node (lf 127008828350631) (lf 6125039689778361270292) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 6346382602072256233604) (lf 1053928081825431563) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 129205167055019) (lf 8486457122796149047324) (lf 129205167055019) (lf 129205167055019)) (node (lf 1495237412451287052) (lf 8265060189303468556360) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1728691) (lf 792718202718519322) (lf 1728691) (lf 1728691))) (node (node (lf 14161240211) (lf 116557561364532) (lf 14161240211) (lf 14161240211)) (node (lf 105564995960976) (lf 1117015860944044072) (lf 105564995960976) (lf 105564995960976)) (node (lf 121510330785989) (lf 630578720528236552) (lf 121510330785989) (lf 121510330785989)) (node (lf 3260687) (lf 891803991590617126) (lf 3260687) (lf 3260687))) (node (node (lf 1286173) (lf 981890281211904064) (lf 1286173) (lf 1286173)) (node (lf 1581231) (lf 981886979388424244) (lf 1581231) (lf 1581231)) (node (lf 1843423) (lf 7305577262904345001996) (lf 1843423) (lf 1843423)) (lf 3359035))) (node (node (node (lf 11074183301) (lf 3424627) (lf 11074183301) (lf 11074183301)) (node (lf 15235113123) (lf 1116978477548240924) (lf 15235113123) (lf 15235113123)) (node (lf 15503794375) (lf 8265006138411358617658) (lf 15503794375) (lf 15503794375)) (node (lf 1630361895557480490) (lf 1044943975133790228) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 647215) (lf 116553870016523) (lf 647215) (lf 647215)) (node (lf 1351106279510409228) (lf 1008900880973791272) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 647239) (lf 9150639012831959007304) (lf 647239) (lf 647239)) (node (lf 16712007864) (lf 828759099197227040) (lf 16712007864) (lf 16712007864))) (node (node (lf 954848892909928580) (lf 900819990092513334) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1387172460461703188) (lf 8633895976193365557292) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122059885166742) (lf 828752500516749320) (lf 122059885166742) (lf 122059885166742)) (node (lf 3244315) (lf 1044946175633473578) (lf 3244315) (lf 3244315))) (node (node (lf 121506572230797) (lf 981894675969933323) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953559201) (lf 1053952271081603124) (lf 12953559201) (lf 12953559201)) (node (lf 141302345490593) (lf 693631314334793740) (lf 141302345490593) (lf 141302345490593)) (lf 3227973))) (node (node (node (lf 79791760605864921497911300) (lf 3506557) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88858040197222780681601030) (lf 6863008536317934354460) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 110514274869385) (lf 9150566947541339553850) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941709) (lf 909828289865531414) (lf 1941709) (lf 1941709))) (node (node (lf 7600842271574581133446) (lf 864785695783780396) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1433647) (lf 1035927976698888232) (lf 1433647) (lf 1433647)) (node (lf 6510207049) (lf 9150566961834990714964) (lf 6510207049) (lf 6510207049)) (node (lf 2105569) (lf 7453250307880231714852) (lf 2105569) (lf 2105569))) (node (node (lf 12416376981) (lf 1035927976698888203) (lf 12416376981) (lf 12416376981)) (node (lf 100617327796375) (lf 9150485875051465343020) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439131) (lf 7305703361494888349704) (lf 121510733439131) (lf 121510733439131)) (node (lf 3309861) (lf 127555160703024) (lf 3309861) (lf 3309861))) (node (node (lf 2080595991) (lf 1053954470104891403) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 1053965465221333044) (lf 4765294659) (lf 4765294659)) (node (lf 1859747) (lf 7453232280287582666764) (lf 1859747) (lf 1859747)) (lf 3260753))))) (node (node (node (node (node (lf 286725) (lf 3490133) (lf 286725) (lf 286725)) (node (lf 1319071) (lf 981901273039798283) (lf 1319071) (lf 1319071)) (node (lf 13356277955) (lf 7379535399074901999670) (lf 13356277955) (lf 13356277955)) (node (lf 15772442787) (lf 1044931879968833548) (lf 15772442787) (lf 15772442787))) (node (node (lf 900799099506311300) (lf 85764591550475) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 127005875298467) (lf 8043600157037493141532) (lf 127005875298467) (lf 127005875298467)) (node (lf 1044945627757707400) (lf 9150639005135377612858) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449960495) (lf 1044946174291296278) (lf 7449960495) (lf 7449960495))) (node (node (lf 139277) (lf 918828891312324652) (lf 139277) (lf 139277)) (node (lf 7449468971) (lf 1008908577555300392) (lf 7449468971) (lf 7449468971)) (node (lf 5167980561) (lf 9150639019429028773972) (lf 5167980561) (lf 5167980561)) (node (lf 3162371) (lf 909828290805055524) (lf 3162371) (lf 3162371))) (node (node (lf 12416458901) (lf 1116992772206690358) (lf 12416458901) (lf 12416458901)) (node (lf 16711622839) (lf 8043735273822407524396) (lf 16711622839) (lf 16711622839)) (node (lf 120410684874907) (lf 891813890416492552) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309863) (lf 1071964475802632260) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1204359) (lf 3277151) (lf 1204359) (lf 1204359)) (node (lf 10625756967207516209168) (lf 1117012563684425818) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 11953832472922519257092) (lf 8043681236124437119030) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 61029808136231) (lf 1044917586854330388) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81000834017446539126980612) (lf 900805696709787676) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 58827831877675) (lf 8633941003393546321948) (lf 58827831877675) (lf 58827831877675)) (node (lf 129207314768067) (lf 9150539929242110165056) (lf 129207314768067) (lf 129207314768067)) (node (lf 958547) (lf 828753601236353050) (lf 958547) (lf 958547))) (node (node (lf 1812111379) (lf 100064886702132) (lf 1812111379) (lf 1812111379)) (node (lf 35737416605737) (lf 1035940071326973992) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728707) (lf 101166210785318) (lf 1728707) (lf 1728707)) (node (lf 3293449) (lf 792724799788285990) (lf 3293449) (lf 3293449))) (node (node (lf 87421711769747) (lf 1053944576715079738) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953559227) (lf 900819985864507444) (lf 12953559227) (lf 12953559227)) (node (lf 8265136760400524181660) (lf 127552476348424) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3178801) (lf 127556637098054) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483134469) (lf 3506539) (lf 2483134469) (lf 2483134469)) (node (lf 2617548835) (lf 774704900767809564) (lf 2617548835) (lf 2617548835)) (node (lf 13758931077) (lf 8486484158687564480566) (lf 13758931077) (lf 13758931077)) (node (lf 1071983720075411622) (lf 720657310145576980) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 139275) (lf 1116978478823964700) (lf 139275) (lf 139275)) (node (lf 8633913990596238000266) (lf 9150566931048665137180) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130305886871693) (lf 8265096218100487585864) (lf 130305886871693) (lf 130305886871693)) (node (lf 8121147495) (lf 7453376403172240179226) (lf 8121147495) (lf 8121147495))) (node (node (lf 46732801187861) (lf 126452897726516) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187603) (lf 900814488306352172) (lf 3557187603) (lf 3557187603)) (node (lf 117112082825364) (lf 7305586267904576503816) (lf 117112082825364) (lf 117112082825364)) (node (lf 3227925) (lf 127554489614374) (lf 3227925) (lf 3227925))) (node (node (lf 10477894764999764770828) (lf 1053947873035026443) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1532063) (lf 954868679756480564) (lf 1532063) (lf 1532063)) (node (lf 14967070879) (lf 8781316788803793485836) (lf 14967070879) (lf 14967070879)) (lf 3522875))) (node (node (node (lf 73735) (lf 3449251) (lf 73735) (lf 73735)) (node (lf 29140078338053) (lf 8633850931400998748188) (lf 29140078338053) (lf 29140078338053)) (node (lf 4899528773) (lf 8043681238323460374586) (lf 4899528773) (lf 4899528773)) (node (lf 131407411962027) (lf 828747003898052630) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1433745) (lf 126452897726504) (lf 1433745) (lf 1433745)) (node (lf 97318390243469) (lf 116553870114856) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 9150539935839179931724) (lf 7449731147) (lf 7449731147)) (node (lf 2105533) (lf 7453376406470775062560) (lf 2105533) (lf 2105533))) (node (node (lf 1252030385236402182) (lf 918834388870463542) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 65424633159703) (lf 7379562415175108132908) (lf 65424633159703) (lf 65424633159703)) (node (lf 1549291054346960968) (lf 828753600028393480) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3440925) (lf 101166881636400) (lf 3440925) (lf 3440925))) (node (node (lf 121506572181645) (lf 1035937874518523976) (lf 121506572181645) (lf 121506572181645)) (node (lf 17248559281) (lf 1053954470104891444) (lf 17248559281) (lf 17248559281)) (node (lf 140752589668512) (lf 6272613637970259607564) (lf 140752589668512) (lf 140752589668512)) (lf 3260743)))) (node (node (node (node (lf 155659) (lf 3227993) (lf 155659) (lf 155659)) (node (lf 14966579355) (lf 1008922874092453972) (lf 14966579355) (lf 14966579355)) (node (lf 13624729795) (lf 8264979114614571089974) (lf 13624729795) (lf 13624729795)) (node (lf 15235326117) (lf 127555697999884) (lf 15235326117) (lf 15235326117))) (node (node (lf 352267) (lf 85770967089180) (lf 352267) (lf 352267)) (node (lf 1035927981061849222) (lf 9150404801462079504412) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 58829979623499) (lf 8265042170506912530496) (lf 58829979623499) (lf 58829979623499)) (node (lf 13503516619794991923246) (lf 6272613645666841002010) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3288604689) (lf 954857688331354156) (lf 3288604689) (lf 3288604689)) (node (lf 1450159) (lf 918839882200645672) (lf 1450159) (lf 1450159)) (node (lf 12396644405983100600336) (lf 9150639022727563657306) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 3252619) (lf 909817290588504100) (lf 3252619) (lf 3252619))) (node (node (lf 87970997764232) (lf 864793392365174842) (lf 87970997764232) (lf 87970997764232)) (node (lf 32439015923739) (lf 9150539918246993887276) (lf 32439015923739) (lf 32439015923739)) (node (lf 990912328639266970) (lf 1071957875511640072) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3457321) (lf 111063023157322) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1335435) (lf 3440993) (lf 1335435) (lf 1335435)) (node (lf 10805813393) (lf 1053965465221333003) (lf 10805813393) (lf 10805813393)) (node (lf 117111478853827) (lf 9150485880549023481910) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407277777123) (lf 6493947549655459119124) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 95118293082253) (lf 981870489734168604) (lf 95118293082253) (lf 95118293082253)) (node (lf 90068884532267569981440010) (lf 8265042150715703230492) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634058123378647646346) (lf 8486511185782886891584) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 974899) (lf 7231889373497756303386) (lf 974899) (lf 974899))) (node (node (lf 10403094675) (lf 105557411659787) (lf 10403094675) (lf 10403094675)) (node (lf 91880723694654925561987088) (lf 1053958868151468072) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1744981) (lf 127555160940592) (lf 1744981) (lf 1744981)) (node (lf 3244301) (lf 909828290939273254) (lf 3244301) (lf 3244301))) (node (node (lf 120409073885339) (lf 900825487650652224) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953559197) (lf 1008906378532012084) (lf 12953559197) (lf 12953559197)) (node (lf 1576312652513886286) (lf 5903624713299868942348) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3473717) (lf 1071967769371279434) (lf 3473717) (lf 3473717)))) (node (node (node (lf 9463472261) (lf 3375473) (lf 9463472261) (lf 9463472261)) (node (lf 11476967587) (lf 864776894657396764) (lf 11476967587) (lf 11476967587)) (node (lf 56630151028807) (lf 9150593966940080570422) (lf 56630151028807) (lf 56630151028807)) (node (lf 16712016073) (lf 7453232284685629177876) (lf 16712016073) (lf 16712016073))) (node (node (lf 647185) (lf 9328558120) (lf 647185) (lf 647185)) (node (lf 26941055131661) (lf 9150620974244193681436) (lf 26941055131661) (lf 26941055131661)) (node (lf 990904631520952460) (lf 8265123239698251857992) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1693419988264583256) (lf 1044946174559731738) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10537312403) (lf 136348502523956) (lf 10537312403) (lf 10537312403)) (node (lf 12550856883) (lf 1035922479140732972) (lf 12550856883) (lf 12550856883)) (node (lf 14967005335) (lf 6272586614173472079880) (lf 14967005335) (lf 14967005335)) (node (lf 3211543) (lf 1044931881982099498) (lf 3211543) (lf 3211543))) (node (node (lf 1279039888305586188) (lf 1116998270033264704) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1581121) (lf 1053947873035026484) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 6051225687487578062860) (lf 1843297) (lf 1843297)) (lf 3440961))) (node (node (node (lf 1122439) (lf 3187075) (lf 1122439) (lf 1122439)) (node (lf 11611185285) (lf 864776894657495068) (lf 11611185285) (lf 11611185285)) (node (lf 4899528713) (lf 8265060181606887161914) (lf 4899528713) (lf 4899528713)) (node (lf 1071986469458690218) (lf 7453223278585886048278) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1695883) (lf 136348770959400) (lf 1695883) (lf 1695883)) (node (lf 130303739076749) (lf 128649974415400) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972619) (lf 8486511192379956658252) (lf 14966972619) (lf 14966972619)) (node (lf 140753327849660) (lf 8781559994178788212768) (lf 140753327849660) (lf 140753327849660))) (node (node (lf 1302679) (lf 954863185889493046) (lf 1302679) (lf 1302679)) (node (lf 12416639155) (lf 8265006130714777223212) (lf 12416639155) (lf 12416639155)) (node (lf 1558297154224275530) (lf 1044926382142177288) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178785) (lf 7453367408067613327408) (lf 3178785) (lf 3178785))) (node (node (lf 8117414157133615939724) (lf 1117002667811340360) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557105825) (lf 1035944469373550644) (lf 106115557105825) (lf 106115557105825)) (node (lf 6913024067) (lf 720652912099065868) (lf 6913024067) (lf 6913024067)) (lf 3195211)))) (node (node (node (node (lf 548883) (lf 3391835) (lf 548883) (lf 548883)) (node (lf 1318945) (lf 1053958870366240852) (lf 1318945) (lf 1318945)) (node (lf 15235375299) (lf 7822284278442500816950) (lf 15235375299) (lf 15235375299)) (node (lf 15906414757) (lf 1044943974596919308) (lf 15906414757) (lf 15906414757))) (node (node (lf 1400971) (lf 819740897712504843) (lf 1400971) (lf 1400971)) (node (lf 22542605918217) (lf 8043618171436002656284) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291233317385855918090) (lf 7822338327135587500096) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16040943791) (lf 720660608680460314) (lf 16040943791) (lf 16040943791))) (node (node (lf 10805715085) (lf 1008900883859898412) (lf 10805715085) (lf 10805715085)) (node (lf 16040452267) (lf 1053947873035026472) (lf 16040452267) (lf 16040452267)) (node (lf 5704933395) (lf 666609718516678668) (lf 5704933395) (lf 5704933395)) (node (lf 3449251) (lf 1071984265669754916) (lf 3449251) (lf 3449251))) (node (node (lf 101165808386184) (lf 954865384644313146) (lf 101165808386184) (lf 101165808386184)) (node (lf 1414162721943142426) (lf 9150566939844758159404) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832853197) (lf 7453376393276635529224) (lf 14832853197) (lf 14832853197)) (node (lf 3260715) (lf 15570763864) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597603) (lf 3408231) (lf 1597603) (lf 1597603)) (node (lf 123705863938193) (lf 1117015860944044043) (lf 123705863938193) (lf 123705863938193)) (node (lf 14295802051) (lf 8633995060882726027318) (lf 14295802051) (lf 14295802051)) (node (lf 128108608413863) (lf 693635712381304852) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 112710479093893) (lf 1008892087766876188) (lf 112710479093893) (lf 112710479093893)) (node (lf 102815948431523) (lf 8633995046589074866204) (lf 102815948431523) (lf 102815948431523)) (node (lf 5167996941) (lf 9150639008433912496192) (lf 5167996941) (lf 5167996941)) (node (lf 13651122103079349665842) (lf 8191120065332397817882) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 12013723795) (lf 112155286732811) (lf 12013723795) (lf 12013723795)) (node (lf 105564995961004) (lf 1053962166686400552) (lf 105564995961004) (lf 105564995961004)) (node (lf 12544308436063486623764) (lf 5903588682303826657288) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3162383) (lf 1071957877524906022) (lf 3162383) (lf 3162383))) (node (node (lf 8043618172539944263818) (lf 954868679756480523) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953542831) (lf 864793387331960884) (lf 12953542831) (lf 12953542831)) (node (lf 15101321435) (lf 6493920523659648335884) (lf 15101321435) (lf 15101321435)) (lf 3408183))) (node (node (node (lf 10000375941) (lf 3482023) (lf 10000375941) (lf 10000375941)) (node (lf 12013854883) (lf 1008892084880736284) (lf 12013854883) (lf 12013854883)) (node (lf 12027736546106338197510) (lf 7379562422871689527354) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1630363545429098570) (lf 891813891221798932) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 385031) (lf 109960223064104) (lf 385031) (lf 385031)) (node (lf 1351106279510458404) (lf 918828887084204072) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1062970472097415308) (lf 8486511190180933402696) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 141303956185273) (lf 828753601639006240) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14295474325) (lf 837769595577647158) (lf 14295474325) (lf 14295474325)) (node (lf 12550824083) (lf 7822239236948668891180) (lf 12550824083) (lf 12550824083)) (node (lf 14899888278) (lf 7305631303900850290696) (lf 14899888278) (lf 14899888278)) (node (lf 3326231) (lf 7453376411968333201450) (lf 3326231) (lf 3326231))) (node (node (lf 121506840682651) (lf 954873081225707592) (lf 121506840682651) (lf 121506840682651)) (node (lf 175926222913568) (lf 981894675969933364) (lf 175926222913568) (lf 175926222913568)) (node (lf 6510288929) (lf 828747003226963980) (lf 6510288929) (lf 6510288929)) (lf 3547567))) (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (node (lf 56628003282983) (lf 1008892084880834588) (lf 56628003282983) (lf 56628003282983)) (node (lf 48933166948361) (lf 8486457139288823463994) (lf 48933166948361) (lf 48933166948361)) (node (lf 1941739) (lf 1044928582104989718) (lf 1941739) (lf 1941739))) (node (node (lf 1433759) (lf 819749699509993516) (lf 1433759) (lf 1433759)) (node (lf 8707709976289488486540) (lf 954863182198259752) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040845519) (lf 9150639015030982262860) (lf 16040845519) (lf 16040845519)) (node (lf 1958111) (lf 7453232293481722200100) (lf 1958111) (lf 1958111))) (node (node (lf 12282224791) (lf 1008906378532012043) (lf 12282224791) (lf 12282224791)) (node (lf 101717107859607) (lf 8043681230626878980140) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765570287405265141786) (lf 7453250292487068925960) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326241) (lf 8191264192615101841456) (lf 3326241) (lf 3326241))) (node (node (lf 2214846491) (lf 1008918475777507404) (lf 2214846491) (lf 2214846491)) (node (lf 141300197630113) (lf 1035947767908483124) (lf 141300197630113) (lf 141300197630113)) (node (lf 1892579) (lf 1044925282898968588) (lf 1892579) (lf 1892579)) (lf 3178833)))) (node (node (node (node (lf 1138821) (lf 3539291) (lf 1138821) (lf 1138821)) (node (lf 10625756950164884652048) (lf 1008926169741606923) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 46734412128323) (lf 8633941017687197483062) (lf 46734412128323) (lf 46734412128323)) (node (lf 129757540286628) (lf 8781559983183671934988) (lf 129757540286628) (lf 129757540286628))) (node (node (lf 24740957888517) (lf 837755301926486044) (lf 24740957888517) (lf 24740957888517)) (node (lf 1400875) (lf 7822284264148849655836) (lf 1400875) (lf 1400875)) (node (lf 129206375243971) (lf 8043735284817523802176) (lf 129206375243971) (lf 129206375243971)) (node (lf 909361) (lf 828752501724708890) (lf 909361) (lf 909361))) (node (node (lf 11879587985) (lf 1116987273641295883) (lf 11879587985) (lf 11879587985)) (node (lf 1450033) (lf 1008916274136809512) (lf 1450033) (lf 1450033)) (node (lf 14698586323) (lf 909811794976522266) (lf 14698586323) (lf 14698586323)) (node (lf 3178761) (lf 828759099599880230) (lf 3178761) (lf 3178761))) (node (node (lf 85231410240267290920763402) (lf 981886982677020730) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12550824091) (lf 9150620983040286703660) (lf 12550824091) (lf 12550824091)) (node (lf 15101304989) (lf 909801897425715208) (lf 15101304989) (lf 15101304989)) (node (lf 3440941) (lf 909834882774548548) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1409359877) (lf 3359083) (lf 1409359877) (lf 1409359877)) (node (lf 15101075617) (lf 1117019159478976523) (lf 15101075617) (lf 15101075617)) (node (lf 117111478853765) (lf 8486457137089800208438) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407143297191) (lf 6272613642368306118676) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7526974222789667537028) (lf 1053928084040663068) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 129205167022243) (lf 8634031075386093895708) (lf 129205167022243) (lf 129205167022243)) (node (lf 121509793849541) (lf 8486421118188385828936) (lf 121509793849541) (lf 121509793849541)) (node (lf 15168323762) (lf 909828290133966874) (lf 15168323762) (lf 15168323762))) (node (node (lf 7748434236364146507923) (lf 119855827861556) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105564995944592) (lf 1117019159478976552) (lf 105564995944592) (lf 105564995944592)) (node (lf 117112149942421) (lf 5682263782215928414216) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293455) (lf 909818390100131878) (lf 3293455) (lf 3293455))) (node (node (lf 18143888236565) (lf 1008911876090232843) (lf 18143888236565) (lf 18143888236565)) (node (lf 1581215) (lf 1008908577555300404) (lf 1581215) (lf 1581215)) (node (lf 15101321375) (lf 7453151215494289850380) (lf 15101321375) (lf 15101321375)) (lf 3391803))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (node (lf 8338730055520019054755) (lf 6715389547731715719196) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15503777987) (lf 8486367067296275890234) (lf 15503777987) (lf 15503777987)) (node (lf 13355938164155175485482) (lf 909808494495481876) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 81605370723245044590002182) (lf 119852807553035) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292645) (lf 1116987273641295912) (lf 97318390292645) (lf 97318390292645)) (node (lf 778319) (lf 8043735291414593568844) (lf 778319) (lf 778319)) (node (lf 140754200363192) (lf 7453277327278972731424) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 1237015) (lf 900819985864507403) (lf 1237015) (lf 1237015)) (node (lf 11363716796102272647188) (lf 9150404810258172526636) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332287332425) (lf 7305649318299359805448) (lf 53332287332425) (lf 53332287332425)) (node (lf 3277083) (lf 8781559999676346351658) (lf 3277083) (lf 3277083))) (node (node (lf 88521223348365) (lf 981894679258415176) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953526449) (lf 1117002666804314164) (lf 12953526449) (lf 12953526449)) (node (lf 140752589668572) (lf 1044919785340747788) (lf 140752589668572) (lf 140752589668572)) (lf 3342661))) (node (node (node (lf 9740205152083120300038) (lf 3539325) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 88859811084653856798556166) (lf 7084369465202851627036) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128106595147913) (lf 8486511182484352008250) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941677) (lf 999900282413105174) (lf 1941677) (lf 1941677))) (node (node (lf 1187857) (lf 900814492534374444) (lf 1187857) (lf 1187857)) (node (lf 3288719403) (lf 1116992771199516712) (lf 3288719403) (lf 3288719403)) (node (lf 647241) (lf 8486511196778003169364) (lf 647241) (lf 647241)) (node (lf 2105537) (lf 1044928583044513828) (lf 2105537) (lf 2105537))) (node (node (lf 10805764233) (lf 1035927979182309430) (lf 10805764233) (lf 10805764233)) (node (lf 12282290327) (lf 7822338316140471222316) (lf 12282290327) (lf 12282290327)) (node (lf 121510733373595) (lf 7453277314084833198088) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162407) (lf 891820490707484740) (lf 3162407) (lf 3162407))) (node (node (lf 6375596059) (lf 1053954472319729740) (lf 6375596059) (lf 6375596059)) (node (lf 5033730115) (lf 1117015860944044084) (lf 5033730115) (lf 5033730115)) (node (lf 15772475619) (lf 828755799320117260) (lf 15772475619) (lf 15772475619)) (lf 3342673))))))
set_option maxRecDepth 524288 in
private def p36595 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbe489ac119067944ce0978038840b081407e513182f61562897c16b027d1cf622e855881bf037c39e884b104e16c2896c06f00a6021a895c11309be037a894c73d01bd42d626d90b4a24f11fc043512586220cf23a4c84b0e91448e3f0871ea24304a40fe8168a23f0c14833511d8fc61fbe43887ee8fcb025c18580fc895b0264256473b81be1cdc39d886f10be1c7c3f2807b00121142258c0990961446e23a850ea23301fc88bd0bb0449445607480fb067100561578015033d444e01e80a6a22303a419e510fa1721e52885d10b01bd4436033846f08a9442e39d90b900f91d063a080dea2130b2c19c416380ce058a883d0b90ff5441639b80dea0d741ac13f485b90ee216c35b510380ce0a5c0208078a203019c03d9091a1221c7a83bc10905320c043a84787879e0cf23a8c0670ea220a43c3827d002a001c83b475180ce1c9c3aa8750a1ff06f410f50fd81ca03dc19e50fb879e43e61658334a1ef425c19a508587fa137400d80df210a1c2a3ccc8290f31422604b90888fbb217c3ee50f5849e0bda3f5c7c90fd543ce1ef833ca1e3016417190ef849e09c239cc73901bd3f8e06f850f1fc61cda876c119066943ae0de821ca1d342ec10e50e780ce0404051807b21cb42e4397505f80e6417a154c08f0551438e14e878f10d1438618782f2a1bf0c9c1eb47bf90ee1efa86ec067021207e410e816121b71c3c3b950d990961e5a86bc11f067943563ff87c90e69434e3cc88290e65434607f833ca19f04641738334a15b024c08c82e72159433611f85e8a197200c3e750c985ce0ce2863c30d0515431636888758dc2218c43b8874a0f31ebc3c7c8570f1d417e186905ea08b41e43ca481790ee205a432c32d07a11ef682287bc9007219c432473f8e7e037a3d3c87710051e46362834506b90cbe3c887a7065d1c761e8871d0f79430e1a2835aa0c7045c83147458e8a21c439047e9822a1fa2860c24d04e142ce362834521651e4e15580df210a1e4a85fc86f0f2142f62eb8b3a8f07217c3c150bb8ee642e642f8722a15f01ac14c90aea16f01a40b1416980d205a285ac11301bd42ce1ad903b072542c644087bca0971b141ad904b0da142be01f80788e5b21c43964fd38d6e1b847e98858a15b016405e50ab811e01ac125909f055642a63c090a790e21e4a84ec06b213d1fa6049804f01791c4e027805103e11c263bf87870e121c4c38f87e92139429639d80dea13b427403e50a390be1f92850c78710521fa284fc24b04fd1d4603c800502c11c3e42f875082d3037c39d870f0ea205a284ec00908a5418e04981df20c5426e437874ca0fb01a483e506580f2037c832871ea133212c3af5097879e0872839d0730efd42560fe8160a1270c641c050918e121d340b1508f90de1dfa846c8710eb5422e04b83152113093c16447e190de1f82843c0df0e761c3c3f28450a10b21c439c50838e1242063b7821ea0ff0f3c26c821d01be41943b741b7812a06da83ec12920f7037c39d90798e1e1d440b147538ea6212c3c2507782c201e483ac74d20e721bc38f50718ee241be4388744a0d3025c8344ff981323fe2836c7130f0d210643b8840a0d71e1c06f87130e7d41a618a82c4837702540dd5067849609f20ddc135037541964378736a0c7015c05e506180e60c6482fc24d051541760398319049a0a3242ac6a10e331c6442a505b804a00dc138487390e61b8282cc0950375415e2268558a0ab10e43ddc5a10a851c6e38d87baa07740ec3de505384ae096435f464d8c9a1b62828c1710701413e05884d6a09b06740e4504b90c61eae43b87aa8e2f219438b87cf07a1412638183850db5411e3e983d28f973fec01c471d8e3a1f2a822c71d0f960f4a821c7cb0f6b22043da504184360f4a81fc51d207b168c0ab85448f5b1eb41e987170f9d40ee44087a8a0730d747fec6e11ffa1eb281bc3d3206b1f3438ac71510ea1b82819c343206309e41b4485d90ba1ada402c8671009205640a88810ec540be09d86bea05b2004815c881102940a640a888110c1409e38b87b906d540963b3902390ce1eb2810c3af0ddd407e18a82c0a03b0c4c161501b8b4219f422184cca033144c28d842500361f644378706a02f2194433882ea02b008401a844aa027094412783a4a0230e9404b824f062a0b0a7f0c40f1fc1403e04c84ed081e12c23d3c86f0f4d40361d483a4a0171bfc804c3ad0ddd36762368d9c80030024002800109ba11b42288163200f1f9c802c84b0ea5400e23190018c621afa7ffc0ef01ea00e27fec86710f13fee12882530d7d3fe627784b09fef13dc07e4ff58d72155a36fc7030dbd208643788209fe7038c07882429fe32dc41d48c609fdf0cf47f6c0f704853fae037811d010d3fa60378481010d3f9e08f83f106793f9628787e11fc721bc3fb4fe1813213b42544fdf8dc20f4443a88770f993f762d283b10ddd3f6e2d286ee9fb3123c7ebc56f1fab1b8440a8fd3910221ca331c663062e0b127e8c25505813f3e247865a9f9b0b5c7e5c6e10f42215c43d4fc98d023f1e2ce86ee9f8b123c2ba4fc3827a06d27e0c6b90c8a190418d828a9f7f1b042b286d48da71b0436486d29f7b148429180389f771b0436986af06b53ee61a483909f6f095418982929f6b0cac16b4fb384f20a72367c6c10d9d3ec6282850b19e5) (ReplayFast.packedGroup 6 0x44ec3ba8161033e08741b1916f871a0ab61e783cc801b0bfc0878dfd059e07048b481f7011e393c1568127008a028c397872b0e621d1c89d90bf0eea05340a581a10556087c28990af001a1ea43f6902b0b5615ba3bfc093022a1dfa8b3c2ed1db2459c8b78d6aa2f7028c8bd872ea2df45bc797517d8a0208928bdd0b900f145be08782ff22de393c0be8e7322fa0b3477b874d22f545f68b98ef722ee1c7c8bdc079008645e679c86151e8545de0949175a136058a8b9c249008245c6155910f00f145be033810f03ee34a417f808f037e049c01f80790e3e1c84392913b0fda41bc3ba81a1029a087c289916d8b563f5a8b3c2ed1db2043c0fb82ff011e459c6fe82cf03823cbc0c181891ce6393c0f48069008a2224051877f0e561cc404287ed0eea294427e821ea2d719ec17b5169808e0924869c0a321a60aaa8b3ced901260454797877f821e07dc17f808f030639cc03481290efe41ea7a0d12b05551dfe3bf821509be3d02873c08f059a092419742ed85da37f4167810521ce35ac01e8f2f0302061c7398e4f03fa04a48b0c1c301461cbc8adc70f216d0bb6176915b2006393c79791611dee0d8c1ba818b1ce635ac085803f212a3d0c802872500f63cfc8b2c47722c7185479c516185363cbc0c58d6aa2b70bb48ad8f2ea2bf1674121440d881a102c35f42ef80b20bbc26580c0a2bb07fc3f6515b86c60dd40c38e731c9e062c6b5810b007e455e03c9075a0ea4252176c11721ce35ac8ab829b1dee3cbc7a183e1030e0bb40f081e322b63cfc727805905de030426586791e72152c194853317190bb61f08059022e081c05e80bf04860bbc176859d22b71bbc36bc6d70715455e8ab8f2ea2b31bec36d5157a1ce35ac0859157030e393a8abc181224e39ca89cc6fd0b7a1be2893c03f024e07f403c911b8e3e446684d90b6a2270da4882c7b50f51439e0c58f2ea157060c73a50a18a26108429a5077837a02f2835d11f208b1e148029094a03342842295003830e3cba39bc1130e6d00560fb80149fdf08048224d9d83fe41f2440c06722310cbe17f832e90ff01ac835487d8a32406243dc07520051c26036870890ef043488d48718116439a437c11f1fdd219e0fc913890bf01d4893416383f2058a42ec1f920ed215e0459112909b0c14855484b80ba09c2422c4791b3901f6033807c80f3019c03c407b80ce01ea03fc06700fd067e046819e84fb01ac13e40a78116029a055c08b01550aae04782aa834302340d041a5811a0692229c06d08a5028e04580a2892b024424a445180da114222bc06d08ad11560368454834702340d1428380d60a0a13fc06b04fd0a06035828082cb01a40b2416780d2059a0b0c06902c1124e0488492892f024424b40a581160292054c08b01510d7e362835e86bb1b141ae43618d8a0d8229dc6c30a7514e636185388a6f1b0c29b435b8d8a0d6a157c08f055d1b4636086d08dab1b0436a45358d8614d241cc86710b920ce43388388f73219c3dc478d90ce1e323cec8770f391d9643b87648e1b217c386480f90be203a3bdc85f0ef51d1e42f87468fdb21bc882470790de1c1a3ebc86f0fd91f563eb87d48f8f1f5c3e347b38fae1eca3d2c7d70f491db63eb876c906320cc418481d90662072403c833100d1fd641987f48ed720cc3b5483f90ae211241dc85710751fce42b87f28d6f220435b4835910220fa415c88110691f263e4882a90271f2440947ff8f921ffa3efc7c90fbd20a6414884c8efb20a43be48279096209a408c84b10211dd642587748e1721c438547db90e21f6a3bcc8710ef11b8643f86e090f321f4370485990f61b82388c8790dc11ade42c86b680371c4400d470d8e1a006a385c70b00351c1e383801aa1d3042403390e8a2a3019c0fb810b053200fc0df90e8a23f01ac88f5095825201a484a50c783ee4542861c073218d42be36290c2a03b025c80e501f812e407a84fc0611fd112a604c84a8818b024c06240c181260302145c073051512ae04c84aa895f0264257429380e60a4a147c073051d0a36039828c852301cc14842c9812e0b22160c09705810b0e04b82c2858b025c1624fd1812e3f42163c097058d198e04b866288c701d423140bf812602fa05ec0930179030e04980c2810f01bc0434fc3812a3f0a0dac095036906ce04a81b2837302540dc4feb80a63faa7dbc0731f6d419e37e86ee8eff01bc26c80fd063a13847a2432f865e0aaa3acc299021e07dc125808d060201ac09381bf007e42bc38f886f0e0e1d643bf801b22a2068484f90670bde14641c786cb1fa5455633e86eea1d343a403c47238f2a217c39181eaa2a735140e18d3a855b023c6fe8e4f059e049c0e182ad0ebe067a8a8c08d024e06fc0cf51198bae11e488c514f8c0a00e28a6c7af0f43215c3d04015837e005410e514b9cb207ae08590ae83d307ac37681e8a2931a041795147a28e07040df8dbea28f37b40e18e44a28b19e4266475b8b563e4200ac08f0eea1dc442588710f2e1d6c00a51438e0a0eb47e45141831238d289fc129225701a4822474d825207f438f886f0e9a058a86cc129212307f4085806b212242ba39bd12b0baa1cdc437876f065608923afd0d90ebd44f67b282991b1144ee4378758a16b022c08282d3008e028a841c10f012242d42eb90830e6d44e60928160a26f)) (q (ReplayFast.packedGroup 6 0x13846d08d971b46085403a841c833707dc12582ff033604546a281bf024e466c772419b83ee092c035819b0e6d3bb610f87730e8e1e0c386909d0bde46323bdc1f70f2a1e5c853870f21321dd439c81a1043e16ac6d086f71b4613ac85b8d970aa6352239bc10f05fe023c73182ab0e6e368437b877a9cc7429c8a287388337024c0fb821704960bfc02781831cc60aac16582cd017a03042d281ed0dd6439c7258e6f024e066a774d1190e85066e166810f00d60bfc047873703363c4437b8f149cc701bc08781f700d60bfc0478e618f2e429c84c87750e7207dc73081bf024e087c0d085ab1cc608542eb8faa9cc7136407e831d09c2175c7d74e6189b2137c2708e611cc6085420e4ee581ca039c08781f700d60bfc0478e45079a0f3c10e876f0fda1a7c26f90dc9c8b0d8c1ba906b1a910ab61b182ac9a43053458bc74900350cbe006824b05fe005414c832f162e37b46ac8ee1059e041415587990e66062417a4b178532092c58b8185030e44f258bc2ff162e382c72c82cf020a070c02290d2962f0bfc69082ab0f321ccc089818b162d3486167818b1a750cbe14c8295049601ac17f808f065e356476a8ee11dda045402780870312060c84f847f1c8a39b47728ee7024e07f4690432f865e045c14a824b00d60bfc047913d1e0e3e4c027818502fe021c84f8e591cfa11fc7c0812703fa3e24690c113009a4212197c1870532092c0c581811a92351409382ff065e0ca4155432f83fa44aa0cdc06b05fe023c270907a802b0034125808f002a042c0cd8ee91a4237b41679037065d436626f84e121b2386a8cac079007a382a8b8c24b211e42fc13e82af06c60e341e64ee983360054085800d04960bfc77481871c160b3c01e9170a21f209c2da50d98dee387a774c19b002a0034774818120c60b3c6df90d91b95418e12582ff05561e5485c91949dd3092c17f8e0b1cb20b3c0f5910f0555066e831801503363b840858ee902fa39b48cec12903fa11e488d807ea3370e343afc19f0ebe0aba8ccc38d033d066e83180151a463484085800d049601ac17f808f1c8a049c0f5803f0e3e1c8484790bf0e0e41bc13e909d055e17bc365838f231a066c3f6919789c2137c77786f71dd5418e00a90630019464e839911ea32342e403e518b89ea452e2038462a0c7042c12582ff2316452c83182cb05561e5485c807f08f23e3a8a5d18b232241b4393914aa323462c8c880591a46045c12582ff04fa4274365824b00d60bfc0478d311cb2049c0f5803f0e3e1c8438390bf20de17bc15582af05960e3c05e81bd231b052c8c6814ca317464402c810b030e06048c5906d0e4e464a8c5cd23022e092c03582ff011e09f484e86cb232a1c7c39090bf20de0aac15782cb071e02f40de9197024e00fc0a58707029a1b1485785ef2315465e84d91851c494656085919383d601fc23c8e5ea323348c7838d23030e060472590d91cdd463e33e86150999348e08582ff059a45ca391c24b00d60bfc0478723059a392c691812703d600fc38f8721211e42fc383906f04fa427415785ef02960534365838f231b42bc8c5c5150d6e1ea2391c10b04960bfc8b982ab0e46392a8c4c3cd23070c7437c42ed87fa114a00ac113001a092c17f801505da37b46ac82cf05561e64399918305eb37b48a382f51c890bb612582ff05da34ec16782ab0f2a1e643878733162e05e46a4918583fa454e09490b6962f34ec8a982f51a890bb60c2818b02fe382c167824b05fe0aac3ca870f05d90bd602280a285e30bd437582f0802b005458b8d59230706247704b17830a061c6c44015801a005458b8d58a2cf16940f686eb21cf44b421d84cc962f092c8b1804f022a348404982ff21ce3b548c187e9018216940f686eb22ce46148538b170555459e8b38b1786562c5c8bbc27104a619ca8b3c06f049601ac17f808f109a0aac8b3879922ed460e125811500de024c03582ff011e0b2c42682ab214e1e648c1918580d6023c0fa82150e72137c7755183a2ce45de39f81fd1cda060c770516789b21a2407e831d1ddd439e81b90e687c7092c17f82cd07c60aaa8b1c04f022a023c1e7832f05961fa406085a5075e07b200ac00d002a458c6c451658fee143a8b1cd45024e01ac17f808f030235240fe907b228b137c27090dd9b421bdc6d14f3fa00a42da739c6790ddd1dee34f8da287c7092c3ca877b07c5005600a818b05961fa411882cd009e045c06081e31e0e1dfe1958f93213e451458b441d863a03f200ac00d04960bfc15587950e1e062c72c812702fe005473e43e3809609aa176ce591cfa049c00ac1fd216d00361768ed922ce1dfc6b58f2f021e00546fe800d059e070401e817d014639cc3978129230900563bf8d6b1e863cbc14d8ef7021e0bfc02c8f3f05960c9c00a8e4f02fa212c73980330252184c15181bd03ca079c86e86ef06c60f8c36b42a382ba406c062401580ce07dc04781bf024e00fc00a821d05461dcc3b7870721721d1c03d814d083a458a79fcf2f23064594727817d1ce63cfc0fb91770ede461e2eb821ea2cb3bdc8c18f3f22ca00fc093807b0e4241bc0a686150a663ce28c1cf2f037e393c0be8e7302523cfc8bb871f2306001c1558795230b1c3c0b1518388f201ea8c0c1330d7d1dfe797877f031200328bfc12903ee1cbc39587310e1e) (q (ReplayFast.packedGroup 6 0x2942eb84f91c89066e0fb808d010a175c0cd8e448a03098416982f1148d13fe0be8dbe87c70d8c1e64365849607dc046810f060201ac1b283e30a02398c27f82cf03820aac3cb90a70f321dd439c87331cd3087c70cc4fb01511406035830104960a541f1800503ee140470c82cf1e81386670e8df5031236fc02686151c211dee2d0854487c7043c1b38d3b09fe07dc10b81291c32175c7888189228e087a1b2c24b060201ac1b2877b07c6398e69d8d49008a05f46a243e383120f8c02284fe8ef70d94125830106ce34ec27fc1831b950d96125830100d60d9427f8501825202340878d3b059e07043bd82aa89ff062412581f7011a043c10b830100d6451c0f483e3008a01347088e190bae000410f8e130ede11f43f684ff14a10f8e10b914703ee02340878dbf059e0aac3cb90a70eea140439c436584960c041b38d3b03120d921b3c10f038239821b2d06b06ce0d94094824b03ee02340878217060201ac8a3875f1cc2346c6df83e31c32175c7764e61859e434a3a6c00d060200543a68eb31bb63a5412582cf020a0aac3ca90b903161dfe6a98299007a01e23a6c00d002a0cbc7008edb031635dc14c81050e9a060473a474d807a1d32151c71f03cf426c8c2400d9d52003478e40158efe00547928ebb1afe0a8c0f38ede9c6b1d0c3b7814b043a35861ad8b098f562bbe3e683d083cf04240fb8aef1cf205f4729803f037e079c03d87250eea461c7ba4aef82522bbc14b8f031ef2079c88080430c2a3dba577c12922321c7c0f3807e85473aec0468f4d0302061c73c8e5303fa00fc1514753a16e1d4c141484da16e401400d42a3822e0c140358093021a079c03d871f0fda3b9426e80751ee1079e23c8f74802b1dfc00a8f1d1aee01ac18082990216079c1518e508b57446c88142a382fa39d475981fd011a0a8c27084df1ebe1bdc7ad42a38fda1c7c03f84791eb1079e0858eb3011a0c040358127007e079c76d81f7037e07ac38f87210e4a44ec3f6906f0eea431c0d0814b029a087c1a283910a2616ac3e2881d0add079e75981270302424473a419b909a137403a8f56802b3984125806b0efe079c07f8117002a0a5414c8d611aa635640fb8aef1a8a05f46a4812902fa352402c82ff22560aac165884b033600cc0de82a295df07dc0df819b85fe023c73182ab064e08743b791450fd900560f3811701fe3984125806b0efe00540cd8d1f1aa63ddc71a805702fa39a40fc8d231f5e3a8476782cb109600cc12882530c260a8c33981e520222bbc8598b089eef092c17f81eb0e3e423c85f827d055e3c3e1a48e5f8726220685888728337079c08b801501fe03940738e6100d60bfc047819b03ee348c4408e5f0e3e1c943f691710eea0f3c8be4e5f80f201fc02184791f3e1854787488181fe03940738fad21b6397c440474d8e9a01e278ac88108f2397e1e7807f22e21c7a6cfd1750e3d1c8e203844a883b1fb43a0871f0fd63eaa00ac0151d29079e730824b00d60bfc3bf81e7052a0a646b08d5300b20cbc0fb81130839079e730824b00d61dfc78a810f03ce354c8408e3500ae05f47348ecb03f211e42eb8faf00fe0b2c39280bd0eea43fa0f3cf151cc2066c0f3805700b21c8a0f3cd9f02fa397c16580bd0182079c83b918f1d0e043c7bb90db88f23eb2831c47900fd397e0fb810f049601ac7d74d9f83ee043c10b824b00d61c8c7d782cb017a03042d281ed0dd61b9c1d7917700d6092c08781f71f5e367c72f832b22a13c56730824b05fe1dfc00a8d531d2a348c0c381811d4238d4734906300b200fc0f5812505961c7c39080bd217e41bc0de8f14a103092c17f803f03d6348c38f87211d42423c85f906f00b209f484e82ab055e1b2c16590b3069202f41c981bd0f82052c3dc812506d541de691810f1cde1d3403f84791e1d3ebe17f808f05561e5485390b90e7213fc03f4fab80fa3dee00484509c9719e48bb47239a461c8c0df8e4a9eef1d3403f4f15855e42cc0a54f138ba6087c788d0db216d39860068ea88eff045403780930efe3c9475d8f4d00d60c140468ee50316062476f8e531eea07dc0888e609dcb137c77282151eed3b9626c84e101fa0c747bd477f822a01bc049877f1e3a3acc0358301011a044c426818b03123b6c7288f5903ee39860df85d71c8b1fb4840484d89be213410a8f5a909b136427080fd063a3d7a3bfc04f022a1dfc754806b0496021c0c5818903063a5473481f9109a013c08a82cb059a02f406091671d41213608982ff011e0aac85387391d9e137423f8ec68eff0bfc047804f022a01dc0378093001a0cbc0cd806b0496085c0878295010e06243bf82ab059602f406085a503da1bac26690e709023c4a3bfc1f71cc11a26197810f042e003412591630d120b3402782cb017a030478385a50efd1d6e299814c8d13043c0fb824b00d60bfc047884d05561e5c85390990eea1ce472c8689037e049c7ca821f03421bdc3ad4d9f842e175c2f4832b19611406280821e83370cbc08781f7001a092c03582ff011e066c07380e5022a39146cf85d7228a1cfc3f687990ede0abc8b782249b47404c1384da1837a05720cdc00d065e066c02b810f03ee092c03582ff0312107620e8d9e8e6f092c17f8f40883b024c047841d0bae1cfc3f687990ede0aac10f82cb20ed107626c84df09ba) (ReplayFast.packedGroup 6 0x1ec3c1d0e501490bd68a382f51b96070473642f582fa0bd4705477f830e39f2227c305011e01ac3ca90a721721e0c39c807900fe427426c8043007a119422786231c22452c709475f8cf219ca174d04307a10a86182824b011e01ac093803f037e01e438f872522761c1c3ba81a1043e146472941a3825600340d182a11aa50ab608e8e7885430474187833d07be3afa0d1c3050496068c072811d0232047c69d8d59038207dc1508d491b1205f46948d45071a049c3af42a183ee0c3c182824b011e01ac094875f071a0a841e68363212a40148a2912885430f7c6c441a3834638146c441a3861e068c04d8e79054208440c182ad02f607a417481f71dc10ba6182877f00de092c047806b1e0e3b843cb876f043a0f3c19a82cb05d20aac45f90a701fa136439c4797a17e3862156c18305e90a8673c8305049601ac3c982a105ea0ab410a8e7d02523b847c78f131f211cce2748d9c855b39e4035824b060a1e4c15082f50efe01bc3998e7d003e00bc1878305049604a43af838d1e0e3b8413882cb05561e543cb870f0eea0ab2399c793061e0c14125808f00d603f426c87ed0e721dbc85382af05560e341658d6b066a425c73644fb8bf2186217ac1c11dc10a8604d830f011e0f7c0c48335228e0b2c1558797214e1e643ba87390e6639a417a41a3860a092c27d81a3054237b40fb817b228e36fc093875f071a382c694c211061e0f7c1ba83cc85430844037830f060a092c047806b0126060c07e84d91dc207dc150873f225206f43cc8775043a43ec15541a3860a092c03587930346372c7058129061e0f7c19a82cb05561e54387909506c606248a3875f1a520e347308e1a83471e4c70281a31cfa024c037830f060a092c03581290ebe0e346b582151f2234a470cd109055535ae182808f00d603f426c90a50e1e42541b18d6b1dc1068e7028793060a092c0d182cb05561e5438791531cf935ae07e907f079934a60948fee8f2707dc0fe8e6c89f705fc3c981bd09f6062c73e44fb840e0f941878305049607f4094875f071a0f341b184fb21291e4e103830f031639f4182824b00d607f41508e0a89f71d3c19a90a705960aaa150c06f011e024c3f480fd059613643c9420580e208120d1c1bd0fd202f46ac8057037e3512095c00d1a523aa478e8e191ad63b3c6fe803d02020c3c7278edf1db207dc77284fb060e3d1419e80e91dda01ec438871f0e4a0a8489d8775033e068c10f812b0baa3f5a776c46508ea11bc7a18f391e76101c319846289f73aa478e8e191ad63b3c6fe8edf1db207dc7278101007a019c046877f1dee3bb403d871f0e421c943f6872d0eea029427d821e9ddb11d48bc4ee587be3cba76fc00d07ca0c3c86b4e4f8382070c76c90031c9d3b3e0068119061e43cc7974e79861e398e1f2833c9cc308541e64e5380ce45b43f64e358b421bba70ec3e5061e433a70cc00d1e5e0474702c3df1beb0c3c19e42e985d20cba6cfc21506c935fe2ff86729a5b147482a42ad843a0ab484a47598bae143a00ac3fd08a1003600a800d1ec91d3610f80a50e6f1cb43b8400d802a00347a84689807a0704874438f86f61afa1b2c31d1fed0cbe2fc8672801b005475f800d04960c041b282cf05561e6439987970eea0414047806b065e07dc0e0821f1c321cfa1b2c0151d7e0054705832f001a00541b28d8903ee0e3c3448299021e0c0473e82110e9a039c39b474d8532092c0358057021e3ebc16580bd037a3e3c23c85d700fe42ec10f47379e2a3e3a344cf8f0532043c8ce438f9a621d6472c4365871e0d94002832f001a00543a681f7021e023c180806b1f1e1cdc16587e9037a34b21b2c04f022a00541b2804d010e3e4c2408f80871f0054344874d002a00341978301071e07dc094810f011e01ac7c78d2d9e263e4483d8215022a01bc04984d901fa0c742708f948d13013c08a832f03ee043c006824b011e0c0403580150d120d9414a8127010e3c1c7c9909f08fe3e048428f88871f0cbc0068015037a06fc3f482cb06ca0e3c3a6c17b1cf90e3e0fb8301049644fc15543659cb2005600a83651e4a3aec7a68d2d1c0a0c143a68edf03ee0704081877f1e060e3c6bf803d1ef218547b78f7508ee346c03d4d23a276068268dc1030e4a1dd47ef821c871f06247028f25060a3aec76f81c102061dfc72980451e4a0c140fb824b024e1d7c1c78e352136060c85b8e788eff0b448b4474d9d7638140c58d7f0e9a061c729474d8e9a060473c474d824e07f47ba803d020211e48804367807a04048694365802a0034180874d021e0d947598ddb04960b3c155879521721dfc1808eb31bb6092c8a0810f038a0114730436586ca0d9c700803d038234ac14c81f7021e01e438f8721227641bc37087c71a3639440be8e75025221747dc819e9a37049c863814b09f30d141c843678602092c27c803d06cd13e614c810f1a361d646df817d1b9604a46918df509f2010c70886151c3913e66cf807886cb0d946bb90ab06ca38046bb84f9008a062472844f982520d9470081c11aee07dc087806b09f20a540c48e511eb2175c10f87730ee21d1c387908d0296219c0cf8343148f42bc81d83908a0312ec05244f982520d9470081c11aee07dc046810f042e0c04035818903d23d644448f131eb608542808efd033644b452880e722fe)))) (q (q (ReplayFast.packedGroup 6 0x1ab436748b991d222e485886fb147e1b04439497d8bfa17ec01c48b9917225f42e28a2092fb23a445c85a90df628fc360808d01223f542b948b991d21bec51f86fd1456023404888b9144227a45098e1f0ac22064401897c93d322e45108a3b11d21bec51f86fd14561b9404680911cda218c4be85650a8615144f481510aae155481f843902de05f47f081b51d7d39b647486fb147e268e360871492fb23a437d8a3f0da625f473683c3134539b6046808f072e396635786ce947723a437d8a3f0d82023404885111faa15d245cc8b91476149447486fd14561b942c484a11cb1270e28f8588917323a437d8a3f0d821bf451586ff13861b940468091011e21e4439876b106a394c32e88b90d660e5c4d18949835e2466292858a91d32524736881f0f8e206c3d08e7d0cfe23a448c49499cda20744a48a2b0b36284c36188789cfb0234045808f0dde39f448c82d906563b3c4e14e7d811a023c1d48e7c91d339b440d87a10116023c16c832911d13b961d486ee846f432c1e9422b846e08ac07e4ee186560b6276ac31d0d3939b64a48a2b1cda3b545108949145616ec2ef4edf828e073276dc83f10b13b564a48a2b1cda023404885730b52177a736c08d0122164c2cd8a211c3e284a4fdc2bb0cdd252673689fb1dbe270c76a89a312921bba728c76d0dc12526045808f1ca20ea43b4891912921e8416d826511d13b5676a808d011e3b6a76fc08d011e0ee44d189491db31b1476c4edb92923b66439834521620e5a76ac6c5129127ee4fd8ed9117127ee76a89c3011a024472987630eda40ac4fd8a210aea1a9c3704ed59daa0ee44d14ed98b4a396276ac08d011e3b541ca49fb8a12165c4fd4ed5811a02443e287c7103a1b8436186a7142615d42ca8a209d9f0e9c73ec9a3129239e61a283969cdf093c1614e6d8cfa3962734c8031085398e43a86ce9cb314244fd4e53811a022c7274e51811a022c1d588b91c9f086c0e54e2589e21a7270fc5130ae93876049811701f9386e01082709c33165c2c74e1380b602fa6f6c72d0fc5372e229912300f936760e280a29aef17fc3364d6b8b3e07ca235c04308d6114c6acd12300f5351670f86271c2534ee02780be9a6314942c44d1b841604d40d947998d0213522f3c5831f8517862f386e50bc11e4e18783388e6f028c39b821e8eff04742d5c0551fd113fe29285930b6e1622227c107009212ec053432f8cee0cba209c1b3036e04f42c444119ff6212a1f7c607229d0f9e2d186ee87b716f42ef43678826104435f419b881a112a095c3f707de1bba006c12b03360032156c51d0a85068e1ed83e70ddd066e07f8e7903360444770419b87be0c3c868412b825600340d1819b055a3d421b2c30f023e0f9419a42f58a2615ba156c30f1d660f7c17a82971dfa3d748678e0106ce3944156836486cf0f7c18782f5052e3bf48678e011eba3acc0e183658f2e18547aa42f587be0c3c7598d2b063e0bd4728817d1cea07f409483651c0200f403c91570e3e0d8c89d82ad033e0e3468d83cd040e3b6a1b2ce5102fa39d409481fd07be0c3c86785ab1df90bd601f80790e3e44ec75991271cea06046948edb071a431a156c1c1030e3b6a150c247220641cc13e419b83463acc095800d1aee3d44187811d07be060c0c4819b066a39d47288e01059607f4094804522c1066e0c48e51023a0ab476d81bf030639d409481fd00de01ac049804f010e3d640cd8f1306123d6c6cf8f5e834704ac006824b060a068c18782a105ea376c01e8ebf07be34ec03d871f217e35aa17ac2a1061e0bd414b8ea11d7e0f7c86742f585423afc08c830f07be433c750830f060a43e48b942a1861e0a840fb82f51dc2047c73142f5854207dc0fe8365052e113c187830504960f7c1b38ded05ea36721b3c3df054207dc0fe8365052e113c187811f066a0b2c0c0824b060a372c3bf836703863892227c44f1e0e38747704365854207fc0fb830506ca13fc3c98ded1dd600f403c871f211e427437b8eef0c4e154c77344ff86ca13fc15081f5061e0c141f28d5886cb13fc15087991a8a046404981ff03ee036c0fa830f060a1e4c77580711c220d942798eef1dce189c237870921391e660fb81f5061e0c14881871f22e20f9477044ff854207f40fb81f5061e0c141ef91710e3e440c03c803d007e113c27f8dca889f0f7c18790cf1cde060476a42a1860a092c03582a1089e0a5c3cc8e0b1e0e3e4c698811f1dc207043cb86151f01381623d84629a630c3c19e830f07ca3b840e0910906cd1e6669883df061e023c39f87991ad735ac1554d319c0a0f7c18790d91a6207046cec3671ad70b2c19b4d31823e465a227c2a11ad6113a344c4df0fd9113e227831f1c163b843448d311fbd35ae150844f061e0c141f282071ab345c438f9194889f092c182844f05560b2c157838d061e0f7c694833501ca45c41e6871f06c601e4835803d1b950a861878d591ad61c943ba82a1052e44d41e783df1e0e3b8487590ac85430c146b5871f049642fc15582cb0e4a1dd46ce8ee11c32396469882a09c330c3c08c8057017a06f487b4e1180e2084407e4d9d9ad61c7c182824b217e0aac1658119061e0f7c19a4d6b82320c3c881913507be43247834d5987ca352618791349a8b38747834d3b88f23b2a1f5c3eb0ddd1e5e01e84750976) (ReplayFast.packedGroup 6 0x123c2b751b78a2614da8d0c5370a2625ca859c099012a16548de4efd833a25ca4cdc4ff12e5212e4d6899b109646dc463484b93163bf48d083af0692024c04b80950dd2168c50e86c31096248417b83f103d2050481c89529097024c01780950596212c1f081e89dfb42cc49088ef234216942cc8a03144e026404b832f12a6291413282a7091e3bf28e1c53723830d748dfc7b310113a760498097012a373c74d82cf1d3946f628f858ea3430ebc049809522df08c40f750b3875e024c04b809505e20be41f886e903dd266e4cd88ef12a609948595027803e3b0601782709337266c4904d299ffa0d6a4cdc3ad0126025c4a990b304c2227e33f82f88d47024c04b889f133646848b78ec10d4634a41c488ef12a6231c513819d2166098413282f112411a8e8b7889f133646847608df1118e262c5138349033a0e4c3e390270d461b82813c89f133646848b78df1118e262c1a48ec1204e289a8ddc5a90ae146e619e82f08c5f18bc35f51b7833a3b0451351b58d8a254a8d9c097012a0e5c68e8880a3630a9c1cb8659235f20fc3e1485590aa21628d6c093012e02546e98e8f038a38b28d5c2f701da038419e51a98bee1afa8d3ce991131469643186d0a3473b6c32c51a19336227c0af91a311321b241a4836b23421b428d1d1a3113d288e0ce8a22a347468c760815f0d821c5437087b70f8e0e4c0ce91a512e53b0604c80951d814696364836aa3470d241a28926a04f06740af9026a3431c6c436519f9fd60fe2813c393204e1f028cec19d068a397a8cdc02d003e05728cbc19d1cbd46562de85e2a2f30d1481c510581320254292858e9d7f0d143609038946300f403d90e510ad266e4cd86c101d640fc44f815f01da024c04a83cd075e08c44cf81e903de05042cc8a3112de25e48bc897294631b045188943927a25148bc894294631b241a4835d220a0daa50bca170ac228c26efc96f0ac225e24cfc093012a167c11981ee933703ac0769197207e227c04980951336085c1188179030207c437286db143a273c3619036933740fc0de8093012a07a40f7814102fa05ec37285a50b321b6c5018a27143a254c28980990126025c3c887b1100e14e42108423065e29142478e0b1b123d441538870913f024c04a8ddf113e46540be8179133626b436d86e50dce07ba4cdcddf113e46540bc8141207e266c4ab8093012a1b248cd81ef0b32167c4cf89a10a26158475f519b9bbe227c07580ed232f0ebc1e651959bbe227c81f899b0d86255c049809503d2060411989a1232e1b9c36d91951359465e049809503e21b948cb86db1359465e36191958ac243ea8c7c2cb231b03b40708338a2fb1c6442c51798ac2144c417c82f0e213d067a08534a2ef1b047314ddf9bbe45bc6f89175935a255c74cc6c922e137c638186da9bbf03ac0768ddf135a0e241e64ddf92ae1b24495834302fa060c0c080ed005e0254469828b1bbe37c48ba81470386266c6a68e8d1e060a5c74586151d3137c6469892b012636bc69b8de5028e0a5c4cd8de31be218547814ddf9256377c0df91749bbf234c4958093012a45d40a381c51336374469a8f03052e373c30a8ddea2eb0d748b9c7b310da1b426f7c1c31bdd45c636090c4a2df03ac07683cc9d8314942e285909c1b3b040e18e0ca2db0c4c12a828ca2d3016c060516782e214742a185570ab213cc7025163854e21cc8588390a2c3096c12e86bea2b71b9c1aa86bf04ba0e928abc24d051938162038e04866b047c1f88334a2a7189c22a5151895612c42cb8918a29f024427287eca29717442da514782320b840605145841a0e840d95141823e44fe10380fca27b047c895c20901f93e0e23a8f82a24f0c2c19c5123849e0b0288dc207061e0f941e651198a2615c2884c4590071439e03890e6a203432c07e8095074943fe25b84b51b7543ee43a86d2a1f30cac7ef50f78d421c6443450f39ab21142875c6750cf212a2874c56910261ca2873c0750ab5437627a86f8a1b700f425b80a4a1b315b424950d3861e0f32868c6c31fbd1d6e026875aa197025c18a80fca193403c7f090ab8cf219ba84bc3190515424629985668e8b11dc299874500f5421609d839f2103171482c507f824a04a46d647458e8a053283dc5bd0aad176e2ed81e3048541de09d9058a0e71f341e9506b80d241ea801c12503863fde0fe915b0eba067a7f7c06100713fa630086be9f5f0ccc1d6868101660bda7d6c2ff04920b341554fab81f603a41468023010d3d5e2768f569f3f08341d0831507993e561d0901e867f04640604337867e039c19b4f91a0461f3a7c7c5a5017607ca7c4c59f0bc53de62cd85429eef04bc0d94f758c9e1b627b8c5430d7218627b7c51f0a853d7e36188589eb71c0c7acc3890db53d5e20784629eab1db40e64f4d8d8a21623f8c7f109793d1602d84c30812112a7a1c3430f660d6a7a0c80710f13cee2ca851f0a893ce628f85489e2b022c0478ee09e2721cc41a865a9e0f10f4781c51d0a8d3bde38285de9ddf216441f865c9ddb1ae430d861900c2102c2254eeb8a3a1512773c4430c3d3b3e15d900c9d7f284c29b4e7d8bf219b2736c5970942162251fc59914551fc641a87f0947705c42ab4a2b835e162a510c5fd0071284e403886b0d9d27a640c882f900a14da416c82d105e1e9c474c8030a6e)) (q (ReplayFast.packedGroup 6 0xec47c751c3824a41aa8dac6fb0db146ce07980e3067946b62cc86eea34f46fc3c84f0185320a5c78051a192ba09e44f3519b8cfe18828cbc07500e646562fb8644a3230f7c36e518f8e4a1f9c2378451001201ea384c70904fd45d682183d2a2df1ae435e825ea20b0ff42348450a1030c2413f507b8a1e46443fd50559ffe118a81cc4f508c540262ff86749fb71a4c2ff86409ea3130c78cc4090951160e2c190589dfb0ee48404efba0a60a2a779c3ab1fb53b4e2b681a49d7b045c0e980bc9d47149c20b86be9d3f16147f04e9d822a021a725c44900ba187a706c2370da937c652086be9bbf0ec40f78d6b1aff04bc82c4a4189e2199420b84aa91ef1bf46ad919502f223da511c22b1f11206e41f881a942f01cc146802f01f927fe40a81ca93370e9c377498b8a3a1afa4c1c705201125fe35686af238525e635786d092df081c86549678dd61ba40f781ed00ae0302446c5f7111925862fc82b50cdd250e34285ed0cad249e1d8868101760bda48bc431088200e2487c05b018923be04c80971afd233e130884b8d8a3a721a5c84b1be203b41a5809d075a212c07780990126025c197867f0d3a0bdc17c831f04c2233a474cf1b1e5e195479b48cf81da00bc14588cf1482262c4778a4504f21a1479b48cf92fe1b4443188690f561e3c857892712963ecc46748d38bee1a1e22e864489231b14694409d813a0d2e1a59174869b1b0443a409f9ea6383c1678f6a813b212c1a687050db60d346f9809f013a212c49088c7092216743438ed3144d1a1e4908df3118e0d240ce88f3235a2912248c093012a280c0508e9b0d0e289a1a6c09f069202744258099012e0d2c490834d2166289c2488a0311e623a45224687833a375a248c099012616842488a450cf2134a248c921236a458a1a6c09d0696248404f8349143a1b0c1a684910d0e458c522488d8c961862442c6cb0bda3f4a343c099012e19e433985eb0bfe3f4c3658a408923026404a85110a263864513434d813a0d2c51c850914050d2e381884b0db504ae04c80950b32163204fc09d109637c44c5409d90961a8c04c888d0256234c74c889912f2243c4cd896f0d8206742898873205620d470f857109ca067444280930112025c04a88f313060a9c2488dd31cca46cc04e809f04021acc1a6834b0cb21c2c3438738921f42cc4b9819d0132024c00f8097012a3ab46eb82a701420b444c189671c963a7a47bc51d20f523ce04c8097065d234e6f9897911a623ca474c2a7091e3d42469c6c91be60ebc04980950b4607c40a0894522e61e42095c093012a04ac47488f7075e234a47bc12b234d23a647488f70b9e23ca483c5a509a523de47486c90d82244c45648f386921b040498095075e08c40f781e90b32050481c894291d3173c3608093012a22641d788e91bbe25bc43c8807046207bc0f4859902824682474c3af01260254469c5a322dd04ae44686c110961a8c04b809511a623a44b786e121661db44b9819d0a3a23cc0958eb5054e260a095c51d0126025c04a8ddd1d6a028416782d112ce3af475185a120aa19e40958feb032923ce2b2896120aa259c05081cd0396050410b819091d3212c44686c90b9e1b0404c80970e2a218c367856511e60cbc47448f38692458a474c1bd0126025450b89eb21661474511905513fe375a469c84b0ac2024c04a8e0d11d1223642588f711a6243c483888d0d92024c016801f012a38fc48b88f302ba051c11f8e419c8238c40e08db89d37164c7694e3f8d82244e2b08e62920f1b241d78df3122e241c2898e9b0b32244a483c5610132024c04a86cf10c61e9c29b8535028207c42d28907097612d470548d391ee024c04a90b3122638fc46988f71d7f0d24364819d231d38fe859891306921b042d191971119234e44683af02ae07c2425c3891096234c71f8e9911ed3a6e04c80950a22144c2c78912905b20b42ec4e3f87be0eb44abc093012e19fc17b48d986860d72469c3891096236446989569be70ebc04980951d7d375636486d091a7234c364892b04ca35961a1904a9ab7166c77549ff814227fa4cfd023215d238671d81c11b6123661c4884b0126025c04a899f1baa44146ad888907c238fc8cd90b30b42238446c819d0142374a6adc02f0596007c1388d6501da00bc1458097012a3a6c77983df1ab63bea6b2c0ed005e0a2c16580e1012e09946f98efd1aca0a6c19c8f189dfb025c1ef8efc9be7062c0c48e3f1125356e14c8d5b031637ca7aacf550dc144161538dd50712212c04c8097220a0cbc4c186c90692463e8e58392a20b267c15386e90132025c88286710d2245c44bfc6c90d8e25fa882c6c11306288c36485950b26285c7314efd852e0a546b84e9d9ffa42ba6eac3891096267c74e8dd49be7025c77d8df30652222274ed10522e21b2477e88989bab0b2c00f802f239a463c6ea82711d39473607682cb01c2024c04b80951ba6409c74d82d306723aaa6eac093012a0b441668dd4a35b0a9c8d94ed3813202542dd858c9c7f025c8d68ed30382070c71f4ed3a35a024c04b8db5037e379a6f9c093012e37cc0e08ed2a3971f048e4c8030da1288e51188be9d7f167c11c81ee91d31b042b088790e22201c474499f875e024c04a8231133e07a40f7814102ae166475f89438d82250a8e3c343238b0d743628ffca37b) (q (ReplayFast.packedGroup 6 0x364c07880e304860cd41f5906b01e201bc8fd806508ce364c1f080e304860784232820103fa25d46aa86f503ae40fc1ec40f380e601bc6b680f306023f9c6c043eb80de14342838107022627dc69e8d81115e132c1f543358116023469e81d31aa9078626e807300de35b407980f1005207840ea83b1075634f46aa82c10116041c6bc830507c64482172c1f90543049485b41eb840242da032c06500ea3e2c172806500ea282c0f584791ee507ae2328a3505ca238c032803f00ea038c00e810b1a8e04946a88d691e7a0a6418081eb0e4241bc3bc86151e1a091c1508363066a1324265826b059602f40f086ef07ea1b5a19ac0e30056007405f844b037a0cd26b4c07523d5354603a8d5123d5355e79d844a9aa300fc03a8f3d053207ac39087790c2a3c346a884791c29354612382d304d5351e03a807108f23a0a51ac06500ea28d269cc32b07ad28d623c8f9c94170fc48d948af81e2038c2d2915e87db078437743358a5e0532177c72d01450bae2d288ae85cb3ba4471406580ea01bc4718d8700ca3662055c1c502060292032c06f00ea119407880e300560074177852f0abe14cc2b18d910896019477480ab0b3a090c1c48a34815747a405586ef07ea3fcc2ee90e6815701bc03a83ed23f202ac8638d50815701bc03a80711a8e049485b874f0e5a00ac00e844b096601cc6b480e3011a02ac69c8f45017a365c17282eb09b635f46b8811320f902ae0229003038602ac1c682cb0765019623282ef0a5e00ac00e807500de14cc6c8844b096647a42b1855f00e2351c092814101e606f42d28a0b1a7201140328d9b1aa207c40fe83b1216e1d3c39680a5020a0cd2032c06f00ea34e40a08d5703e6040c0324d9b83aa1bbc902807500de366c2ee8d75908a28d2505c4650056007422585a523d201cc03a806f1ad201c46a38f450176365c04884db07d635f4180811320d607e40fe8d571d7a3542177c06f00ea01c40a080f1004e282c6ba8d3905de35440da81d3031d0bbe03780750282282c6ba8d3908ca038c00e82ef017e02f477490cf23fe1a0403a80710ab64784502819d132e0ea437783f50bba3fca8ffc07500de13242398d90a19f47844544ee980de01c46afc141031d0bbe037807500e2351c09281fd216e1d3c8378d751a7205040de814d009a012c6c88d5f05de063a485c5a31dd50bbe07182ef00de01d4079802b003a078c0f086ef07ea433c6be8eeb23fe112c05d890a9aeb01bc03a80711a8e04946ba8d5103fa3ba48fe4d75808a01bc03a80711a8e049407980f1004e06d482c81bd029a1d0c3a3909b0e5e42dc06581f90742028c6ab8d7505960b3c19ac3351af9282e03a80711e76156c2db88451416159450c51fd808a070c0a650c781e2009c86351f980de01d40388d4701e2009c0fe8d51218f07541cd81b290cf00ac00e859b23f90f668f486ee80cb01bc03a80711a8e07e407980f100ca47e410f87730ee21c3c846886706c60f641e6838d0736431c6a851f980ea01bc0e28d3901e2038c03a806f004e00740de81bf23f202f23a6c1c50e99486635c8548a42f16842a54d7186020c146b8521585a6029a909c5f70c31443e2d887c90ead0fce88787e687d746cc1f983eaa42321b436a520f854e3ee2906c07500e21ae42ae520b8f660d82904d0b70eae1f242da52078d7a1572902c5a921cd480e0858299060248063f6906b0e3e001403c51fb80ea47ec7c5c46f08f23e2a43fc24b10fd4276182909ca3ff0cac4da51fd8b3a112a8fdc07500de361c2368d8aa3f335441d481b2a3ef14747bc51f583f208928f9d17311b1238e47191f18b7a439a8f4c02b003a19f422548e3a39a238c2858845146a01bc505856323e247a42338d92a3d3142c4228a351416158c20d91e90da947c623788e38a16211451a807500de238c8e68a0b0ac647be6cc8f9d88ea3e728f6c5a10559238e28591cd108a28d403a806f1416158c4718f3ca3a71abc1ae48e39b3247ac30a88e31e193cf603a807323a63cf2786c4791e1947ae23c8fa6a3d3218c3d3853a91c70a5c47151e78fce428c80290a5001e42da8f2c5f70c35478e35c85589b07360c6b74e938ca217dc30f4deba3c63a4c0e18deaa3c707140df8dd8a3c314743bd51df894219b26a6c6810176135a6a0c403092534fe0fe907c9a6f218c3d5835a9a6b34d46a08d33038234fa69acd351a6e070c6a64d35838a06fc69a51dd9efe361a6e5c019000e372a8e7c4270fb61c827bfc46f08ea3dfa7d2c71f0fc211426f6cded01491b7e1c286de9b4b19fc377497580ea01bc6d2846f1f492116422915907120e1c37d86d912ea238c327850b11ad25d603a8073239e477423789751e794776039806f12ea35b28e7c0f301c601cc4ba864f135e0cf41968f26908b473c7ad884523af0e1c8ac484580ea01bc8eb8844a3ab0d0c6b04845908a47528d0c32d07ad211603a806f12ea21144ae8279232e279a4bac6492342142c4ba51d5a3aa01d403791d70d86474c4d789e30bae476e19691d9a06a0f5a235c3fd08d5475603a806f23aa475e3278488a3ab474c8e689d6a3a701d4039806f08da11e46b451d186863f4a8e7c6fb0db2238c8e7864f11ad473e2af91cd11b54686324864f2341473603a80710a3a15624bac97504f228a28e5c7db0849360e14a8d829f1f) (ReplayFast.packedGroup 6 0xa61d58597093206bc789858b0d721af4808861f062a130c16181ef251e00a44b752918b0e1afa7a0c6c31e814a3e058822f03dd4a3610b83d6a5171b1c36845e3847e178a944c34306b53c4e2cc83ab1e25482e90586e0a50f028425e4f439e861b82942c0a110f21fd425e52838ac24a060a3897ea4ff016405f527d868649d293dc21b206d46462b0897f92fe464293cc8791ffa0d7440386b50a7149de04d82f8a4eb09841ad52738a5a06c42c54e638d8a398a7f4c34f1fd149c620784ed095540a68148e1ea483403410681b4a02f2b4465b821b24813b761968edc8d9f176480b86cea4df40a42ba51338132150c2a28409226549b601a84b093df01944f749af80ca26ba935ce930c4149a636086c5129d499e18582c8a4cb00cc01a82c901f612c292ac0f701f249528e4c1991cf103d68e48842805700ac07a52638a4e00e2930c835109d497e11480fca4bb387c0a0819903e103d607a84b0a4b71bfc37c51a58bda1b1c42d91a4a4b317dc32351798d8a45e27e5c4f1062e4952352cfcb0d4a1a9c32e881b0ae93f2e4398eef20563f2a92bcfd51c3d49561648037096139a63638e691285494e2948038a4a305c42ad524f8ac2158c66c524d82da00e2925c8651681492621d888ca48f082c09a81b4a48b098430f51918d9e218c3d587a72321490e32383c3051534de69b86d4a4830f0c62a923f8f5a236291ec8630da9474e38a871110c6408c8e986d0a44b3a8c25852138c92484a7b4c6cb24493b7676e85d51ed148ee2f68eeea467051c919523980720d5c91bc5290d7d40b62898e1f205a14d291ac529027d48ce10d923191b23e441eb4f839f06362a917c45d1bb948b61a18884a07739e481d90aea45710ec30f4237846e1b4a914c447244f09bc30f52259072210a911c6c10d862fca910c20301f9487e81188d8a43b111c26b521b80c20bea499c065126548562af8561156947fe2af856119b947f6185833ca3f740941b048a580ca22924ebc06513ad47e610d81c8a3d7095418982c8a3d304bc0ae51b38406090a8c8c5370d6a0d728c7c6c3028e3d528bdc8750da9457e68d855ca2a7157c2b08bdea0f7043483d4ddf8b3e377a39bc1030e6d141e0818506a29704348c751418a4a28ea890c109043d43ae26f914aa19f085484248af8cf622ba863c12723f9430602392149da707fc769508184663e2283ec4eb22a5140608385008bb708242ed501d861e45027fbc1291fed36760228d9c8f2f041c3cb4871807a21c27cec5991f393cf612b8f3c9a8f136c6a35003841e0fd2055c045015535362d28d4c92c319ec4b049498b32252242fc11d10bd215e08088569fcf189c45c4e7d8cee39f26b6c20f1ad93a760278e9c8bcf083c2f34fd186263f42515c4ad095600dc20a8a2b058d1c2631387089f971ac42ba4f9d835e16327c5c6eb0dd23c4e0d789c78b16246e35e83a4920b02340478e788b7713dc18b80fc8aef1b8c37483850aee246c2dd8509219a24122c1c5831e29246e4e385bb0b063c5448d49c78b7619dc4e3494d8dc61be248dc67f0cee246a482c677145d196e11c8f888b7715dc48286c50122023c4a6865b0cba1a0c35886e30df216a433f8fd9122214242dd89149db7192436c4995849a0a2a4a6c6c51db524163628091011e3c4c045808f1f961a7c16c45778d8a0244045808f0cee19fc33e89fd120a3b6c32e86b30aee1e967e582d88aef0cac4d891630aed160e3d286c50dc115de1dc8994870b0e1433f88f1065223321c2c3850cee25321c2c577070a22e22bbc5831082214434286a0870b0e1433f88f0870b15dc4a883851eef192436e45838aee254404889431172192433f86dd070a23c22bbc6e3011a024433b894d0b06210c42388411006207442886d10d421ab434186f90b8a16a42bb89408b070244045808f0cba1aac33f86d10b0623c21c2c0910116023c1c2895105b21e7c3cd8803106a1b44355865c8b07218c3ce82d8870b0b2c045808f1eee0e142c188490f4a0b622c1c6530dc60234048808f0cb6250c32e8683117217ac32486f92322190c10a83b9077a28d414590531d5600cc2c14f778116023c49782d90f421f441e84f73861a0a4239dc73b0006004c8794f3d86e20a3a786c24d051d3bf600984509cd339a43674ebd8bf219dc30d4e97a1d619ba741c6bd0701385638f807a9bdf014c8604dcb89e20c5c334869c8e13372c3844ddd8a4a17142aa4d9b8b8a24626ccc05d02b9365e7c98f9b0caa3d4a1ecc3d91bde3a5a6c3c59b0a89360608f85e09afb17dc3204d79823a0cf26b8c3a505be4042505c03d141535b609e85829a77045469d4d698a3e162a6aac20f1eed354635f840d1a97180c01c4d4787fe12d42494d3d8c6640e251ac2552039282e080917a93ef04f42c3905892eb08341d0831506ea04d41e690590a4a3bf42aa48e38cf2181424f866c915f0aec1794867a1461142079c6272101019603280f308de01c4037846d1a951d360e980be8daf074c0da450d8a2614d2283c0450e990fd62c281b483c307e40f043eb84e2187a1edc3631f3d03ce032846f01e50f660e281bf1bb903ce032846d11c60504038806f01e6063a19ac6fd0bd10786087906a81e701bc03280f308ca119c6c9886703af1bf41ed40f3a3f6019407988e3024a01bc26e83e108ce))))) (q (q (q (ReplayFast.packedGroup 6 0x387c8e2835b1fb23f4c093814904c607fc2f9801a9c4b40fc8088e25199a140c6734e259c4a1b1438a8863209615946ea8c24a09734442818c249c4b30c47128cb8a0231b146818c3d1f0f1b248624a139426143200dc19f2132006a7a0c6c510f2201c6888c35185242846224edd9faa446269bd2f320224adc30f80230dd23072694ccf325da34347e28d14983b07b40f8811701812ade2898fc49293008c01b844a87d71ab47a041a98ca21862014c029005717144a440298cfa00ac21d83eb17361bfc1d585a5207e02dc26b8093078634a430f8261066e368c1c5819903a61bd4266848d005206a45788bd11dba2ffa0d4d21d255500a633e802b087616945cd83eb016e135c0498d290c3e0eac6d184cd0de61bd40e981d903320f0c61b82610dfe40fc36081a9005221d494740298d8212341c5833700523e1c55b85610a6621cc8e2883525192ade69b86d50686218c40188171082387c60e8ab716b13e1e7b1869f1f0d06a61c5833708c206a45738bc71dba2fb2694c5fd25b61bd490641a98c3e09840d4904a805700ac9788bdf0a162ffa015cd290b4a00ac6cd83c325e2497420d92faa4bb0eac361871120464bcc33e925d0c3d4bf61958716805706bc01583c3083640fc69492f125f6454c9518bf8a5f71b0c388902325f63d0495186b5167248c45cb52fb8d861c4481192f906864bf41ad855f164209945be52f19a520f0c81f917b0ac23a64974517b8d8645ea694d03f25f634a45f6850b17a934a60d486c125ba4bc469441a98d5e45c2015c1af0cfa169401581a8a43b1b0c3888873204640ac70f92891891118636486c7187d06a605b867d0352186431085fd04e106a605b81a9075616945cd867d0ca23a4c1388355049a0f1437984d724b202c42309100816f169433e80b7243948b63628c4f1a264bb49168d14a5fb0d0c3628b3d173a099469452fb9a06142c66652f786520b5a978d2f10aca4bda97ccc4f0abe30ba97bcb1d04ca2dd297ac3430d920da2979c6bb0bfa4ada975d2eb19414bc6596826517114bbe19383d0a557310c6538b3125562e3a976cd0d0a26340a8a9d15317be2ffc2af8bf2a2a74bb48a9856517a94bb65ec856317d94bae2b28c8aa5d330f42b18c28a5cf024c04c84d2805700ac26643eb806e00942fd83ea97a714242858bd2a5cb12b4971c4ef09e24b22970c5ed0d0a196296fcbf517ca3f145fe52dd8d8245ea96dc3ab25b200e40d592b6a5b30d541ab8038a5af025404981f0a5ab17f412f4c1d983e250c60e52cf86160b0a966c14d20e2087a959c87320563f12946c6b30686195c3428c4aa4e733cc2828cdaa4bb0984808834106b549261ad82651665490e1a18b25246309941ad515b83323f12816d2750c3933962d182ac98a317dc95a4c378cfa49225cdc67d1de52b2e93a861e957f3fec1384ab786560eac3cf87cf05ba026c94681f29567051c9054913a56645da014d2731226102401483b915962acc2558ce509e24b2455b9283186e32da559c3b908762afc3628ab31ffa051c46c850b078630b2559c50b15652b2e3628d011596051c7fe88d907863132014c913081249cc5cd802918a1405e62a8b4112ff099494440298756106c246867d097e10ec2618ef300521bec1e1901723fe25fc9518d0e92ff25fc0a081f1033240b42858cd2a02f332c6838c411c4b1594688c6c91cc52e6e489840924e61b145cd8c5099631f341eb4c51929212ba5cdcd010756106c246867d097e130c0148d0b0a261c4443988052056497429c4913a4e6244c1dc8b9b18a249c46728cb1250630dc6888cb6986f051c9388c371742344696484f1255212aa61bc21b065648c41e18509186d32c65cd8c51156f142455b4c51877219f47128abf25a62b440a39016957f2e3455f8ca506564b325cdcd011596051c5cd92711bba4aa42574b9b8d8a19f47128d1512fe493c9248d1114571b1c8624913a4e60eac4898599035e162c35c86bd2022187c33e8a2a92270ee4362900f173632c425684af01f613c401b841724860f0c9648913174243e465b49138d8a339448986c70d923142672c50919c932c62d283ab0cfa1bbc7128b9b07721b142468cb11a1e341c3888873204640ac70f8199259e456c95b86bb069e187c93e8c54996332c4969c56125a31b148bd4cb18d8a2e3487c8ca497370ee43628b9b21f232c2967c6b90d7a105480884af0cfa187a966c21b0d8a4762963c03906aa3542939d2c70b2a147c9398f6f0886102422484ab1ffe4b2e1aa85fd0d7d3dbe2ca8f6ea42710242574e25a4263892964c6fb0df1389637d86f9078a3892963d00f258b14742aa52c38dca1be2960c0570179176610d85d8a57f050477552bd82823cea95dc2651f654ae630186bea56f0e9418a82c2a56b0d3c4c552b38d5e34da823c76b208d4ac62ca851f00c201742a44f438d8a3d0a957c3271fbd4ab636287148e2f1c5c36852ab864e4752954c4150aa9413e2d2904ea53f1ecc94f52a78d863f52952c2170bc14a8e2898f40a543408c94fc6af06b54a7614f82f8a537070c25e52998142073a7c5c341074928ae3748f8b145613c44a651c1a38214ea861c02321852cbe1328b2ea52f20ac430439b8736366a94ac3430d961ada949c6c717614a3e36886d50d8e28862b08bfa8933188430d84471441) (ReplayFast.packedGroup 6 0x338638085bd210127a628989e90ae133063f787f89037206c7e24c9b8d7e18063008d4a97cf158496e4be19baa2eba5e2d0d50a1d2ece87c8cac973740ac88c4b8d8b961be25c1d1bf0a712dfe95f91c496e706640f64b698e2a1f3469c4b498e721fbc6a34b2f870e1b6a3d2c32b0f492c8e36290f8885310a41e84b178bda1b2c3428b0f84f218aa56dc43919c928f62e5845b0ab5146e40d8656805718640308270803700ac00d40298c9e46d200dc02917361bec00d44298e321f42014d03f085200a428d8bed0d863d6c5a690f91795146e7ad851a946714245f3451b8a361b0c2848bc521f22d2207ac6c701ea250a509c32d16cd283624684cc9413149c22c841893e30cac1948b1293db13bc256498586521a824b4c5270d7d256e83787e292370cac42a4429877210a2484c32d15b51e2e02d81f0885300a421483c30df62e6c8da864f0c92242436287150f16246c2848b69182a326c587826506523eca48dc71510a2142448d850b16e5246e19586a10a161a1465f49098a12142c660484f922e186241cc3870db91ade1a092748b5b0cac350442980521bec7ac8429005114d6220861c885346d41e186fb17361b1432786490a6a1c543c585ad08521c5442886a10a0a1a1466b45ad970630d42d68b25257633ba343c82b109d16b65c18329164914d6678864f0a0a3362214c42916de0cb456e442986560ca458a44238c96190a1b6c5250d7d012e27784aa805300ac00dc0290036012c5f1850917e9012e00d804b00522fa42848bfe809700a400d903f2446108c025903f06da146c29a8fd50756123c2b085131c3e15bc0cc85a9078639a421490fb176114d62b090fb07862ea228dc50917c1099e2fb826686db40fc5f8856121f60f0c5d9404ba07e0eac5f6851317fa2f94247887910e63f6440e88350b524b7c0cc92f307860db428d842917f5006e01484230036012c3628b970e22408c1e18c492512107e1328b38854b1904131c31b0515067e22e848880971b140258513033e14d413183c30e0e1b143889023170a30e41a192311651098e81f804b0a6a144c3628879103a0eac6798d291fb206642d483c3085248b20cfc04b0a261b1443c881d100e0eac9518537083605040a281490a6a1a1c1e18263033e2e145af8fc51fb222140cc85a908522e7a0cfc6c510f22074289841b04c61c4481183ab037a0e3415288850d6e3f1420f8fd9033202342d485ad033e1d7441c864b232e223437186e90df207b40f886990d360f1c70e4839947a256a35bccf50bee192c81642a58a2621e440e83ab037a0e3461c898513123f1420f848f1fb206642d485ad0852067c629875d24760a94386426386820d0c131915b18711a1e20d85130d8a40fc388902310f220740de838d19e628dc5198b9d1a52107c7ec819903fe098c0cf834106b6412c3ae45358d8a1c448118ba10786405a025d03f1a061424673401b8036012c96985348beb093c9674535a07e1b145c3871120460f0c61d834306b60994595404b8d8a2e443889023078631141a19248803700a4211804b25a6006a28cc5f70c39098e1d58d368037146428986c5075621e4439881d106a098c2478fd91f8a16a40cc92f307860db428d801b08522e621b6c6ab0d921b1c32b8c4b0d06192c133c45d0c81006e3628879103a144c7e2808d03323f642d4848f0e22408c43987b5075606f41c68ff70a3614d41a18fd306b647141b685f504ce01ac00d45358852312a28dc5ed24761adc14f8f8a84c71b14388902317060f0c13145198d8a1c4440183c31baa3132214d2f30c9611743228555146a246a131d2431869012e81f81bd04c610a41e185350772123c362871120460e34343890d12122d5c1a186c92512471402588390d62146428d8eef029a092458b48398d8a1c44811928900960d0c43c881d23a217d400d46878d8a1c444018dd5091e4b44362896912da305c34387078ba23f62343c6c50e2a1f34388902310f2207435886b51dde47141ad82a504ce0b3434385d307ad1a1e2b9856f024e146469045f38bee192c34345358d8a2e3462083430e22408c597835a885340fc3628b7f0e22408c1e18c3106860d6c1328b2284c740fc3628465037a0e345068a0917123404670848f10f21c443fa881d20460f0c61e83430d920d741ad826704c6006c35885190a363bbc38382d10fb210a425e401b9fb220e47e281ff0be6049c00d44238052108c81f83c30a6a27b45f4850317bd27b62118029207e0f0c29a9153244627b428190fb174d27b687d8ba88a6b454c5f28bd9175e2ffc5f68a1317e9108e1e18029071a06f481f8e251e82108c29a8cd50a0633b229ac6c50dc21ecc43c881d100e1c543e681bd0a2614d44f691ff0abe3f645be85d3077234e464a49ed8a261b141c68537254605140a48421083e30bc4f889ed16fa33747ec8fc50b5a067c3ae895b8e1a098c94445359f62330a211c6c50ac24044211871510c61b4c2b086c5184e21e421088070a6a1ab47314423a022144c2b086c5071a1c5495188790dc2344443184230842107c403881d0f66257c4ad8c2d16aa14dc7e28fd9028a16b40cf875d1f76412e131870ca0231584688850b1845284e21086c914253d0693986c50dc21ecc43c881d1e82158c92792e9197a333c5bc89e113ca123c1a186c90a26)) (q (ReplayFast.packedGroup 6 0x4f747488de8a7cf0b4c00c80090f024f963bc826aa7c719f431053e1825e04cc2c553df8b4615229eec1c51bd14f6e0e281bf1ba13ae6047808d1d71425e126837f212d1c262758708a39f010c1ff84b9239e4f66080807ca7af0c5c1644e478d96390e13c8a288e3b1c747dc4e3d8d861c52719ce331b7938ae7158db29c6f370471b81c11c8d38ce72181c11c6538ae71581c11c7937a66f481bf1bad3a460e18e90a7ab010403d53d386323bea9e8d05305194f3e1d781eea79b458416053cb89de161478c53c9841a0e8420953c789de3c629e2c2550c6a0a329e1c5b102464f062b581b4a77f458480f53bd842e0cd29ddc7251022159a9dcc40309c6114a9dbc03d00f54ed62cd85e8a7670d241c953b180c210dc01c53af811e02346e95081806e00d484053ad8fbe1cd29d5c05304e24ea633f8618a30f04448c353a78bee192430d431384aa0c4c14553a58a3a155a3acc46d0eb14e5e9cb858f0b1618749d1c40900954da633b9368a743128470c539f86360a429cec5951b354e6e11f9344a73305c40ca53978d72162c2c7841700954e5637c93938b8a4e4627784a8a71f1af42ab538d8a5215629c5c06125fd4e2638086d8a70f171492153858c4e3e32159c2bd0566006a1f6c1e307d94e0e0ec81b4a217019c8855381a0a60a3a465c09701260bc4465537f8c6e38129bec03f024e06fc08481a1263a01ea9bdc20105414de62749104a6ef1374882537589c6100c2285373824e07dc0d05371858a0b0412e866ca243174c0fd9120a6df04d48014745807e1d121f4c3e907ba1bba9b6c3fd08d24dae2998424a6d317e4337535da6ba1f326b4c5951ad14d9e085807ca6cb10f433f888ca6c71c9403d53618bfe27ea9afc66909554d763df9358a6b7051c46c5359868a0e4a9abc41b09094d562d19020a6a71efc1c946cf8ac21b3a8cbc07500e214942e2855c9aeb1aec1c04a2986920da24f1ca2900ca278c3259197145335d451493518d8e45c29a7c67f269b486430f49fb8cf627ea9a5c6c70e2d4d2621e888ca63318fc924514b89ba452a3ccc0bb0f31196e382865aa4531a049144fcb8cd23f2a773c67d1dcd22be1d488aea183041486045db822e176a6cec1031b39460e37d9182a62b164c98a4e638b32398a8f3c67f263140663808b2e89a301a48f344cf89a21ba426740f38c4e406407950f388ea010c03d47858f0a1c9403c800704fd058e8a5846f200a058c00b800521e54d1e0468d3e86630ccc19880fc91ef166c47b53458b7a17829a1c19d0ae14d06362933f865a3f7a99ec1470f214cde99b9138a677017c2255337a66e1bdc2f053378b7a1bf499b85dea04b40943c853398482493a99bc23f0b3631043618217206e307a99ac3112279493e1df83bd01f934069278ccb0aca3402999c2fb05f20cc416453318cde3f44323532fa60e0ce2996c09301321352995c175265315647be8556a64f497491b416b82d60e02992c11501814c8e2fd84370c314c863518194a63f188430d85fb08954c7684687209ad70ebc11c8d6aa5b7144c29c515ba5b6456a98dc5a302ae4b5a98cc5fd04da186a897c14f225d4c5e4eb80650ac2278a16bc2a705ad4c562db8918a6273c2c70782d11ea54c4622184d6a61f10dc2908548a61b0a7c27c530b812a025c1d252ff81324bfa984d25d06d9398e0d68e62a60f0c2c188866ea60b0a9c1c852758bf2186c93a930380c21862280c0490a0100ae35d825100554c0610690589c3700cc70d52ff881200e2632cc6518d2158c63a4c658ac2319297dcb2d04f233fa97cd0b7001e1fb2926c18f00e24932979c31505914bc69468b50a5d319541554415882a12a209cc0710272498a96dd2e90aca4b6a976c7ad06b5488e3629222a5d72f4458c826516e14b7e18c828c9efb13cc2314ef19de2369c7be8e8910ba3d1a808c5990a5a06b4808804b0b1d40462cc90110b1612ac0d68ffea5b730946148561185d4b4e5908b310abe2cf2850d25d0d7d3c0601f807a9abb42846ae8f011de94b461a29162a59f099414e4c658aca319295dc265215d4aae09c86bea51f08542ad528d97820a9c6014b7596f215845ba52758bf219cc877861aa4bb0d4492e527396fa2e742af8b8ea4bf05b40c651a58d824692921c5252021428692190a0a4bb0d4c01c524986360a32901c06b2405490e14d82951acd48ee6c68f6b245b0a6479a521d922e483629483530d7d47fe2d18fbd0072054c2a251d183e607c41149058a30302ec483515ba5f2310a87dd0fb192a329c2af8cb2a1f74bac2b18561191d428678f8f011af542061ac840c8e7701b439d504b82624602816c13d0d7d405e117925e8f3316943cc50118b3216227fbc52708313f561a28343181d171e2e3858a9fa71afc09b85589f8b2cf413c8d129f7702bc0f74ddf845603f40578dde9cc714b42c549c7876217e433d82bb0cde398c0d785990dee271a731c5f90cf60aec337867309e2398c2548fe10dee4aa27c5d0791f653d6636288549e830ec47124e6997a20cb45784e63877217e433d82bb0ce6026433783b1017616949148927093e0be4188826d067a038c08f8039035607ba712c59f20cd352e33d859f130534de1d880af06660bda694c01b19e3167c6784d2185a6282a688c5df0bd217041154cf184660cd2677c6832271) (q (ReplayFast.packedGroup 6 0x36eca5893771b7952c623285d7294252c46e184df03f652ce28784b3295e3f82a58cdc508d611942eb8217294213d403a831f08fe18cc7028d33024236ec87987290ffe4f0ca4cc0991b3d4f0ea508dbf28c6136c287508389ea07d41889491003e217c6e24741a8fa36bc03781f50e8236dc08e94991b891d06035809103f6137c2eb94a103ea0c0484187411a7e41ac0de87c9278636b2a57c56b0b6152ae3118454a5d30c1c97449d189a21142313d4ab1b8a043e012885f1b6e4f14a3e8daf021e103c6df8091080e36ec267946309b637042eb84730a1e27443fb86270fd952ae7be94ab290236caa56c1f505fa0c0ca5654ab89e6154c6d5854d1efa07d4a5594a11b8a18cc43d8dc706124d1c8428daca95b52446db54ab89c2371c69e8dc4a1d711e46e0507fa1e636ea0fac1f50422083410a8dab20fe370c6e090b70eae1f2487554a1821a0444a5054a9a8fa36baa53cdbb1c0a3712a52c5d50b6900562338014a9474584164410b821e042ca50cdaf28fa34caa4fc63705194a3e108928ea93b1d5c3f5845487e70fcc9bc433985be0ce2885c10d2215081608f8204a937136c1ff8494a20b13743fd90a32209114e2018452a9330c7469e84f5006203f23a9c00f00221d4a822d045050525d626e84df12ea36f2a45c20103f636ac6d7817f291634caa4bd4771f6e18d46e252f98c7a1afa7f1c0531b620a546db94711b7204740c58daf1b8a01ac02a8dbb004a34f46e383091b5607e46e081111fc611cc2eb84e11b7e13b49a38dad25f2143c2598e9f1b06155a97cc7fb0fee1c3c97c4fe389b60244088847f0b56021c6dd90ff004a34f46e394951b6601ac1848db9030637046d585d708e607e47f1549588fe18dc7d58462a927007c04c80e11b7e3714043847f291a36f2a48c06f023a03f27f7c40d1fdd5236a3d811100da136c048948d1b6e4f14a2390a503f6523e2a78dc28f0f1e1c112548d8efe43fc08884db1b821d64a2387faa78b0bf417f8301060636d46d993c51b8d522ea3d8db702260a6c020807d0e3e1f84a448dc709e24dd46df54898d3e36daa43c3df1b7152162708dc6a90711fc6e254818c6e37121f8d0d707e236e2a3fc10d00f951f60c58db8a8f711b46e0547989d61152861d0c3010d51de1b98db8a8eb11f471b487f811e21faa39c36327a736d47cf8dac8e13044c184829908de1c226acc585201d189e0fc862692eb154c6e146278aa636aa079c0f328e5153e37b846b8d3e371a079c1f703f636b46e1854f01e64f4c6d940f38aa625d46da8dbd030634cc6e0847101e61bdc6e340f381e641f40048d5881e713ac313824b011e0c24038806b01e6114c14b90a30fd636c43949475214a0604235807b1b5e36ec01d81f703f636b46e18095026a153c7fd90cf081a00e2a3ac10928e706046d75471830636e2a37c47b1a794bbe1d880af03e539069778f912461364e233846f1b252e665cc8561171537a66f48e40a8db1534829546b82120872a34c561179615840a38aa2a8cf329c554814717a151960b78192a8c712ec25a8dbea8c30094231545f83be51720b3c1f902cd28c60808a30a8bb015c0ae545b8ff21fbc24a545980be0572a2bd06b09a2515600b8450a8a73c2c79a82971b194036106900ca8a304ec0d9532d823a38de02a8086939312fc2bc93c6931f086c82648fd931e23f24dec147238926ce33e932c931f228c4e489bd1366263c4d3c2a70132024c04b8095014238046e9848f033a269a1ecc3d91c6d513e37482aca65b1684221932ca89b0caca25c6c123b14c2e049809722d5402621e82ac8a37123c28d856e9fbb0e9c9854e8b8d023f7271dc099012e4022714d27b118d23864708e289bc7378c74581c31c75512610d91d8a88f428c9ba54458cfa4b9aa21c34f261538ce04b8095069e40326f2c1c31bc937ae6f58e32a88326548f2543f81da03ac04e83cca87b070410f53ff8bfe4ffaa1dc5250b21126633e8498a8733d5c2695437806e00d41ac54358cfa1862a19c5f7280150c60a8816d032548662d0844324323b9a0d8c5f9006a0aec1ab89fb065e403427881b10951489e33f8449244d22be15d83a9115e50be17c942d823202faa15c5fd04da3b9aa14c5c50df1509e3608854a84b116c2ac5423824a0592a10c5530909507e26e84549acb1b246b2541d9d322eba41ec171031d1c6e38d883ca837042403d54198fc2202aa0bc44d0aa905de0bb8556a82b0c0413f4cc7998e051c55754138fc21f62a08cfe526e937b60839375096e37b2a07c10d21e5503656681471a05502e08a8488a6db01349b65409868a0e5e1538396a59f19ec2ff866e961f1b2c5875079a0f24b3a415c82b0f51501e2ff94058d2219baa01c3b107cd291e1a28a46a2bf457c2c854018626191a1bcc6bf0c8e414c1bc53ff8d2219029fec6e90a850de618c837905154a469488eeaa7f719fc30d53f98df63b6a99ac5a10886150a993d32700713e7627b93349e5312847ce4ef98d22190a6c1c5250829358e77c8d831ac53be677c8299052e3c1277ccef905363ca26b7c2951add4fde033810b05fe44a29fac6e90dd607ba9f9c51d27e305c42ac53ef8b2a1bba966c12503f24b329f6c6e90dda0bda992c04f26494fae0be8eeaa7d3147451d53dd9ab6166c948c05f0a853a4694883a49bd3) (ReplayFast.packedGroup 6 0x42c0fa870919b211bc26e8dc713a236d404b831701fa01c46d58a17110610724e8c7851b66043c699877d05321c246e3844d19b20c744e88a171b56384404a8dad03fe059250bc20102c927463c28db3011e13740878d3308de1df4180829902161076033841c8f0b0c643c2482993a236e23c2cdc50efa1e1431a846a8f0b1e146de877d063e07d4a44828d1052285a3c2c6370f0a18dc0fa84f5142d2746a2d82011b551df66db94871be91d06189905f05f11c9e237947e84d70a5c123804128fe09ac3be8726821f043c6e243f3810e3eaca30433986160ce2087d4711b5627446e383f31b7a11fc3198d3d1eae00dc0878dbf2632370c6d987411b810fce1f98db7278a5284a3e8daf28e236ac6e0862789ba07e423686270026515a4e8c3f32911189e2368d3e87e751f46d794930c4e0fcc6e34627a8fa36bc0fa90831ae236f4a468dbe87e71dfc6dd811d28fa36bca4983f3010e00946e085d708e627446de8627292a178476949d19b8211cc27094a128fa36bca388dab03f21134a4683fd13a23cfc2ad43f38efe36eca3e8daf08fe36f41f9948d1b8652d46df4f3f9b7e13bca564ed3963e3f8c6d94d7189e20c44a484d3f83f22742176c4dd08ce0bb266ccdbd1b660c0403694a109b21a7c6e384f109ee36fc6e18091080651ec84381fb1b5e51f469993750fd61ca403f4829863e371c2788dbf09ee370ca3d8403012201b4a5084d9049a09546d88db505fe522c843478599b2527a3aad4771ee51cfe02080ff283601f46d7829b023e36da275c299021642e403f43f1880e371434f946f1b8d0e662fc861e84ff101ca3740d783f6453a003c035000e36f413f8dad027604f406b84d909d613a42718dc71b8636fc2c283990961035e06b8dc720da059206bd06d1b861cfca5080071b7a05b46d580d7024600b40fa869f1b6e0fc46d781f902c634cca4884ef1b7e024483543f18e7e1a7c1f88db68e7f0c746e3830f29111a3e33493d684ff05b46d5808d000e36f406b94a109ba34fa0b2c6f71b85001e83f8d3302ca188c003836302da36ac06b8035004e00b48818db31b721a3c065820103f207f46e18daf1b5a13cc1f0813b027a3e7c80e8db51b6e092c14c827f211e1c7c769807e8d1f05b46d58007220636cc6dc907f1a661d540b2862306c601a406b80350042009c01681f525f21e146db83df079a528496c8f3f052e37146d886310c661afc6e3813d1b5a023439f88290d1e194c19b83a91ae13cfe01a802d004e00840b6800701ae0594311875520fe34cc97c836303ea36e43c28db707be0f3496c94a110fe36d47cf92348f0b05b46d5907f1a66059431180d70246042c14c8f3f0f094be618783151b6e36d4085829910fd440ea408164a0ff059422e816d0c4e14a42ab475582ca3714319948482cb05940b68dab004e00b48368dc30eaa07e46d7901d0a9f153c6db4755806a05b483f8d33294236ac09190b70eaa401427087251b8e43cc6dd946f1b8941fe01a8165220541b6294816d0b52155a3aac03502ca118c232816d1b56035c09190b720d64014001936282cb05b46d580d70246136427984ed1b8636fc1008091294241aa003c16d1b56035c091800709b213cc2768dc31b7e080404894a102d1001e01a907f08c6188c06b94a125f2370c6e086271a664d9c0b284791b6e1d54802931d20da1c946d9807b000e0a0a9b3cdc101ae05943aa900520da11e4392937f26ce36ca97cd4a1006a41fc23186230a5205b46d580d70246080426f8169011a1d4c6d68db302764be283fc165200a1c949e18d3320fe36cc98e8db726ff042c8798dbb26fe371298ec03329060c3498e507fa78634cc0b290050e4a1d54836846501ae4d9c83f8db7019e520a9e1c1650eae1ffc232947d08fa36bc6dd8dc10bae4f0ca588db72906420ca42507f9b8a11ec83f536785324d9c003827c82cb05b46d5812302c9520e187816d1b56035c0918035004e00b40fa80fd292203fc08f8d331b5e07e40b08169200a023400187251b5a01ec09d813d1da54c762708dc70c7e0a32881d48308c53b4e232887b1b891d861ba8db88733199435f40d781ae0bf4019828b28ee035a184c63b0d7d035e06682fd024600d40108027005a07d46d9830906020c146e38db71b6a035ca488d330ec20e3496c83a1073236b4a538d711b621bdc34e8dc3295214b42588dbf22064c7476954a98c5e3712a53cdb3060a36d43b08035005a009c01083091b8e00cc33392388ec336cc1808db703ea00b417e80d7004e03f41828db50612371c01982c9203e199c199920d0799035e6d983091b8e13c46df84f51b7a100c27b8dc3060a36d41808db701ba036406b80d305fa048c019869505860b2416f838d074236c46d682470ada3b4c3ae87610e1a1f2402085b31a661754a54546d8cce1afaa31c4f10cca4542a2dc37501e5432627694a71a66174426f94a121e61c7c39488210ffe21dc2598fe10ad616ba66cd46d1b8609646e085d11b8e09546da803700463364231937f08ca36eca2d90c90a4a414aa2dc4e11b7e518c9e1865507fe516a66ccdc71b6a03a4276845b1b7e19d432a8cd9010e34ca66cc5d108f244e466c54b787760cf2875d0eb00f54d9e14c936687e717540fd8dbd09ba0fcc6e054b5813207d42778485061e5242a58c7c90fd6)))) (q (q (ReplayFast.packedGroup 6 0x16342c484130d720ee41e18f9f0ce9418e3488d770cea19ec7e8504d8bfe180c164501d826e0d627f7cddd285209fc7b74fe3857e097a7d5c3ab035e4ada7cac38106324f4240dc48f1036195a7b1c6c3105d3d5682183689e9319e47794f3f84c23eca78bc2791e3d3c1638a85d719610e6633b83989dff1b2c1b44829905219ba76ec5c522813b4e2e285251cd939460248425275a0292703c3e90d724e82701cb2f194d058e26e81629bef07e410f46358c6a4e7a6e3c5c10d321be26e2c43b27c5370e2ab855502ea44226e0c3191cc136fe0198037093225224cdc705133536f608d896e819f159c405880f0fc21dcc22880db019e087a6ddc4e90ba61144a0c85669b7311dc89090bb283536de8c390710eb536d609387449b67139486c41ed83de015c0f64db180ba01640f84daf840e090c07383cc9b5b038407582429b5704cc9314da9857606c44e392408cb319648d783909b0339448264d7b825e06d26b8c12f040606d26a8c1171a7f015c05f4d338ce60be42788f509a2f19e48ef4ceb9af611d47b14cdf874235b266cc97d0c39285e33d82bb07520be24e8c6c51fbd25d67a48f17052e36a24b9c6d1065a438a29ac5f70c9614d243fc51d1dd64fcc2a1815902a2117c92e8d508f0b1d843c28b3290530a7c1c847858ec21b2462283bb19521b0499f47618ec244e23bec52708be15623b0c6830ec21df43648c45077632a43c286c9188a0eec654842988521a82269c4d709a610242584785865a2cca3bec6990d361b243be882912e6309c2de845d0ab61e1470848298d361a643be85bd079620a44ed89df0f0a03f2414c45d24a11e1611e85e08efb075c2ce859b0a0a337c2b192dc8ec31d8436386c9188e342437e85bd11ee0eec67d831d19561a743be8cd10ac61e142f282171c191e162ce850519d51df60b88a3c8ec31b1c36486c10d22311c1dd8cab0e2a1f341e886c7065a2cd23afcb9d0a122e123aac09909de44aa0fac1f51c0e37dc1668e028ea3083c82c473f9d2e12c239dd2490cdd1c26302896884ef01cc13b46898a3a4cd22bfc2d5229a0d6a21cc439242d153e33f861e89d71a0c9b4446b9d7a4e5a20ecffd12fd0fc633d82bb0ce50fa6250875e87cf0eac1f343e38d863b721edc68123010df618e913e84eb130c9094255825e4e0a0fac1f51e9e0b4478241f585a60b3c77f416582221a22087c05b25fd042e33c8d7681e70e848a28f9520b21664977400781e6043c003818e80f31b641c54007800e042c08f8db705fe36d41818dc70602525c6d94007800e137c27081651b8d001e13a8db3000e51dc0798dab021603fc073810f1a660a448308db1053636dc6e2811f0c6e36bc0b18dbc800f01e40798dab0402370c13a8db3000e0fc42a7407984ea36cc00380f31b56042c07f810f1a66019c8328005008205a46d8836306f9001e0798dab021603fc073810f1a66001c0fa808f012202340688003001e36d46df8dad00f209541d091450e3e3e548f59059213619ec2bf816125de0fa41f1427581e636ac08580ff021e34cc0338d1707b60f3c13a871f0e4a11ac3ba8daf03f251ac3f6808d1ea909d613a841c88d70f846dc43db88d636dc13a83db0e1203cc275470988d636dc0798dab021e480c69943db81e636ac08580ff021e34cc047808d01a236d46d683db0ea111ae13a80f31b56042c07f810f1a66047c6d781f90ea236e41b183df07e2023c04693d287e303cc6d5810b023e36bc0fc80ff021e34cc033920084eb03cc6d5810b01fe043c699806705320a5c6db8dc51b6236e408f83df1b5e07e413a87ed0e3e0fc4002906a84eb03cc6d5810b023e36bc0fc808f011a51cc13a43f1821603fc08790eb1a650df6126810b0517039c1454277849a3fba13ac10b01e636ac07f810f1a66003c0b08615200a36ec39290f281e71d84079846b1b6503ce08583f1023e36bc0798dbd0aa6370c0fd84df1b82175c0878d3308f236041be80ff00ce09dc384845d163e30a44f282748e132cec62588b904eb09d43f6427782160fc408f8daf01e636f46e085d70aa636046e1837d01fe043c69980670c4643246df80d704ee09ec57d40f386fa1f8408583f1023e03fc0878d3308de137483e937508aa371c6df86231b9636d4182873b01e6065a235c37d0fc2042c1f880e7021e34cc3aa86231df615446de897522190df66e0810b021e34cc1f8846b1b661c7c07f80e301c2001c23c873f21e636c46dd905f049a0df47f7446b8e3e042c07f810f1a66107414b8dc51b6243cc30a8dba883b042c07f810f0e1234ca1f8c10f021604840c08db882171df4085841d1b7a11ac1f884f31052370a1f8c41d1b7a01d40878d330efa1e146d98299021607d48658db507e2188c84e908f0e3e1c268318dc087e311ac3be83f109d736ac100948e87e31c2420e8dbd0f0a36cc3be810b021e34cc2a98dc11b8611e42e890c909d636fc3fd850f07e243fa235c87f1b6a025c20e8dbd00ea1df40fa89d101fa0c5c23549d18efa10746de84f508d521fe384841d1b7a1df43c28db30602043c69982990216019c047887f214a188c85c88831b76101c4e8903908d527460878d330efa1e146d9846509d5220e021847528fd1c2626f8dc3083a36f403a84e109b6371ca4c8dbe883b11343be87851b660c040878d330532) (q (ReplayFast.packedGroup 6 0x674360902b216215c49d985a9175e21d4498892d24a124c636691530da924b622e89308c03223c999866510022fd40ce894513c61bb428e8eeb02a2150c0ac892d10c6180498e8be08c0325144f1860112634a2c5fd492d8f7e205c9d98393175e1ad48dd8a3a9003223c33283ad10022f2410d86c1206d200644783ad0a620ea4373819d14e6086c400892d178e15844f4492d8a62223c539821b0a3a1bb42a18eeb02a205641d68931125a2af45d2897d26392af675f888e9003086c2d485d310022f1c28e93e90aae2a560b7918894e71b046c048938ac246da447d33307621bb453b888f0aca1584538900914e5223e91e86ed075a0ec429883a914da199453a8a95111e224c3d391b714e621fc8438a78952b29bc52486cd14d60e2c36486d310c6218443687a70f6a1f548db8a2907a229cc14a851d1e123e5c30a8542927b1a446bb48ad823644b2298ca0f26660ec445683ad0a622514498893d157a224a298c53126661b3450788ad12f3454c96e453182824ccc1d883ad0a6201bc0388ff3031d14c66638a0f266619941d888ad075a2a5437392dd1c1a25e45f68a770a6206748ce928b278a2fea8cec86310d21efc40b883b0ae216a492886f9089a11743418bfb07261b1c359862892f315845e38a73043606741e987cd0f9e1efc4018979072538365fa856117d5331e4568e99076229ac5078bab075a4ccc5d28baf157b086c2b08e0c950b497401c8607131522b60a086ed1dd60eb445683b1150a2a543328c9f153e1b048ce4aa7833a4d62542c3ad0cca0ec445681471542144c9999469152a0d1454282610daa218c3d3850d0836153c1cc85f7154e46945524a8590962a52507c141270522b6456814726661bb40a08cc71dd63a64360871510c62a145078c3c950b1bac6638a950cca1bb40a08eeb1096098445b88ad0d821c5443181471c9e06749458cfa941f4ccc4f18a0f278a4a2c67f4a2b8436468245bc64b23c922b61d886ed0282331c7758e990d8222dc54288ad14562af2456c3b1115222b49e248b7a6660ec46638e9917ce278c54488b71346218c36886c715924f1632593c49ecf3c247b382951e614f1637591e7111a17dc90e53c38ca23af29dbc5f70a9d4e7e10d8e0c998f4b7437681411dd62a54999866507624e7c663856319f22aec0ce93590f7e1f349d7c3d1065a2cb29cfc6ed02823bac33283b1152a1b042b08565155633140ce8e4ea6bb4d741e94e4fa892212c3708ed9063e09843b6829f05e2026c72753838dda3baa54ad2dd0dda0eb41d483b126fe4ccc0a08eeb270631d454a821b16064e5e196944aa707158454c8147177d4dfe0a08a91176e051c7758c58a6fb10ec1cc537387160642931cbc124c62a6a9b3c32d14b94d8e0ce8cfd028e2fe2549cf7515254cce37681d6a4830074013806f24814c764c592f924b94c667be91e2a5f3101c9f95025833a051c812484fa3ce213a72cce590ee53016602935b176d4bbe7f084150ab14b0e7018bd1195a519c8d352a98ab20c64741509381da49748495263828e31e2920c15d03253966387918490d7139c0b44801a36e06744008807216221ac72c8392a34f469c8db520181360c7c17851ef8206029a8d9cc990842323a89fca9d0abe2a8a573c6c30d8a2b9a332c3b1075219948d94d4f8d760d4c427485d9d563a3c7528e6510ba353a332c5250dda1b9c2e294291b3644fc1e4858909e2346c33292010ab946ce1d483ad0dda1b9c2e291ef1b35171e29291b30b8e090a812d025028548fe0b691e2a46b086c0a3923ea43f187c23d861aa407487c3b349198a4a171448c52018c721a728f7c20d2311477e36d93eb0ab146be7759181a39a44328a7c525123324648a0cd1b0aad44fe2928d9b0d7e0834a28512b8d7a528a887c565174d43762e590dca21b05440ac80389b2307dc6c850638bfe418a83fcf4920fd36e60fb937c9adf010c6dc4417882e518a313c1110c4d0a6e14d8d6ea213023c9fb5011806640426a0c4e31a81440e25a949a84d31c141344dbd80de36f200ac4dd00291d862e78760a18704748614ef98bfe3be287fc101276d43de01e93d8a1e706fc9b94dc78dfa371a4e1c595138535460ef8d509ae307446b844fb8cee13ea875c08b275d438e28e93dc8377082c0dd50d9875a4cca864c40f255140460109010a17716742f450b586a24ae284ed10f054138fe08b8e129b271b043628bf88e9b045c3a647cb80ba1f2a6c8c1032879300e147828d06c60bf40b44bfd8b0a3fe25f8c3170cd239ba5eecbdd08da364a5eed1ef08e611e46c84a3386320a421f5c3eb1c7d12765ee8c03093a2ff45198be717e1421e363917697bb1bec5ee507fa0fe006a841c5971b352f7624e8bfd0db2142c3278bdca0ff1a04779507d8e063dd2838c23507f128ce344849d14662ff2836c7a105b941963f582ec887f056421f85468bcf179c2ac4f9f850e097a5e7c7050b3e17a25b9c59d20cd12762de849c8ef343dc368470b8a2646dc2b885e382822dca2efc5f71dcd127637e849c8a771a04772449d8bbe17842cd8bf10d86085c11f9037179d0d1e3ea83d284d3166c2f141c9828e14ea0a1c147039101ae2cb867d093a10d426a4047852a091c03582d3008e022c3c093e70e5a1de438590b504d20d1c0a191c4882703f42e486952586) (ReplayFast.packedGroup 6 0x19d2389c599023601bc04b8dbd094a16342c78d9f0d72345c33686658dd619ec3898185183916e62c985b90b19180680391848be3023c17f90a48b6b2bec57f856115ed15c66a0911d26e913f615d936887ab13c478c43698572097a0f0d3350d723b9a0e7c19926b9051613092ec82870ec41d486ed039e18040a281e115360d140a18b7f1581050e0a283a90762073c0f08a9b0c02233c0a283b1039e078499986650c021b140a18acd158e0da420d92a326ce3c121b4c14503c2073c1d883691572199456385130c020ea454d834507aa2b3c36283990a9e2b4435c8fd9110a16a451d8a8e86d318043628145039e0ec499981e1159a1994439883507aa2b3c56386ed0dd60da41cc8ad1141a250a1b4c41b0876485495142199d7a10ec32841e1a666073c33281450c020ea410c8c830dda0da40f08d0286d3343413dc19d267a1ea485893588433050c404860083c30d145bf4145828618041ea83a90dda1b9c400821906d2051410d81e104f631dc5818b2f18160d0c36582791eaa0f4a13dc601028608641b48145043606749ae41e1843640943628ffd028e23645978f750a16301a0a2c14307621b9c1d483d5165e05140f08f75150107860f0827b0ae22a4a13dcf75156107867ba8a50828b1b9c5978369028608641d886ed07520f5440086010be229344438a5314b2292c1a2855f0b6a1b2c8d387b70f9a28a41b5814507a20f4c13d84fd03c117c60a185b50bdf1f3443245b5a55a18021b4c1430cca0ec437383a907aa0da454b8ac514aa2cbc54385719c8e1ee43e7886486d3086437386ed07520f5440081430cca0da46398cfb1656086c3738b2f10ea30ea1b4c2190286086c33286e70752180459783690f5a4cf21b4cc0d160a0cb491942198cca4ccc1d886e70dda0ea41ea88010286180416582191a1231ec5998ac319f24cf43d487b51c8e2cbc62242198dce1bb44008219153231d463f8147165e3f54607835d0d961ea458387b520610866373821915762b242898369165e2a243c88a570f521ed47234369916a22cc1a286c5029205145978a890d96295c72387b70f721eac3df885b0f9e4a247dc85f10bde17b438687951f5a0f4210cc6e7033a086467f8b2f187a4d643e08b2d0f72391a10cc19d0a26051c812933d04321ea43d8902b0ed6201c70f85711dbe14e427284b9009247bc2da88210e55050e30083d5039e4ccc33283b107520eb437686e70dd6050c62e8ca9154632cc0ce880119423dd499e81470a261ea43d8902b0ed6201c70f8edf0a72123404d841b09aa46ca0a1c1430cca0eb437386ed07520ec41ea81cf195a200464f8c5b19562a843008b13165e3064365933d0f521ed472141438dda0eb40e7814306d2329c804850b19290da637386ed075a0ea40e783d50286200470186e70dda0eb41d483b1039e0f540a18369100231640ce8ca30c02305c36593590f821ee47218b1086d32aa44008a9e82874ccc1d683b10c020ea437383690abe050c41887bd1eea44fa418cf7518ad1ef60ce9025267a174c5cd87a882870eb40e782cb1fe218041d88aa9033a14bca33814326b10da630083d5039e19941d883a9075a0b2c3de83691fe20674554436985960eb41d483b10cca073c1ea86010f7a1b9c3768831033a2cbc53f8aa5149e09e436583450d8a1c543db836890632cbc44947bd8a5e1bb437387bd0f6e20c459792c31fe120c6418889395224dfc60291bf236d20c68d38147154a29fc3658e43149d1ef63df87a7236e4d649bf4601a6660eb437386010f7a2f2c7ba850b17851ef637386ed07520ec41ea860110024ccc33283ad0f7a224a400c8310db11ef63738801165e2b845758ae915c6086c0ce87bc90031b9c597880090632cbc28e82ad23be20c4840892890030cb44958aef0f7e20045fa8baf033a4eca400cf750a162f5c0ce880092570cb45df8bbb04360f5c71e87cc925311ec7be489387520ec453683d514f218043738a49065a2cbc53582e985d2391a43ad1751c8d2006538821b100120c628e883090032ee45e187bd174d134e37686eb09a518061d69333039e19945fc8bff076229ec5e8821b0c0241ca354c68922a518061d48bc1076229ec0ce87bf07261aa438a43d5839e4ccc33283a9075a1804400887517fe2f445fc8bc10436067444991d907aa1aa49a987cc91270eb4734488f841e06da0a1c7c10f8a20143b5881d236e050c2e99118905f144c0ce83e3105e174c6c04875875a073c40082cb10ea3fc43008665195a06741a286c51cbd21d643a9333039e200430083a922f2320c10d92ad0f9a0f5c1968b0a90eb1b1499981cf07621994400860107521bb40a0814710ea283c93193631c9d21d67758d0290631b6c9f585568f7b1ef49d948098d8a49ea300c6e70762073c3008edb14f5180637383ad0762073c30088010d8a4d9c7ef48018dce3b6a300cedb155114c628e854327e60d1c9f441cf839e14c42ecc6c123a50d1e2038f7c846f147477593f3221a101c2a141cf8a621b04999866507520eb4376888f0c022efc5db8929177a24ac10d83471776147477581510a8608dc2b28bb9085e443438a86e10f9a1db41eb81cf0f964584900423784360f4c11b87d3174620c49f485a90bb10d1e10d8893068e2022300c6c110e61994999888f100218045fa8bed0a26))) (q (ReplayFast.packedGroup 6 0x1cc46b80e3105a0e1c4a78345078626a246bc9af01c620b41c38073129e0a6c934807100de0d740a0818f042e476a039c29b00e620b44d7807100de236c4a3832d1526235c431886d0faa468410b87ab1abe0d7246bc07500e21b542ad93f30b7a235c50848e78d8e292246dc9af05360cb49a5429b853601cc071882d070e23ac473807500de23fc46d843d090923fe843807500e215844da89e291af15844f1407380ea01cc038855b23c61bdc323429b80ca26bc03a807311ae0a6c2fb8647065a1a0c21489ae8537038c416838713de019446b8933154a1944032826511fe19fc13089af00e601bc14d91e52696279a552c9af01c620b4499838713de019446b832d1ac22a4e357871694931a143bc49cb876202ec34082fa905b2a4c41649b58b7a156a416c38b01c726d407189cb105a01d403980711492050449c85591d0625ac078c6c923e5038e07880e300e201bc524819502ae090a4dad1cd1369272e4169159143201bc03881951492055c47b8ff2905b45644e5894f105a278c29789b4905b2a942b0807500e2156c52485a9028220b2552c2171371272e038806f139605040c94aa183f6087a4dac07100de26d24e5d15900ea01cc03889cb0ab23a0c8e389869397439c8c885bd13c526d64da8194937301c40378194936b08cc92049af9526272c4d7807500de465c4dc90e70b7a278c8e689b50ac21b5443187a726ae1432549d1f110892a462ff8a738d22191a11ac2351f7529c635e816714db0afc1d2478b80be1e2a52cc6bf07464f32526c6c70d922bf2524c06f00e2064a514c66d0ce60c5c9e64a0f862a44aa506c13d183927a6327843d0db21b8c3728f708d0f2c5c34386a092634b2c91c491da09614fc3e548e18bfa093430d463f896e215a1f9c051010d0a2e14588e085e319547b24293812a4882145cde3038a06fc6e742599c1e071477142578142001a0b0c16107e6033428c416187e6033402a847d080e058404380e9031218f4231416188fa101c1f980cd00de0584145846301de03ec149825704b2262c6df428b88fa0584861805507e603340378407051618fc28e863d02a2414c01c92ff012e024c71d82f103ea365c48e463d85163bac37491e48517112c33e91e482c3015423e8087080e11f402a806f01c203a492e8463050e18f422a40cd80de014c12680cd010e0a2c07080e722ae24c41f9863d02c2101c9934931849a014c066828b010e0384037880900a603341268171051524b604580911bb524ae35f85818b0213bc20a4929a93a42da06bc5d501ad20262ac91e30d7a1152399c4db096e143c86a80a68c77023c04580911c0114b67de854888ab25a49934309811a1cca066c24d25be0c240664453a3c64eaa18dd10d0a8d0c26184824d0c960a340768f0d07e6014c037860b25523cf42ac896924a50c2632581711e190bbe35f81678a5a059a0b4c73d0a4e494a0b3c52b00710336066824d02c317dc9d540cd8902033206ecadf06562c62066c0dd0636265412692490c7601bc06680972439033612680dd2492188c0b4830908ca11f4066816102ce137422a8095012620247138e871cf639dc7358dcd08a6044c02282cf03860bbc3f14809863605c44ca445581ba0c6c4ca824d00de245c924863b24190376126806f08aa037414680ed0c1e487222acf0d08fa183c32043098612102412680dd22da0a3407d843b26d212aa184c40900a601bc12692ff01320c6c4ca925d08760c220b4c0cd061a35e41f2905f061a35e41c190970321059e74281831f190586830824d25be1194311816102ce1d5c3f5941e82cf037431d8363019a014c126806f212a508c0b38e3882c3037431d8289019a11f4029824d00de397421886170876059c764816903fa3e8c26d816082d3026427884a91a9e20220b0cfa71f46058437b8fa882cf10c404a8917027a42820b0c56d0ba2427206ec47d1af90336066812f024624a449681f912560d8c23e846502c21c3c3b980dd1f4e3b242eb91871b2206f470b8115087634fa06ec12303f20d8c0b087570fd60444097824d09ba52ac8b68eb918050336037824d2716245c0668089012a0624496892b06c624a423e811102d23e32066c0ed22ae188c0758093012a24b44958363125211f423280dd02ce03341658dee82cf11543f3900502cd03360668e171f463b2425b81c122fe02a20b4c1f909ba189c0b481291da124b60bd81891d0124ae23e824d00de3c340bd8fc10e7924a60c281891dc522d60998d988a3717b4342851a91673664a2c861e91271324709487587e213c44fd424b84960c14155485b8cf6181c15c866e90631b14559480980e600e4146852d23510c2627892491e3214b4184463789e24d7a1f9c47f292a18dc01b83f301ce0a32321cff50c8516ee04b85ba8f7b02348ae40d789b6044406b91648f5b08341cf94508e271814303910c8ccb4c647fa45b98ac615845bc428b8516021a252c14f03d1104e2928556840f066498a81990cca104c08d8207077a090a209c11b040e01bc2dc824307ca0f741dc841301fa4c2c1dd943e882701bc07784a5082516e608d820700de16e474d80fc8b7312942dc4665823601bc0cc85990e26381c3d687bd01320df42e2858b0d72199433747bd8b3216342c786b90dee19d23d6c0ef094a16342c78d9f0d72) (q (ReplayFast.packedGroup 6 0x17ec727492d811a24b2507c39d141d0fae2b083ea9a6734cc33740f3841a03ca3a9c0d10ea505960fd81649e7b07eca5248af8cf622ba79cc6c525291d6626e875896eb19dc93a45b9a4e62dd42dc856517113ca633e861a9e271a64559440d8d7e103429f933a93a70f1c1e289d29ad708e42cf8d6b025e4f3a506c6e90d7e412c5064f05887a47da469c8d304c6099a19fc2e7067d0f862de83e10bc12b6656c8d3916213a3638290cc9c573b5489c42a588ba479c2fb82a511a5384607e8e110b9a155a6f2ce2b27b637947464ee9869246c2768c6c9252537be35c8def12f9312e28991bc944328845f74c3f9896158461f4ec980ba00e274dc3b10cfe3a6a75fc16d1b5537366e682f29d73051c8e04e9b93960bec05a931e9d0f0d0c4de49838b36260a742c11705ed3a0e3408e349cf717dc28e90e323ee10dc4984e77891e0a9c0508e009cdb19f45b94e6ba102112a72fc48f250939761d88da49c9f10d4a1a4e4b823234fa721d369065e38f634a84a8861b45b41864487890e465271cc97d12d1389e294932a99f310dc67c4e1d888650d2698c5c51a61385e2cf8705204138360b385889c1719fc4c14e098c3a188435c93fc909f19fc4274e078c1e1152701ca0520a10c36146830d05e533e62fb844919f137be0a993de9bc717e4906473ba2da1cea6efc43d19c9376e146924912c1373e82581929b9b49fc17b4dc3940a262a6dfc6b90bfa0c6a015c6bb0056186a6dec193115a06426d5c5fb0cc9367e07480f90485121e06684869b33051c7b14d818b261bba6bec021018107b60f680c1279d35869b886709abf490c68d943a9a9f147c35f4d11833a4aca67dd291007133e64d48ae293c70f2407e454b82860be22a2d29113c511162d084450a8a150c2199180888b168429089a9230211142a546458d72154432241b9825e06e266cc175101105ae1a9816a998f0a1c322469b8d361a6407e4cab8a4e2c0a64fc509197d326e130929c98ef0ec462bc0bb0b4a07ba61dc6e30cdd2f3e11c8bce8d271a4c7ed84ed1aed27fe4ff8574980f0674603487f8cf238d2298c87f0a61302e0738fec980b172c07e49c39ada270a601c12115652f865f084b7096a38225f0cf810976382a5dec3bb287e2aca4e1c9c3260127ce82c93ce8b8717042e183bd13e52eee153868525c249842d649478942251a5d1c3b10176474249fc3b1127d2e6e89b82f294e317142d3497b8b3e25ea00ec01d14e1247600e891c8a5b007429645bb803a16ea149c01d0525202600e880885df00741774167803a059a22ac01d08a90c6e00e831a82d300740b44713803a1c4a498c01d126108de00e8236950b007454247cb803a1f2a5bfc01d2125213e00e884e96f300746a7487f803a21fa595c01d19b11d5600e8754961300746df4b05803a36aa511c01d14452c0e00e8c9a95fb00746e1410f803a043a577c01d27150df600e837c95c70074850497d803a25f2562c01d24712af600e93b0866300741984ab3803a493a552c01d26712a4e00e8f9c9493007480b4a3f803a4bfa50cc01d2611284600e91fe940b007492e49f3803a377a4f7c01d25b1279e00e92c68933007424c49e3803a44ca48bc01d122d25be00e896e8fcb00743f249db803a44f24ebc01d2195274e00e91009373007470e422b803a08aa4d7c01d1b3d03f600e80fc8073007401c49a9803a3ef2420c841106d265e2ce81d693270fbc4fd4987878630ba4bdc01d0dfa34424b5c6812015258e1e8829f063e249a4aec8031ba9253e2a693cc929b17fc99849478cf224f249fc68101760be249cd08905ed24ce00e83bf249e0cc48384923827a4c02461d3ff1df23f8483146758bfe1a4433a45498892392c2a448a9818a243c02c8398914b4c1c876489b91360e849d0489b8cf2128437b8670912b39b479486b90b2e12841f493c90b1921162c981d68f771afc1f7c01d07dd1c2e2c983348da7171420946cf8d224d82275c29f09d515be34886f885b30a7c16c42eb8cf61bba03ac01d1e2628fc15b816680e717fc348894d0cdd01c621987ba80df0e840db4065823e47f200ed1f1108a0072013c3fd0849007600e89ef23e2473400e807300ca009c1dd895c804f275c98b90e700e624cc94088a504620ebc3698863102e1e9c03285a9232e276c289850d0e1615bc2d284b513a500768cb91f1004e01cc1c189e3239a00744a78939124624fc2b086d310c61e9c286841b00ea01bc242401da4d23ff4039801d00e21e441dc89a880e3007401380730706261c50c935b118608c4774401d804e01cc1c1801d23e2278c4a386cf1baa01c450289f30ac24a0417546cf92d6258c2b092810b4a2252038d1f1003a009c0398383128e1ba44f188630f5626bc36790af00e2098436486c7116e25ea367c9971326158494085a5113501c643188170f5601cc90289e300ea01c403787910282063c2ac82170462144436793431151251e8f8850913c5009e8e6807300e226e41189240803b47344a3807300e201bc013801d13ce05741f0818e93cf01c44a39240936b099442549af877201ca4a3c0730dfe0ebc03a806f0dde12143088488844f19ec3374221844e032c11048ff8b36419a475c5951e71236e327938891af1a142d6482d89ba114214dc56b0951038e33f940280e726bc14d832d1612) (ReplayFast.packedGroup 6 0x3c261ac836c9b173c24798826b1b152b6675e86cd0ca219dc2fc917483931c1c8e08ebd13aa072452ad1b70a4a1714800839d232d0726383839923fa47042ef8ebd066e2754366838b0c96106c3489139039247cc7b341c98d9a47cc36a886310da1e9c3ea8a5503922cb456c821b162147f68e087071d7a2754539c5f923ba29ca0e4c50d03922ba252aca550a1a294a8f8ce37023606428e0d1f1238147ce74c915aa3e31c1c75e86cd071627548e691df949a45c28e0c6cd27861c1a876c677073217e44a4901523821a5c87682c1120545b68b68285173547763198fe11cf9476e84b8d3f01ce0b228e9c6510c3947463828d80a39b3af41cc8481066e357284ec201213947069b48e7d058203ec78c45878b0e0f6a8a7c2b91a6503768a780dca37f0cb4a134f6d8cf63db2318c63123c546f60c28488a373025c04980e101da46e28ddc097212d46de3489368a3671b0c99f511f91e645fa854c3cb13c5092e88f90a9049546c67e192470aad36266c48554a357297459480a115bd453e196914ea00317fc3488ef92002191a161d2b705863f0a8d3d00d03694696371861ea33f327465b848f1959467621a8e92a32f4efc039517f8d2e1a5407e439786920e5a68bcc7f1a2e320219fc059067d31363428c4ca2eb1a4461f893d1fc2191a8afd15f25b9455e8b092f29da73b4c8ab515f952a45c28aec48f1081455e29285c528520c7434e90dd09e2457a8a7c32916e130fe3488313259e30fa89fc29f227b123419745798cf61a4449e857920153f562f6819d103521064a18841162d345e6ea9297162d163625085972742163435c86f11a2d086610c839889633f54258477986521de22bcc57924b524ae33d85ff0ade24ac49e51378d0a468a899c3cb01f94476223861ea23319cc3368697224544367218409065d38f671e867298772e3434a8c3aa2034e4437c50ed804a008c34b8695058212a433950e7862a438e33786710c0a12a2866c20d036d128e2518dc18d2a19b2393c8af00ae285a020c0410e4d30fe7e88dc100e52a5636386c9187d24662e289190da61b9454a50cb8b2a246200ec1af003a1afa861d0c304ba4adc1618d7aa1870e948508d7a858703dc16190a1841a0e922c7cf57231619b2295c1af0b3214ac253858ea037033480d5097a85e0bca7d8c5b7229d0a5e7d88296a1273df49c7503988c640e47ab80fb1ac12e3634a8b8c9d870804761508989de496a843c5cb0ab93e8624f832e9edb23bc6d34299853223a24d3c9a718453d2e107855a9bcb028416e428b851634d26d3c5ff195748dc65580389b2b3d5c81c8e7c88eb11d423984791b292c962858505164927ae2a186e90c3d11d67d084751b4d277e27a925a852f330c2848cda85170a2c14b8de493ab0c4c31a9368934f142461449919f0a12ec7074903873228fc1974317862e0b02453c66f0ce202641f7465593d627544c88903114e269c4ef42f18c2a3612168cef51bf60b4478d429985e20a6432a42f19e960bc47b645f585be17d2417c6c3105d40c608482249b0b36148ee501b9b1a11bc7c64f7f9652123c59c4f3b854e468a6c2cf7f08ce36126f7c3110d3931060c2919e985b16646d24c1592fa370a4e1c9b3088637ba296d2970da112c625892188a47148c4e144b19366110c2d0867d261e135c02c852d285602f407484b120352d760d680388e0f3a6438393370e0e3a6460f8ba5151a313410d8c15289a2d7260ac7071d322e946268a8d093a4a0c62092dd212615940a08f0718592e965d287071d324cda5d2ce990e0e313481f8be718812bd62f592448e0f3a643838ba50d82216441f871510a245c489c88450d561a0c3b086570d42123c60a832d15e9305660a848f1831397e13082da974b265c383cba50e0e3a6436692dd22b630dc9a88c3e974b1a243834b5ba0624d3a383ce990e0e4b748448e990d82216438c86cd22b645c43638c3f04ce16d434186a10a120cb460d47079d3240fc84b917125ba1ab45d2908702823cec7838f0308361c1c611856518691c1e360870715122d6c72f8c44a10f1b0443c876b0bb22ebc5d48a6b210e2d0a84bce99207e4b7484b90a1186a15947838c22a1433cec360887922e2424c3fa86ad1e0e3c0c20d870715123114247929b25651c1e36085650e0e309a84bc141212745c42ec86c7175e2ec42b28f9d174d2e9660d8ba50aca176460981411e0d422661885611869421e10d9298a0e7025c838c0932355418e21e861f0d72151a82fc67f1c49414e90c8443285640c6137852ca04b1a040a18b72a043025c04982f8a02f3a746b3501184c235927f9c5611945363e2cb891891a7192c4694d898272156a031c08300c50bbe2fb82ee9ae71bb4375934c8cab36246c786551ae53fc6086807a9fdb3a743bf82fa9fb726cc7ecd42b08893f061d48fc09fab110c4754fc186aa0adc1d2900d1af53a4e33e8e9327c53ef648b854e9f7705042ec4fa9828636927d3c5f713153e8e4e58065127d3e7632582a482b70be493382fa82a7056c0a9897c9f03353451f83da980b17346024f71815e03f26d5c11125992ef62fb8daa82570ee45de4075825601d211ac3ad04692c260178b088ea7034c3a94f3d89be3cf23acc1110eb1058e08481628933393c24c42678c96099a037c20d00dd3d5601a90109c9f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18c0b48f09003a2a2c1584169921e018c0a98a8b003a17dc0b882b10882192c45b82670be61cf43758683050e28d419b8525058605a40fa88fd237e232a158c6cd0d824b74153915321f616e4388944d22e2408c35792310bae2c9458f42a78b7a44e40eb925114761ba43198eec82a70e640318677116e00744a486770bee50141e1901e81eb28fc7064063950603d415383b100c610f498d815280c72a0c15380f5151600741638063003a2a0c15383b10cfe2a2c1638369056200cc29142b1803a2a0c15383b10cfe2a2c5d580f5088210c48dc8a0525ba2bcc48b897d23ce097c1588ad908f605c49288a3d180a29240578121063e1b047ef8ba486d303d4220843115162a0c15383b10cfe007447985f9140a2eac1b4845480c7153c35c91b900c6397437a8a3a8a470f2497982f905e602bc19e40638a9e17f435d86b907320ec433f806312fa44bc0ee815a858f0f0c00e42a781ea2a0c6ef8af30d824b74388917120461abc3638a21173248c45938509167503d6541903f054e19fc366926b15060a9c07a801d0d9a25241e183b10cfe19444818e9b24ce0be2153c2a701ea2bcc541801b003a1b343288e09058e484c70484490b46055c81e86b90c361bac2918c1c858f10dc22490b3140a3d544be8d4e854f0a9c366801d23a617ec0b88664854f03d45798a83003625241638a8b0d9a194419b92dd0b72340463290fb054e0cac7a74bb182ea3e52031c0b502aa018a5d5d16d06191cce083873295e733c4541caf31516007436088f715063c1c0a085d90e2a45c43e686c717f62f3453c8a2b15d9015e02b91da975323cc1cc8b839bc62a1a57bc51d06352bce579801d15ee4b748b886c714422e0c671850919fd2e0e2b08b8315912e968b886c71fe632ba57bc6fd1c5616f486e925095e717e41cc88f31d7a19dc00e86cd278611ec2208431140a1afc9288ae18dee16043364a0d88622814506891695b3187c240861a95a714744f54a8b87760072543c449086e3052541c51d27d24fcc0b88f7d177a10dc4f54a559afa16d20f6c2390b3e0ebc0f64a4da09622ca205c9490896102c2038fe923d64f5c32349f3886e370a4d3c3511f3d259e32893fa92071944935805b263d16d611c859f1ad627ca161c34f05861afa295c17103210a967a5905881eb1b349e1401d9d3203d400e85a315ee4b7415292bf0bb10a965d78ddf221d007674c82a5003a19fc366915f25ba22dc8ad401d854a3a6407a801d174a1b3400d915f25ba17dc8ad922f116e192c22e9197260208c49fa940b12cd0a9607a801d179e2e9200ec399003a03d41528677076217e48a788f31d7a2a2c366852a854b007448186770b6a0a9487645b5803a0ee475e86cd0716275429591cd14e6477a295c9d515b1007648183991d7a3a6407a86cd003a14ac2da8a830d9a2a1c8ad45b58a563a644818ebd0d9a0e2c4ea8ae114aa47342da8a4d22ed14ae4d380f4803b16642fc839911e60eac0d7852b0f1627bc00e49038cee03d47a080f51d3219dc70b859f0d9a240c5798ad306564ef4a254b578cfe402a5a1c3bd05892bde67880f482a7168c2a78153269d2b8632889d514a92b6653986509517245c23d91968a1b31ec2868c74950f11ec6ee4a838bf20e646c58f6695030ec482f49a7875e19dc37f91ac920717e475e89d5073223cc33b859f1c2e0e2c19b91cd1aba40544a480551d3a38dc08d80391206039c2f4840b0dce29640f7492b887a3c22230c6ff26a90a9645b915e847f08fc2f041c98a262b6207ac92b134e07243608e99186203d45d5846115ee1c448b892dd20461abc60392310c960a945ab40f583922a045c18ae1175212745c180f516860ca4677942681eb0eb433f91d1175a123c54180f517612a0e33f88b70a0a2e9a540c6c1151a29ac5418a4b1502297c388917104ca4a82540c1c9075a19fc8e88a87091e2a0407a8a8a950319fc45b8505150130c674c89a71f7630f42848c309f773eec74c8b8317ce2eba7ddce9917ce2a226b9c67f116d2e0e0a385d892572e0c4d38e991d7a24ac32584610bb2051c9a88a8a88c311848b84b839d323af4495864b26a22ec256cc14717064d6a495c6cd1d7a19444d381c912562b642bc86770b4e402a495c6cd1d7a19441cc89a7202a25240e4870515b245d41ac892a95b3072456c89a7934e10f40e48d73075a19fc2a786b90bf617f48364d7391ee269c21e8e991ede46ec0e48d73289e10f41cc861f20c61aec2fd85fd218602748c04d739f7635ca8ddcbaf0a122ea2836c43f23760c6a784c64b0a3130a683687ae934f4b7447b8c290aca3a644d34c299e123a646144f098a0a3c22612c50517a62f62611c67f05f5301e4228c071d3230c42b18c22980f1b042828e99266e309c6128a810a264acc1dc8c069e133a6461a4d3387720d6256cc399202a25242fc83b91e1243b20e4c6cd0e0e072456c838b07323af433b843b02863fb421a85f9245223cc0b38d33229e0ad401c904b0ca224f426182fb067a047c92f4e1987520aec699416789420fa415c803902ce40bc70c4ad98e0e0e640e4917512321c1c1cc8ebd15b211ec0e485f911e6443415c8917232f14a47e94ad98e0e0e640e4917512321c1c1cc81c915b245d6457805b142d362e1658ebd07321194240838b13aa362a7b3c949202a) (ReplayFast.packedGroup 6 0x9bc1368f8080d706b47c783b118ae04bc4d3809501760c2c745843500d61e6475183a324aa41da185c1ad1f1e0ec462b812f012a32144e5830b016e25f42a7843500720adc393430b93960c2c1d881ad18ae3e3c09789a7035e161ca514727a1fa41620d6c1ad0e4e269c2fc904a934f28d42fc922911e63a2c4d38038946b10d451a4727835a271c3938b5c996b41dc8164b5d8762169405d81f1035a23cc2fc8cb5027a40ba0d6cc85017616941d8867f045202dc6a6890725ce10d467a81f11f4609b474581ab035a2d7493280fb21ae249a67ac67f1a9a10d42d292e7029e32d66428e8b1f452d76385806b16b932162d2896a8f534cf43d4902b2162387c89f8e7898031bf485d4b3f84c23f32567cc01159e32d44e8832d167d2e7e3628873206e1b848588217173d258e2888d10839f073c0a087910f521eac85887cd12c613e20e7c5a501760ec47c781f1042e073a629c6c324f12e7e3d985e2959f2b3c1dc8c84959f300437f8b9f0cfe0eb48368acf0776314c1a489bd1a0a23fc7418cf51a2541b65cf867f075a38946898af319eb142467a4c29865225fc1328c28973f2e7c60086c50776314c388902312fe2cfa831c29f227a15d280ec26525ed3fce38085e1236a3fcc8ac81810ab540566628bd7028e2ab2806ca8f028e310a7f9cd3d0db6149c0c085569fd32ca45f4826517093f962c29390827f1ae435d813e9fc72f2c1958b4c8d1b1a3424a4fc78382383a7ddc6cd233a018a7cfc6c11d252bce1d786ff15e53a4e370929f22e138661308e9287d319fc2fc89c705760e6470c83e922e93e5667c8dee9ecf19249c440e38df6038a7a7c32904f241e44bf4f4b864e3b0a3bcc3c30e0d05a63bc816913093d061948ec29e533ca40314ec384ca0b5c8a692ba9d7f371c8544e9b878a03f2745c26f04da00e2742c25120390426084807e848f01b404884e32149011e1238047052a505273fc64927f5399e030805b02b521ee2a6887a92072cec4818fcc9c4f3b3c35d83f089ab09b433e85a109aa46048294e17887a0e62706c6b71315382633e922a9263147421b84491261128625085f9057648a47d089ef1d9e40347e186be9be71b14905482b962e20ac46c4995932a17ca6efc54d1ff533066c58cc11a8d0bb625d8fe505d9370e07380e50799041608285f09b17136c25a88769afb40fc8f08e129ad70454267439f873e41da274d09b0fc213a4a2a81ea9a93056c6a482f299f303ec8884ce39d4612a263ac9a90a8d314633e8fc698633cb42748f32985b254c5228921182b1b149684c07856e14820bac441086205d448b4727806a02ec035872697632f5433f839902b52dfe35c85fb16fd12668f3803904de1262223c67f004609bc22380b9073243625bfca05176200e20bac17502d62dfc1464bd58cfe17f4136861e979f1ae491389a897533a146e64ba59d3a133a5d1cffb142d2e669f984592301059e2fc922902cd2de637d8e8a93a751644e94abf8cee385a548c5ed234519d60f080628a3f147c9588abe80e71a4454890ab00e619d422f9392967745f44c24b278d861b145ea473b849a1cea579c5a522a92b4e21a844714092a2e63082d7196d2a0e0a38b3094ab2e3c0a38a68824302cc0904433833a2fe220cc5ff08be127c2198418946b127c3cc46058c0a199250bd161212d1cf636691530e7a2882013d413004d283604b809305ed27ce0b8939907e6064226bce9d09ad274e8f8819289ab16847d08433093e0b8c26a49a7857224fa2c6c6790b4a0eac37781af0b191c2e93690588b87170c7618e668b8707f40ff8e7e847308e46f9865b0e160ee42e145e38f22178c9ac498383da295482c4933a80e0c4c77c492b8cf20ea415d8a17017202cc7d0809313de42844e9917f093619c2487c5ff0d22501c22e94008a6b1f5c8b244a189420fc435c853492071a0c14f90aa91370d5444d48fd82860eca02bc05702b5232e3609034915f17fc571489b8c0e3f8a44ac0351c4d148630189a68947181425140718a4201c241ec3ad1265121e32584868e4f16945d146558bee3afa29ac89b1129148e1a88b78881b2acc2e5925a88171bfc5c6436986620bca163c69122710b0e15d88af22ea1c9c010802511d60b0c35d91a71d9d0b0e1f8887509510ac655b849c851319ec4c141698d5e21443d5923081e750dc7514065875e46b2031ca8b00c6054c8dc85f70a9e0074032922713e5019603185f702a6153c545867f116e00740b482890cfe22dc2fb854f129240543489405127a25842048f452676050c03282fb22223c62032c6912852050c29285c50dca0bec2c5833d00ca03ca144c1431292056c02d840b0896425c1798407015e0cf489282890c8d0a9e1d88c2c82d3018c2fb81530a9e19fc45b93fb003a2a2c1a783a9033610347f6805b05f20bec032883c82a7018c0a985f715a6007403185f702a624ac5d492dd054e41a44d3816915161b0467c80e11c6e23dc388917120461abc81f81711b5a19540c7856502820d744a242a780c6054c628801c82d342cc28f8f6f216a33e20a9c169003a018c2fb8153054e3c243258535116e1ba437582b120d2269c506809501264b5c9fa845d23790a9e96e806302a600740b486cd0d820b0c1538d0122a616e49688c6485870a9c00d42b18036510c1e2897a82d3)) (q (ReplayFast.packedGroup 6 0x1046a680ff01ca045408d8dfb1dae175c06f8f2b0976036c0de81c50382393475383f51af6088e797856b09b614d46a340db822a37ec06f8f2b09763cc408d8ed70bae353407f85010e621cd43ba87ff0a1e036c8c340df81be3cb402080e9080e11f443d8f3481bf04546fd808b02363b5c08e8f1f1e62010407f80e10b663cac02a80df096612dc79784090b024e8c9e38fe50ad63a9c0e081f70446068409187ba8447137403685d7213244ec894876f064a088a06fc4dd02363b5c79880411a9a1d643fd87f921461fbc3968f7b022a37ec08d8ed70156393407f80e5014a037c0de81c10ad61a366bd8ea68b67046c76b81151bf612ec882875886433a9c176d3cb1e5d037e07f80e5015602946a08d0481531f8400a40419e660104037c5d11e61010679984df1a9a01bc79680411bf602a476b811b023e359c78f803d01ae3cbc25b89e10e660c8483d40d78236359c01e811f1e3e035c26f8d4d01fe037c287907b0ff23574396885705960b3c4cf40df823e3c7c08d8d6709be353407484b3097618dc7958f1b081212ac32980df0f2a041685c90fe81bf0b3c17f806d05563eb412280191dea2bbc433810503fe080475381351ce102a606b808b00da137c6a680ff01d207ec0548165214a1ce43fb80df214e143c6b384b3096e12ec08e8f2f1e563c7c4e58f348153035c26f8d4d05da359c08e8f1f05fe3c6c2d987fb0ff2428c39680a926ea3cba054c0ff01ce19a431b90c11dea093c737868f05960e844ba80a88c6f12cc25d863708123caa2d9cd4d01fe143c25984b717e23cba176c1fb09be353407f80e901be1fec412850f096612dc25d8f2f1e5652bc78c40df807a353485c941a81af01b426f8d4d01fe3cdc34f8f1f023e3b5c06f8f2f080612dc28780d70ff61fe43f687ef0d19037e79b869f1e3e047408f806d01be1a7c78f811f1dae07ec26f8d4d01fe03a434582ed1e561fb43fd88250a1e16cc259856b1e311fb66a690a328f1037e6b3803d1dae022c6a681650e3e506a020c06f1e5a3ccc06f8f2f080604546b38f331a9a1fb40208f2a8fdb010c6c584b50ff61f7421340419e5e100c08b8ed703f6046478f806d09be353407f80411e36219c2f840419e5e046408a80e70fda01041718e6f0c2a2dd2020cd671aba010477a47ed8806137c6a68fa481bf045c76b81fb02323c7c03684df1a9a03fc06f871f0e5242e43f087ff0be21fb4287869f1e360fec25986371e6d037e08b8ed703f6046478f806d09be353407f80df0a1e1a7c2598f3717e23c6c2f888e121461fb25f8cea30c6d238608b8ed7022a359c6a688838012506a3f6cd4d09be114206fc1171dae01b426f8d4d0ff61fdc85180df1dfa059206fc1191e3e03a418182ff1e6e3c6c33480df1d4612aa06fc1191e3e0bfc78d83031e6e04544418d6680df3ccc26f87ed00de3cbc20788e11bf6045408c8d671e3e0c0c17f80df1e6e3c6c3fd86372172220e05984c317e23cac6ae888291c33ccc3f6806f1e5e137c62b872f0e6a42e43ff80df1e3e047c08e88e11acd315e79987ed00de3cbc20780e118ae359c08e811b1e3e3b5c18182ff1e6e3c6c31b86690966403c86080ab0b2e3bd472693e1049e3b2262bc06f1e5e137c7308f1f023e315a730c40f1a9a0c0c17f80df1e6e3c6c3fd8637217212cc87b832110ad315e0378f2f01b2137c6a680ff11c21c7c39488210ffe52ca4bac1c11d4d238676b803d1a9a506a037c4df1a9a25d43fd87f921721f743f7872d00de3c7c08c811f023a37ec76b8d67007a506a037cd4d06060bfc79b8f1b18ae37ec25b90c11dea093c0378f2b04fe01847308d6702363e044708ed680df351c280856b0ada06f40378ea69f0303a4070840708fa00e423186392095398691690f698af04546b38f351e6e353413f8f2b008612d41ff842692eb353407f850f096e12d46fd8f2b02323c7c1818c568fdb3ccc26f807d1bf6045408c81171ace3c7c3f6869f01be3cdc79a8f2f04fe362c79547ed9ace3b5c6a680ff0409037e6a680ff0a1e12cc06f420580ce1fec3fb90b902ca000c03d40df9fc21a7c79b8a4106d901f679984df1a9a03fc045807d1ce201a410080de80fb3ccc26f8d4d01fe03a407380e10fda3b5c08d82051ace3c7c033803d00fa1ef4753897520f612ec795869f18af3cdc13f8f3492eb04d46b3803d1e3e353407f922d21fe1c8439689750d3e315a03ec03d1a9a03fc38f87f700fa143c34f922d18af12ec79b827f1e5527866b3803d00ce3c7c26f8d4d01fe039c25b87330a1e41ec16582cf0fee357478d87bd22460e8475347ed9e6607ec04584df1a9a03fc4f080df8fda037c3fb856b0a1e12cc25b8c5693c3085c6a680671ace02142f089e09a9b3cc423c847308da359c7958f2d1e6a047413f8d139e3e344634f8f369a0b393467ac3f51e5d315e7f08f2e96bb208479e4a358d3e3c7a4e5c4090c6e12ac78d86530c2a3eb477a43f5837a0704753812f07e9269e51890c105960b3c77a899f97e23c6a4bac0a7014a0b3c0de91451e3523860558e4c84c7238413147999cc24b22393c6fb20fd0b5e16b899f0f3d07c60f8829f239116362c6801a8b0f2f548f3864f129110d605a82fa87370e6c47e43a392ea3e546b1430b8bda44da0d6d11f0d3901ae0d68f8f0762315c097806b127e) (q (ReplayFast.packedGroup 6 0x112c25981c71d4e053ca2c8033024604c40968e71034a17dc91b41a583fa101c7ab84631efa462c6ca8f2f01f6136479991850ada1d3c84687ef034a125c1c682c911d1053e013805f080e112c2d29445029e009c02f8407089600e403585b3161209fc79b8a3500821e4a0e3cf31004e017c203844b0cfa0254097897d11660104013805f080e112c33e8095025e25f40848157007216940ec806b287215447bb91610f960b442dc41579c6e0652084c12f03a222ca013c1410a5e3cc4013844f1ce218dc3468d67021a04240ab819517b22abc10b85671016204484d8725230a43fc9ea91fb038d04260848f2d085e101c2a0853f0d1a359c0868f31004e113c73886370bae174476b8f331efa1cd47539185200a1c9487f93d51bf63bd40498ddf235d1cd602f809503a204bc4f38d54885f1a346b38f31004e113c73886370a5e3cac7b7940f0e3e426c39a85d7085d1cd69dd940e8d1b009c31fc04107e518de020847308f23cac6b3805f010d113e798844f08f217c60bd8d66889f3cc40848f2d0a5e154c79985d10ace05e44058b5d1dad0426798844f0212175c0bc8ed6889f147482b4163a296058c802842f9dae0bfe8c28d711d4d0426798846d0a5e159c0bd88112296359a013c51d207a3cd40848f2d1a5a1194798852f008234fc6fd80271e5610bc2408d672296037c80288111e5e159c2eb85d11dae3ccc7f282ed9d4e05e4024d1851ce1009e00a80490976009a084cd2d08ca14bc020847f08f6359c7958f6f19ca010ca078fe11a7e1c847978be10fb6042211ed40f096a0ffc8e58720845f35446fd410987fe1092082d1851d4d037e23880d98806138c7d290fe81af061476b40a9896e5042053c0a90fb1028e27084df1e6e2a4c799407d89763942037c4b70a1d01060518dfb022a359c03381191e3e037c799807d1dae07ec2ea806f09be01046a680ff01ca035c78d80a705c63574084871f0e4a1dd41cf82251d4e0c943de40d780ce07ec2ea84df221217c43ba90b9044a0cb408440a78082039c12d839d0581028e06f8f3300fa3b5c0fd85d509be353407f80a30a1e1ff43ba821f014e393403e8ed700de03940de81c10d19028e25d80a31e55029e06f8f3300fa3b5c2ea84df1a9a03fc02281c50e6a3cac0518bc50149028e03780e9096612dc78c8f2e80fb037c799804101d2039407389b9023e37ec78f807d1c9a028c3ae80a705960b3c1178f1b1d4e07fc12d82c10386049c8cc40a781461cbc07280e701d226e46fd811b1ace00f403780ff089e18fc0538f2b1e5e12cc78c40a381ca039c07489b91bf6046c6b38d4d020901f607280e701d226e46fd811b1ace00f408f806f01be3ccc02086bd1a9a03840988d711d4e07fc03e80a304a21f2c1fd80d7247609c430a82cb1e5612ec22793ad084d035e02080a304a2039407380e9137237ec045811b1ace00f408f8f1f01be3ccc26f8d4d21ee442c390830305fe1cb479b8f1b141e0e741608669059618fc79740a381ca039c07489b91bf6022c08d8d67007a047c78f80df1e66137c6a680ff1aba3bd487b910b05a61c8418182ff0e5a3cdc78d863f014e18dc797407d823e3c7c07280e701d226e46fd811b1ace353402e805f1aba3bd479590f705a64394227406f81be010435e856b00de01f4753858b0dd21bb42cb80a31bf607040e18ed71c9a046c08f8f1f01ae017402f8d5d1dea0bec79582d309762b5a06bc0410ad601bc03e8ea7014637ec0e18e4d0262037c6b48da08147037c020856b00fa35a4753806f037a045c76b81bf1c9a04c4a2e407d80de06f43d6804080df037c799806f047a3b5c08f811b05da37ec06f8f330146036403e89e11e5a035c79740a381fe353406f8f3309be0bb46fd823d1dae046c6b3811f1e3e16c401e8825104642e439690f70652028a11ec0df1e66137c07f823c8e6b12ec5e285008e6701b479642ed81be3ccc26f80ff022e3b5c11ec5d503f616c43e48777043d08be02086bb0d7a039c16582cf0479037e1178f2b01be359ca07871f0fc2426c00a8f2d0aa60bb4738468f9ae215ac2c28d471e5d08f652c8f1a845f3cc411780df823a037c78f422f808235340728d67045e3b5c2eb868f1ce204dc2a981971e5a017c8a587751022159c297873303ee08f2399cda1230d1a3e1178ed70bae353407f8d2703f20bb438790050ee61c94112933f02110bb60209185219e3a9a117c0411a9a03a407280e7137237ec87f871f0fc2426c1178e71230a08f68428ea6845f010435d8d4d01d20dec2a98f2d047a08ec117882d26ea36bc37b83fb1e5e0e746ee873e81b7175c88b941a8083036c6fd81191e3e010406fc69f0dee3cda06dc68f1e560bb407080e90082039c06f8ed713b63c7c06d8d671a9a43fc518871f05960b4c16787d71dea3c6c34f8e6f1e6e194c33491031e5d1a3e17680e101d2010407380df1dae276c78f80db1ace353451882d31dea16ce30a8f348a6b136c79742ed81c203a402080e701be3b5c4ed8f1f1a2212cc02084b71e5e16046f840df81b6359c01e8f31008235342eb941b0e421c94394872d0eea1ffc6c88ea701be3cac29a84b3096e0bb229acd4d01fe039405580a50a1e393426d8cf481bf036c6b38f31007a3534a0d87290ffe1c8439685d70082039425d85011b1602ac68240db9e62) (ReplayFast.packedGroup 6 0x1374236807f0ff61fdc85c80a91e5e04246fd90ff1ace05ec0c28e711dae07e40374109898634fa03fc05f1e5a01fc14c8f3108da137401385cf0212359c08683230a1e37ec25990ff26761c9424488110c2a018c2b4410980be3cb4798846d09ba009c2e7817b030a39c47468ed70c4e07e408882fd00de1dbc8fa832502110a66798846d09ba035c02084091e5e02a43fd82991ace38dc0c2842d1dae384c19087588533009c2e7810d06460c8428740a99e6211b4a23407f9e5a3cc423684dd01ae009c2e7804100fe10240388f2f1c2637ec08380a880ff14fc2978f2d1e6211b426e80270b9e159c405880f0fc21fec9ba8f2f0aaa16dc27793911ea212cc6fd81070a1d017e03f805f1acd01fe03f8dfb0246035c01380a3096612dc797809909da3f8479a8e0528b239ec7d840a39e6211e487f87290ffe1c943ba87210e5a040406b80270b9e143c26f84e109b63ccc79b8f2f200602644d38ea71e3e36440518ed680ff3cc406b8041258234fc26184b31e5e136c02f8d67021a11e419187fb0ff242e43f793d500f601fc77a8009215a0b8c24a923b04fe0a6202fc05f008211f404341238082048c096812f1ce23a9c0fe82ff1bf6069485b87570ffe0c8c71b8d668647035c0208d3f1e62009c2e7810d08f2041217fc12d1ce204bc75381fd02463cc401385cf216e1c3c80287730e4a364476b81851ace11e487f41df81ae009c2e78133281e441c43b40d7804e035c6fd81df0b3e0cd2117c4771e61055e0bd855a820b12cc26185350a1d035e01381bd0b9e041479580d71ace08bc76b81570447040487f82230e4a3ccc3ba8aa0845f08cc01341d19ace055e23c8f3081af035c01381051e5607440208f31037a173c10b85e102ae3cb423684dd03b205ec73841d983f237dc037876e82af11f42a9815683a3040c1198ed6820b0414080810301ae359a082c1bd020a39c43cb85f082c73f842aa4105837a04143988500820b06f401385cf200a1dd48c28df71d4e074476b40dba1fe04043c140d98ede0c8c1124049825a5172021c2fd01f9009e79880270bae3b5c0bc8e711e62009c2eb8ed701b63ccc0828f2b0086119417f8f2d009212046b38163229615ac80291851d4e1614797857101b212cc11740499e620bfc02180270bae46f476b4027820a3cac021804902f239c401384dd0409009e02481051e56017c01382ff1e5a07640fe8ea703a247a2190c4b71bf50bfe0828f2b034a010a0eccf3100861194000806f0e3e07647f88d6683b30614024c1051e56010c024819589023cd2084cd791e3d01be3f0909b08a2005c85b40499dae044406d8f33020a3cac02184651ace01240848dfb21fe088c0ca872904261ffc1fa8f2f09b601ba084c1110082024c9608d3f0966130c79784db0a1e1fec3fc90b90fde506c9ea80091dea125417189af11d101266b38ed701b63ccc0828f2b1e62010c23281bd044637ec0ec8ea703ee461c3b9870f02120122111c111007a43fc39087250e5a1dd405290db1b2212cc1904109837a359c06d8f331e62076475381f7230e1dd42a9914b1e59036e0828f2b1e62010c06d81bd021239c40bd8d670446053c76b4223821210ba0a7d1210eea452c10241099e62041479580430212053c6b3410982be16a40828f2b0212010a06dcf310b520414795804301b63b5c0bc8e71029e04246b3414f88ca053c102cf2d034b11ec79a414f821a080400084e91c29036e0828f2b0086036c10b85a9032a042623e855a81b707ec08884df1e6217440828f2b00861194020817b1ace019c0a7850f0966384c6fd808b007a43fc06d871f079e04240b2414f83f604443fd87fd040a42e43ba90ff00fe4f548188dfb06463bd48568f1e820b3cc40218465020a3ccc2e884df034a3b5c0a78e7102f6359ca078d6f0e5206f43ff813310ed053e26f85d11e7a044441387c90ffa1ddc287814f1bed06960828f3309be3cc42e881791ce206941008ea71ae215ac2d88185104a359c0e3d0b9281d06960bc8e710086461400a90051e5a1c94a0782ed1acd04160d28ed7030a010c20d81a51dae071c7388d67281e1c7c84d87d70d1e04120d2c41b0086069473881c782f650820d2cf310bae04440218465038e04cc0d28ea7025e083c80182230369069602181a51ace005479682ed88fe3cd20e3c1f91e6206f48c387710e5a14046fd81d91cb23a9a0d2c15f042e01de03b8194829f06f409940158c020052099c041096612ec69f8dfa82130bf4192833d1e3d010e01380431e62454c0a0802700863cc48e291c7068241448ad404380861b3479881091e56010436d870308e618fc6b3940f0e3e1c943f0909b102200542b48f2d0bae154c76b8e710412461412181d11d4d010e3668041008604c61f98d6680873ccc79885d11e623ccc0848f2b008611dc0988ed70ad205e44058e710826426c17f41318ba643a4a0d4109826604c479680271e62053c6b38471034a12cc8a59005038e3b5c08487eb0e5243fca2f8dfa821304cc0988f2d00be009c9ba8f2f098228fc2fe810905d910be0bc8e70838f137423887590ff6428c85c888308a106960988f2d08e2009c020933b08123cbc06f93751bf61f9c6a88e1303b21dd476b81bd1d4e07dc8c3414f80be01040434133826204cc0968bbd1fa504c602f8027080e)))) (q (q (ReplayFast.packedGroup 6 0x16140dd813509de3d44795820f0082026407e8f31009e010c25984c700ee2ff415e89af114d01de23980271c9a14cc02683fb081e109479680618fba1fec3ac4043808a37ec798800b1e664dbc0e98ed70bae16142778f511e5611cc0138e4d0a664e4474f83fb019e3cb2005c0451bf63cc424680271c9a174402a80a30192074c76b81fb00ee044410f87730ede1c3c407937b1ce2082c09a800b1e56130c084804309da1ccc03040438132010407e807d0955002e08885d103f6087c3b9880f0e8e1dbc04c848d004e393402084730eb6002c007806100860592064c0a3008a37ec2468055009e3cc42e885a9004e393469d84c3098a3cac90b85331576178477b817f153e294c738832d01b63c7c79a885f1e59028e0228dfb091a015479885d109be009c72681bd1a7612cc2618f2b009a14cc23980a30a1e1fec3ee842a81473cc40228dfb037a123402a8d3b09863cac23980271c9a013425987e90ba2137c0cc80c9018e04440898ed71e3e05fc17090ad1ce23c6c77a8249213a21f44ff40559ace043402a407d809e4c9401c831d10b501de2e980271c9a0fec204840f1e563cb42998469019d01160138e4d008a01f476b4045804e393403b8ea70386011203bc48d014601dc79985850266082402281bd1f864dbc2ac4133891a028c03b8f33020f009c06bc5530325028e05181231e5613b40138e4d0082011425d81bd03863a9c0bf82931ce2035c7998585078a223a06bc10709be035a098c1312006104c0da41319eae02640198021027a04ec2ab8da71ab1048e020947481b74dec803937881473cb479880271c9a01140de81c31d4e05fc73885e71e66174426e8201014502ae0138e4d00fb071402240779ace040402acf311e5e009c7268d67007e019c23c85d100f61c7c392881100c201548488f2a80c320843f084df0ba23cbc27684f11e5a3cdca3c8625105a15a434586d10b5e10143de926e80ab3cc42e88d6708f2137c0138e4d007e01ec39487ff0a1e12cc78c856b1ace3cc423c80271c9a00fc03d871f1042174426f85ae808b01dc05580610246359c0228f1f00aa48ec50582cb0265015603b86150155011609181d1024601f41658d6700ee009c7268055024e3a9c02280db096612dc79784091fca3ccc09883651dad048e03b80ab0082427c79a40ab9e6a02ac03b80410b5502ae055807d9ace0744438405580ee009c726804500fa102408480551ace036c87f887109661c84837814d0a5e048c0558061089618542444123804e3934022807700fa042402a8d6710e20b2c06d84b324e202ac030860f02463c7c099c2cf21de3c6a091c67700824cba055c2cb01360104091912705a1015603b804128ea0152052c4091aae3f8202ac0771e6201f408480271c9a011405284b300aa05343a1874b2276204c0558f330ba2159a055c409004e39347f293c700963a9c2b590f3040e3b5a02ac07d00ee102405284b300aa14bc0ca844a814b01dc03e8107004e393402280a50e5e1d1c0a6852f032a02aa03ecf3100ee009c726804500823cbc25b807d1ace04cc2328e36826701dc0138e4d008a3cc479784b700fa359c0208ded28ea3cb203ec47901b501de79580771e56009c7268f31002f14043978747020e14cc3ad801700f9048e6b38ef51e3e3574690410f8082009c0918f310986384c0de91690cfe043c0f1859913923b5c13a83d51e66053c2fc93691ace43c456c410f8082009c091805b0986102404c8e1322d204cc0ae82751fc20f542fc885b232e043a0aec67f004e1494731858b1d1625f40e98ad9032d04ce26184091fca366c9e34131804e39340e285d50445048e2618e1312163d12055cf451bf6041c2048f2d09ba009c7268055089612cc798812302fe3b5c05590d50eb1048e04c8027008239c42ad91e3032213bc3aa82fd268e3a9c2c28bfd12de0df474b410988ca010471b81d081af022c0138e4d00820494100906b05420bf43a782930e5a02ac76b40a98eb6079c3a140a3824a482203fd37912b61d6a02fc4b3096e112c02d8dfa8093503c8838d8a804f009c06b805f1e560124738812d026647dc0bd8d67014601fa024c0a91ace01240978ea700be3cac151940e8153009c0c2934480ef11cc798404980be3cac79880410092119423b81308093057c02f80d7004e012403b8d6700a247dc0ae404980923a9c79880270b9e46143ab900510261c942b3852f015206146b340a981ae43fc03fd45d1bf5012602f8f2b00923ccc03f81851ace137c0ef407f809217840134049812a01a40248f2d00be3cac06b804109e6083c8018d7b01fa3cbc2b582fd012201fc76b81f909b604445a4407f80be3cac01385cf030a33046b34049804e012402f91f68093035c03f8dfb0152012473840a982be01fc6fd844d00be3cac013855b0b6e16fc12a80151d4d01fe798805f1e5611a406b80270b9e13740998107220a143a02fc0d7004e010402f88930b3a164c6fd80a91e5a042403f8f2f13920f5479985e118623cdc0838d7102f23a9c2e18e71061204a43458928821302a4081cf2d01bf11b479840a980be150406b812328b101fe06b804100be224c6fd80270b26173c271807f1ace05ec73881851dae040c0ec81c11d4e08346bd407f81ae010402f88931bf6037c798405f80be3cb479880d70082) (q (ReplayFast.packedGroup 6 0xfe019816d08a5009e075820f027e00e2005d07314090006020800100160694795400b9e62010423280271c9a01246b3803f00163cbc299823c808301246b380411e5608bc0208f2b00163cbc25a8027008239347958f310a6601240c9816d28ca002c797804f1e6613941ff8d67007e010c76b84250fb21f7c3eb8729092636cc87f856b1d4e1b5c6fd4041809a012c0058f2f00023cd413f8f3709ce101c0248d671e6211e40278f330ba232f4020903f00bd013e0248107000101360248d67021a002c79780011e6a09fc79b84e7004e393401f84b31e6211e403d87290ffe143c2e880d71e65012e0008f3504fe44e2024c0010246000417680271c9a3cac0058f2f096a3cc4299847300922e9465c4049804e3c0a000c10300863b5c0008049021a029a024c00b1e5e3cb49ba87eb0e52010c76b8001004e393478080a68083010c76b800b1e5e009c726803f021a012403d8f2b0e521ffc28784b3096e38fc6fd4001800239c40058f2f1e5a010406f9374808b0e849794041804e3934092800b1e5e100c27180410fc61f9c3f79005092a07ac8c286531e663a9c04a89af11d2337c1d09156800339c425980271c9a04940058f2f1e5a100c03680431dae024402084b7096a37ec795805b1c7e45a43a681bd1d4e07f402281131e3e0b841738f311e363bd40008249109901160fe80271c9a049479680431dae002c79780450e9e1c3c846824703420bf42b68f33041226e427b8f3706060c1c78f82e11e3501160fe802705423932021c0ab1bf601140218067202d010e02185d50222002c79784e503f602440138e4d009a429439c8e45214e06f40df8ea700ee012c795811100163cbc02184e503f602440138e4d080e013c8e18e70809f01040558dfb00963cac02d80bd0596024c09a8d1b00720e341d0824505523c6a026c0ab1bf6012c795805b008a024c02185a9004e010417e804d1ce2015403b80611e6e0c0c0278f1e80ef3cb406f800b288e3cba030c407231609fc27a863901fa154435f817702e618f44f7825106b101560558dfb00963cac02d80930086175408881fb0b52002c0138e4d00821dcc10f8225037a06fc19280bd11263a9c78f82e105ce04d492380f522de1622026c2fd0086175408881fb0082013478f80550e1e1dcc3c34055804e0b94726404f85fa02ac6fd804b1e56016c02083071e36451c17084cb0992068c19d404d804e393409280430baa04440fd8325044a1dcc38781ea809701140558dfb008617540058f2f0092405a022c0430baa04440058f2f09ca009c7268465008a3cac02683ff096a143c3fd87dd26d63cc2022c20508ca02ac6fd80430baa04440fd800b1e5e0104201804b1e563cc441687e721461dd43fd8045230d012e0058f2f0806010c2ea811109ca12d428787fb214620b2022c1bd020a384a021cf311e66002c79780271c9a010405581110bae37ec04989af1e6e010c6b3803f009211e4a0d8f2b0e3e1ca434f805b217e1ffc78f81050182451c19f82cb1e363bd412492e8808702ac6fd8f311e66002c79780271c9a011479680431e5612d4030804a80873cd42408042809712d49b640438156010a022c041012626bc79b821509e603f41878a3480873a746fd400b804e01146fd8055009e010c0058f2b098611f4052400b80ee06f402a800b1d4e012c79981ff004e39340938f310eb61d0c84d937b1ce236dc03e4077808a37ec02a804f00963ccc0058ea71e62009c7268041017e130c79584730ba214cc2b380271c9a049c406880b20de426c3ad937b037e028a021c0451bf601540278f31004e39340208f2d00ee02fc25984c300863caa03bc04b1e663cc479680271c9a002c7538127008a37ec0de807f021e3caa02ac04b1e66123402a404b804e39340228dfb1e62012c25984c31e5601dc6b3940f0e421f6c9b680d71e5901de02580451bf6130c79584b31e62009c726807700863cb2051ce7100fb05fc76b4077809601146fd80770172103c79a847f10be34f46894077804e01146fd804b09863cac0208e4d00163a9c09384b300ee02f40de80a31dae3cc43ad87490e4a503c6b3804d08e614cc3a587df084a10043a1913b0b5212346938fd7034205fc0fe8e7080ef009c7268f310a660134239804f1ace503c39087db0855012e27780271c9a002c7538127008a37ec798804100ee3cac02580c301824c940de80251ace1d6c6da84a90e86032c2b58d228097009c72680771e5613bc0058ea7008a37ec7988041059601f4012804f00b212a40258d671dea15ac32984771b723b5c3aa82fd056a3c6c12482ab038e1e5203ec0771e5613bc0138e4d00163a9c09380451bf63cc402080bf037a1d6c3a1913b01463b5c0f1807d095a15ac0d080cb03fa1d1473880a782fe359a051c0271c9a3cc40058ea7024e07dc6db407d87621bd41754077808a043c6fd4043814e4db2005c0451bf60264020800b1e6613bc10780fd008606f48018021006a02f45fe89af12c1010e79880451bf6002c79984ef0b0a3d447958473004e3934299804d041e010404c80fd008639c4092875b0e861d2c85f87e10fbe4ddc7968fe11ab212cc212801900ee223c0e98ed70bae36aa03bc65305fa0e3415e82af1e35010e0058f33008a37ec013936f03a6065c0228dfb00163ccc9b781d31dae) (ReplayFast.packedGroup 6 0x4469839134821f17e41f4922904da0aec7d08ac4821b085c8d041098626418417941079fe64b22017c02f003e255c1384105828e314a081d3030c3504067628fc71dc503d68068bb481df252c42589a481bf06743d4407180e233ea06bc06b0cfa3bcc37e858c817b1bfc34883bd017a15ba067c6cd0432018a065d37d00c503262fc83f104da09bc0d884a70071030e4c5904b077634ca060c279000102f633b91b7129e253205cc51f1dcd02ae2d283b1017607c449f40a38d8e14b4315407f9b06058a02acbed165a1b1402a933f194101e61968f5880ab0eec61e80ab25f601545c480a3075a01e403f838900020a3c7db8f732292161a055c0790146029e3818eda814730f45968ca1065a2fb402a8b890cfe01e48ea834304c20f449d387cf19fe4bec3dc8efe80ff30f497d8f0d00f20e24000407d8cf6370203ccd0300f201ee1dd8ca11a06232c9d74077919e018a02ac0771a06015403cce991879015602a83bb194101de02a8ca1209230f45968bed00db1b1420e40678d8a099459d806189d63f3202ac32b13a22fb2025c685065a1a1a024c59d00c5010659e8cb31a2a2e746418f4b17fd00f61e49188803300f4024800106c6009c2328d8d00c2006470780551ea500f60138049007e012c0b5805912fa213c82d8271140a3fec0368380803301840138d8d009217cc01f804b00020d8c232824f21e205d470784fb1f0a00f487b85f5239e1c7c3908f6b1f26423c3ed8301050209f400c8427096649c46e5804080c3019c013803f00c23fec036c55109110186025804902d617cc01f806104de2dfc42740618092009c030923a80cf0124013923b009605ac6ba884f00c30eec19b404b809200041b18027012a025c04480930132383c6c68f531f263b14080830502e2012c7408f9b03fa04a44354055a32643da025c0ef01da03ac07080490be606b2024c03f08ca0934024862308ba234c1b1804b012a02647c98f8d1d8a4ee43f39005212a0dfc740404b809217dc01f824d11a6483422e8917090d012682e803f9b8a018c75e91b500922d040338acf009618843749009166200fc7bf8943107e3d7a01fcdc500c646d4024804b0c421ba48048b310d8618742fe86bb0d723af45a08067159e1a142f6803f15be11ac0cc80551f563cec585405580c646ac52e918f15e1012e8da8dc500c63af40248b4100ce2b3c34285ed007e2b7c594804b0836110421e843116621b0c030806d14ba4a14246805480db14940318ebd16823d542cc897d08d628640cc81af15fe3ba458540619652106c5a086850bda2b7c59c80611efe144c28d881b013646ac4a185a90332210c42488050faa14e42848141167a07a432d82171a722c62033d1b51b8a018c0248b29116e1ba40eb850916790126024805f804e067a024c03f004e017c8da8dc500c600fc0138d6314660dcc1dd804880bf0cdc18783bb07be0a44a29403fa36a3714031804b1d7a009c8f3814323364fec33f841b088210f448b85eb0bee2b3c186803f0136017c179909702323d5403080670d0610346fa4067a8a60f7c1d1406196822ca47bf86850fe2195a02fc09b053e0b846b18b4116524b8442387f5097a12347bf80558a1213fc59e403f8cfe479c0a193fb0bee0c3403185eb1d7a0be40ad829f007e2cc43618b41226e2b3a01fd453007e1bfc1e1838a807f0ee41e18078804f46d401f8dc500c6009c025c0970126012c33f854a8097024c04b918d03ea2482013c03f1d7a012c013847d010a060c2ad91e327f6478c8cb8c050ab2245c1e286bd20d20c6412f4027807e46d402a861d0bfa17ec35c804b010602140c1818b0312155ca12802713c64dca02ac03f2336187435c804b010a060ca12812a809700fc041804b0c42186c23e923f12f9012e041803f1b8a018c75e91b50cfe4c94025861d16561ae42fd816d284a12ac5f08fe91e15012e8da803f00aa19fc37586e301063af42188e03010a012c5598a3d222a05fc1fc4055807e0214041805508fa183402f8641251e1a6a02fc03f0106015423e808500be28cc92882851809017e0ba828e80ab187478485fd16fe0a3a027c1431845010e04c838b0e0e3e4c5138a45091e280a01fc0cd0be6014c0218617007e025c760814320e201361dd83b9069500fe02186170c1e10c423e8085007e46d448b8e8b049e0134337840d009649441e48c04809b010c21e91b5086200fc911808508763a2c48b824f0c1e11f406685f30d0601344d7928f063a49440d68c3b1bba4e6c8af8acf10b220fc3af8b3b16823dfc4a1404d808610ec218803f1d1611f48da804d16ea37741ea404d80961bdc928404b866e1c1c1c5804981ba3daa021c0cd0be613ec02480431daa13d4241404980a6033401780971d82050c33f895720e24eac1ef86bb20a23f741a54043807e014c4be884f0c321b8c37c82711bbe120a01fc03f08fa183c8cb402d805a00cc66c4041a70a3e6a01fc0cd007e05ac27d80430e0e02140b68035006600b457b85290be646d451e86d31c56386c2ab938d201e173460282fd1f2e3e147c984db096a01040c2824307b6396c2998ce680833a040208190808702140b6802d0a5250945594041825e3b8c7628111268d00fe294802d0066014c01f845b00822bf410a808513c5010601f845b005a46d41c580851565))) (q (ReplayFast.packedGroup 6 0x4b1413f92c880c323cc030402d804200b20f8c63504c501ce2ff807283d7147420c41e78bfe18120f1c8452601077e3018cc683b317dc73f41679366059a0e9c20d073d074635c8ae0839f19ec8a741c989023fb20c4c1891881071e37f883c838b29cc77c41ad97aa2d6a0d1cae50d8a06b40b281a3163e3d6c58681c7160243e456a81cf0389071e0d18b1f02ca06b439381c58a122c6a0e0c5a3055a0f9c30886d8837f1b9429841ad82ca3d6c57286c503462c7c528927b1619068e0b281078b7a041a0baceeb0dca1b620b2c175164205945728f9f164105d60ba8ae51642068c58f81ad15e629420d6d2830d122c720d1c17515ca19f42ce899b16020d145798a51137a2c7442584431c3105d60ba8b1f1cda050c0ba8b1f0dfa2c342ce8b2115aa513410b85e882eb173c0ba8b21161a01ac56a92dd030b175ca264175963e2c845868a5104362b94941944d163a3f6c56a415d992a0cac5be41539f8a313a053c0a717fe054ca0e40a79eb6029a0a9c3bb014f054c5fd93f902a62fec0ae816317ca2f2c0538bff0e0e17dc031817515d60984434832d0f1e1c6414e86a104e63094341842282bb054c5fd80a70cf6061400a9407053e05745ff86c10dc21c543e388631f7205d45d7415d82a605720c2c15317f61b3c053414d8d22501c367814c82c72f2c575818503461c1c0b18bfe8347054c5fd80a703462ffc0d2c6491071068e1a68174830b2f2c0a98bfb014e2bac196806b14ee17dc9148681128a1a44a03893d030a251c36793f910b60a7c246803917ea00545ff904b033a1c740b38baf00aa40a40ba41a186821afa0a9c0a7128a054c0d18be503423f645ff86c722a645da0d0c1a317ca06845e586230df62bac19681a50b4220020d2d0d100a9068e0a9850517b106860a981a1184a2f920d0c3c3128a029c087867f07522f2c3838bff0df638d402a91b315d5054e014935117fd029e05385f903422f640a9802917fd06860d08fe303462fec053815317fe1bec36c8b2f171a2ebc5758337146609e4793846d08e63c8c7028f2083432bac0d08bd902a641f45ff41a182a62ffc1c480a703423af40d283bb13a9069600081a302a62ffc5fd827920922eba0d0c46503462fec053815317fe416c33b8d950e7606947f581a1000209e45d782f10dbd06960a98bff0712068c5a6832917f6054c5ff90491e2e2eba0d1c15327f22ffa0d0c15307122ffa053c1a102a62ffc0d180a7179506865758bfb02a62ffc0d18bcb034212745a69049175e2c5c41988531309068e0d08b4d15d612740d18bfb0bda235c4298833161e067c5d741a3969a0684575815317fe19241e78337065234bc59d41a1893a054c5ff868502b9067e0a991d717fd06561c580c083171b4443188690f3a1c640b5cfb509d616b20a9c16b02a6507205ec3b90179054e0c58677280e0a7c5a686c107763f8c59f818b0d9a032c0a985df00aa454c8bd418ba83a2d342fb86cd0d82062c38a92dd076a21445e585ad256a1a0c13391528317127400a86c122e21abc8b141858d22238a0bac9450bee19fc36686d5241a05d40318e8b02f2117c9f9915282f310c44464175986e1aa2051c295014505ae9a88bfa82c72ebc24e88650f9e20cc58b815da7f22fea09fc5f90cee009422492271c860e64891911901f612a209dcd370dd208d2064d4370e11018606483e8803b393c24c401580c200540148c82802b005400e8bbe802b0054641802900c1005600a8c5d027604fc0ae816302cb098403141639f3e2efa0aec061186e01ac63f8b610d8e4bf209fc141177e1b140308a99028e04fc02a4015977e1b1403080150276050409fc43900c609847494083a54245c200acbbf00aa04fc1c18015028e2a64118852a802b0e0c0308e5b02e2064c0c88e230106120423f822d0462395472b802d03660054718413f828204ee2ec8bbe80c3059409d8061190631944898bbe803b00745834061a7f231fc09f8b61160e0ca409d816500aa1b0c7ad8c5d02f22cec0308c80827f4fe40ae867f160e0cb463f813b02ca0154634813f02c61414637806b15322efc0a381791c920614640416382762c1c63f832d027e19fc0b189a10c2a182c0bc8c810e76000413c8c0f02d63a2c634817519d614148968c6f093e35aa0bacfeb05be36147ab832e82c72c1c1968c7f02761b7409fc387177e303c7c5928882772efc09d8b0704ca2d84035816282772efc1308a9902ea320c0b28c6902764e9c7ad8c5d160e09945b0818b083604fc44a838702e2274a0c5d3a718fe0e640bc8c80827731a433e813a830b17e4526417982ca01543618b07065a05de342885482eb059402a8c6525022efa0b9d2ad10c5059e2d0905282cb31a4344813a82c731bc2828c6882bb3d6c62e414f8a3a00d432a816d0d7e424c9c6413f981e01549fc813b0df601ac7698a99039231ea00ecc0f13421b346ea814f10c631fc3d587a70bee25fc5b0867f1f3a0574383813f003a49ac0948fbb02ce106c632850c82bb1b340a78c7f181e375443187ab12fe2d847ce85f702ba4044094415d98d201549ad8a99190a04ea0a7cc83181e188c68b9011019d053615a8798827f09849448bbe827714146374135a38e313a099d17f132504ae1d682ea82533b9c031412589e6277a091c59d0a75044e130804903ad) (q (ReplayFast.packedGroup 6 0x1c4781860f0716262ca18835880e3054428e8ffb00e2010e28e800b02a23fec1ac86bf02b2045c305804282af0134005851d22ae19fc80581570a964fb47fd81bf02b205441ac811723520d2a0dfcfeb1e06183c4c58e8507ca063a0abc1430dfe3a0c33f81570666392c6be8f0282af050c37f8e831a76024c005851d1752373417980ad1ff6045c0b68151031d045e01c83591c71030e2198bc0813343d417d404d9a5a050c21e82ad1e063dbc374809901860134506811717aa2bda08bc459022d01360ab845d08b602640df83331bde013420641bf8a3a10fc696903f285a10f415686e90016050c3a0815708ba3c0c7b7809901861c1c014838b159e2f8459480c11871055e28e843d1e0644c424240c39fc227b40ab8484813310f47b78d2d0132015e01b8056813310f4781809911e61c4c0614099887a47dc0058143047609dc04a809901da4c2c0df8e271af24c8213bc43d1ede34b428e827700ae0c6a13bc43d1e06147422c9131087a1164242423b801600a41c5423782da491c01c8a3f1c4e1a8a02bc67b0c0e015a0efc23b04fd015e15c8252806300c402b400b8016262c0d48171177906a628e843d1ef200fa018c023142d002e018800b055a1b94597400b83521aec018867f0c32489c00593f30286194422f8a0501c241cc1c189f283530d4478381a9173100c6018835106a606a497c8038835303b40708143296e255a038c51d0b4226cc038403186a20d3c0d4803080170d441a781a9001600c6012801f0286147494886e91cce2bda005c8f706a200c400586e9046d002e1dd80310286002c741834f0352500c6058d9f27d244ac4ed8ba88063050c01881bf07ca255a018c1430016166c6d2400b82861474371803123ee1c142ee8555080e002a018c6e3028600c45028a0d07ee06fa018c6e506a200c411b41bfa63636b20d4c19306a20d4c13b81a9013200e420793f28353064c35d835106a6077c13b867b028614743368673012e00e40d48541080e0bac3788554835309dc0c9835106a619ec35d8673012e00e47fb8a0908be06fc59781a884ef05640efc19303be1aec91342539c7a19ba0efc8f303260d445c18c74832717e44c5411f95a6381a08bc5fb1fed03be98093870365017e0a185a71b4900fe014801907860eec479805f007e273c4a989ad185a050c33f820080bf30dc4d994450b4a488c02e88cb22e21b1c51689c5208222ea02ec9cf1c5228e201fc05f00c609848b886c701dd00661dd8171147a00fc00c8f09073200a41e483cb01fa1a74042848508b201747fa91a50df101761cc8edd201e0f0c0b8854d22ae045c02e81430cfe2f546a441179b7e27aa02ec39924460174031867d099e13342ed818f028245c496e85d90d8e1cf202ec0dd05263f7c975401987860eec130803f00520d8c142922300ba2f54126824f066e17cc08b84fb004e00641ba829305224d440c382991de1045e0b8861300ba09342f983c3077600fc5ea802304a600dc50c824f00520a1491183cb0792098451e80fd010a045c524904f031e390c0a0829325ba17649a88a20822f0eec02e8029049a0f241e58a3d01fa02141e180330046094c01b8a19260217cc01f8bd5066e093c7fd828504c2119445a8291031e4da408b81de80bb0a141dd802907960f241e18261007e119402e82a10bf219dc6f1888d053a4c041558a3d01fa02140c9818f06de047c08b8a490e12115474582a3058242ac0efc68303be3e7c0539351144229e49cf8bcc83bf488c1b180dd04ee077c52a90f928cd0aae2fc837b071e11542a8805309090a8e012826f0582390a150c05d07864bcc148429d8a4a17141c78556852300a4142922307760f2c1e483c304c200fc0b886d3147a017c07e80850326063c1b78217023e045c524922511fa122c267861317520a4c81b93511f3e2f3202ec3c9007e01745828a3b27e2301422c8085140a1afc305848a850b3c1c28e8ffb173109de5a88b3b15e1077e0038e211c5e350c83a90fe83a311042188a0508ba192c2fb81df195500fe2208431140a10ec01f8a190d7e115413b8e430cee093c90f81d124a109de14883c3007e11042188a0508aa0eec014843d244610ec13b81430cfe09b41798063053e21cc85882851fbe39a427c80150a1231c213bc3c3088210c401f8a190876484c1488a0508aa0eec014843d244641a413b806325aa03741b98fdf233e3d9213bc3bb07861104218803f241a2814014843d2446098413b85f3053a0a4e06e8292853b10f420d8f9f014e0fac8b886c717dd0a667cf8a20852300fc9068431077600a41488e8b066d0a4e42c8fdf0f422a2c5b84291863e10f4911843b00c63f7c142ccb30a12327201fc60f0c1200fa02fc64b00bd0a063d992230dc109fe2058ab284fb4bcc17b42638a3a3c0c2ac83470aad097e8cb8e8a84ab17fc3198fe10cd9091e2858c9e848719fc29385291d1610d401c412d825a1994825423d8652379211acd5308de3b1a118c791002908be0d18329142508b68738798844b42bc00a42238126111469d41ab83563d241f786790de619ba10fc3432226236210cd197039e00e2105c3b105d5081e36084b30e22018c811927c840b09847cf42018d8a274442586e1063e09843e3930d05e507fe2cf8e5c83fb09840a0921900c507de304893083eb) (ReplayFast.packedGroup 6 0x11405d92e30df600d40de80c7001e000c068808d0116023c68c80750b0a083c0dd875120ee1c2c6718dc9025e1694739800703aa379c172874f0e1e41bc3b9814b043a43e476c88f880eb460c10681330799011637d8035008a01d401a808d0122023c7599069062a038c2bb8d6081c70244046808f1d6600d480f824f1d4209747e88ea90df641a402286f70cc63b341f688a51d2a3aec14a8ecb0ba6239205dc6fb00eb076c0ee814e808b022c048808f1c0224b480f820d006603ba01ac0910116023c03a80bb008a038c01a8e01125a4b248c1930103a600cc09e946d059100d697180e3008a02ec03a8159037e0ec487581f70382249c87e8034838307048754035a0b200d409790d71f1e12a20fbc0f7062245ac38541bf81c64b220acc0e3008a02ec7e592c881c702ec03a80e301f2083c1048213125a31dc97740e38176011403a808d01162de407189ed272200d475180c90ea20dbc6eb40e38122022c0478e01125a416483b8d6d00661afc07186fb25e615dc3338b2f0459038e0458091011e380407d84f709e6413407188b8808b1c9c03a808b012205640478e01056e0aec022892c82b302ec0ac82bb037d056605d807502b243aa0dfc9ed037d05660e992e319c504ce045808f070e37fa071cd45051a37f205dc3b1015b1bec056407587621bec056807502b202bc05d83b10596023404880e30cfe161c09993f90bf2376c0fb82e307323af432781c91e8a163c6a982351d5209ac75041f78b0e04cc2fc867f01120cbc12982271d464b8c34b9133286d04ce0468091011e4b949798eb280eb056405780b5017602240468091011e04cc03a92e51d66347c17181d911720c2c4fe8509145d01d605780b5078e01d42e48e9a82673b3c1ab83c7026507d64c68905125d056637d8158838306ec7f092070aba338c07c89f6837f4324257415983ba0ec40a7c5770ddd04d6045808f0f4904b63d08ee0822f3d6c09688c5022e286c4a8808d0116463a08bc12d118a053c48f81c11486045c2bb808d0122022c047859b133625444d594090f861e843f9883f026a0b6c57a865c829f15dc08b808d01220eb48e88a25029e20740df8573143616a4134414f8f8a05640a741c1838225420f3d2a71c3d070609688c50382247c046808b011e15dc0f383a7135624143e187c50f421fcc3b58edf143604d472f839883cf04b446281170e0a0234048808b0dde47442cd8a251436073e70f88151dbd070609681170e0a0eb4144867b14363604462808d0122022c5128e1f103e1db40c941bf825a2314046808b0ed6064e76f8950825b045c09681931a96290a0c9c12d022e1c140468091011e0a9c3528a24825b247c0968a4311da2544045808f04ca064c3cd82da832702348589409029d04b655f81179eb6053c048808d025a3d6c51281171436387c40f87c702b324144a841179eb6023404589510aee1184462811703961d8c8588905029f0ee44d54117822e04b47ad8a250aee11840468091011e053c2ba85730a22174c02b83b9219a4efc75a414f822e3d6c37f857712a2207c3e3890513560e9c71a814d8a12280209fc97f11d904b6046808b1eb625441dc89ab120a1f0c3e287f30ed604b44628edf039a15dc50d814111d604d42ca900b123d04d620d8091250e110c500412d875e1bfc05641179eb628da056c5772359029611880a680e304d4053405da07e14740a1805d015a04fc05290cb029e01c400580c9009a045c096814c829f3fec30381ce829b03241ac823703ce1afa08bc0710016017409f867b009a050c28e877b174623cc08b40a5815a01c4005805d027e032433d804d0d2238ec6bb85ff10b600e48258445014a465a056c00b027e017406480ad0d2238ec42d8af6815b002c026805d027e0324056898b00e219ec0a1851d23da3c0c5d1812d06b102b62ff860715ee1a8c332407180ba002c09f802300420d640c9405780ba19ec0a186ff10fe4fbc02b88f304fe0ccc0a680ad00e10536005805d027e032433d81430dfe4fbc43f8e4300ba050c33d88f30dfe21fc9f78057081612a401c8e7d0a3a1bdca368137274904fe02e867b0a3a04fc2d0892b1ff64b9c222413fa07e147402e82c31ff604fc2ca939d0a8a34c209fc05d0576147403f86e5221a150a03fc2bb0cf62e3487183c70dee46c403f8e268087017433d81430df6010c43f8b8d27de04fc15d86f721c504fe0a1805d0df621fc33d93ef00ae002c7ad814d009a41cc09f8117829e045a02ec00b028614740188f5b0df63a0c02185cd1f521ba402e85a30286455c1e680e721a6373202ec0310df63ea437491b51eb6050c83981f71e06147401886fb236a3fbc0a18e83038245640be855902b23f040a0805d0c16262c1a0804d11ee050c01886fb1d0647140abcbd3014d017628e85430dd2050c810909715ee283c1b34043a36a456428e81f50aae05f478140318062002c81f87070772055a018d03f11ee00c41dc804312a61b1402e4043806223dc0268043088a0a5a038c1430a3a00949488af70dd2486a02dc45f0ca1010e28e92ca8063050c28e867f0062008c3448ba28063055c0058919037e01c4049867f02861474222805b1e06010c018405b81261114111908100b638fc8c0924c837f14748ab40718cfe013400581430a3a152c17b8ffb1fd6))))) (q (q (q (ReplayFast.packedGroup 6 0xb841418ebb0f020a549f24059800e00d41e783c90e0d003e8458007006a0f3c38386d10d8e22e436a80890122023c00781bb015a117c8078f5d0c7618c402c892315c502b60dd802d0549003e0038035079e1c1c00780d501a20234048808b011e374c7598275201e3abc758817108e624a4732407f800e00d41e787070da21b1c45c88450796075c2cf83c30792371c0db8049211602ea01ac00700ea1b4400380350d9201fc1dd892480ff001c3648035015a01fc1dc8954815b01fc48287c5103a001c36486ad015a0234048857512e102b601a8007011e01fc05686ab0d5e1b2436388b90b8a496c37f83b90ade1a0c4aa8659130102b600380750da101fe1dd803480eb218c022c9a3000d00d601a83c3008a01d44508035011a022c497918f001626da03ac07510c61efc01a83c303e901d600380350daa33c400589bf0ac226da01ac92f12b2001c383808d0122022c047803511f617e44ae87670f3e1f0440c82db03ea09840318129136e3b7c70f88a101ae26ea01ac959000e1c1c044803512ba1f040fa84a1040e26c201ac007011a023c4e3806b131a02b40314007800e045c46a8007022e24bc01a895900fe23ec0458c28806b475c01a400780fe01d4478807f00ea2324003807f00ea03bc099891481df00d403a800700fe4064422811911ee243203ac0070116023c03a80ef042e086c4728135025a1da209ac007011a022c09a88dd1dbe233209ac0350e024ed2077c32b000e32c4046808b0eca072a03ac007011a022c03a81cb0ed61f4c86f407581de0994003821b014e00d4380807501de09841328925064e01fc08b809101160e149d38f75117224d419b82790a0a210449b849d146607841cc8f251e8a37e2077c3270116023c16a81350b0603ba09ac7a10fa2437a077c007064e022c04782d50f461dac729879b205600d40468091042e029c38088451282387c9da893a80eb001c03f80350116023c77087a30ed6394c2c19019033d001e03f8007022e222c450807511561b0c09a40e384ca15fa03ac117000e00d403a88b10b2a1bec2bb839b27dd01d608b8007114201fc03a888a80ff00d4021807f01c6001c08b808d0122022c0778941125e2244053893b0a26086c4ff40ef806a1bec59780ef00fe038c08b813d023302340458edf02321d9c4b8902326b504f602a89b711ba04ce729821b0ed61f4c8d04119811a024404581ce81df1b140718007011a02444589257115501fe47b80350df6038c003808d0122023c07787670ed21d8c811883f205642c408c8e1f0ae615d449d85a90d62241496489990d06265c03f865f142904660718007116225045038905028e267446c83c312e103be0718007011a022c07788b112823b7c50340ef8aee00d4003808d0122023c80c8119112222ac44b86c51c3e206440f90230f8e4a244828261113a0fa49d380ef1179046604680910116072c10b81190ae604be2d485e0823300d480c8577011e206440f90230f8e4a9c49d896d0d8a4a24482826113320fa49d38a1501df0c2c45c40e381c6001c08b8845112224bc09e80a681c7038c01a8117011a022c077812f0df604cc4c683a9023226dc76f8147240504ce0778133027b394c10d90468267211409780ef011a022c09987b10ed63b7c02a92bd039904ce42288d926b64af402a412f81c621140978015078625da097c0350df6038c0978b2f12a904be2bb80350df63b942cb83c30a122592077c0e3000e227407783c3112d04662bb93ee81df0d0c01a86fb000e1714a1486d908261a0c6ee888702be113431988b90d9609e41b5871b0c59038e01a8007022e0e3437d8919165e00d2056c261207500d601a8117139a001c46280ad10f21dac7298845146d02b6362895080eb022c04780ef1dc100d600388c5022e2734046808b144a00d47298a37039a050403a8d5b143501d600388c5011a022c0c98035822e273404680910116023c3b487630f4240ac7708e1f00ea247a003c007006a289408b89cd015a247c07180ef8f3640ac0468091026a1a9c2ba4035908a00d2071c007015a247c08b8f15139902b60a1905f006901d602e8a1a806b001c01a898900ea0f0c4d54075800e25443628881120900d60038951000e28dc01a891f000e01ac0a64035800e045c4e6808b011e04fc09687ae800f045c6788035000e01d405686fb0e4e038c50f891112e225044fa850313ba193446f8f4f1171038e00386fb015a0234048857707ce03bc36280e324ae25b2077c08d0122079c49d40e3800e1bec01a857707ce038c486806d11b9038e362808d0122495a056c3c3000d01d600383ab0159011647d898d011a023c497903b04ca2352003c03501120234047804525c6001c03a92c92306105c0718eb70176370c079837d1d1e4544875808d011e19844528eab0baa26fc195891481770f2c05d40e38cd241a205dc08901fa0d8c046808f21d63ab44dc811502320dd41b9885c80eb001c01a804500ea43ac9718089042a02ec2e292e5244a3fe405889e3286d02ee0228035000e1bdc03a90eb25c61bec0de800f01a2023404785c51ea23abc2bb83ed21c63a3c2d28e7303ca38b46db8eb480eb4b8c046808b1fa241a43358669042a4efc4eb8581016237446f0854d0c8e3f9c6ec4007808a00d400390690cd24b2466f93be800f) (ReplayFast.packedGroup 6 0x1de028808100ee233c33f86ff075a22dc0318e830776457a03bc0510dfe02041d68ccf00ee09840318e8315e6331480a919080ef212c0284017952e005c639403b80de00ec03b809f077231f204fc03b00a2335404f8d0f109609846c9871110660eec6248b39162e35cc567409f8cf60eb451385f9013e0e6490f84310882086204fc3b9119e31f203bc03b00a232b49a08b3880df00ec6c9806f00ee01ee5d98b9680ef01bc03d805100ee00ec04f816504ca35941e18c26813f011c04f80a9840a018a04fcc371f3e098413280cb013d024614f901c811f1b1c3b0803f188d01ee0378b7716da011c03d8c3726962e4a03dcb810a121e1438b40778076014403d808f0122018c0658047186e027c03b8b9511ce2e4a04fcb3711ce2cd2048cb9718fa107c425408f84c208145cb8c7d195a42bc19587af05ae1e8438c816b1a1d01ee5bb8051007633540b2807784ca3e7a037c051007601bc66a807b18ce0d1403b8aad137a331442582610ce901de579807680f700ec66a8d93076a3e1c613406f9b2601bc1dd83b9012230dc579807b011e09948ef409180c60984047cffd215e359460640818ec245c203dcb5914c63594078814704c205045c3843900c501be1dd8b39172e0ca45138c4900f630a456780bd077a30dc6878ced1d86028463e8ac712f6006a028c03b17ae2fe46c9805117c614243c290c480a301445fc8ae900de29d40408bf915b62f9c5f5408197f22ba40288bc90f0a1b4443687d5021a0144600816280df2f24196806902c61e1437e86d110da1f541eb8217217501a610d939680a32fe46c983bb1f0e2eb201dc0290df62cbc0d1805100761bec61380691db63342034cbd706860cb4174804b1e9e319c6698b77138e40548e240519eb63232023c9f112122db201dc9e90d1223dc010ccbb0a12333a00bc14725060d843c291728013018c05b89c30251001610d8b6880033a74707800101ca03fc08e811b1ed600ec040802102f6005c0018ee31d0207e40348f970bae383c00281bd020235ec098856b1f26136c25b80090ee21ce419291f480131fbc3968493001247ba002c1f90e6e37dc0028f1080430004040803b02363b8c08e8e9d1c1e396c01082591b3a1cbc387804705ca3a02023ce0f1cb6367439887751f2e461c0fd85531f3100ee7c6800109ba046c771811d1ed603fc74e80811f2e175c23681a3007605ec740862703f201bc06c403b9dc6175c7b58e0f1cb6008412c8d9d0e621dd4196822080433dac707801785960b4c04f90ef1e1500060438e3700a23e1472d80171f3200047c68f9707fa14cc23480db1b763a040bf8ee28003005c7cc808700a2008471b8e9d007606f4000403b9f0a396c7cb85331c1e00ec0bf8e8126f61d3c3f7906f218e3b1410181b5026215ac7c984b907fe1394249403b9cb63e5c7078ee303f6174c4c885068003005c0438051225a00ec012801f1d3a023c23181611f2e3c2c70786230002011c7b58f9901223b8c0c881fb0ba605bc39b87e526250246524817f0622190a00bce9d1c6e021c00f802100a2005c72d8f851c1e06f412c81c304123b147cb81b3036a400c2b5857b1f2612e40488f8d08d215c2048c20909e603f427f83b70b8d005e0438e37225a009400b8f8d0a323df2047c08700a2396c71b8f851d3a06f40478ec503d2049c0bf8f9701523a02047c1bd010e38dc0118e9d011e3e3400bce371f0a021c0288e5b1d3a383c23380171f2d023e26c80fb1f0a383c27684f51f2626441ff85010e561f5c24a86531b2e0e84164408d877e19ec19988f3156645fc844867081174fec7de86508113194430a848480ff3824328407b98922ce47a78b9680eb2a0c57840619c12018a02cc3ad113d011620d92da806b233c7734033828202aa009c3291205001e24e8be914f62fe45e08e7716a1000e01a80450f9a0f4401a832b0066000c33b8007008a218c00986d10d8e22e42ff8089236e24f415c80590c96148c61b81030d260bbc6714059800e011443180130da21b1c45c80590daa000c00582c713b215844f240598006001c02288630da21b1c45c86912272001c009804510c61b542b285630d9a002c03d4033800e011443186d10d8e22e40018691058e099c48a8fbf1201004e0228863000e37544688035000e0114431928b1172004c001808b011e1b3c1968dd50da2249447a86af01c5004e0228863000e004c0228863000e375402288630006001c046808f124a40ec13086d10daa1b1c45c82c712ee1594065895e802737544aa401187d209841b0835b02820d040b3800f80c236a2001c075000e00d41e787070d82024404786d10daa1aac36388b900fe3b74001834f007e3e9c7778d008007001c01a83cf0e0e1b4436388b9018e004c06a80d101a60234047800f0006148402c8011006602b47568eb106ee115c2688e64815b001c01a83cf015a1c1a019c091011e403ca4f8f5c8023001c01a83cf0e0e1b4436383630122023c00881bb015a403c73a87531e3900460038035079e1c1c1b1801101a60234048808b011e374c7598ea504ea403c1418eaf1d6241943c44003800e00d41e7870700060f2416480332601000e8f5800f000e00d41e787070da21b1c45c836300b20b148268003201e3f2c32340038596004400180d3011a02444968ea11d52)) (q (ReplayFast.packedGroup 6 0x1ae42fe915700b2452203ec00707720eec04e8b5704da09bc06692f3007617cc013847f0696182c8cb835912d200e201dce9d1fd64fb2003c3b90776027401d83df07ca001c136826f2642016619983bf077a0cc460281251b11001e1dc803b013a0efc33f83ad20420cc409280070d9a1214935400780c62bcc04e833316ae023c449843b00b2001c03f80cf0bfa4bca01dc3b9013a2d5c1d6867f00fa018c8a482fb099200ea03ec09d075a19fc5068b57011e052c03e80890212169c090827e8213015c04e408980fa02741d6826d0cfe28341dc8b57011e4bcc17b8089156602cc02b85a6811302741d6867f04da09bc506813c80fb1b341dd809d075a09bc136867f021228341df83bd077201f49798d3701fa04940a6815702723a1404484890d7e195408c4157a10e19fc506824280fb1bfc04e8af3075a052c33f8a0d011e17e403e8ab3015e300a0a7ccb5094901f634a84a3220201f20a6c69924b1052e04e83ad0cfe28340ef809d04de09b41d6867f141a0efc1de83b925e60bdc4dc813d824a172c6c4407f8d9a018c03f93fa813b0eec04e813f0d12052c09e92dc8297027409f8c371a5a457a09fc6ff18a216742de83dd0bc904f636691f282673a14955409d826602742e0823e813b04cc1dc80ff013a2a949a28132826b17dc8ca87230c3104ce09a806304c203fc099915f077a265209ac0631c36409c28e8ffb08222af42a341338d9a4b747cf9152826343bc129412d83de35fc0f94127844a029a08ec6e903ad023e37f83bb077250a436985c51abe023c0318a411d0a0db2047caf3011d046e94490af181104662fd85f923ce19fc74580391cce188205fc67f03923a745d840999b9a4f5c01180bf0131045e2b2855f19f9044e36087111006006476886d0821b25fc7c890de8203031c2fb834f1c6602f422a407380e6028c65380ff869a0062065c26103b100b62fc802c8147475c039c0a300e6329c06581068147028c64b80fb8a120152051c073194e03ec4cb805480e7305c5e38343019601cc65186cd014501ce9fc8ca7182e1b2436888610f6a218c3df87ab0e0e2f1c1a192f504e601cc14f84f918b21b3c5b592311621032e0658029194d032e38380cb04c2305c6b28bc681472c443118ca70ca24a2c43187ab06b609847948ebd0bd6329434280a311cd03ee014850b191503be2fc89fb12c21e62071d1c50d6a3d8a06dcc2b15622f6c6648cd72466324206cd323230217f430c891d0c35035e7f5932d0c4103561458deb1a6a0f6423881a281a3447403140c784da301a016c3a9057621d41f8810f1d22338a00cc01911ee0064344803f02ae0064102867480330354068801902860eec36a86cd02e21df433f85f7005a02f40639073241a454c01c8e8b180e080463240d581a200640a185bd22721bf49288a3b08ba18cc7e481d70dd23bb2069c56500a9034600c83bb0d9a034401f8171177a02f406986511e51034e5de88950cfe050c13690730ca2202401c8407275103461dd86d10d8e1b040688bcd267e2bb205ec26f2452018a016c45d0032050c1dd867f0bee0184016817920e63a2a055c1d1111900661dd80bd003216f416380ab01a2232c5a292a507a502ae1e183bb015603460898f9e81571b4435786c1093a43e405540198daa1b3400c803f0b71006636a83bb018e061400c40c78d9a00fc87d401987761b5436680c71382006487d40c78d8243e205ec3bb0daa1b4436386cd017a288401f85b921f651347cf8265217902f61dd86d10d8e173c422913907861e1434180bd018e2e2c5b1827b19e22992063c6c10dc2509c87c8f9f0f8e0b3427c8c5e817b1b4436386c1169e43e45e640bb8c96009a056c67d262101be0b480830d061e7c03740aba2c62eda048c091194e027e91190f881230a045f9809118f24aec598409197e60ed4621806d1661023e1dc8d8e800f1ba42fb861f0c361dfc1f2800724b60f7c04785410a7a06342a98378811f29340cb40078dd217dc1f2809f00c6187c86693a7077a1a441ea808f058a001c0488a4d01562a6c5688a5d1e8229a2048c6e90bee0f9430f831f274e15040558090811f1a442fb86e90c3e186c376808f02b618bc29e8948813f17dc3748ee7149a187c30d83df013d02ae1ef8de8813f1dfc0cb409194d229ec54d8ad11d862972047cf5b011e1aec4b3408f87761aec33f854f00ee283c33f86bb0a9e01dc35e83bd1df6023c34c83ad20420bcc1998ab2811f0eb481086bb0c8e496c50783bf09e60da203bd00b0dfe24f42bc8b8d097e3c62001c0030e1901be048936880bf029c523801480a342c4815819d20c639e201dcbd507324bca010c2650479005e028806f007602a400b83a90cfe01dc839810f0ef1005e055807700a200840358017199e2ab4941805d19890086028807701560084031826100be1b4443187ab215e027c00a405f8d92023c32588c30175005e00b86e50176032c13080ad1aca023c61b864b1185005e00b86c9011e4d9461b805e802f19fc36888630f563ea43769073017617e4065826104da005c1ad8bcf034102ee01f8706815b1b4443187ab019623cc130801706c210f40a081ac815701443b080aa802f1b4443187ab215e005a055c1730da101de04083b900a201dc00a80ab2506017463940ab952e01ac04fc50918d9) (q (ReplayFast.packedGroup 6 0x1bec3284069a3ae0224686404f8bee026465480a7000a00540088c45034a02346864011868a00d46868b33065a021c72091d51a12032c5c84005800a00440568b33013232a4053804f251225fc1308b9107d20764685804b1a11013e04c8ca90f5617ba008c0bd078602645d68c19188a2be4362809c800b02f41e18099017e001460c8c4500d23122002c005017e02f400880cf009e029a067cdd510da1f5404c804f14562f22008c005017e026405e8cad17f2343410d832d1456043491987cd172e33f43d58010800b02646c980bd07861c1c6248bf9000a0d0c5cb89bd006233f205fc3c3002e02fc2858c44817f005c05f80cd8a16029a05fcb39006b00d4042404f806a013a05ecac3015b142c00b4005995a001468640a191e6378c2fc851d0b421524542409987763d6c0038bf918922b1c04c8b97167230a404d80a119da02b47438cfc815b168405640999eb6001c04c80bb99da028e282801681333d6c0038bf9158e450c686867f075a31241a180170dfe11947418cfd022e3ae420d926b04c220c2047c473004101d6042807480873d0c57f402180421b1402181a30146023c99f8c908043008404c80431ece2f6a04cc02123ae0264051d3f9004102660218bdb011e32443628cd71856068c19680991562036c002850916f63f6c65f40998346010c66b804317b60084036850916f62de465f40438086475c01040438042028c021808f017a026405e808f0c46068c519822f066e09e469280ba817b023c5d38c1316462d52051c08f164e028c05e8c1321f22d5205ec08f01462c9c04c81a3017702ec9578b468177023c043809981322f0a051c08f00421bec0d180a300d60a9c00b80bd138e02ec05f8c8922ba324a05fc32d0096434466540bd80421bec05181ff00d6068c04780bb017a0cb417480150a12318a05ec08f1912142464740a38042068c04780bb017a2f0c0518e87153902f65938087065a0ba40258bb9093a1c441f4878d1e7d02ee593933f1825027681a8a2a81332d9c03681a2811f3d6c01040359aca07f40784021806a01fc0104035804203fc01a406f84ca01ba046c01910c61eac0428e0d025100d601085f9006a2e9c04282050251022602e8084806b3a64010cbdf006a2ad4010867f0762022466185091c4a336a010cb7d00422c8c64a4089806a2ad40108c950d8a01ac87c8b7c806b023401a8cdd0112336c4228cd501be23dc66640358042325436287150f9a023c01a8cda811f02341a289bd199a194c0de91c5028212c466186c5108a361c4b18cd4811b31ac4c380210d8a3254046815d1fbd02361d48343137a333433f808911fe336a044c021192a1b1438a87cd006b28ac0b2402197be023455a8021199a051c8bc91c718d60ed46174021811e17e40448c6b17be00d40448c6b01322df40468ab517be330c0d192bb229a0082047cbdf011231ac04c8b7d011e3372044c09916fa2f7c1da8089185d02665ef808d156a1b1437087b3077231ac99e80571999023604683b918d502360468cdb17be068c04c806b0a12330a04cc9b516f9023655f808c811f3d040b2408d99ba0ee4635859f17be2d5c0d18f4116f902260368164810f1b2c43290432065021603f804f809e016606782611f3e044a027c02b00b2001c36685f700fe1a4471d8677236e39f45268089010a03fca19840f009e0afc56280d1020609844ea838b011a0d0480085511b79013e03f8691236e03fca198089009e00ac2fb8677149a0164003901f0046096c95c85511b5e370c043818e809f03fc03f869110b617dc05e84fd0112001c01580850d9a016433b8a4d1cfa38ec064838b1266050c7b68039068204dc046826100c6187c05f84c3009e21bc0c6408d8d9a0d6c6b287b322b64842044c69104cd0216366805912f101fe07f804880fb0d54536402b81fe01f403f804911e6021401580b7074206aa015c04900560eac05b804913aa23cc2fc8da3113601847dd8ac4810b03fc024807d00fe23cc1d5806320b6386c0428599035e404c6d88038810b03fc02c807d00fe012401589d5038a457a015c67711e617e41d584fb1d7a040c0158b751c3643bc45383a51d221a540d58f1880ff271c024407d81fe4b748b8804900b2001c36686c9152a456c61f85f280ef158c069405f94463e2427883ed120d01664cb80a901fe01248b882c71da1012600387068077167c1054027964a068a003c02700764d14003403b813a1bfc00381ff22860eb433f824107760ee489c911b0131009e00388f3004e090413f4027800e0f8404e8b57000e012437f83ad07f20ccc19c808c800f02741dd83b9000e00ec05d8027069611fc02c85f900ee032412f403b800e0ee404e83ad0cfe1b3474e803b00be19448f380d704f9017e01d809d000e3a741dc83ad0cfe0ef42fb80bd010e0ccc49c82fa80771bfc04e80071d3a0eec02e807d07722d5c1d6808f0bf223cc03b827f01920984456818900760394745829f029e04cc294805f219a169c9c685570daa0f646ca85a90dee218c0858817091a142c00b82f5155501f603e807704c223cc00383b9013a2d5c366805d04fe0ccc08a93ed010a0a7c8a98a4718c901de04e867f019e01dc1cc407d800e0ee41dd809d075a19fc03e80591f3a02fc8f240598772027403e8063088e19fc1d6902100fe) (ReplayFast.packedGroup 6 0x1da05ccc37013f005c053401d8bf20072027c2cb01a600940b586850272027c1dd80d106924c14858887324462bcc2fb80b9009d027e05380d702d2027a0b5c2cb026a05ac0124173a446246a0b5c0a702d2488c5488139186e005a0b4cd2d002d059e284810682cb192c098407180e2000405341638d8a1c543e68129145601d20b0c2650185057e8e3810a82bb061c0c0826282b70d141a180a082b317140024157812202fa08dc11b020d054e3408b7282a33f7c081414f8f7e1eac8578c9b09f10006000940c809f000402740438002010a0a6c00125a50246000809081eb000407a4071800201c20a5c00102a501060008040827b0004806413980022b3a09bc0011fd104d600092f08267000452a413180020a5a06ec00101b904b6000875e82530004a334127800239a2092c001140504860008952823f000446041198002231a08bc001147104560008a1c822700046304111800232ca086c00119cd042e0008c38821300045c2410780022fa2081c001193904060008cf281ff000452e40f180022ae206fc0011599036e0008a6881af00045e840d380022f02068c0011769033e0008bf2819b000461040cb8002310a061c001167902fe0008b8e817b00045ce40bb80022dc2056c001189d02a60008c70814700045b240a18002304204ec00118f1026e00089ac813300045af408d80022aa2044c001153502160008b0a81070004594408180022d4203fc00115bd01ee0008a7a80ef0004578406f80022c62031c00115fd01860008a8e80b30004598405780022b0200fc71110e6408c858801e804b00040308cb700b200040308cb7093a018c62a802500ae01bc5d040258002009424e8d07068a26f45684063800201841dd8cb680b30ee464340258002016465b849d00c6009202cc00100b23454579850919ed01660008059196e2bcc03b884500c601ec0f68983034e078a03dc001108a016465b80771742127403180e50b6a026c1dd8c5518522d0202cc00100b101de000859f093a018c643823907622e7c65b406f80da2d02031c00100c20ee465b40618002127436287150f9a492a02cc49d0d8a1bf40ff90f9174100960008c870d8a43e481b80470dc22e8410b90b10f660ec410086e90bc5008e04b8a108003000402c807e803b34b43288e1c80330cb45a940098d7e21d41f8841507520fc415d8e90800301fc163807f0cee23cc00080ab0042006443188171bc60d8c2ff862300463af427d8103150e01dc0048e4f003a047c4578a1916ea43bc12282870a221914002848d1d123d847a38575060a4112004c00903360dc409a402380c2018c037802325620212011c06100c601bc1378025004601fc33b80010bfe47741298085256a0c5c4a6406f80c2018c03f867711e6000405585ff010201ec03781308103018c130867711e602ac010801910c61eac080850b024d018603f800100c2021203dd05b1f75018633b81eb0141000600085f700c2234c12685f280df182c813905b143101a633d82f302220be2032c0650009016e2c480048093371c1e483cb108a167c75f822b0091000e001879480a71084010404f94f62f045a8928d093a00145a180c3072e1a943e3848f0dc22fa49118d1d037212c2024c0b109a604b2023c6c510e500de4179083000900ce33f83a9069e09b415b92d5076a2eaa017c8db020d00ae73589491ccd007e857879104c200ca007c8450009001e1a7800e80030214023801f00a60124015827111e626a400386cd0002194430a84d50cee3dbc63a82552261001e3668007071500ae0248047049e17f401b801f0cee00ac12984430b42135a015c04704a217f46a7401f8d12001c38388f3008e00bc21b860f003e1b3428e838b005500be8fb86cd004200bc383867709f62f747b782550ca100be01786cd004211d402d8bdc805f007c02386cd00421474781815108ea150c376802f204e09c43288251160500be7b78bdd1fc23a2c049802f07be3e0c5f0856513f1007e011801f004a112457b4047809217e40948084806b165c002402b8d7e3fec4f783591d0a373a004c021026a1c8c80d400580120014056804f1951005e285802080133d6c00440058056008400b8009000a3384066402b8052002200bc02b009e005c01a80690a16011a034c009002e013c0028b790a16005c2828ce8808f01b45c84035802e142c599402b8d8a00ac00b803521f22d6201ac009000a2de42828c328057475c004c00900d201ec07f8706801301a4023800915f200d4574400980d2011c03d80091832375443187ab00f601a40028bc912fe2db403589c700c60984040400980d2011c002802b0012098403786c91aca062c4b98b4b04e609e403581c517ed01be0028069005600241308677175a020c3cf885302d62d641d8806b1c4a30cc2848c44808f01bc023408180f62f248578c5a80df0014035806f01462f8a037c0a900d1011e034801910da1f5403d804700de0f445b6406f80d2006443687d500f6011c1e8807b00d22f240378b1280f7001c034c0bb1b2600140358af300f5013e6788004802314140104005800a265c00b8011009e1414676404f800a005c232810680230204002c0ad014e02640028015068a32a45618011188a005c232804f1a1201a45c883b3177626f42828d0b00aa33a42fc887f1c3a)))) (q (q (ReplayFast.packedGroup 6 0xcac05e9235017d01a601e800714e1011e003804721620d1401e80df137a02c4553810e80a3001c01e86ed00a20d144678069053e3b6406f89bd016206740874051800e17e4479803d00ba060402881b107d20fc40bc8e8a80a300f4003805d030217e437686e501120054070821b018e056435f86f902f60d04334814500d1001e2cd805101d61ba42fc803d149a023409481030226001c45482570175001e2fc800713f61b3c0f880cd0272065403740eb81d601442cd80f701da488c01e86e10f66011400480f98112051c04e40098bf2002435b83e8808b488c38888050dc21ecc2fc91c506c20d0413080090732011404e40ed81d601442cd92230dc21ecc87c803d01b602fc051935b07860262075c59b244600f402740518b36488c01e8051009f013c06b40518b36488c01e86ed0dd20144046820101d343e406d405181ee166c91186ed033a21cc76c884b00a20a7c130806902a103860b587ad0d7d037e06f850901e101a62fc8068816f219407f40b180aa142408640af819e035c09390d0807b16942cf81530b46488c42c87a110e640ac01e80b101f60bd424684b71896009407084b51cfa02dc34b86950e22201496d814107c6066452481e9015e024c10890a926e5038606e812d05b20cba058c6e9001a169437681070152040c10085a5020e1ba400680a900fb04dc425403d8dd200342d185a50dda488c01e81070152040c87c8201021100f62d4803d01d2167c2d1815300fa02c4029c05301c102c6374800d0b461bb404e80cf040201ca03ec07d0162055a074c5a32446167c374800d0dda044400a80a721f2080405e40b78a12045a01ec6e9001a1b9401e86f90b3e169401f91891b8603ac07c8211251e08a47088d8326e63fd422c845d0a52055490f80390d3a09b488c40b180a64a8a04bc0230cf234a2048c677001b0034074407d830a02442dc400d8772008c1d58e2500360034246903f2446216438c8e7d0d061bcc779809701da01f448d80ec812f02f448d811080fb2614037400d812e008c81f8151016e0eac71292230786006c32986e110f21ecc40e8575033201f41d2828f06821aec006866f0d2a1bcc779829b016203f60b380a6816310245654097a07e488c0118151075638947eb85a910f220742ba8199012e006c07e80b11de503f61d58e25207e008c0a8922310f220742ba81991fae16a404b83b9003603f437286f90d0604b40b9819281fb1bbc058c6f31cf9025e05b80230756389400d82bf0566025c6e5866b0df20f1c1ce86e51d4602c414d81651b621e2c1cc40b1893603f40588a4903dd05967ff904b183905462898156816f008c1d58e250036501c15f82b30d2224f41e19433016e0594a208ef8816f103c00d85ff11de02dc56240ed8a120422074c16902a60012049c0931ee103860c292a28183065c0a840b5891e1b143888873204620d432b8fcf0d660a7c1ad826121c22e6a021c4f102fd008e1dc83c300860eac070867f0062271c01280c101d203e467c82f305f60a7c15b80b5004603b409c419782060cb4041402380d619fc9db869b116e50cc20380230e4503b6362830a8183010c1d5867f01da030417d40ed878a0eac07080af078e03f2060c3ab0cfe01ac7128031063e1b140a889d10a120442021c3ab0cfe3894035803100860f04060404384de09b41d580e10cfe3894018806b008617dc060834f08a903061308f4302161424056404384da09844e38025006204e414683c30716010c06080cd0d0a01e2070c67f01c203b450683b90679064e08885090205022e745808a81e708e400580f32445056e0ad835c8143018455380a080eb01d407f41918022041a0c7c4ef02fd063606780bf04ca0162079c59b1c1502e6027823f01ad013e00590f90101002e03d82cb0062034c05c80d70e221c5441987cd001603cc027865310e642c437e800f0ade067409c93b30df21a0c4328393072a092c35986af0c5503ce0c481070a1216f4053400b80f60624083849d01e600c40698873216240ac0ce93b3156e002a079c07b0172035c38a87cd001e013e02780a6817306240798107001e02e20c5c139162e01da095c3bb01a21bfc2b781390062063406940f38312041c01880d300f606740958e0b0dd2166c067818b093a0eec07981390776034401880d327661f043dc818d9c8e01da079cdc7127a03cc14d418b8062034c55b881f0f8e0eec9d980d0825700c4069807b033a1bfc0c4810710e640ac02e8181019e04ac15841898062034c03d818912d600d40ce83bb1e1e03420c4d02500f61c543e680a701ae013e10d804e800b031c0ac8004804311b4010418788f200820c2c55f004106062b585a682ff15ac25640058b1600120bdc591000905e6253800482d715f40024169835e00120a9c5990009043e2ca800481ef164c00240c78a4a0012019c0c7006500b6479802c807b03dc01e40ab91e6043a027d1a100ed00c6027806b0752013c0a980a70062488c1dc807b01ae086c09391d8809f01dc33f83a902ce029c1dc88ff01ae488c99f403180620ea433d804f020e02ac91188ff0173142405340ab87720f0c06886cf02721c443c683e904c201dc0938fb2809f0484087400b819e002c068401d8cfe02ac7ce40138172013c009801d2445004e0538017009e17e470482610026) (q (ReplayFast.packedGroup 6 0x7e911801f0066488c87c92230e2a1f3400f886500fd00ce02780ba801b025c006402b8dfa048a00ed0af01f20d8200ad1532446001c37087b3002a045c038800102e20d3c00d8033177a012a00ad2230e2a1f3487d818500ae28ac0a6400180020292002c007006a056406391410009003e0048007012a046408b81150136051c01b4009932e001e01d803924460024003887321624ab43db8345002a19fc00783bb0216007401285f91052020c3488040803b003c00a83ad024a002401c80070776042c33f92230e22408c9568837071a194c041811b162e098409c801d00564eda003c0392446002c0678121020e001c00a80090e2221cc3dc902b007a16a40ac85cb00a6312c0e38025070619ec0688077121e01067238138807b00e4911800910e642c438887b910b220ec0058121002a0eec09580d1004a0d241c9818b07220664024829f027500ee00385cf01fa0024007807c805b036c4da80fe802b00e491180c1001f1424003c00f2736003c00a8009007a0d143628007004a040401d813900720154016848f0a2602c41dd80ac805b19fc01e86ff004a019400083bb005a02b201dc015022e0074098400f802a001c01d86fd001207fc007810722f200e402e400f8dfa07fc0048025001e04e4020800b0cfe233c02840418d8a488c9b28190801f003c24780090d0a250c41f8f4d10b201ec3538fd48077029c004884b02220054003802504c2040433f80c3002201e445b8044802b001c004838d0076010400480250086011c08491790072003c24786c502a204cc1198014808f010c0128c150011010e06b800f004a041c2478009071a04d404086fd20d243e46958043031e1be2003c05f000e011c003805f00c2002408880a70cf61b9c10040618dfa001c02f80478286011c175405fa7361bfc003867b00120e3402f8691077624f4064939480bf001c01e88f3075a19ec004803904fe102c07380e5077604e405686cb0186052c723821f0f6e0004049814e807b03cc0534007800e00ee01d939b007900ee9cd80a6800f00ec053800703ad00ee01d803d817a058442580088077002401d803d009f26d4037403d964600ee05d8cef00f201fa00ac12f1fad0026004801b0029008e0368060802b002405480d30146021400a813906521b14033805f1675005606980a3010a099419486c5002a1a449b4829f1f99005606980a3010a1b1437087b324621acc194885904ca1e8416e883f004a12dc284865719de0052004c009004a008c054808b01a61b14007848f10e620d44a181390dfa034c008867f116e07fc9a48261011220c404e40238772008a016c82b0185008e01c83c3005a008c93880c702b21552018c8d900c1008e011800f00e200c436286e10f6621e43b5803b02c604a409e805702b23d0c13080c700b605ec1d486e921a20c7c1d082f28077008c01883a9007600f404680cd0686031c0ac835f00b605ec13086e903320e8493b8ede807b236403091f9018e0564027403b91b2032a016c02d004600c41e1803b004600f2022c685027100f62848070805b19fc016403b80ba057a016c3c307520094833802d00620ea489c8683016900b601e810a801300b401886c50dc21ecc004402d8072034c0168091002a1bf401d80f90089024628480a8805b003c01680a90117142400a402d91e617e401683f10d9e06c41aa8179011501a601a896a809f06640bd404ba452115200dc04b0122006c08e800c80970f0c025403d8b3a00f2025c04f0096013202ec10d028e03c2027c04d007203d4099806d00e901361dc80392446013a01cc8f700720174221804d0261017602e82ac80bf1a14012405d8b42166c02680390261013678280391e0e05040268d2d00be03f4025c6c51ffa0d8446c809904ca018a01ccf5b00723b6c32485f70dc61b9c0ba80d90c3641cc813403980720ab421b851d1dd627a4994817d22b100e628e903d0d1227a47ad805f0dd21b94376859b021e1b6c36c938102ba017422484370c1218542a0826302da05bc0c193c100d2031401c92cb0172012c81c8a2913924b12025c04b151a1274533806d14b502e61ec81871a69012e0258a4f14de29fc0368a608097012c5358a5f14963d2c53e404b8096091c564404b8096005c52b4039a0aa00e406a889911e622fc44488a3009622ea034d021174600e202ec6e513d21b6c28e8f0302fa155c2ac8bbd1efa27ac02e905a80bf017c0348649165e1b948b340699072017e0d4868911ee04c2024c6ff1e261be2009c081071a004c37e81210cfa01242d4806924461be418e805f01710126040838d002623dc040838d0026037409c867d0dfa314400781212446054405f848d127a00949cd83b300921b8406887c7241d0376040838d002601a491180dd004a04d418540dd801e05449118081017e123473e8683123604fc06b40bf9fae003a034c081071a23dc009403da44600f4027806901ed02c62f68f69128501a67a18261007a488c37087b311b221cc41a86e9008e0094058810d091e250c03440b18686051c28980f1110a01a609c8051916e0042023c0070326001c07e8007007a011c03480b100a202241e18060816300541e180ac80a3086c02886c50dc21f5406e83d680d3001c0348f4304c2385c0984069807a001c02880df0dca01a437c86830852) (ReplayFast.packedGroup 5 0x144435886ad282e18a2010c03900121abc35a86b310ca1f343e787a7106614dc0108628803f00e40048147003a144c0ac401d8f62201c29b808f0a71005601c8009028e1b2c13c821e80070014013800f00063d3c00783290d8a43e40bb80670055000e013800f0d8a005400f80031fbd005601386231466001c00e8033004a0052019c279065a34947ef40278032003e006800f000e027a00cc00500722b9c0068027001e00e457380170031009e003800d001e009c035800d000e00cc00786e10f66005c57d935b14ad00ce01c8008804b003400780168037005c00880248033001c56e90f90035000e00180188003000c07780008063000c53f402f80062a8a016c003195d00ae0018c1e8053000c039402580063262011c6490001007e0018b52803b000c19b401b80062c5200ac00316dd004e0018c1a801f193c000400da36a0002005c029000100260008029000200bc00b8054800f00bc0004005a3ae0002001cf5b000300e40008005000e004c0014001800a0004003896b244616940c440058d8a3ff400080090016001407c83bb02b5002e1dc80008013001436286e10f660e3400080070012002c1d68681001e17342e58331003a098417d82f3016616ec206400b800a00b400286c50dc21ecc1a2838d003a26f40c640098002001436287150f6e21cc858800907761b843d98345071a00740c689bd01b6008c07f400989f20a7c9ac83bb000e0e340348faf033a028408c80ff1c8e012409c400580022bcc00340038036034a000c01f001a000c05786c501d2001c00080ab000600340038143015e000433c82010111000e00080af0006051c082841b1be609841cc4003815e274419680588003003400392230002002c009804d01a500060069223003e1c543e680010d6647144328074800300340008057000600240b180548007003402b9223003e1c543e680071be645e404e8059031a28ac01580548003009400085110d6a144c28a8517238a001c01a800d2446216441f81470292047c248800502b20e3400d805b059612347778657060e000a000c00d2446007c00081470e2a1f3405b40038492000c1544001a446003437087b31ec60004018800d001200fc00a4001a446003400f86e10f661db438a87cd001200cc00080051456263c0424033a4460034004801f0dc21ecc46c87150f9a0f0c0388a2b00c5007e00680d7011a01cc00f86b31379007e00f800d01ae023403980330d6a26f2019d223001a035c0048873011a01cc0038d99002a30dc09c83c31e72033200fc00d01ae04a48bc8112801b001c006801f022601ac91190f90145007e00f806b0025))) (q (ReplayFast.packedGroup 2 0x38a004c001000a00c2000c001000a002c0048011000e005c5444011801e021c0134009801e009c043800300d6002c00280070022005c61a4001801e000c01380050072002c0048147000e005400e8683000221943e687ab0f4e0d7435a8537030a313200ec039001600240a3802106ba1ebc00e801f1076) (q (ReplayFast.packedGroup 1 0x4d0401640018002000c002806b00162a0400d4005800a001c013800b0002003c00a8017005d001601c80010052003c0058009028e001c0028013030a) (ReplayFast.packedGroup 0 0x2c003801700020034011800f0032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36595 : (runProg 6 (evenMask 217) (s36595,get4 s36595 0) p36595).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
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
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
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
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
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
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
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
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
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
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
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
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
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
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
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
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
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
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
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
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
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
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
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
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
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
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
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
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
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
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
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
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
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
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s36595 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3707,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z723 7),Z4547,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1668 1),(R Z5410 u90 90),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2547 121),Z6976,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u76 Z178 76),Z3881,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z942,Z4954,Z942,Z942⟩,⟨Z1860,Z5568,Z1860,Z1860⟩,⟨(R u126 Z2818 126),(R (R Z7255 u28 28) u52 52),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4207,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),(R Z5103 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u56 (R u40 Z2038 40) 56),Z5770,(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,⟨(R u126 Z3302 126),(R Z7512 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z578 76),Z4355,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1391 u123 123),Z5260,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2332,(R Z6835 u108 108),Z2332,Z2332⟩,⟨Z3500,(R Z7742 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3750,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z781 u12 12),Z4631,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1723,Z5441,Z1723,Z1723⟩,⟨(R (R u114 Z2612 114) u122 122),Z7042,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩⟩,⟨⟨Z267,Z4071,Z267,Z267⟩,⟨Z1025,Z4983,Z1025,Z1025⟩,⟨Z1905,Z5610,Z1905,Z1905⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z7314,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R Z386 u104 104),Z4248,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1183,(R Z5136 u84 84),Z1183,Z1183⟩,⟨(R u121 Z2117 121),Z6325,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3352,Z7580,Z3352,Z3352⟩⟩,⟨⟨Z621,Z4396,Z621,Z621⟩,⟨(R u95 Z1487 95),Z5308,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u126 Z2391 126),Z6871,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3531,(R (R Z7813 u52 52) u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3803,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z804,Z4704,Z804,Z804⟩,⟨(R u114 Z1754 114),Z5469,(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨(R Z2660 u123 123),(R Z7072 u28 28),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z296,Z4113,Z296,Z296⟩,⟨Z1070,Z5019,Z1070,Z1070⟩,⟨Z1956,Z5659,Z1956,Z1956⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7358 u28 28) u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z440,(R Z4283 u90 90),Z440,Z440⟩,⟨Z1235,(R Z5188 u84 84),Z1235,Z1235⟩,⟨Z2180,Z6733,Z2180,Z2180⟩,⟨Z3390,Z7620,Z3390,Z3390⟩⟩,⟨⟨Z654,Z4444,Z654,Z654⟩,⟨(R u95 Z1590 95),(R Z5338 u90 90),(R u95 Z1590 95),(R u95 Z1590 95)⟩,⟨(R u127 Z2435 127),(R Z6897 u108 108),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3858,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z864,Z4924,Z864,Z864⟩,⟨(R u107 Z1808 107),Z5519,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2748,Z7160,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z318 71),(R Z4160 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1105,(R (R Z5073 u84 84) u90 90),Z1105,Z1105⟩,⟨(R u40 (R u7 Z1987 7) 40),Z5710,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z7447 u28 28),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z514 u12 12),Z4324,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5228,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2254,Z6800,Z2254,Z2254⟩,⟨Z3449,(R (R Z7683 u52 52) u108 108),Z3449,Z3449⟩⟩,⟨⟨Z692,Z4485,Z692,Z692⟩,⟨(R u95 Z1638 95),(R Z5363 u90 90),(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R (R Z2502 u104 104) u108 108),Z6931,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3715,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z740 71),Z4561,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1692 65),Z5420,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u114 Z2589 114),(R Z6993 u28 28),(R u114 Z2589 114),(R u114 Z2589 114)⟩⟩,⟨⟨Z194,(R Z4052 u84 84),Z194,Z194⟩,⟨Z961,Z4959,Z961,Z961⟩,⟨(R (R Z1869 u104 104) u108 108),Z5587,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u56 Z2831 56),(R (R Z7288 u52 52) u108 108),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u7 Z339 7),Z4213,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1148 7),(R Z5111 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u56 (R u40 Z2044 40) 56),Z5818,(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨Z3318,(R (R Z7527 u28 28) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z586 76),Z4363,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u76 Z1439 76),Z5270,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2342 u125 125),(R Z6842 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3506,(R Z7748 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u76 Z785 76),Z4654,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1736 u50 50),Z5447,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R Z2634 u52 52),Z7054,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z271,Z4082,Z271,Z271⟩,⟨Z1044,Z4989,Z1044,Z1044⟩,⟨Z1919,Z5625,Z1919,Z1919⟩,⟨(R u57 Z2937 57),Z7326,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4258 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u56 Z1195 56),(R Z5146 u84 84),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6425,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3359,(R Z7586 u52 52),Z3359,Z3359⟩⟩,⟨⟨Z628,Z4414,Z628,Z628⟩,⟨(R u126 Z1535 126),(R Z5316 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2401,(R Z6883 u52 52),Z2401,Z2401⟩,⟨Z3563,(R Z7830 u52 52),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3809,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u1 Z817 1),(R (R Z4905 u84 84) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u114 Z1758 114),Z5486,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u114 Z2694 114),(R Z7085 u28 28),(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4123 u84 84),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1075,Z5037,Z1075,Z1075⟩,⟨Z1968,Z5667,Z1968,Z1968⟩,⟨(R u57 Z3022 57),(R Z7381 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z460,(R Z4295 u90 90),Z460,Z460⟩,⟨(R u57 Z1248 57),(R Z5197 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2187 u122 122),Z6758,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3417,(R Z7632 u52 52),Z3417,Z3417⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4456,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u127 (R u95 Z1597 95) 127),(R Z5344 u90 90),(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨(R u127 Z2441 127),Z6905,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3862,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z885,Z4935,Z885,Z885⟩,⟨Z1820,Z5525,Z1820,Z1820⟩,⟨Z2761,Z7182,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z322 71),(R Z4171 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1115,(R (R Z5080 u84 84) u90 90),Z1115,Z1115⟩,⟨(R u7 Z1995 7),Z5725,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3207 126),(R Z7475 u108 108),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z519 u43 43),Z4329,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5236,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R (R Z2267 u12 12) u43 43),Z6811,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3455,(R Z7694 u28 28),Z3455,Z3455⟩⟩,⟨⟨Z699,Z4495,Z699,Z699⟩,⟨(R u95 Z1642 95),(R Z5371 u90 90),(R u95 Z1642 95),(R u95 Z1642 95)⟩,⟨(R (R Z2506 u104 104) u108 108),(R Z6936 u28 28),(R (R Z2506 u104 104) u108 108),(R (R Z2506 u104 104) u108 108)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3729,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u95 (R u71 Z748 71) 95),Z4570,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u65 Z1700 65),Z5429,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u114 Z2598 114),Z7010,(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4059 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z968 u84 84),Z4966,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1888,Z5593,Z1888,Z1888⟩,⟨(R u127 Z2862 127),(R Z7297 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z4223,(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u71 Z1165 71),(R Z5117 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2083,Z5843,Z2083,Z2083⟩,⟨Z3323,Z7554,Z3323,Z3323⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z4376,(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z5285,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R Z2347 u125 125),Z6856,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3517,(R Z7756 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3762,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u76 Z796 76),Z4660,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u114 Z1741 114),Z5454,(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨Z2642,(R Z7058 u28 28),Z2642,Z2642⟩⟩,⟨⟨Z288,Z4091,Z288,Z288⟩,⟨Z1050,Z4997,Z1050,Z1050⟩,⟨Z1923,Z5634,Z1923,Z1923⟩,⟨(R u57 Z2945 57),Z7336,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4264 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1210,(R Z5155 u84 84),Z1210,Z1210⟩,⟨Z2140,(R Z6545 u28 28),Z2140,Z2140⟩,⟨Z3376,(R (R Z7593 u28 28) u108 108),Z3376,Z3376⟩⟩,⟨⟨Z644,Z4427,Z644,Z644⟩,⟨(R u126 Z1546 126),(R Z5322 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2423 u43 43),Z6887,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3827,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z845 65),(R Z4909 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1787 u43 43),Z5499,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7112,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4131 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1082,Z5052,Z1082,Z1082⟩,⟨(R Z1973 u104 104),Z5682,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z7393 u52 52) u108 108),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4307 u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1276 121),(R Z5206 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2230 107),Z6772,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3425,(R Z7646 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z679,Z4469,Z679,Z679⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R Z5350 u90 90),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u40 Z2459 40),Z6919,(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3617⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3868,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4940 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1827,Z5540,Z1827,Z1827⟩,⟨(R Z2769 u125 125),(R Z7217 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4191 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1123,(R (R Z5086 u84 84) u90 90),Z1123,Z1123⟩,⟨(R u71 Z2019 71),Z5734,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 Z3245 127),(R (R Z7484 u52 52) u108 108),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z4339,(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨Z1369,Z5245,Z1369,Z1369⟩,⟨(R (R Z2318 u46 46) u61 61),Z6818,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3470,Z7712,Z3470,Z3470⟩⟩,⟨⟨Z703,Z4507,Z703,Z703⟩,⟨Z1649,(R Z5378 u90 90),Z1649,Z1649⟩,⟨(R u57 Z2522 57),(R Z6944 u52 52),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3737,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z761,Z4582,Z761,Z761⟩,⟨Z1706,Z5435,Z1706,Z1706⟩,⟨(R (R u114 Z2607 114) u122 122),(R Z7023 u108 108),(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4064,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z976,Z4972,Z976,Z976⟩,⟨Z1899,Z5601,Z1899,Z1899⟩,⟨(R u127 Z2868 127),(R Z7305 u52 52),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z363 71),Z4235,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z5125 u84 84),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R u57 Z2100 57),Z6053,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3335,Z7567,Z3335,Z3335⟩⟩,⟨⟨Z599,Z4383,Z599,Z599⟩,⟨(R u95 Z1475 95),Z5293,(R u95 Z1475 95),(R u95 Z1475 95)⟩,⟨(R u126 Z2384 126),(R Z6865 u108 108),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3524,(R (R Z7766 u28 28) u52 52),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3787,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z800,Z4668,Z800,Z800⟩,⟨Z1749,Z5462,Z1749,Z1749⟩,⟨Z2651,(R Z7066 u52 52),Z2651,Z2651⟩⟩,⟨⟨Z292,Z4103,Z292,Z292⟩,⟨Z1056,Z5010,Z1056,Z1056⟩,⟨Z1931,Z5653,Z1931,Z1931⟩,⟨(R u121 Z2961 121),(R Z7341 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4274 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5170 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2161 u46 46),Z6724,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3384,Z7606,Z3384,Z3384⟩⟩,⟨⟨Z650,Z4438,Z650,Z650⟩,⟨(R u127 (R u95 Z1583 95) 127),(R Z5328 u90 90),(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨Z2429,(R Z6891 u28 28),Z2429,Z2429⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3833,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z853 65),(R Z4916 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u107 Z1793 107),Z5511,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7131 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4148 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5063 u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1977,Z5689,Z1977,Z1977⟩,⟨(R (R (R Z3118 u108 108) u122 122) u123 123),Z7417,(R (R (R Z3118 u108 108) u122 122) u123 123),(R (R (R Z3118 u108 108) u122 122) u123 123)⟩⟩,⟨⟨(R u76 Z481 76),Z4319,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1282 u90 90),Z5214,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),Z6787,(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,⟨Z3441,(R Z7674 u108 108),Z3441,Z3441⟩⟩,⟨⟨Z683,Z4475,Z683,Z683⟩,⟨(R u95 Z1633 95),(R Z5356 u90 90),(R u95 Z1633 95),(R u95 Z1633 95)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6925,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3632⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3876,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z926,(R Z4947 u90 90),Z926,Z926⟩,⟨(R u40 Z1836 40),Z5549,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u126 Z2806 126),Z7242,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4199,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1127,(R Z5094 u84 84),Z1127,Z1127⟩,⟨(R u40 Z2031 40),Z5761,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),(R Z7499 u52 52),(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u76 Z573 76),Z4344,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u95 Z1378 95),Z5251,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2323,(R Z6825 u108 108),Z2323,Z2323⟩,⟨Z3489,(R Z7721 u52 52),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z710 7),Z4528,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1658,(R Z5395 u90 90),Z1658,Z1658⟩,⟨(R u121 (R u114 Z2538 114) 121),Z6960,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3708,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z733 71),Z4548,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1672 1),(R Z5413 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),(R Z6980 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u76 Z182 76),(R Z3903 u84 84),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z943,Z4955,Z943,Z943⟩,⟨(R (R Z1865 u104 104) u108 108),Z5570,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2825,(R Z7274 u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z336 7),Z4208,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1139 7),(R Z5105 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u40 Z2041 40),Z5772,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u126 Z3303 126),Z7516,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z580 76),Z4356,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u76 Z1426 76),Z5261,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2334,(R Z6837 u52 52),Z2334,Z2334⟩,⟨Z3501,(R (R Z7744 u28 28) u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3752,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z782,Z4636,Z782,Z782⟩,⟨Z1730,Z5443,Z1730,Z1730⟩,⟨Z2613,(R Z7043 u28 28),Z2613,Z2613⟩⟩,⟨⟨Z268,Z4072,Z268,Z268⟩,⟨Z1028,Z4984,Z1028,Z1028⟩,⟨Z1909,Z5612,Z1909,Z1909⟩,⟨(R u57 Z2933 57),(R Z7316 u108 108),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z387,(R Z4254 u90 90),Z387,Z387⟩,⟨Z1187,(R Z5138 u84 84),Z1187,Z1187⟩,⟨(R u121 Z2119 121),Z6377,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3353,Z7581,Z3353,Z3353⟩⟩,⟨⟨Z623,Z4403,Z623,Z623⟩,⟨Z1490,(R Z5313 u90 90),Z1490,Z1490⟩,⟨(R u126 Z2393 126),Z6873,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3533,(R Z7821 u52 52),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3805,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z808,Z4715,Z808,Z808⟩,⟨(R u114 Z1755 114),Z5471,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R Z2661 u123 123),Z7075,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z297,Z4114,Z297,Z297⟩,⟨Z1072,Z5029,Z1072,Z1072⟩,⟨Z1957,Z5661,Z1957,Z1957⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7359 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z446,(R Z4284 u90 90),Z446,Z446⟩,⟨(R u57 Z1239 57),(R Z5193 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2183 u108 108) u122 122),Z6737,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3412,(R Z7621 u52 52),Z3412,Z3412⟩⟩,⟨⟨Z657,Z4451,Z657,Z657⟩,⟨(R u127 (R u95 Z1592 95) 127),(R Z5340 u90 90),(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R u127 Z2437 127),Z6898,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3594⟩⟩,⟨⟨⟨Z87,Z3859,Z87,Z87⟩,⟨Z869,Z4929,Z869,Z869⟩,⟨Z1814,Z5521,Z1814,Z1814⟩,⟨Z2749,Z7162,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z319 71),(R Z4162 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1108,(R (R Z5074 u84 84) u90 90),Z1108,Z1108⟩,⟨(R u7 Z1990 7),Z5712,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3201 126),(R (R Z7451 u28 28) u52 52),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z4326,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1341,Z5230,Z1341,Z1341⟩,⟨Z2256,(R Z6804 u52 52),Z2256,Z2256⟩,⟨Z3451,(R Z7689 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z693,Z4486,Z693,Z693⟩,⟨(R u95 Z1639 95),(R Z5365 u90 90),(R u95 Z1639 95),(R u95 Z1639 95)⟩,⟨(R Z2503 u108 108),Z6932,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3725,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u71 Z742 71),Z4562,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1694 65),Z5421,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u114 Z2590 114),(R Z6995 u28 28),(R u114 Z2590 114),(R u114 Z2590 114)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4055,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z964 u84 84),Z4961,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5588,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u56 Z2832 56),Z7293,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u7 Z340 7),Z4214,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1158 71),(R Z5113 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u56 (R u40 Z2047 40) 56),Z5819,(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨Z3319,(R (R Z7529 u28 28) u52 52),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z589 76),Z4364,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5272,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2344 u125 125),(R (R Z6844 u28 28) u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3509,(R (R Z7750 u28 28) u108 108),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3757,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z788,Z4655,Z788,Z788⟩,⟨(R Z1738 u50 50),Z5449,(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨(R Z2635 u52 52),Z7055,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z272,Z4083,Z272,Z272⟩,⟨Z1046,Z4992,Z1046,Z1046⟩,⟨Z1920,Z5627,Z1920,Z1920⟩,⟨(R u57 Z2939 57),Z7332,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4260 u90 90),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u56 Z1197 56),(R Z5149 u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u121 Z2126 121),Z6469,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3372,(R Z7589 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z631,Z4415,Z631,Z631⟩,⟨(R u126 Z1536 126),(R Z5317 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2403,Z6884,Z2403,Z2403⟩,⟨Z3564,(R Z7837 u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u1 Z823 1),(R Z4906 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1760,Z5489,Z1760,Z1760⟩,⟨(R u114 Z2695 114),Z7089,(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4124 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1076,Z5038,Z1076,Z1076⟩,⟨Z1969,Z5668,Z1969,Z1969⟩,⟨(R u57 Z3033 57),(R Z7384 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4296 u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u57 Z1253 57),(R Z5200 u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2188 u108 108) u122 122),(R Z6760 u108 108),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3420,(R Z7633 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4462,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u127 (R u95 Z1598 95) 127),(R Z5345 u90 90),(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨(R u127 (R u107 Z2444 107) 127),Z6911,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,Z3614⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3863,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z887 u50 50),(R Z4937 u90 90),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1822,Z5530,Z1822,Z1822⟩,⟨Z2764,(R Z7186 u52 52),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z324 71),(R Z4182 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1116,(R (R Z5081 u84 84) u90 90),Z1116,Z1116⟩,⟨(R u7 Z1996 7),Z5727,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3208 126),Z7476,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z522 76),Z4330,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5237,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2295,Z6812,Z2295,Z2295⟩,⟨Z3456,(R (R Z7695 u28 28) u52 52),Z3456,Z3456⟩⟩,⟨⟨Z700,Z4500,Z700,Z700⟩,⟨Z1643,(R Z5374 u90 90),Z1643,Z1643⟩,⟨Z2507,Z6939,Z2507,Z2507⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3732,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z749 71),Z4571,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1701 65),Z5431,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u114 Z2599 114),Z7016,(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4060 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z969,Z4967,Z969,Z969⟩,⟨Z1893,Z5594,Z1893,Z1893⟩,⟨Z2863,Z7300,Z2863,Z2863⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4224,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u71 Z1167 71),(R Z5119 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2089 57),Z5845,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3326,(R Z7555 u52 52),Z3326,Z3326⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z4378,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z5287,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u126 Z2377 126),(R Z6859 u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3519,(R (R Z7757 u28 28) u52 52),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u76 Z797 76),Z4665,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1743,Z5456,Z1743,Z1743⟩,⟨Z2645,Z7061,Z2645,Z2645⟩⟩,⟨⟨Z289,Z4093,Z289,Z289⟩,⟨Z1051,Z4998,Z1051,Z1051⟩,⟨Z1924,Z5636,Z1924,Z1924⟩,⟨(R u57 Z2946 57),Z7337,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4266 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1222,(R Z5165 u84 84),Z1222,Z1222⟩,⟨Z2151,Z6713,Z2151,Z2151⟩,⟨Z3378,(R Z7594 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z646,Z4428,Z646,Z646⟩,⟨(R Z1547 u90 90),(R Z5323 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2425 u63 63),Z6888,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3828,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z847 65),(R Z4911 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1788,Z5501,Z1788,Z1788⟩,⟨Z2719,Z7122,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z309 7),(R Z4136 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1088,(R Z5058 u84 84),Z1088,Z1088⟩,⟨(R Z1974 u104 104),Z5683,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7399,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z473,(R Z4308 u90 90),Z473,Z473⟩,⟨(R u121 Z1277 121),Z5209,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2233 107),Z6773,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3427,(R (R Z7650 u28 28) u52 52),Z3427,Z3427⟩⟩,⟨⟨Z680,Z4470,Z680,Z680⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R Z5352 u90 90),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2461,Z6920,Z2461,Z2461⟩,Z3618⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3873,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z917,(R Z4942 u90 90),Z917,Z917⟩,⟨(R u40 Z1829 40),Z5543,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R Z2770 u125 125),Z7221,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4192 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1124,(R Z5089 u84 84),Z1124,Z1124⟩,⟨(R u71 Z2021 71),Z5736,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 (R u95 Z3246 95) 127),Z7489,(R u127 (R u95 Z3246 95) 127),(R u127 (R u95 Z3246 95) 127)⟩⟩,⟨⟨(R u107 Z532 107),Z4340,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u95 Z1372 95),Z5247,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6819 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3471,(R Z7714 u108 108),Z3471,Z3471⟩⟩,⟨⟨Z704,Z4522,Z704,Z704⟩,⟨Z1650,(R Z5380 u90 90),Z1650,Z1650⟩,⟨(R u57 Z2524 57),Z6947,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3738,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z774,Z4583,Z774,Z774⟩,⟨Z1712,Z5436,Z1712,Z1712⟩,⟨(R (R u114 Z2608 114) u122 122),Z7024,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩⟩,⟨⟨Z247,Z4066,Z247,Z247⟩,⟨Z982,Z4977,Z982,Z982⟩,⟨Z1900,Z5603,Z1900,Z1900⟩,⟨(R u127 Z2869 127),Z7308,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z365 71),Z4239,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1174 71),(R Z5127 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2102 57),Z6077,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3339,(R Z7568 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z602,Z4384,Z602,Z602⟩,⟨(R u95 Z1476 95),Z5294,(R u95 Z1476 95),(R u95 Z1476 95)⟩,⟨(R u126 Z2386 126),Z6866,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3527,(R (R Z7768 u28 28) u52 52),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z35,Z3789,Z35,Z35⟩,⟨(R u76 Z801 76),Z4695,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u114 Z1750 114),Z5465,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2652,Z7068,Z2652,Z2652⟩⟩,⟨⟨Z293,Z4104,Z293,Z293⟩,⟨Z1058,Z5014,Z1058,Z1058⟩,⟨(R u40 Z1937 40),Z5655,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u121 Z2962 121),Z7347,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4275 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1232 u120 120),(R Z5173 u84 84),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2162 u46 46),Z6725,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3385,Z7612,Z3385,Z3385⟩⟩,⟨⟨Z651,Z4439,Z651,Z651⟩,⟨(R u127 (R u95 Z1586 95) 127),(R Z5330 u90 90),(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨(R u127 Z2430 127),Z6893,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3835,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z854 65),(R Z4917 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 Z1796 107),Z5513,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z7135 u28 28) u52 52),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4150 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5065 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5691,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u123 123),Z7428,(R (R (R Z3120 u108 108) u122 122) u123 123),(R (R (R Z3120 u108 108) u122 122) u123 123)⟩⟩,⟨⟨Z484,Z4321,Z484,Z484⟩,⟨(R (R Z1310 u28 28) u30 30),Z5215,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),Z6794,(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,⟨Z3443,Z7675,Z3443,Z3443⟩⟩,⟨⟨Z686,Z4482,Z686,Z686⟩,⟨(R u95 Z1634 95),(R Z5358 u90 90),(R u95 Z1634 95),(R u95 Z1634 95)⟩,⟨Z2484,Z6926,Z2484,Z2484⟩,Z3633⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3877,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z935,(R Z4950 u90 90),Z935,Z935⟩,⟨Z1847,Z5559,Z1847,Z1847⟩,⟨(R u126 Z2807 126),(R Z7246 u52 52),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4203,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1128,(R Z5095 u84 84),Z1128,Z1128⟩,⟨(R u40 Z2032 40),Z5763,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7501,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u76 Z574 76),Z4350,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u95 Z1379 95),Z5253,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2325,(R Z6829 u28 28),Z2325,Z2325⟩,⟨Z3491,Z7722,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z714 7),Z4535,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,(R Z5398 u90 90),Z1659,Z1659⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z6961 u28 28),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3710,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z736 71),Z4558,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1674 1),Z5418,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2550 121),Z6986,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u76 Z185 76),Z3914,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z954,Z4956,Z954,Z954⟩,⟨(R (R Z1866 u104 104) u108 108),Z5579,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u56 Z2826 56),(R Z7276 u52 52),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u7 Z337 7),Z4211,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1141 7),(R Z5107 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u56 (R u40 Z2042 40) 56),Z5781,(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨(R u126 Z3306 126),(R Z7520 u52 52),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u76 Z583 76),Z4361,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1427,Z5266,Z1427,Z1427⟩,⟨Z2336,(R Z6840 u28 28),Z2336,Z2336⟩,⟨Z3503,(R (R Z7746 u28 28) u52 52),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3753,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z783 u12 12),Z4643,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1734,Z5444,Z1734,Z1734⟩,⟨Z2630,Z7047,Z2630,Z2630⟩⟩,⟨⟨Z269,Z4074,Z269,Z269⟩,⟨Z1030,Z4986,Z1030,Z1030⟩,⟨Z1911,Z5613,Z1911,Z1911⟩,⟨(R u57 Z2935 57),Z7320,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4255 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u56 Z1191 56),(R Z5141 u84 84),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6405,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3355,Z7582,Z3355,Z3355⟩⟩,⟨⟨Z625,Z4404,Z625,Z625⟩,⟨(R Z1498 u125 125),(R Z5314 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 Z2394 126),(R Z6878 u108 108),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3534,(R Z7827 u108 108),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3806,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z811,Z4716,Z811,Z811⟩,⟨Z1756,Z5481,Z1756,Z1756⟩,⟨(R Z2663 u123 123),Z7076,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨Z298,Z4115,Z298,Z298⟩,⟨Z1073,Z5031,Z1073,Z1073⟩,⟨Z1959,Z5664,Z1959,Z1959⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z7360 u28 28) u52 52),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z450,(R Z4288 u90 90),Z450,Z450⟩,⟨(R u57 Z1242 57),(R Z5195 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2185 u108 108) u122 122),Z6742,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3413,Z7622,Z3413,Z3413⟩⟩,⟨⟨Z663,Z4452,Z663,Z663⟩,⟨(R u127 (R u95 Z1594 95) 127),(R Z5341 u90 90),(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R u127 (R u107 Z2439 107) 127),(R Z6899 u52 52),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,Z3595⟩⟩,⟨⟨⟨Z88,Z3860,Z88,Z88⟩,⟨Z875,Z4932,Z875,Z875⟩,⟨Z1818,Z5522,Z1818,Z1818⟩,⟨Z2757,Z7176,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z320 71),(R Z4163 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1110,(R (R Z5076 u84 84) u90 90),Z1110,Z1110⟩,⟨(R u7 Z1992 7),Z5713,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3202 126),Z7462,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z4327,(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨Z1355,Z5233,Z1355,Z1355⟩,⟨Z2259,Z6806,Z2259,Z2259⟩,⟨Z3452,(R Z7691 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z695,Z4487,Z695,Z695⟩,⟨(R u95 Z1640 95),(R Z5366 u90 90),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R Z2504 u104 104),Z6933,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3726,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u95 (R u71 Z745 71) 95),Z4563,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u65 Z1695 65),Z5423,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u114 Z2592 114),(R (R Z6997 u28 28) u108 108),(R u114 Z2592 114),(R u114 Z2592 114)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4056,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z966 u84 84),Z4962,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1871,Z5590,Z1871,Z1871⟩,⟨Z2838,Z7294,Z2838,Z2838⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4215,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u71 Z1161 71),(R Z5115 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u40 Z2048 40),Z5821,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z3321,(R Z7548 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z593 76),Z4371,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1447,Z5273,Z1447,Z1447⟩,⟨(R Z2345 u125 125),(R (R Z6846 u28 28) u52 52),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3510,(R (R Z7752 u28 28) u52 52),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3759,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u76 Z790 76),Z4656,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1739,Z5450,Z1739,Z1739⟩,⟨(R Z2638 u52 52),Z7056,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨Z285,Z4084,Z285,Z285⟩,⟨Z1047,Z4994,Z1047,Z1047⟩,⟨Z1921,Z5630,Z1921,Z1921⟩,⟨(R u57 Z2940 57),(R Z7333 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4262 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u56 Z1200 56),(R Z5150 u84 84),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u121 Z2128 121),Z6509,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3373,(R Z7590 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z632,Z4416,Z632,Z632⟩,⟨(R u126 Z1541 126),(R Z5319 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2405,Z6885,Z2405,Z2405⟩,⟨Z3566,(R (R Z7838 u52 52) u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3824,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z840 65),(R Z4907 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,Z5490,Z1765,Z1765⟩,⟨Z2700,(R Z7097 u28 28),Z2700,Z2700⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4127 u84 84) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1077,Z5040,Z1077,Z1077⟩,⟨(R Z1971 u104 104),Z5670,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z3071,Z7385,Z3071,Z3071⟩⟩,⟨⟨(R Z462 u12 12),(R Z4299 u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u57 Z1254 57),(R Z5201 u90 90),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u107 Z2226 107),Z6764,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3422,Z7637,Z3422,Z3422⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4463,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u95 Z1600 95),(R Z5347 u90 90),(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨(R u127 (R u107 Z2446 107) 127),(R Z6915 u52 52),(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,Z3615⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3864,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u114 Z897 114),(R Z4938 u90 90),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u40 Z1823 40),Z5534,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R Z2766 u125 125),Z7196,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4183 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1119,(R (R Z5083 u84 84) u90 90),Z1119,Z1119⟩,⟨(R u71 Z2016 71),Z5730,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3209 126),(R Z7477 u52 52),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),Z4331,(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R Z1365 u28 28),Z5239,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2310,(R Z6814 u108 108),Z2310,Z2310⟩,⟨Z3458,(R Z7696 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z701,Z4505,Z701,Z701⟩,⟨Z1644,(R Z5375 u90 90),Z1644,Z1644⟩,⟨(R u57 Z2518 57),Z6940,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3733,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u95 (R u71 Z751 71) 95),Z4575,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u65 Z1703 65),Z5432,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u114 Z2602 114),(R Z7018 u108 108),(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4062,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z971,Z4969,Z971,Z971⟩,⟨Z1894,Z5596,Z1894,Z1894⟩,⟨(R u127 Z2865 127),Z7301,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z361 71),Z4227,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z5120 u84 84),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u57 Z2091 57),Z5848,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3331,Z7556,Z3331,Z3331⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z4379,(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z5288,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R u126 Z2380 126),(R Z6861 u52 52),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3521,(R Z7758 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3784,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z798,Z4666,Z798,Z798⟩,⟨(R u114 Z1744 114),Z5457,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2646,Z7062,Z2646,Z2646⟩⟩,⟨⟨Z290,Z4095,Z290,Z290⟩,⟨Z1053,Z5000,Z1053,Z1053⟩,⟨(R u40 Z1925 40),Z5645,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u57 Z2947 57),(R Z7339 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4267 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1229 u84 84),(R Z5167 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2157 u46 46),Z6715,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3380,(R (R Z7595 u28 28) u52 52),Z3380,Z3380⟩⟩,⟨⟨Z647,Z4430,Z647,Z647⟩,⟨(R u95 Z1580 95),(R Z5325 u90 90),(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨(R (R Z2426 u43 43) u63 63),Z6889,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3829,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z849 65),(R Z4913 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1790 u43 43),Z5504,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2735,(R Z7129 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z310 7),(R Z4139 u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1097 u30 30),(R Z5061 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1975,Z5685,Z1975,Z1975⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7405,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z477 76),Z4315,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1279 121),Z5210,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R Z6775 u108 108),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨Z3428,Z7661,Z3428,Z3428⟩⟩,⟨⟨Z681,Z4472,Z681,Z681⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),(R Z5353 u90 90),(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨(R u40 Z2463 40),Z6921,(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3619⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3874,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z922,(R Z4944 u90 90),Z922,Z922⟩,⟨(R u40 Z1831 40),Z5544,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R Z2771 u125 125),Z7232,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z329 71),Z4195,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1125,(R Z5091 u84 84),Z1125,Z1125⟩,⟨(R u71 Z2022 71),Z5745,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 (R u95 Z3247 95) 127),(R Z7491 u28 28),(R u127 (R u95 Z3247 95) 127),(R u127 (R u95 Z3247 95) 127)⟩⟩,⟨⟨(R u107 Z535 107),Z4342,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u95 Z1373 95),Z5248,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6822,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3472,(R Z7719 u108 108),Z3472,Z3472⟩⟩,⟨⟨Z705,Z4523,Z705,Z705⟩,⟨Z1651,(R Z5390 u90 90),Z1651,Z1651⟩,⟨(R u57 Z2525 57),Z6953,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3739,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z779 u12 12),Z4584,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1714,Z5438,Z1714,Z1714⟩,⟨(R (R u114 Z2610 114) u122 122),(R Z7025 u52 52),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩⟩,⟨⟨Z261,Z4067,Z261,Z261⟩,⟨(R (R Z992 u28 28) u52 52),Z4979,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1902,Z5606,Z1902,Z1902⟩,⟨(R Z2874 u120 120),Z7309,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 Z366 71),Z4240,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z5128 u84 84),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6245,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3341,Z7572,Z3341,Z3341⟩⟩,⟨⟨Z609,Z4391,Z609,Z609⟩,⟨(R u95 Z1484 95),Z5296,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u126 Z2388 126),(R Z6867 u52 52),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3528,(R Z7799 u108 108),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3792,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u76 Z802 76),Z4701,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u114 Z1752 114),Z5466,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2655,Z7069,Z2655,Z2655⟩⟩,⟨⟨Z294,Z4107,Z294,Z294⟩,⟨Z1064,Z5016,Z1064,Z1064⟩,⟨(R (R Z1949 u46 46) u54 54),Z5656,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2963 121),(R Z7349 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4276 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5176 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2167,(R Z6727 u108 108),Z2167,Z2167⟩,⟨Z3386,(R Z7614 u108 108),Z3386,Z3386⟩⟩,⟨⟨Z652,Z4440,Z652,Z652⟩,⟨(R u127 (R u95 Z1588 95) 127),(R Z5332 u90 90),(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨(R u127 (R u107 Z2433 107) 127),Z6894,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3837,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z856 65),(R Z4919 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u107 Z1799 107),Z5514,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7156 u52 52),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4151 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5066 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z5703,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R (R (R Z3121 u108 108) u122 122) u123 123),(R Z7434 u28 28),(R (R (R Z3121 u108 108) u122 122) u123 123),(R (R (R Z3121 u108 108) u122 122) u123 123)⟩⟩,⟨⟨(R Z491 u90 90),Z4322,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5218,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z6796 u28 28),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3445,(R Z7676 u52 52),Z3445,Z3445⟩⟩,⟨⟨Z687,Z4483,Z687,Z687⟩,⟨(R u95 Z1635 95),(R Z5359 u90 90),(R u95 Z1635 95),(R u95 Z1635 95)⟩,⟨Z2490,(R Z6928 u108 108),Z2490,Z2490⟩,Z3635⟩⟩,⟨⟨⟨Z164,Z3878,Z164,Z164⟩,⟨Z938,Z4952,Z938,Z938⟩,⟨Z1848,Z5564,Z1848,Z1848⟩,⟨(R u126 (R u114 Z2815 114) 126),(R Z7251 u28 28),(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4204,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1129,(R Z5097 u84 84),Z1129,Z1129⟩,⟨(R u40 Z2035 40),Z5766,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7506,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u76 Z575 76),Z4351,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1381,Z5256,Z1381,Z1381⟩,⟨Z2328,Z6832,Z2328,Z2328⟩,⟨Z3495,(R (R Z7728 u52 52) u108 108),Z3495,Z3495⟩⟩,⟨⟨(R u7 Z716 7),Z4539,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),(R Z5399 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6965,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3713,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u95 (R u71 Z739 71) 95),Z4559,(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u65 Z1689 65),Z5419,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2551 121),(R Z6990 u52 52),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4051 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z958,Z4958,Z958,Z958⟩,⟨(R Z1868 u108 108),Z5582,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 Z2829 56),(R Z7281 u52 52),(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4212,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u7 Z1145 7),(R Z5108 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u40 Z2043 40),Z5784,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨Z3317,(R Z7525 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z584 76),Z4362,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u76 Z1430 76),Z5269,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2339,(R Z6841 u28 28),Z2339,Z2339⟩,⟨Z3505,(R Z7747 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3754,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z784 u12 12),Z4644,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R Z1735 u50 50),Z5446,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2632,(R Z7051 u52 52),Z2632,Z2632⟩⟩,⟨⟨Z270,Z4076,Z270,Z270⟩,⟨Z1032,Z4987,Z1032,Z1032⟩,⟨Z1914,Z5615,Z1914,Z1914⟩,⟨(R u57 Z2936 57),(R Z7322 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4256 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1193,(R Z5143 u84 84),Z1193,Z1193⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6409 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3357,(R Z7584 u108 108),Z3357,Z3357⟩⟩,⟨⟨Z626,Z4408,Z626,Z626⟩,⟨(R u126 Z1530 126),(R Z5315 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2396,(R (R Z6879 u52 52) u108 108),Z2396,Z2396⟩,⟨Z3545,(R (R Z7828 u52 52) u108 108),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3808,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z814 1),(R Z4904 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u114 Z1757 114),Z5483,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R Z2665 u123 123),(R Z7078 u108 108),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u7 Z302 7),Z4116,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1074,Z5034,Z1074,Z1074⟩,⟨Z1960,Z5665,Z1960,Z1960⟩,⟨(R u57 Z3020 57),Z7377,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z459,(R Z4294 u90 90),Z459,Z459⟩,⟨(R u57 Z1245 57),(R Z5196 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2186 u108 108) u122 122),Z6757,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3415,(R (R Z7628 u52 52) u108 108),Z3415,Z3415⟩⟩,⟨⟨(R Z673 u30 30),Z4455,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u127 (R u95 Z1595 95) 127),(R Z5342 u90 90),(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨(R u107 Z2440 107),Z6900,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3596⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3861,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z881,Z4933,Z881,Z881⟩,⟨(R u40 Z1819 40),Z5524,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2758,(R Z7178 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z321 71),(R Z4170 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1114,(R (R Z5078 u84 84) u90 90),Z1114,Z1114⟩,⟨(R u7 Z1993 7),Z5715,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3203 126),Z7468,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z4328,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1361,Z5235,Z1361,Z1361⟩,⟨(R (R Z2264 u12 12) u43 43),(R Z6808 u28 28),(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3454,(R (R Z7693 u28 28) u108 108),Z3454,Z3454⟩⟩,⟨⟨Z696,Z4494,Z696,Z696⟩,⟨(R u95 Z1641 95),(R Z5369 u90 90),(R u95 Z1641 95),(R u95 Z1641 95)⟩,⟨(R (R Z2505 u104 104) u108 108),Z6934,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3727,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z746 71),Z4564,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1698 65),Z5424,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u114 Z2596 114),(R (R Z6999 u28 28) u52 52),(R u114 Z2596 114),(R u114 Z2596 114)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4058 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z967 u84 84),Z4964,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1879,Z5591,Z1879,Z1879⟩,⟨(R Z2851 u63 63),Z7295,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z342 7),Z4216,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z5116 u84 84),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R u40 Z2052 40),Z5833,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z3322,(R Z7553 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),Z4372,(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨Z1464,Z5275,Z1464,Z1464⟩,⟨(R Z2346 u125 125),(R Z6847 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3512,(R (R Z7755 u28 28) u108 108),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3760,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u76 Z795 76),Z4659,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1740,Z5452,Z1740,Z1740⟩,⟨Z2640,Z7057,Z2640,Z2640⟩⟩,⟨⟨Z287,Z4090,Z287,Z287⟩,⟨Z1049,Z4995,Z1049,Z1049⟩,⟨Z1922,Z5633,Z1922,Z1922⟩,⟨(R u57 Z2941 57),Z7335,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4263 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1203,(R Z5153 u84 84),Z1203,Z1203⟩,⟨Z2136,(R Z6525 u52 52),Z2136,Z2136⟩,⟨Z3375,(R Z7591 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z635,Z4422,Z635,Z635⟩,⟨(R u126 Z1542 126),(R Z5320 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2422 u43 43) u63 63),Z6886,(R (R Z2422 u43 43) u63 63),(R (R Z2422 u43 43) u63 63)⟩,⟨Z3568,(R Z7839 u108 108),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3826,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z843 65),(R Z4908 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1771,Z5492,Z1771,Z1771⟩,⟨(R u114 Z2706 114),Z7101,(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4128 u84 84) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1079,Z5049,Z1079,Z1079⟩,⟨(R Z1972 u104 104),Z5680,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7386 u52 52),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4306 u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1274 121),(R Z5203 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u107 Z2228 107),Z6767,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3424,(R Z7641 u52 52),Z3424,Z3424⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4464,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1606,(R Z5348 u90 90),Z1606,Z1606⟩,⟨Z2454,Z6918,Z2454,Z2454⟩,Z3616⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3866,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u114 Z909 114),(R Z4939 u90 90),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u40 Z1825 40),Z5535,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R Z2767 u125 125),Z7209,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4184 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1121,(R (R Z5084 u84 84) u90 90),Z1121,Z1121⟩,⟨(R u71 Z2018 71),Z5733,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R (R Z3210 u122 122) u125 125) 126),Z7478,(R u126 (R (R Z3210 u122 122) u125 125) 126),(R u126 (R (R Z3210 u122 122) u125 125) 126)⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),Z4332,(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R u95 Z1368 95),Z5240,(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6816 u52 52),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3469,Z7706,Z3469,Z3469⟩⟩,⟨⟨Z702,Z4506,Z702,Z702⟩,⟨Z1646,(R Z5377 u90 90),Z1646,Z1646⟩,⟨(R u57 Z2521 57),(R Z6942 u108 108),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3735,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z758,Z4576,Z758,Z758⟩,⟨(R u65 Z1704 65),Z5433,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u114 Z2605 114),(R Z7020 u52 52),(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4063,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z973,Z4971,Z973,Z973⟩,⟨Z1895,Z5598,Z1895,Z1895⟩,⟨(R u127 Z2866 127),(R Z7303 u108 108),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z362 71),Z4228,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1171 71),(R Z5123 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2093 57),Z6029,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3333,(R Z7566 u52 52),Z3333,Z3333⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z4382,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5290,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2382 126),Z6863,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3522,(R (R (R Z7764 u28 28) u52 52) u108 108),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3786,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z799,Z4667,Z799,Z799⟩,⟨(R u114 Z1746 114),Z5460,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2649,(R Z7064 u108 108),Z2649,Z2649⟩⟩,⟨⟨Z291,Z4096,Z291,Z291⟩,⟨Z1054,Z5008,Z1054,Z1054⟩,⟨(R u40 Z1928 40),Z5648,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7340,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4271 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5168 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2159 u46 46),Z6716,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3382,(R Z7596 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z649,Z4431,Z649,Z649⟩,⟨(R u95 Z1581 95),(R Z5327 u90 90),(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R u107 Z2428 107),Z6890,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z851 65),(R Z4914 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1791 u43 43),Z5509,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7130 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4142 u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5062 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1976 u104 104),Z5688,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z3115,(R Z7413 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u76 Z479 76),Z4316,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1280 121),Z5212,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),Z6786,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨Z3430,Z7667,Z3430,Z3430⟩⟩,⟨⟨Z682,Z4474,Z682,Z682⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5355 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u40 Z2472 40),(R Z6922 u28 28),(R u40 Z2472 40),(R u40 Z2472 40)⟩,Z3620⟩⟩,⟨⟨⟨Z141,Z3875,Z141,Z141⟩,⟨Z924,(R Z4945 u90 90),Z924,Z924⟩,⟨Z1833,Z5546,Z1833,Z1833⟩,⟨(R u126 (R u114 Z2803 114) 126),(R Z7236 u52 52),(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4196,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1126,(R Z5092 u84 84),Z1126,Z1126⟩,⟨(R u71 Z2023 71),Z5748,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 (R u95 Z3257 95) 127),Z7495,(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩⟩,⟨⟨(R u107 Z538 107),Z4343,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1375,Z5250,Z1375,Z1375⟩,⟨(R Z2321 u61 61),Z6823,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3475,Z7720,Z3475,Z3475⟩⟩,⟨⟨(R u7 Z707 7),Z4526,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1652,(R Z5392 u90 90),Z1652,Z1652⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z6957 u52 52),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3741,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z780 u12 12),Z4623,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1717,Z5439,Z1717,Z1717⟩,⟨(R (R u114 Z2611 114) u122 122),Z7026,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩⟩,⟨⟨Z264,Z4068,Z264,Z264⟩,⟨Z1023,Z4981,Z1023,Z1023⟩,⟨Z1903,Z5609,Z1903,Z1903⟩,⟨(R u56 (R u40 Z2888 40) 56),(R Z7310 u28 28),(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩⟩,⟨⟨(R u71 Z368 71),Z4247,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1182,(R Z5131 u84 84),Z1182,Z1182⟩,⟨(R u121 Z2115 121),Z6269,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3351,(R Z7578 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z620,Z4392,Z620,Z620⟩,⟨(R u95 Z1485 95),Z5305,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u126 Z2390 126),(R Z6870 u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3530,(R Z7804 u108 108),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3801,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u76 Z803 76),Z4703,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1753,Z5468,Z1753,Z1753⟩,⟨Z2658,Z7070,Z2658,Z2658⟩⟩,⟨⟨Z295,Z4108,Z295,Z295⟩,⟨Z1067,Z5017,Z1067,Z1067⟩,⟨Z1955,Z5658,Z1955,Z1955⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R Z7356 u28 28),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨Z436,(R Z4282 u90 90),Z436,Z436⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5185 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2171,Z6732,Z2171,Z2171⟩,⟨Z3388,(R Z7619 u108 108),Z3388,Z3388⟩⟩,⟨⟨Z653,Z4443,Z653,Z653⟩,⟨(R u127 (R u95 Z1589 95) 127),(R Z5333 u90 90),(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨(R u107 Z2434 107),Z6895,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z859,Z4922,Z859,Z859⟩,⟨(R u107 Z1805 107),Z5516,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2745 u61 61),(R Z7159 u108 108),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4159 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1103,(R Z5071 u84 84),Z1103,Z1103⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5709,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R (R Z3123 u108 108) u122 122),Z7438,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨Z493,Z4323,Z493,Z493⟩,⟨(R Z1312 u28 28),Z5220,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2253,Z6799,Z2253,Z2253⟩,⟨Z3446,Z7677,Z3446,Z3446⟩⟩,⟨⟨Z689,Z4484,Z689,Z689⟩,⟨(R u95 Z1637 95),(R Z5361 u90 90),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6930 u52 52),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3641⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3879,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z940,Z4953,Z940,Z940⟩,⟨Z1854,Z5567,Z1854,Z1854⟩,⟨(R u126 (R u114 Z2816 114) 126),(R Z7254 u28 28),(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨Z334,Z4206,Z334,Z334⟩,⟨(R u7 Z1132 7),(R Z5100 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u56 (R u40 Z2036 40) 56),Z5769,(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7510 u52 52),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u76 Z577 76),Z4352,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u95 Z1384 95),Z5258,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2330,Z6833,Z2330,Z2330⟩,⟨Z3498,(R Z7741 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z720 7),Z4540,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1666 1),(R Z5401 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2544 121),(R Z6972 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3696⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36595 ok36595)
