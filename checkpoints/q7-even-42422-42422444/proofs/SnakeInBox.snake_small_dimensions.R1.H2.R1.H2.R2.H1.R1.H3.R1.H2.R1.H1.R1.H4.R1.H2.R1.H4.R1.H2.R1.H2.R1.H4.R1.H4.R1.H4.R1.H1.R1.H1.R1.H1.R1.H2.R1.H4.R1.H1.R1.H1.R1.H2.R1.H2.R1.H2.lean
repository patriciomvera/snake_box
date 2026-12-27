import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s31495 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473789) (lf 57349) (lf 57349)) (node (lf 100067236438178) (lf 8486367065097252634678) (lf 100067236438178) (lf 100067236438178)) (node (lf 51132727140421) (lf 1130488178260787212) (lf 51132727140421) (lf 51132727140421)) (node (lf 974947) (lf 720658410730946582) (lf 974947) (lf 974947))) (node (node (lf 1269899) (lf 1144024264971190283) (lf 1269899) (lf 1269899)) (node (lf 16040452263) (lf 139651667968076) (lf 16040452263) (lf 16040452263)) (node (lf 9003002017000365523092) (lf 137999044902938) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 893021) (lf 855785095410728998) (lf 893021) (lf 893021))) (node (node (lf 5704458261) (lf 1035933474257109016) (lf 5704458261) (lf 5704458261)) (node (lf 69823216672799) (lf 8486421118188385828936) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101305051) (lf 16845832272) (lf 15101305051) (lf 15101305051)) (lf 3227925)) (node (node (lf 6375596055) (lf 7822284272944942678060) (lf 6375596055) (lf 6375596055)) (node (lf 125907571876035) (lf 9371954912317672259668) (lf 125907571876035) (lf 125907571876035)) (node (lf 1035953273856082082) (lf 7969741112153366380552) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3162443))) (node (node (node (lf 1204363) (lf 123151744958475) (lf 1204363) (lf 1204363)) (node (lf 1333122667527831560) (lf 8043735279319965663286) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 7449731147) (lf 1130525561656688652) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 855785094605422618) (lf 2023651) (lf 2023651))) (node (node (lf 139275) (lf 1144034161448697946) (lf 139275) (lf 139275)) (node (lf 450611) (lf 15033253984) (lf 450611) (lf 450611)) (node (lf 1108007568621060246) (lf 137999447556128) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 14093884496544902398014) (lf 855785096081817648) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 48929945346069) (lf 112157300195352) (lf 48929945346069) (lf 48929945346069)) (node (lf 1144019320927797406) (lf 8486511190180933402696) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 105785658228184424664121374) (lf 134703328591940) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3326235)) (node (node (lf 53330676293649) (lf 8265060173910305767468) (lf 53330676293649) (lf 53330676293649)) (node (lf 8412634141899923931268) (lf 1035947768177016922) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911075) (lf 909801898499457032) (lf 16040911075) (lf 16040911075)) (lf 3473749))) (node (node (node (lf 4630814725) (lf 918834388870463542) (lf 4630814725) (lf 4630814725)) (node (lf 11068532857727317475340) (lf 1026920777712959542) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6107586627) (lf 137998642249748) (lf 6107586627) (lf 6107586627)) (node (lf 8121147447) (lf 855785095008075808) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187857) (lf 1026915279751708696) (lf 1187857) (lf 1187857)) (node (lf 105015777091763) (lf 8412616123096857378880) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101272265) (lf 134702523793446) (lf 15101272265) (lf 15101272265)) (node (lf 2105537) (lf 12348883024) (lf 2105537) (lf 2105537))) (node (node (lf 14698143899) (lf 123152416636952) (lf 14698143899) (lf 14698143899)) (node (lf 106115288670369) (lf 8486457149184428113996) (lf 106115288670369) (lf 106115288670369)) (node (lf 1843297) (lf 138004682096744) (lf 1843297) (lf 1843297)) (lf 3244331)) (node (node (lf 2886000675) (lf 981879283881033772) (lf 2886000675) (lf 2886000675)) (node (lf 57729259970569) (lf 9372063007504822370404) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258185) (lf 828753600296828940) (lf 7047258185) (lf 7047258185)) (lf 3375461))) (node (node (node (lf 1677860873) (lf 15301959780) (lf 1677860873) (lf 1677860873)) (node (lf 4228259887) (lf 112163608428616) (lf 4228259887) (lf 4228259887)) (node (lf 51133264076821) (lf 134700241584150) (lf 51133264076821) (lf 51133264076821)) (node (lf 206716307161192) (lf 101166076264484) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 11879587985) (lf 13422362648) (lf 11879587985) (lf 11879587985)) (node (lf 136902151184567) (lf 9150566950839874437184) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610379350219) (lf 1130522265135022122) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260681) (lf 1071975465952804952) (lf 3260681) (lf 3260681))) (node (node (lf 14832279693) (lf 8412535047308448284716) (lf 14832279693) (lf 14832279693)) (node (lf 15235326147) (lf 9150611993433217990732) (lf 15235326147) (lf 15235326147)) (node (lf 141302345441441) (lf 6051252706886319079432) (lf 141302345441441) (lf 141302345441441)) (lf 3424567)) (node (node (lf 6778363941) (lf 105565330604086) (lf 6778363941) (lf 6778363941)) (node (lf 99739700883462732043010058) (lf 1130500272620437512) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438291535) (lf 6493974571253223391252) (lf 69826438291535) (lf 69826438291535)) (lf 3359091)))) (node (node (node (node (lf 155655) (lf 3383707) (lf 155655) (lf 155655)) (node (lf 3288653861) (lf 8412616117599299239990) (lf 3288653861) (lf 3288653861)) (node (lf 100344827939109294114947140) (lf 1130493675819008012) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1007699) (lf 828753600967917590) (lf 1007699) (lf 1007699))) (node (node (lf 9887652990688889487364) (lf 1008918476045942860) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 35737416622125) (lf 126458065109076) (lf 35737416622125) (lf 35737416622125)) (node (lf 14564352151) (lf 1130494776672829472) (lf 14564352151) (lf 14564352151)) (node (lf 2056381) (lf 972878685722574886) (lf 2056381) (lf 2056381))) (node (node (lf 14295408773) (lf 981894675969933336) (lf 14295408773) (lf 14295408773)) (node (lf 106115691372719) (lf 8265096218100487585864) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101305045) (lf 138003608961118) (lf 15101305045) (lf 15101305045)) (lf 3211543)) (node (node (lf 12819112095) (lf 864785693569187884) (lf 12819112095) (lf 12819112095)) (node (lf 117111747322053) (lf 9371972926716181774420) (lf 117111747322053) (lf 117111747322053)) (node (lf 13134568226422340206628) (lf 828759097586614280) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3457357))) (node (node (node (lf 1597587) (lf 11543085067) (lf 1597587) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 954863183674900534) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714443) (lf 1130485979774369812) (lf 16040714443) (lf 16040714443)) (node (lf 2056403) (lf 84669375315994) (lf 2056403) (lf 2056403))) (node (node (lf 81605370723245044590002182) (lf 1117018061242564708) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388627) (lf 15301689444) (lf 12282388627) (lf 12282388627)) (node (lf 53332287332377) (lf 1130500274499485732) (lf 53332287332377) (lf 53332287332377)) (node (lf 9445881521099734106334) (lf 909831590682116158) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 18143619751945) (lf 1026937269984591896) (lf 18143619751945) (lf 18143619751945)) (node (lf 175926223028256) (lf 8486529204579442917448) (lf 175926223028256) (lf 175926223028256)) (node (lf 17114603743) (lf 138002266128458) (lf 17114603743) (lf 17114603743)) (lf 3277089)) (node (node (lf 87046201075363972919787536) (lf 9150503889449974857772) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1646787) (lf 1026943867457142880) (lf 1646787) (lf 1646787)) (node (lf 135805726941351) (lf 999873891047030792) (lf 135805726941351) (lf 135805726941351)) (lf 3359067))) (node (node (node (lf 13221568645) (lf 12885426187) (lf 13221568645) (lf 13221568645)) (node (lf 95119232770189) (lf 9371981917422762115126) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916739) (lf 1103472078725873686) (lf 14295916739) (lf 14295916739)) (node (lf 17114800375) (lf 828753601907441700) (lf 17114800375) (lf 17114800375))) (node (node (lf 5435957261) (lf 12214255640) (lf 5435957261) (lf 5435957261)) (node (lf 101717107859607) (lf 8412634137495366893632) (lf 101717107859607) (lf 101717107859607)) (node (lf 136904298930389) (lf 137999850012710) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227907) (lf 1071978769453793374) (lf 3227907) (lf 3227907))) (node (node (lf 10805797005) (lf 125351439925272) (lf 10805797005) (lf 10805797005)) (node (lf 7121298999747529801888) (lf 8265123241897275113548) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 53332690018385) (lf 6051198663690790535176) (lf 53332690018385) (lf 53332690018385)) (lf 3391789)) (node (node (lf 15235063971) (lf 1008900881645305900) (lf 15235063971) (lf 15235063971)) (node (lf 57730333745161) (lf 1130480481410842632) (lf 57730333745161) (lf 57730333745161)) (node (lf 109412288176133265261609034) (lf 882806691430170636) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3506533))) (node (node (node (lf 110510650499205) (lf 1138794) (lf 110510650499205) (lf 110510650499205)) (node (lf 7449468971) (lf 125357748158536) (lf 7449468971) (lf 7449468971)) (node (lf 12544182333624451366932) (lf 1130493676758532122) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 141303956054201) (lf 1071957877390688292) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1812111379) (lf 15033171992) (lf 1812111379) (lf 1812111379)) (node (lf 16644513974) (lf 9150593972437638709312) (lf 16644513974) (lf 16644513974)) (node (lf 9224371956933029675210) (lf 1130534359763107882) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3244301)) (node (node (lf 990895282853200012) (lf 109962706092076) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 14161633475) (lf 1117004865827848268) (lf 14161633475) (lf 14161633475)) (node (lf 1153045214564941984) (lf 6125057697579801018376) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3309887)) (node (node (lf 125355869642914) (lf 119858981978166) (lf 125355869642914) (lf 125355869642914)) (node (lf 120410416455883) (lf 1103489669972656136) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911055) (lf 7969732111551181389844) (lf 16040911055) (lf 16040911055)) (lf 3408249)))) (node (node (node (node (lf 286739) (lf 3539327) (lf 286739) (lf 286739)) (node (lf 7046832167) (lf 9371846809433940754486) (lf 7046832167) (lf 7046832167)) (node (lf 120960038027404) (lf 134702523580428) (lf 120960038027404) (lf 120960038027404)) (node (lf 679987) (lf 101165136936982) (lf 679987) (lf 679987))) (node (node (lf 11611021453) (lf 1144030862041055243) (lf 11611021453) (lf 11611021453)) (node (lf 11879702701) (lf 123159932829786) (lf 11879702701) (lf 11879702701)) (node (lf 2023641) (lf 138001058627616) (lf 2023641) (lf 2023641)) (node (lf 2007261) (lf 91266445082662) (lf 2007261) (lf 2007261))) (node (node (lf 10256524826167014998022) (lf 109958276907032) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 140200686117023) (lf 9150539933640156676168) (lf 140200686117023) (lf 140200686117023)) (node (lf 1810645) (lf 1130514569895690302) (lf 1810645) (lf 1810645)) (lf 3326231)) (node (node (lf 14966579355) (lf 8265042159511796252716) (lf 14966579355) (lf 14966579355)) (node (lf 117111478853765) (lf 1144030862041235540) (lf 117111478853765) (lf 117111478853765)) (node (lf 125909316706469) (lf 855785093397463048) (lf 125909316706469) (lf 125909316706469)) (lf 3244369))) (node (node (node (lf 1409359877) (lf 981879286095626284) (lf 1409359877) (lf 1409359877)) (node (lf 94569476931722) (lf 8486484158687564480566) (lf 94569476931722) (lf 94569476931722)) (node (lf 53331750395977) (lf 1130493676355878932) (lf 53331750395977) (lf 53331750395977)) (node (lf 1728691) (lf 738678305187987488) (lf 1728691) (lf 1728691))) (node (node (lf 1695889) (lf 139647305891946) (lf 1695889) (lf 1695889)) (node (lf 20669939732) (lf 139653412798566) (lf 20669939732) (lf 20669939732)) (node (lf 66526963769417) (lf 1130514568150859812) (lf 66526963769417) (lf 66526963769417)) (node (lf 17249067257) (lf 104465953521726) (lf 17249067257) (lf 17249067257))) (node (node (lf 10330573015638421454868) (lf 1144030862041055256) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 106115691389105) (lf 1035937872572366920) (lf 106115691389105) (lf 106115691389105)) (node (lf 14967070927) (lf 16442523728) (lf 14967070927) (lf 14967070927)) (lf 3227943)) (node (node (lf 12953329809) (lf 8412670155297269645356) (lf 12953329809) (lf 12953329809)) (node (lf 1892547) (lf 9371981940512506298464) (lf 1892547) (lf 1892547)) (node (lf 66527500755045) (lf 666609716033650700) (lf 66527500755045) (lf 66527500755045)) (lf 3162463))) (node (node (node (lf 11074183301) (lf 13691347020) (lf 11074183301) (lf 11074183301)) (node (lf 103915460010125) (lf 116561118134336) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728659) (lf 1130500273559961622) (lf 1728659) (lf 1728659)) (node (lf 17114783975) (lf 8191102056431446442020) (lf 17114783975) (lf 17114783975))) (node (node (lf 3288604689) (lf 981884780365135896) (lf 3288604689) (lf 3288604689)) (node (lf 105015642742935) (lf 8043735284817523802176) (lf 105015642742935) (lf 105015642742935)) (node (lf 1794139) (lf 137999850209318) (lf 1794139) (lf 1794139)) (node (lf 3293443) (lf 909834883848290372) (lf 3293443) (lf 3293443))) (node (node (lf 14832328853) (lf 1117019159478976536) (lf 14832328853) (lf 14832328853)) (node (lf 9445602264933327044768) (lf 9150566957436944203852) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 53332555735073) (lf 666607518621007880) (lf 53332555735073) (lf 53332555735073)) (lf 3211569)) (node (node (lf 12013887651) (lf 9150611975841031946284) (lf 12013887651) (lf 12013887651)) (node (lf 14564270217) (lf 1130485978969063432) (lf 14564270217) (lf 14564270217)) (node (lf 7315742797) (lf 101164465848332) (lf 7315742797) (lf 7315742797)) (lf 3391851))) (node (node (node (lf 13422895236) (lf 17046790270) (lf 13422895236) (lf 13422895236)) (node (lf 11879702699) (lf 139651399532616) (lf 11879702699) (lf 11879702699)) (node (lf 119311307530389) (lf 134702523695130) (lf 119311307530389) (lf 119311307530389)) (node (lf 1121531563521802424) (lf 972867686445547556) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10403094675) (lf 16643981336) (lf 10403094675) (lf 10403094675)) (node (lf 1581245) (lf 1035933474525855808) (lf 1581245) (lf 1581245)) (node (lf 9224371956382669815962) (lf 1130522265537675312) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3162383)) (node (node (lf 2214846491) (lf 123156845821996) (lf 2214846491) (lf 2214846491)) (node (lf 46734412161093) (lf 8486484175180238897236) (lf 46734412161093) (lf 46734412161093)) (node (lf 6913040483) (lf 738665111048454152) (lf 6913040483) (lf 6913040483)) (lf 3522881)) (node (node (lf 125355869642884) (lf 12214681654) (lf 125355869642884) (lf 125355869642884)) (node (lf 981897982156300426) (lf 137997836746760) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1144045712428351662) (lf 792714905257377812) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3506553)))) (node (node (node (node (lf 1138821) (lf 105557411430407) (lf 1138821) (lf 1138821)) (node (lf 7046733833) (lf 8486421108292781178934) (lf 7046733833) (lf 7046733833)) (node (lf 5436465227) (lf 1130514566540247052) (lf 5436465227) (lf 5436465227)) (node (lf 2007267) (lf 972859989864153110) (lf 2007267) (lf 2007267))) (node (node (lf 13758472325) (lf 119853881704459) (lf 13758472325) (lf 13758472325)) (node (lf 11879686289) (lf 136354072559706) (lf 11879686289) (lf 11879686289)) (node (lf 1728663) (lf 137999447359520) (lf 1728663) (lf 1728663)) (node (lf 2089087) (lf 972878685991010346) (lf 2089087) (lf 2089087))) (node (node (lf 12282224791) (lf 981896874993221656) (lf 12282224791) (lf 12282224791)) (node (lf 1144019871287656622) (lf 8486484168583169130568) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 69825498701915) (lf 134702925938750) (lf 69825498701915) (lf 69825498701915)) (lf 3195163)) (node (node (lf 8191210140627843104918) (lf 9150485875051465343020) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125907840311429) (lf 9150593986731289870426) (lf 125907840311429) (lf 125907840311429)) (node (lf 134155788124324) (lf 882780299124572168) (lf 134155788124324) (lf 134155788124324)) (lf 3277139))) (node (node (node (lf 2483134469) (lf 1144008871808172043) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 1008906379203444790) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396644407632502292496) (lf 1130507970007253012) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007253) (lf 6494001599448057430048) (lf 2007253) (lf 2007253))) (node (node (lf 1433759) (lf 864785690750451736) (lf 1433759) (lf 1433759)) (node (lf 34638307581975) (lf 7527172407557188288576) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691900407449987383320) (lf 137999715991588) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2105593) (lf 972885284000301124) (lf 2105593) (lf 2105593))) (node (node (lf 10404368998033136959498) (lf 119853881704472) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 141300197744817) (lf 9372062992111659581512) (lf 141300197744817) (lf 141300197744817)) (node (lf 140202699612319) (lf 1130534362850115672) (lf 140202699612319) (lf 140202699612319)) (lf 3457321)) (node (node (lf 1008911880453079184) (lf 9371900847131911159852) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 48933703852101) (lf 9150621013826612281444) (lf 48933703852101) (lf 48933703852101)) (node (lf 8121032807) (lf 7010456379322219577356) (lf 8121032807) (lf 8121032807)) (lf 3408225))) (node (node (node (lf 188423) (lf 14630871130) (lf 188423) (lf 188423)) (node (lf 846773498580074636) (lf 126456722931776) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 48933972369429) (lf 1130514567211335702) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577781943) (lf 7231916400593078714404) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805715085) (lf 100062672109592) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651925142) (lf 954868681233039424) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357961290) (lf 138001058709546) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3383707) (lf 972888577166475338) (lf 3383707) (lf 3383707))) (node (node (lf 14832378005) (lf 1144050653250650136) (lf 14832378005) (lf 14832378005)) (node (lf 5570601027) (lf 1008918473831350348) (lf 5570601027) (lf 5570601027)) (node (lf 12986944727638820388896) (lf 675614717875765256) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3473717)) (node (node (lf 6778298403) (lf 9371981911925203976236) (lf 6778298403) (lf 6778298403)) (node (lf 58829174317131) (lf 1103472077786349576) (lf 58829174317131) (lf 58829174317131)) (node (lf 7315497005) (lf 972854492306014220) (lf 7315497005) (lf 7315497005)) (lf 3285391))) (node (node (node (lf 221195) (lf 981894679258415176) (lf 221195) (lf 221195)) (node (lf 11745452199) (lf 125358016593996) (lf 11745452199) (lf 11745452199)) (node (lf 119311307415701) (lf 137999044706330) (lf 119311307415701) (lf 119311307415701)) (node (lf 1007707) (lf 828759099599880230) (lf 1007707) (lf 1007707))) (node (node (lf 12013723795) (lf 954868679756480536) (lf 12013723795) (lf 12013723795)) (node (lf 69823350956087) (lf 7822338331533634011208) (lf 69823350956087) (lf 69823350956087)) (node (lf 6241869901) (lf 134703329247300) (lf 6241869901) (lf 6241869901)) (lf 3293455)) (node (node (lf 2080595991) (lf 136350985551916) (lf 2080595991) (lf 2080595991)) (node (lf 55531042021381) (lf 8412724220483030745172) (lf 55531042021381) (lf 55531042021381)) (node (lf 15369789635) (lf 8781388844198808289288) (lf 15369789635) (lf 15369789635)) (lf 3227973)) (node (node (lf 6912663591) (lf 7822284278442500816950) (lf 6912663591) (lf 6912663591)) (node (lf 59928820162635) (lf 137997836943368) (lf 59928820162635) (lf 59928820162635)) (node (lf 1949872) (lf 882786896194338836) (lf 1949872) (lf 1949872)) (lf 3375485))))) (node (node (node (node (node (lf 90117) (lf 3506557) (lf 90117) (lf 90117)) (node (lf 126455515504802) (lf 864791191127326774) (lf 126455515504802) (lf 126455515504802)) (node (lf 59928820162629) (lf 1103469879031496716) (lf 59928820162629) (lf 59928820162629)) (node (lf 974931) (lf 6125057705276382412822) (lf 974931) (lf 974931))) (node (node (lf 1400971) (lf 954875280517398604) (lf 1400971) (lf 1400971)) (node (lf 16040583343) (lf 119860995244116) (lf 16040583343) (lf 16040583343)) (node (lf 9003002018649834291348) (lf 1130534358689366042) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 208915397443676) (lf 882806693175001126) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 5704425477) (lf 105560230330392) (lf 5704425477) (lf 5704425477)) (node (lf 11732417495893667069982) (lf 918844282260521032) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14832853205) (lf 134704671424600) (lf 14832853205) (lf 14832853205)) (lf 3277077)) (node (node (lf 6375858207) (lf 8043645201829859950636) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289283) (lf 8486529211176512684116) (lf 117111747289283) (lf 117111747289283)) (node (lf 1876069) (lf 8191102041038283653128) (lf 1876069) (lf 1876069)) (lf 3195211))) (node (node (node (lf 1335435) (lf 123154631229464) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 8265096208204882935862) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 134699570495500) (lf 7449862223) (lf 7449862223)) (node (lf 2023635) (lf 972878684917268506) (lf 2023635) (lf 2023635))) (node (node (lf 647179) (lf 1026943869671735392) (lf 647179) (lf 647179)) (node (lf 417827) (lf 136354475212896) (lf 417827) (lf 417827)) (node (lf 1777753) (lf 1130534359092019232) (lf 1777753) (lf 1777753)) (node (lf 140204310388959) (lf 101166881767472) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 18143619768329) (lf 1117004865827602456) (lf 18143619768329) (lf 18143619768329)) (node (lf 1581121) (lf 1008916274808094792) (lf 1581121) (lf 1581121)) (node (lf 15101321435) (lf 138002265931850) (lf 15101321435) (lf 15101321435)) (lf 3178785)) (node (node (lf 10625612834976808763408) (lf 8412634126500250615852) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 8412670170696942895236) (lf 1117012562409242714) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143526567) (lf 999873890375827464) (lf 131407143526567) (lf 131407143526567)) (lf 3490133))) (node (node (node (lf 9463472261) (lf 981884783653765174) (lf 9463472261) (lf 9463472261)) (node (lf 11068532859376786243596) (lf 9150611981338590085174) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12470404363979179180050) (lf 1130488178931875862) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 8523800679) (lf 101165808025632) (lf 8523800679) (lf 8523800679))) (node (node (lf 1140957193) (lf 1035922479140667416) (lf 1140957193) (lf 1140957193)) (node (lf 101717107957911) (lf 8486403099391829803072) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711950553) (lf 138001058676774) (lf 16711950553) (lf 16711950553)) (node (lf 17248821441) (lf 130854232637520) (lf 17248821441) (lf 17248821441))) (node (node (lf 14698111123) (lf 1117015860944044056) (lf 14698111123) (lf 14698111123)) (node (lf 141300197695665) (lf 954875278302806092) (lf 141300197695665) (lf 141300197695665)) (node (lf 53332690051161) (lf 7231754255613330292744) (lf 53332690051161) (lf 53332690051161)) (lf 3260715)) (node (node (lf 11208532131) (lf 9150566939844758159404) (lf 11208532131) (lf 11208532131)) (node (lf 57730333810761) (lf 1144040757645885542) (lf 57730333810761) (lf 57730333810761)) (node (lf 8121032777) (lf 7453232280287582666764) (lf 8121032777) (lf 8121032777)) (lf 3391845))) (node (node (node (lf 40133852274697) (lf 15435874315) (lf 40133852274697) (lf 40133852274697)) (node (lf 7449485359) (lf 116561655005256) (lf 7449485359) (lf 7449485359)) (node (lf 48933972254741) (lf 137998776467478) (lf 48933972254741) (lf 48933972254741)) (node (lf 206716307161176) (lf 972878685588357156) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 792721505079361672) (lf 13690830872) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12886417590) (lf 8412724209487914467392) (lf 12886417590) (lf 12886417590)) (node (lf 122610245066955) (lf 1130525563669954602) (lf 122610245066955) (lf 122610245066955)) (lf 3326217)) (node (node (lf 846764701211852940) (lf 819749697295401004) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1663171) (lf 9371972922318135263308) (lf 1663171) (lf 1663171)) (node (lf 1153045214564942040) (lf 6125039683181291503624) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3522871)) (node (node (lf 125905692565667) (lf 109963377180726) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291179273090748661770) (lf 134702523547656) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13503516619794991923246) (lf 720657311219318804) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3391859)))) (node (node (node (node (lf 548871) (lf 3408255) (lf 548871) (lf 548871)) (node (lf 2617548809) (lf 8486403093894271664182) (lf 2617548809) (lf 2617548809)) (node (lf 112713566560397) (lf 1103473177566429196) (lf 112713566560397) (lf 112713566560397)) (node (lf 1007667) (lf 855785094336987158) (lf 1007667) (lf 1007667))) (node (node (lf 9887797105876965343236) (lf 112159515033676) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 4362477613) (lf 14227947604) (lf 4362477613) (lf 4362477613)) (node (lf 1827033) (lf 1130496975696117792) (lf 1827033) (lf 1827033)) (node (lf 2105589) (lf 999900283486847014) (lf 2105589) (lf 2105589))) (node (node (lf 116558232961156) (lf 1008916274136809496) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115691372703) (lf 8412670170690432434248) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101305037) (lf 16443179112) (lf 15101305037) (lf 15101305037)) (lf 3227927)) (node (node (lf 14966595743) (lf 7527172396562072010796) (lf 14966595743) (lf 14966595743)) (node (lf 125907840344261) (lf 1035944469642133588) (lf 125907840344261) (lf 125907840344261)) (node (lf 13134550210374361710628) (lf 7969786148149640167432) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3490125))) (node (node (node (lf 1597603) (lf 11543863340) (lf 1597603) (lf 1597603)) (node (lf 10994736874783047434250) (lf 9150539923744552026166) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1827023) (lf 1130488178797658132) (lf 1827023) (lf 1827023)) (node (lf 2056371) (lf 972862188887408666) (lf 2056371) (lf 2056371))) (node (node (lf 1187979) (lf 1144039658134208523) (lf 1187979) (lf 1187979)) (node (lf 100067571941522) (lf 136354743648356) (lf 100067571941522) (lf 100067571941522)) (node (lf 66526426865737) (lf 134702523777060) (lf 66526426865737) (lf 66526426865737)) (node (lf 9445881521099734106302) (lf 104465953325118) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 48930482233365) (lf 1035944469373550616) (lf 48930482233365) (lf 48930482233365)) (node (lf 175926222913568) (lf 1026930673317609544) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101321375) (lf 1130534361910591562) (lf 15101321375) (lf 15101321375)) (lf 3293473)) (node (node (lf 12953329823) (lf 9371864818334892130348) (lf 12953329823) (lf 12953329823)) (node (lf 1695945) (lf 9150612004428334268512) (lf 1695945) (lf 1695945)) (node (lf 16040911015) (lf 1071931485487693832) (lf 16040911015) (lf 16040911015)) (lf 3391835))) (node (node (node (lf 10000375941) (lf 12886040640) (lf 10000375941) (lf 10000375941)) (node (lf 103915728511141) (lf 9372062982216054931510) (lf 103915728511141) (lf 103915728511141)) (node (lf 14295916691) (lf 1130493676490096662) (lf 14295916691) (lf 14295916691)) (node (lf 16712130791) (lf 7231871364596804927524) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214731785) (lf 900819985864507416) (lf 2214731785) (lf 2214731785)) (node (lf 135802102669479) (lf 918839884214009920) (lf 135802102669479) (lf 135802102669479)) (node (lf 136903762026697) (lf 1130522264866586662) (lf 136903762026697) (lf 136903762026697)) (node (lf 3252619) (lf 130854232637544) (lf 3252619) (lf 3252619))) (node (node (lf 12684894363) (lf 1117018059967332376) (lf 12684894363) (lf 12684894363)) (node (lf 9445602264933595545776) (lf 8412697194487219961932) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 53332690018337) (lf 6124985639985762959368) (lf 53332690018337) (lf 53332690018337)) (lf 3440941)) (node (node (lf 11476983971) (lf 9150593961442522431532) (lf 11476983971) (lf 11476983971)) (node (lf 99135754527527676485861384) (lf 1103463281693196296) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 109412288167125515646877738) (lf 909828289194442764) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3539301))) (node (node (node (lf 9664798852) (lf 16643981323) (lf 9664798852) (lf 9664798852)) (node (lf 4228243495) (lf 126457259802696) (lf 4228243495) (lf 4228243495)) (node (lf 12544200348022960848916) (lf 1130494776270176282) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1153058410315284696) (lf 882795693897973796) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 5570207763) (lf 15301640216) (lf 5570207763) (lf 5570207763)) (node (lf 136352328261814) (lf 1026926275271098432) (lf 136352328261814) (lf 136352328261814)) (node (lf 9224371956933029675162) (lf 1130507971886301232) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3260685)) (node (node (lf 990895282450497676) (lf 112161729380396) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 15235375299) (lf 1144026463994724428) (lf 15235375299) (lf 15235375299)) (node (lf 1153045214564909216) (lf 6493992579054663139336) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3350935)) (node (node (lf 1026915284114751620) (lf 123157516910646) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120410282221763) (lf 1130511267736879112) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040911023) (lf 6494001592850987663380) (lf 16040911023) (lf 16040911023)) (lf 3424633)))) (node (node (node (node (lf 548883) (lf 94567328481304) (lf 548883) (lf 548883)) (node (lf 7046750217) (lf 7822338321638029361206) (lf 7046750217) (lf 7046750217)) (node (lf 990904631520952460) (lf 1130507969470382092) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13651140118577370775602) (lf 7453367393773962166294) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 13758505101) (lf 1008926169741606923) (lf 13758505101) (lf 13758505101)) (node (lf 12953460911) (lf 125358956118106) (lf 12953460911) (lf 12953460911)) (node (lf 1777815) (lf 1130507970812559392) (lf 1777815) (lf 1777815)) (node (lf 2007229) (lf 972868785957175334) (lf 2007229) (lf 2007229))) (node (node (lf 10256632915856673923078) (lf 1117002666804314136) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 140200551833775) (lf 9371900862525073948744) (lf 140200551833775) (lf 140200551833775)) (node (lf 1810637) (lf 138001460625470) (lf 1810637) (lf 1810637)) (lf 3408153)) (node (node (lf 12819095703) (lf 8412616112101741101100) (lf 12819095703) (lf 12819095703)) (node (lf 125907571875973) (lf 9372062998708729348180) (lf 125907571875973) (lf 125907571875973)) (node (lf 134155788370116) (lf 972878683709308936) (lf 134155788370116) (lf 134155788370116)) (lf 3260753))) (node (node (node (lf 2483101701) (lf 1035922481624170540) (lf 2483101701) (lf 2483101701)) (node (lf 95668988559498) (lf 9371927874227233570870) (lf 95668988559498) (lf 95668988559498)) (node (lf 53331750363153) (lf 1130494775867523092) (lf 53331750363153) (lf 53331750363153)) (node (lf 9224480056518695862450) (lf 7969732118148251156512) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1302667) (lf 1144050654123114616) (lf 1302667) (lf 1302667)) (node (lf 169328146415636) (lf 16643981418) (lf 169328146415636) (lf 169328146415636)) (node (lf 53332287234073) (lf 1103500666968145956) (lf 53332287234073) (lf 53332287234073)) (node (lf 2105599) (lf 1071961177267748926) (lf 2105599) (lf 2105599))) (node (node (lf 10330573015638421438472) (lf 1008926169741606936) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 106115691389089) (lf 9150620998433449492552) (lf 106115691389089) (lf 106115691389089)) (node (lf 17114587355) (lf 16845176912) (lf 17114587355) (lf 17114587355)) (lf 3260711)) (node (node (lf 15100813457) (lf 8486457131592242069548) (lf 15100813457) (lf 15100813457)) (node (lf 1892559) (lf 1117015860944126048) (lf 1892559) (lf 1892559)) (node (lf 57731273498697) (lf 7231799293808627335180) (lf 57731273498697) (lf 57731273498697)) (lf 3277151))) (node (node (node (lf 13221666949) (lf 14227767307) (lf 13221666949) (lf 13221666949)) (node (lf 846773498580123812) (lf 119859653066816) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14698569923) (lf 134702523662358) (lf 14698569923) (lf 14698569923)) (node (lf 2089207) (lf 747687705076613156) (lf 2089207) (lf 2089207))) (node (node (lf 5436088337) (lf 1008906378532012056) (lf 5436088337) (lf 5436088337)) (node (lf 135802505322647) (lf 8265096213702441074752) (lf 135802505322647) (lf 135802505322647)) (node (lf 52233044189259) (lf 1130534359494672422) (lf 52233044189259) (lf 52233044189259)) (node (lf 3449251) (lf 999906875724660804) (lf 3449251) (lf 3449251))) (node (node (lf 14832328845) (lf 1144040757645852696) (lf 14832328845) (lf 14832328845)) (node (lf 9445602263833815416992) (lf 9371927886321861476428) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 53332287299617) (lf 6051207670890045292552) (lf 53332287299617) (lf 53332287299617)) (lf 3375413)) (node (node (lf 15235113123) (lf 9371972904725949218860) (lf 15235113123) (lf 15235113123)) (node (lf 119310502109321) (lf 1130488177992351752) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315742765) (lf 7453340366678639755276) (lf 7315742765) (lf 7315742765)) (lf 3441003))) (node (node (node (lf 13422952585) (lf 105562445267008) (lf 13422952585) (lf 13422952585)) (node (lf 11879702695) (lf 116561923440716) (lf 11879702695) (lf 11879702695)) (node (lf 117112149942421) (lf 138001058578458) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056315) (lf 999889284209819684) (lf 2056315) (lf 2056315))) (node (node (lf 12013707411) (lf 17046683672) (lf 12013707411) (lf 12013707411)) (node (lf 1548461) (lf 9150620994035402981440) (lf 1548461) (lf 1548461)) (node (lf 1810525) (lf 1130525564072607792) (lf 1810525) (lf 1810525)) (lf 3211535)) (node (node (lf 2214846487) (lf 125355869110316) (lf 2214846487) (lf 2214846487)) (node (lf 55530505183301) (lf 981901274113589332) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181475939) (lf 7969732104954111623176) (lf 7181475939) (lf 7181475939)) (lf 3547567)) (node (node (lf 1368103) (lf 136351656640566) (lf 1368103) (lf 1368103)) (node (lf 981897982089117834) (lf 1130522262853320712) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17248936113) (lf 855785094202769428) (lf 17248936113) (lf 17248936113)) (lf 3539321)))) (node (node (node (node (lf 1204357) (lf 109960491499544) (lf 1204357) (lf 1204357)) (node (lf 7046832137) (lf 918834386655871030) (lf 7046832137) (lf 7046832137)) (node (lf 6376005711) (lf 134699570298892) (lf 6376005711) (lf 6376005711)) (node (lf 2007251) (lf 828753601236353050) (lf 2007251) (lf 2007251))) (node (node (lf 112711552835717) (lf 119856096428122) (lf 112711552835717) (lf 112711552835717)) (node (lf 12953460881) (lf 139652607492186) (lf 12953460881) (lf 12953460881)) (node (lf 2023647) (lf 1130522264463933472) (lf 2023647) (lf 2023647)) (node (lf 69826438225983) (lf 101166479114282) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 100066162565266) (lf 1008918473160097816) (lf 100066162565266) (lf 100066162565266)) (node (lf 1144019871287656606) (lf 981894677043822664) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 69825498701855) (lf 138001460822078) (lf 69825498701855) (lf 69825498701855)) (lf 3244315)) (node (node (lf 1318945) (lf 9371846803936382615596) (lf 1318945) (lf 1318945)) (node (lf 125908377182341) (lf 9371954915616207143002) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892455) (lf 8191237149027105013768) (lf 1892455) (lf 1892455)) (lf 3375445))) (node (node (node (lf 4630618117) (lf 1144008872681259052) (lf 4630618117) (lf 4630618117)) (node (lf 26941055082509) (lf 9150593966940080570422) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396644407632502259728) (lf 1130522263658627092) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023543) (lf 828753601639006240) (lf 2023543) (lf 2023543))) (node (node (lf 1695903) (lf 900814488306286616) (lf 1695903) (lf 1695903)) (node (lf 11437512784544503578662) (lf 7822320312737077985344) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101272277) (lf 1130534359360454692) (lf 15101272277) (lf 15101272277)) (node (lf 17249018081) (lf 111063023091786) (lf 17249018081) (lf 17249018081))) (node (node (lf 1270064574955216906) (lf 1117012562409111576) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 141300197744801) (lf 8043735291414593568844) (lf 141300197744801) (lf 141300197744801)) (node (lf 17114587343) (lf 138003608305758) (lf 17114587343) (lf 17114587343)) (lf 3522857)) (node (node (lf 1335331) (lf 8265123224305089069100) (lf 1335331) (lf 1335331)) (node (lf 57729796874309) (lf 9371981942711529554020) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274569) (lf 7453178237092054122508) (lf 7047274569) (lf 7047274569)) (lf 3440993))) (node (node (node (lf 319495) (lf 15033524320) (lf 319495) (lf 319495)) (node (lf 1433647) (lf 12885770304) (lf 1433647) (lf 1433647)) (node (lf 51132995625029) (lf 137998776270870) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023607) (lf 7969786163542802956324) (lf 2023607) (lf 2023607))) (node (node (lf 11879456909) (lf 1116992771199516696) (lf 11879456909) (lf 11879456909)) (node (lf 9076626847213796245654) (lf 8412697187890150195264) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584825608357357961242) (lf 1130507971483648042) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178761) (lf 118754235842640) (lf 3178761) (lf 3178761))) (node (node (lf 12684894349) (lf 100067101294636) (lf 12684894349) (lf 12684894349)) (node (lf 1614019) (lf 9150593979034708475980) (lf 1614019) (lf 1614019)) (node (lf 123710025212065) (lf 7231817306008113594376) (lf 123710025212065) (lf 123710025212065)) (lf 3506485)) (node (node (lf 368677) (lf 1116987273641803820) (lf 368677) (lf 368677)) (node (lf 58829979623499) (lf 1130493675550572552) (lf 58829979623499) (lf 58829979623499)) (node (lf 1957999) (lf 6051207677487115059220) (lf 1957999) (lf 1957999)) (lf 3309935))) (node (node (node (lf 352267) (lf 1008916274136809479) (lf 352267) (lf 352267)) (node (lf 12819226795) (lf 126457528238156) (lf 12819226795) (lf 12819226795)) (node (lf 9003002018649834406084) (lf 1130522264061280282) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2089211) (lf 7969786164642314584102) (lf 2089211) (lf 2089211))) (node (node (lf 12013756563) (lf 981890277923356696) (lf 12013756563) (lf 12013756563)) (node (lf 69823350956079) (lf 8043699260418551283784) (lf 69823350956079) (lf 69823350956079)) (node (lf 6510321749) (lf 134703731900490) (lf 6510321749) (lf 6510321749)) (lf 3326223)) (node (node (lf 4228112411) (lf 139649520484396) (lf 4228112411) (lf 4228112411)) (node (lf 97926090784102505085681668) (lf 8486511196778003169364) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369789603) (lf 6494001586253917896712) (lf 15369789603) (lf 15369789603)) (lf 3260741)) (node (node (lf 88859811120685952352403462) (lf 8043645207327418089526) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921869) (lf 1130534357481406472) (lf 44535388921869) (lf 44535388921869)) (node (lf 17181819056) (lf 909808493958610964) (lf 17181819056) (lf 17181819056)) (lf 3391869))))) (node (node (node (node (node (lf 155653) (lf 3539325) (lf 155653) (lf 155653)) (node (lf 126456052375714) (lf 7822320307239519846454) (lf 126456052375714) (lf 126456052375714)) (node (lf 44535388872717) (lf 1130491476795719692) (lf 44535388872717) (lf 44535388872717)) (node (lf 974899) (lf 8191093041535610290198) (lf 974899) (lf 974899))) (node (node (lf 1663115) (lf 981896874993221643) (lf 1663115) (lf 1663115)) (node (lf 1450033) (lf 123159530176596) (lf 1450033) (lf 1450033)) (node (lf 14967054547) (lf 1103472079396962336) (lf 14967054547) (lf 14967054547)) (node (lf 2105595) (lf 909828290939273254) (lf 2105595) (lf 2105595))) (node (node (lf 10182981044251920580612) (lf 918844280247222296) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 96114251527134608588390430) (lf 9371864833728054919240) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 14832853197) (lf 138003206307928) (lf 14832853197) (lf 14832853197)) (lf 3326229)) (node (node (lf 10805829787) (lf 8265006130714777223212) (lf 10805829787) (lf 10805829787)) (node (lf 125907840311491) (lf 1026937270387376212) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731139018789) (lf 747672311913824264) (lf 57731139018789) (lf 57731139018789)) (lf 3260747))) (node (node (node (lf 1597579) (lf 139646432641035) (lf 1597579) (lf 1597579)) (node (lf 58827026571307) (lf 8412670160794827784246) (lf 58827026571307) (lf 58827026571307)) (node (lf 1695947) (lf 137998105378828) (lf 1695947) (lf 1695947)) (node (lf 2023603) (lf 882790194729222170) (lf 2023603) (lf 2023603))) (node (node (lf 385055) (lf 1035951068926492768) (lf 385055) (lf 385055)) (node (lf 417811) (lf 139653010145376) (lf 417811) (lf 417811)) (node (lf 53332287332425) (lf 1130494776941264932) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204310388927) (lf 972874283515314224) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 48930482233367) (lf 981901273039798296) (lf 48930482233367) (lf 48930482233367)) (node (lf 35738356162593) (lf 9150593976835685220424) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202833862875) (lf 1130522267282505802) (lf 140202833862875) (lf 140202833862875)) (lf 3211553)) (node (node (lf 10625756950164884619280) (lf 8486421102795223040044) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8412670172895966150788) (lf 1144034160576118874) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007335) (lf 74773770665992) (lf 15504007335) (lf 15504007335)) (lf 3539285))) (node (node (node (lf 10000343173) (lf 1026920777309929483) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292645) (lf 9371972910223507357750) (lf 97318390292645) (lf 97318390292645)) (node (lf 1745107) (lf 1103469879702585366) (lf 1745107) (lf 1745107)) (node (lf 8523800631) (lf 1071957877122252832) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214731789) (lf 94565113888792) (lf 2214731789) (lf 2214731789)) (node (lf 105015777091751) (lf 9150485886046581620800) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711885001) (lf 1130507971215212582) (lf 16711885001) (lf 16711885001)) (node (lf 3195139) (lf 118759604682840) (lf 3195139) (lf 3195139))) (node (node (lf 981871590588432522) (lf 1144037459110920216) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 141300197695649) (lf 9150539935839179931724) (lf 141300197695649) (lf 141300197695649)) (node (lf 53332690051153) (lf 7453115184498247565320) (lf 53332690051153) (lf 53332690051153)) (lf 3309867)) (node (node (lf 11476967587) (lf 8412724198492798189612) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852041) (lf 9372063008604333998182) (lf 48933703852041) (lf 48933703852041)) (node (lf 61030211084363) (lf 7453250294686092181516) (lf 61030211084363) (lf 61030211084363)) (lf 3424613))) (node (node (node (lf 4899151881) (lf 15436177510) (lf 4899151881) (lf 4899151881)) (node (lf 3154468903) (lf 119860189937736) (lf 3154468903) (lf 3154468903)) (node (lf 12544200349672429731908) (lf 1130534358420930582) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 206716307046488) (lf 999900283352629284) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1204243) (lf 14227767320) (lf 1204243) (lf 1204243)) (node (lf 136352328261814) (lf 8486511185782886891584) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245001371) (lf 134701583761450) (lf 122610245001371) (lf 122610245001371)) (lf 3178765)) (node (node (lf 990879889287708812) (lf 9150404810258172526636) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1728707) (lf 1035940071595622476) (lf 1728707) (lf 1728707)) (node (lf 1013431976714764448) (lf 6493974564656153624584) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3244351)) (node (node (lf 125905692565637) (lf 112162400469046) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291233317385788735498) (lf 138001058430984) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13503584176538181550126) (lf 6125057704176870785044) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3252619)))) (node (node (node (node (lf 155659) (lf 3441023) (lf 155659) (lf 155659)) (node (lf 7046750245) (lf 900819988146356278) (lf 7046750245) (lf 7046750245)) (node (lf 120960038027460) (lf 1130494775330652172) (lf 120960038027460) (lf 120960038027460)) (node (lf 811091) (lf 909828289865531414) (lf 811091) (lf 811091))) (node (node (lf 81000834017446539126980612) (lf 1144026463994478603) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11215908654132681342992) (lf 136353669906516) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16577716441) (lf 1130500274231050272) (lf 16577716441) (lf 16577716441)) (node (lf 2105565) (lf 101166210678822) (lf 2105565) (lf 2105565))) (node (node (lf 1237015) (lf 1026930672914726936) (lf 1237015) (lf 1237015)) (node (lf 140200686117047) (lf 8486457146985404858440) (lf 140200686117047) (lf 140200686117047)) (node (lf 1843421) (lf 16845832296) (lf 1843421) (lf 1843421)) (lf 3277079)) (node (node (lf 10671579287) (lf 7822320301741961707564) (lf 10671579287) (lf 10671579287)) (node (lf 112713432342661) (lf 9150621005030519259220) (lf 112713432342661) (lf 112713432342661)) (node (lf 13134568224772871192612) (lf 8191147077034557440008) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3178833))) (node (node (node (lf 873787397950750852) (lf 900814492802809900) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 783720904639398026) (lf 9371900852629469298742) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1958095) (lf 1130491477332590612) (lf 1958095) (lf 1958095)) (node (lf 1859795) (lf 6125057710773940551712) (lf 1859795) (lf 1859795))) (node (node (lf 1302673) (lf 136348770959466) (lf 1302673) (lf 1302673)) (node (lf 3422855189) (lf 139653278580836) (lf 3422855189) (lf 3422855189)) (node (lf 48933972287513) (lf 138001058660388) (lf 48933972287513) (lf 48933972287513)) (node (lf 9445881521099733975230) (lf 972881985465417790) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 48929945329673) (lf 116555346771992) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115691421873) (lf 9150611991234194735176) (lf 106115691421873) (lf 106115691421873)) (node (lf 140202833862863) (lf 138003205521488) (lf 140202833862863) (lf 140202833862863)) (lf 3326241)) (node (node (lf 15100813471) (lf 8043735273822407524396) (lf 15100813471) (lf 15100813471)) (node (lf 15503843529) (lf 9371972933313251541088) (lf 15503843529) (lf 15503843529)) (node (lf 16577781927) (lf 7231790286609372577804) (lf 16577781927) (lf 16577781927)) (lf 3440987))) (node (node (node (lf 11074117765) (lf 13422911560) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 109964048269376) (lf 97318390243469) (lf 97318390243469)) (node (lf 1794259) (lf 1130494776001740822) (lf 1794259) (lf 1794259)) (node (lf 2040055) (lf 747687703466000420) (lf 2040055) (lf 2040055))) (node (node (lf 3288473609) (lf 918834384642424856) (lf 3288473609) (lf 3288473609)) (node (lf 105015642841239) (lf 9150503900445091135552) (lf 105015642841239) (lf 105015642841239)) (node (lf 136904298930377) (lf 1130525563401519142) (lf 136904298930377) (lf 136904298930377)) (node (lf 3260675) (lf 972881980096708670) (lf 3260675) (lf 3260675))) (node (node (lf 14832378011) (lf 1144039658134208536) (lf 14832378011) (lf 14832378011)) (node (lf 9445602264933595545760) (lf 8486484170782192386124) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 53332689952801) (lf 6493920521460625080328) (lf 53332689952801) (lf 53332689952801)) (lf 3457325)) (node (node (lf 12013854883) (lf 9371954890327439704108) (lf 12013854883) (lf 12013854883)) (node (lf 14564270277) (lf 1130484879457419272) (lf 14564270277) (lf 14564270277)) (node (lf 109412288176132714901618730) (lf 101164465651724) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3457383))) (node (node (node (lf 109960827576452) (lf 16644137080) (lf 109960827576452) (lf 109960827576452)) (node (lf 7449468967) (lf 13422641224) (lf 7449468967) (lf 7449468967)) (node (lf 12544200349672429617172) (lf 1130496975293464602) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1153058410315284664) (lf 999889283538616356) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1812127763) (lf 15435874328) (lf 1812127763) (lf 1812127763)) (node (lf 16644571321) (lf 9150611986836148224064) (lf 16644571321) (lf 16644571321)) (node (lf 9224371956933029609626) (lf 1130514568956166192) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3293453)) (node (node (lf 990895282853150860) (lf 116559775957036) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1613893) (lf 8265123246295321624660) (lf 1613893) (lf 1613893)) (node (lf 1153045214430691488) (lf 828752500516749320) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3408193)) (node (node (lf 125355399856260) (lf 125356540198966) (lf 125355399856260) (lf 125355399856260)) (node (lf 8043708269824413548682) (lf 1130514566271811592) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17114718415) (lf 828753600833699860) (lf 17114718415) (lf 17114718415)) (lf 3449251)))) (node (node (node (node (lf 548899) (lf 196619) (lf 548899) (lf 548899)) (node (lf 3288637449) (lf 8265060179407863906358) (lf 3288637449) (lf 3288637449)) (node (lf 120960037978252) (lf 1103489670241091596) (lf 120960037978252) (lf 120960037978252)) (node (lf 2023669) (lf 882787995705966614) (lf 2023669) (lf 2023669))) (node (node (lf 112711552868493) (lf 1008926172627337306) (lf 112711552868493) (lf 112711552868493)) (node (lf 106114751766673) (lf 126458467762266) (lf 106114751766673) (lf 106114751766673)) (node (lf 1827027) (lf 1103489671583268896) (lf 1827027) (lf 1827027)) (node (lf 1810621) (lf 999890383721447462) (lf 1810621) (lf 1810621))) (node (node (lf 10256632915856606773254) (lf 1144024264971190296) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 140200551833759) (lf 8265123239698251857992) (lf 140200551833759) (lf 140200551833759)) (node (lf 1826911) (lf 1130522266477199422) (lf 1826911) (lf 1826911)) (lf 3424537)) (node (node (lf 14966579351) (lf 8486403088396713525292) (lf 14966579351) (lf 14966579351)) (node (lf 125908377247941) (lf 8412724223781565628506) (lf 125908377247941) (lf 125908377247941)) (node (lf 134155788370084) (lf 101164197412872) (lf 134155788370084) (lf 134155788370084)) (lf 3293521))) (node (node (node (lf 4630585349) (lf 94567328989228) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 8412724203990356328502) (lf 1417261) (lf 1417261)) (node (lf 101553310987325458780586000) (lf 134702523645972) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2040053) (lf 8191093047033168429088) (lf 2040053) (lf 2040053))) (node (node (lf 1433739) (lf 819749693805658136) (lf 1433739) (lf 1433739)) (node (lf 20669825044) (lf 17046683754) (lf 20669825044) (lf 20669825044)) (node (lf 66526963769369) (lf 1130525563267301412) (lf 66526963769369) (lf 66526963769369)) (node (lf 17249067233) (lf 909834889216999492) (lf 17249067233) (lf 17249067233))) (node (node (lf 1269787) (lf 1026940568519524376) (lf 1269787) (lf 1269787)) (node (lf 141300197744825) (lf 9371981927318366765128) (lf 141300197744825) (lf 141300197744825)) (node (lf 14967070879) (lf 138004682096720) (lf 14967070879) (lf 14967070879)) (lf 3309863)) (node (node (lf 15101075617) (lf 954857686116761644) (lf 15101075617) (lf 15101075617)) (node (lf 126457663258818) (lf 1144037459111002208) (lf 126457663258818) (lf 126457663258818)) (node (lf 7047274597) (lf 7453160222693544607756) (lf 7047274597) (lf 7047274597)) (lf 3318163))) (node (node (node (lf 13221798021) (lf 14228217940) (lf 13221798021) (lf 13221798021)) (node (lf 846773498580123788) (lf 123158187999296) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14698569875) (lf 138001058545686) (lf 14698569875) (lf 14698569875)) (node (lf 17114783927) (lf 8781397866791225835556) (lf 17114783927) (lf 17114783927))) (node (node (lf 5436219409) (lf 1026920777309929496) (lf 5436219409) (lf 5436219409)) (node (lf 7010591510958326464662) (lf 8412670166292385923136) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398278219) (lf 1130500274902138922) (lf 51133398278219) (lf 51133398278219)) (node (lf 3514795) (lf 999906876395864132) (lf 3514795) (lf 3514795))) (node (node (lf 10805747853) (lf 136347495776280) (lf 10805747853) (lf 10805747853)) (node (lf 1597507) (lf 8412724216084984234060) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600517712) (lf 6124994647185017716744) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3391797)) (node (node (lf 8338730055520019054755) (lf 1035922479409578028) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118760746287240) (lf 1103469878763061256) (lf 118760746287240) (lf 118760746287240)) (node (lf 7315693645) (lf 8191264172823892541452) (lf 7315693645) (lf 7315693645)) (lf 3457387))) (node (node (node (lf 1138699) (lf 918844284475113544) (lf 1138699) (lf 1138699)) (node (lf 12819243183) (lf 119860458373196) (lf 12819243183) (lf 12819243183)) (node (lf 121510599237829) (lf 1130507970409906202) (lf 121510599237829) (lf 121510599237829)) (node (lf 1040507) (lf 1071946878650482724) (lf 1040507) (lf 1040507))) (node (node (lf 14161191059) (lf 900825483422728216) (lf 14161191059) (lf 14161191059)) (node (lf 1564735) (lf 1116998268758081600) (lf 1564735) (lf 1564735)) (node (lf 6510321755) (lf 134702926594110) (lf 6510321755) (lf 6510321755)) (lf 3244303)) (node (node (lf 4228128799) (lf 126455380754476) (lf 4228128799) (lf 4228128799)) (node (lf 55531042054213) (lf 9150566961834990714964) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181492323) (lf 8191093033839028895752) (lf 7181492323) (lf 7181492323)) (lf 3178821)) (node (node (lf 3691307043) (lf 139650191573046) (lf 3691307043) (lf 3691307043)) (node (lf 1679437) (lf 1130525561388253192) (lf 1679437) (lf 1679437)) (node (lf 2097390) (lf 972878684514615316) (lf 2097390) (lf 2097390)) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 119856096296984) (lf 1335429) (lf 1335429)) (node (lf 1333122667527847972) (lf 9150503894947532996662) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 7449747535) (lf 137998105182220) (lf 7449747535) (lf 7449747535)) (node (lf 2007219) (lf 7453250302382673575962) (lf 2007219) (lf 2007219))) (node (node (lf 13758734477) (lf 1117012563684425818) (lf 13758734477) (lf 13758734477)) (node (lf 864788446912544912) (lf 125359358771296) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1826967) (lf 1130525562998865952) (lf 1826967) (lf 1826967)) (node (lf 14093884496544902529118) (lf 909820590197129258) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 18143619768341) (lf 1026932871938015256) (lf 18143619768341) (lf 18143619768341)) (node (lf 1144019871287591070) (lf 9150566955237920948296) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 69825364451407) (lf 1130534361105285182) (lf 69825364451407) (lf 69825364451407)) (lf 3277083)) (node (node (lf 35736342700049) (lf 7822338316140471222316) (lf 35736342700049) (lf 35736342700049)) (node (lf 8412670172896167502018) (lf 8486529214475047567450) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61029942616103) (lf 882780300735184904) (lf 61029942616103) (lf 61029942616103)) (lf 3391829))) (node (node (node (lf 2483200005) (lf 12214255627) (lf 2483200005) (lf 2483200005)) (node (lf 11068262641749675245580) (lf 9371954895824997842998) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1728595) (lf 1130525562193559572) (lf 1728595) (lf 1728595)) (node (lf 8523817079) (lf 747685506053357600) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695919) (lf 954857684640038936) (lf 1695919) (lf 1695919)) (node (lf 11437512784544503578646) (lf 8043681241621995257920) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14564368585) (lf 1130496976098770982) (lf 14564368585) (lf 14564368585)) (node (lf 17249018049) (lf 972888582535184458) (lf 17249018049) (lf 17249018049))) (node (node (lf 10404368998033136959498) (lf 1026943867054456856) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115557171377) (lf 8265096220299510841420) (lf 106115557171377) (lf 106115557171377)) (node (lf 17114587295) (lf 1130534363252768862) (lf 17114587295) (lf 17114587295)) (lf 3162411)) (node (node (lf 2617548835) (lf 8412697176895033917484) (lf 2617548835) (lf 2617548835)) (node (lf 44535120437257) (lf 1117018059967381604) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500738633) (lf 8191048000041778364428) (lf 66527500738633) (lf 66527500738633)) (lf 3490145))) (node (node (node (lf 1122313) (lf 15301640199) (lf 1122313) (lf 1122313)) (node (lf 3288719403) (lf 136352327729216) (lf 3288719403) (lf 3288719403)) (node (lf 46734814781461) (lf 1130522263792844822) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 792723701350400036) (lf 2039929) (lf 2039929))) (node (node (lf 10805715081) (lf 1144014369366392856) (lf 10805715081) (lf 10805715081)) (node (lf 9076653869361651826838) (lf 8486484164185122619456) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357895706) (lf 1130514568553513002) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3211529) (lf 122052770775120) (lf 3211529) (lf 3211529))) (node (node (lf 14832377997) (lf 7527091331768779194412) (lf 14832377997) (lf 14832377997)) (node (lf 13624713411) (lf 9371954907919625748556) (lf 13624713411) (lf 13624713411)) (node (lf 123710025179297) (lf 693629114774667272) (lf 123710025179297) (lf 123710025179297)) (lf 3522869)) (node (node (lf 6778363941) (lf 1144008871808679980) (lf 6778363941) (lf 6778363941)) (node (lf 58829979639883) (lf 1130494775062216712) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826438324327) (lf 6493929535256949604372) (lf 69826438324327) (lf 69826438324327)) (lf 3342703))) (node (node (node (lf 614411) (lf 1008916277022687304) (lf 614411) (lf 614411)) (node (lf 16040452267) (lf 13691076684) (lf 16040452267) (lf 16040452267)) (node (lf 9003002018649834406036) (lf 1130525562596212762) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056411) (lf 8191147093527231856678) (lf 2056411) (lf 2056411))) (node (node (lf 7748434236364146507923) (lf 1008911876090232856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823350956063) (lf 8265060189303468556360) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510321741) (lf 138002266783818) (lf 6510321741) (lf 6510321741)) (lf 3178773)) (node (node (lf 6375596059) (lf 7379562415175108132908) (lf 6375596059) (lf 6375596059)) (node (lf 97926681115943860034904068) (lf 1008922871877861460) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15504007363) (lf 828753600028393480) (lf 15504007363) (lf 15504007363)) (lf 3342661)) (node (node (lf 127005875298467) (lf 8265006136212335362102) (lf 127005875298467) (lf 127005875298467)) (node (lf 42336231399437) (lf 1130484879725854732) (lf 42336231399437) (lf 42336231399437)) (node (lf 2097328) (lf 972858890352525332) (lf 2097328) (lf 2097328)) (lf 3416479))))) (node (node (node (node (node (lf 548869) (lf 3359103) (lf 548869) (lf 548869)) (node (lf 126456052433063) (lf 8265042165009354391606) (lf 126456052433063) (lf 126456052433063)) (node (lf 51132458639373) (lf 1103472078054785036) (lf 51132458639373) (lf 51132458639373)) (node (lf 1007715) (lf 738672809240461334) (lf 1007715) (lf 1007715))) (node (node (lf 1155085) (lf 981896878281670732) (lf 1155085) (lf 1155085)) (node (lf 3288719405) (lf 125358553464916) (lf 3288719405) (lf 3288719405)) (node (lf 1777875) (lf 1130493677161185312) (lf 1777875) (lf 1777875)) (node (lf 2056413) (lf 101166210482214) (lf 2056413) (lf 2056413))) (node (node (lf 14295408787) (lf 954873077803057176) (lf 14295408787) (lf 14295408787)) (node (lf 11732696719070564040734) (lf 8043735289215570313288) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1810651) (lf 134705074077790) (lf 1810651) (lf 1810651)) (lf 3162391)) (node (node (lf 10805829783) (lf 8412580083304722071596) (lf 10805829783) (lf 10805829783)) (node (lf 125908377182403) (lf 9150611997831264501844) (lf 125908377182403) (lf 125908377182403)) (node (lf 13134568226422340206660) (lf 8781397851398063046664) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3342667))) (node (node (node (lf 1335443) (lf 11543085063) (lf 1335443) (lf 1335443)) (node (lf 10994466657705893576714) (lf 8486457137089800208438) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14966972619) (lf 1103512759985618956) (lf 14966972619) (lf 14966972619)) (node (lf 2056419) (lf 882790196339834906) (lf 2056419) (lf 2056419))) (node (node (lf 647199) (lf 1117015860944044043) (lf 647199) (lf 647199)) (node (lf 12282388643) (lf 126459138850916) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769429) (lf 1130496975964553252) (lf 66526963769429) (lf 66526963769429)) (node (lf 140203773386943) (lf 882809992917844030) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 48929945346057) (lf 1008922871206674456) (lf 48929945346057) (lf 48929945346057)) (node (lf 175926223028272) (lf 9371954905720602493000) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321423) (lf 1130525565817438282) (lf 15101321423) (lf 15101321423)) (lf 3244321)) (node (node (lf 10625756967207516225552) (lf 918828889097732140) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8412670172896167501956) (lf 8486529217773582450784) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16577847527) (lf 972852293282758664) (lf 16577847527) (lf 16577847527)) (lf 3342681))) (node (node (node (lf 11074084997) (lf 1116992772475125814) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292621) (lf 1035927976967716918) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698586323) (lf 1130491477466808342) (lf 14698586323) (lf 14698586323)) (node (lf 7986798647) (lf 6494001601647080685604) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288473613) (lf 1144008871808172056) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091735) (lf 7822338327135587500096) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709622493385) (lf 1130514568285077542) (lf 123709622493385) (lf 123709622493385)) (node (lf 3219847) (lf 1071975470918910040) (lf 3219847) (lf 3219847))) (node (node (lf 10805797013) (lf 1035953265466703896) (lf 10805797013) (lf 10805797013)) (node (lf 141300197630113) (lf 9371900864724097204300) (lf 141300197630113) (lf 141300197630113)) (node (lf 53332690051105) (lf 630578719991365640) (lf 53332690051105) (lf 53332690051105)) (lf 3326251)) (node (node (lf 12013838499) (lf 8486511174787770613804) (lf 12013838499) (lf 12013838499)) (node (lf 57729796874249) (lf 1144050653250650218) (lf 57729796874249) (lf 57729796874249)) (node (lf 61030076604459) (lf 855785093665898508) (lf 61030076604459) (lf 61030076604459)) (lf 3457381))) (node (node (node (lf 79791760533807327459983364) (lf 868363) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4228243499) (lf 123158724870216) (lf 4228243499) (lf 4228243499)) (node (lf 12544200349672429731860) (lf 1130491477735243802) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 136905775325369) (lf 101166076461092) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1543675923) (lf 14630469656) (lf 1543675923) (lf 1543675923)) (node (lf 136352328261814) (lf 1008911876761583680) (lf 136352328261814) (lf 136352328261814)) (node (lf 120410684874907) (lf 138000118644778) (lf 120410684874907) (lf 120410684874907)) (lf 3195149)) (node (node (lf 990895282853200020) (lf 105564659515436) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 1859779) (lf 9371981929517390020684) (lf 1859779) (lf 1859779)) (node (lf 9445746397716005191840) (lf 720650714149552136) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3277119)) (node (node (lf 94569074278532) (lf 116560447045686) (lf 94569074278532) (lf 94569074278532)) (node (lf 113813212455107) (lf 1130507969201946632) (lf 113813212455107) (lf 113813212455107)) (node (lf 17114718439) (lf 7010501419716539875348) (lf 17114718439) (lf 17114718439)) (lf 3375481)))) (node (node (node (node (lf 286731) (lf 3506559) (lf 286731) (lf 286731)) (node (lf 3288653833) (lf 9150485880549023481910) (lf 3288653833) (lf 3288653833)) (node (lf 112713499443340) (lf 1130496974353940492) (lf 112713499443340) (lf 112713499443340)) (node (lf 811059) (lf 972878684648833046) (lf 811059) (lf 811059))) (node (node (lf 9887797121270329483274) (lf 981901276328181844) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 106114751783085) (lf 139652204838996) (lf 106114751783085) (lf 106114751783085)) (node (lf 14967054487) (lf 134702523744288) (lf 14967054487) (lf 14967054487)) (node (lf 2105533) (lf 1071957877524906022) (lf 2105533) (lf 2105533))) (node (node (lf 84022336846697872777953286) (lf 1035937872303685656) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 140200686117039) (lf 954873079279550536) (lf 140200686117039) (lf 140200686117039)) (node (lf 14832804045) (lf 138004682702958) (lf 14832804045) (lf 14832804045)) (lf 3293463)) (node (node (lf 12819095707) (lf 8043681230626878980140) (lf 12819095707) (lf 12819095707)) (node (lf 125908377215173) (lf 9371981933915436531796) (lf 125908377215173) (lf 125908377215173)) (node (lf 13134568226422339960868) (lf 792708308187611144) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3211601))) (node (node (node (lf 872488965) (lf 918828891312324652) (lf 872488965) (lf 872488965)) (node (lf 95669055742090) (lf 8412697182392592056374) (lf 95669055742090) (lf 95669055742090)) (node (lf 16040845519) (lf 1103472078591655956) (lf 16040845519) (lf 16040845519)) (node (lf 1859763) (lf 828752502127362080) (lf 1859763) (lf 1859763))) (node (node (lf 1433745) (lf 139646433312779) (lf 1433745) (lf 1433745)) (node (lf 20669939748) (lf 136354877866086) (lf 20669939748) (lf 20669939748)) (node (lf 66526426865689) (lf 1130507971080994852) (lf 66526426865689) (lf 66526426865689)) (node (lf 9445881521099197104318) (lf 999903583229689918) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 48930482233353) (lf 1117009263874179096) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115691421857) (lf 9371972920119112007752) (lf 106115691421857) (lf 106115691421857)) (node (lf 140202833862815) (lf 138003608223824) (lf 140202833862815) (lf 140202833862815)) (lf 3211559)) (node (node (lf 123708011454623) (lf 8265096202707324796972) (lf 123708011454623) (lf 123708011454623)) (node (lf 1892553) (lf 1035951066711900256) (lf 1892553) (lf 1892553)) (node (lf 1108016365720846502) (lf 7453151215494289850380) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3490139))) (node (node (node (lf 13221601413) (lf 13690830859) (lf 13221601413) (lf 13221601413)) (node (lf 103915728511117) (lf 112163071557696) (lf 103915728511117) (lf 103915728511117)) (node (lf 1728707) (lf 1130496975025029142) (lf 1728707) (lf 1728707)) (node (lf 16712130743) (lf 7969741127546529169444) (lf 16712130743) (lf 16712130743))) (node (node (lf 5435957257) (lf 954863182198259736) (lf 5435957257) (lf 5435957257)) (node (lf 100617327796375) (lf 9371864829330008408128) (lf 100617327796375) (lf 100617327796375)) (node (lf 1117015867454554312) (lf 134701315325990) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3285391) (lf 909834882237677636) (lf 3285391) (lf 3285391))) (node (node (lf 10403094669) (lf 126450951569432) (lf 10403094669) (lf 10403094669)) (node (lf 9445602264933595480224) (lf 981896876067078220) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 53332555800609) (lf 7969660047360073564168) (lf 53332555800609) (lf 53332555800609)) (lf 3522861)) (node (node (lf 15235080355) (lf 1026915280154820652) (lf 15235080355) (lf 15235080355)) (node (lf 13490495625) (lf 1103464381204840456) (lf 13490495625) (lf 13490495625)) (node (lf 7315742821) (lf 972878683977744396) (lf 7315742821) (lf 7315742821)) (lf 3359083))) (node (node (node (lf 109960827576452) (lf 17046683659) (lf 109960827576452) (lf 109960827576452)) (node (lf 7449600047) (lf 136352864600136) (lf 7449600047) (lf 7449600047)) (node (lf 119311307530437) (lf 1130500273828397082) (lf 119311307530437) (lf 119311307530437)) (node (lf 9445854497302812229816) (lf 90166933454884) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10134659219) (lf 868376) (lf 10134659219) (lf 10134659219)) (node (lf 12953559213) (lf 9371972915721065496640) (lf 12953559213) (lf 12953559213)) (node (lf 9224362949183415074970) (lf 138000521101360) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3326221)) (node (node (lf 1302559) (lf 119858310889516) (lf 1302559) (lf 1302559)) (node (lf 55531042021443) (lf 8412697198885266473044) (lf 55531042021443) (lf 55531042021443)) (node (lf 1859683) (lf 7231862342004387381256) (lf 1859683) (lf 1859683)) (lf 3440961)) (node (node (lf 1026915284114751620) (lf 126456051843126) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 927853687049044106) (lf 134699301863432) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 17114718383) (lf 747678908983590932) (lf 17114718383) (lf 17114718383)) (lf 3473785)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1138712) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046832165) (lf 8412634131997808754742) (lf 7046832165) (lf 7046832165)) (node (lf 1695823) (lf 1103492968776024076) (lf 1695823) (lf 1695823)) (node (lf 2056437) (lf 909809593470238742) (lf 2056437) (lf 2056437))) (node (node (lf 11610988677) (lf 1026940571136852058) (lf 11610988677) (lf 11610988677)) (node (lf 12953460909) (lf 14630600794) (lf 12953460909) (lf 12953460909)) (node (lf 14967005335) (lf 1130514567882424352) (lf 14967005335) (lf 14967005335)) (node (lf 1153058959936684220) (lf 1071947978162110502) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 12282159251) (lf 954875276826345496) (lf 12282159251) (lf 12282159251)) (node (lf 864796144030826654) (lf 8412697192288196706376) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332690034767) (lf 1130525565012131902) (lf 53332690034767) (lf 53332690034767)) (lf 3162395)) (node (node (lf 14966841503) (lf 900814490588217388) (lf 14966841503) (lf 14966841503)) (node (lf 117111747289221) (lf 1008926170412744794) (lf 117111747289221) (lf 117111747289221)) (node (lf 1099004218327990436) (lf 7453367386077380771848) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3342673))) (node (node (node (lf 1409392645) (lf 1116987274916986924) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131661) (lf 8486511180285328752694) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396576851988690042896) (lf 138001058529300) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007269) (lf 738678306798600224) (lf 2007269) (lf 2007269))) (node (node (lf 1695883) (lf 11543085080) (lf 1695883) (lf 1695883)) (node (lf 1499191) (lf 139654620758136) (lf 1499191) (lf 1499191)) (node (lf 66526426767385) (lf 134701181108260) (lf 66526426767385) (lf 66526426767385)) (node (lf 17249067201) (lf 107764488208452) (lf 17249067201) (lf 17249067201))) (node (node (lf 1270031589404983306) (lf 1035947767908483096) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 106115691323553) (lf 1144024264971468872) (lf 106115691323553) (lf 106115691323553)) (node (lf 140202699612367) (lf 138003205652568) (lf 140202699612367) (lf 140202699612367)) (lf 3408169)) (node (node (lf 123708011454609) (lf 9150539918246993887276) (lf 123708011454609) (lf 123708011454609)) (node (lf 1646665) (lf 9372063005305799114848) (lf 1646665) (lf 1646665)) (node (lf 66527500755017) (lf 675616915288408076) (lf 66527500755017) (lf 66527500755017)) (lf 3375457))) (node (node (node (lf 73735) (lf 14630469643) (lf 73735) (lf 73735)) (node (lf 846771849111306380) (lf 125357211287616) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1744981) (lf 1130507970141470742) (lf 1744981) (lf 1744981)) (node (lf 2023655) (lf 828759099465662500) (lf 2023655) (lf 2023655))) (node (node (lf 9731940489) (lf 1035927976698888216) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651925158) (lf 8486457142587358347328) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909840411) (lf 134702523826218) (lf 52232909840411) (lf 52232909840411)) (node (lf 3547567) (lf 111057654382666) (lf 3547567) (lf 3547567))) (node (node (lf 12684894357) (lf 139646433312792) (lf 12684894357) (lf 12684894357)) (node (lf 5033730115) (lf 8486511192379956658252) (lf 5033730115) (lf 5033730115)) (node (lf 12986944728738600517664) (lf 6493929528659879837704) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3424565)) (node (node (lf 1351717) (lf 9150620983040286703660) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 1130491476527284232) (lf 1663051) (lf 1663051)) (node (lf 7315693613) (lf 8781559983183671934988) (lf 7315693613) (lf 7315693613)) (lf 3506539))) (node (node (node (lf 106507) (lf 981894675969933319) (lf 106507) (lf 106507)) (node (lf 16040468655) (lf 123158993305676) (lf 16040468655) (lf 16040468655)) (node (lf 121510599237781) (lf 1130514567479771162) (lf 121510599237781) (lf 121510599237781)) (node (lf 1007723) (lf 828755801064947750) (lf 1007723) (lf 1007723))) (node (node (lf 10403111059) (lf 918839882200645656) (lf 10403111059) (lf 10403111059)) (node (lf 35738356211759) (lf 1144019866924957760) (lf 35738356211759) (lf 35738356211759)) (node (lf 6241869909) (lf 138001461477438) (lf 6241869909) (lf 6241869909)) (lf 3260687)) (node (node (lf 6375612447) (lf 11543593004) (lf 6375612447) (lf 6375612447)) (node (lf 55531042086981) (lf 9371927890719907987540) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504023779) (lf 738665112659066888) (lf 15504023779) (lf 15504023779)) (lf 3195205)) (node (node (lf 3691372583) (lf 7379562420672666271798) (lf 3691372583) (lf 3691372583)) (node (lf 44535388921925) (lf 134699302060040) (lf 44535388921925) (lf 44535388921925)) (node (lf 17181819056) (lf 7453367392674450538516) (lf 17181819056) (lf 17181819056)) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 123151744958471) (lf 1597573) (lf 1597573)) (node (lf 1333122666856742920) (lf 9371864823832450269238) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 6375989323) (lf 1103503963892465676) (lf 6375989323) (lf 6375989323)) (node (lf 2056439) (lf 765696606027989018) (lf 2056439) (lf 2056439))) (node (node (lf 7527046280383705464964) (lf 1144034160575987723) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466419) (lf 126458870415456) (lf 1466419) (lf 1466419)) (node (lf 2023575) (lf 134700912672800) (lf 2023575) (lf 2023575)) (node (lf 14093884496544902529086) (lf 972870984980430890) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 13745439023113) (lf 1035940071326973976) (lf 13745439023113) (lf 13745439023113)) (node (lf 9371810785588483047582) (lf 8412724213885960978504) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 12913153249393756454942) (lf 134703328395332) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3293467)) (node (node (lf 53330676293657) (lf 8043699245025388494892) (lf 53330676293657) (lf 53330676293657)) (node (lf 7822338331541218279556) (lf 1026940568922259546) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108203214782563847118798886) (lf 909801896888844296) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424597))) (node (node (node (lf 4630683653) (lf 12214951990) (lf 4630683653) (lf 4630683653)) (node (lf 11068532859376786292772) (lf 8486529194683838267446) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6107603027) (lf 134700107366420) (lf 6107603027) (lf 6107603027)) (node (lf 8121147495) (lf 792721502327144480) (lf 8121147495) (lf 8121147495))) (node (node (lf 927837191354318986) (lf 981879282806915096) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 11437512780695877238806) (lf 8265042170506912530496) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16711885013) (lf 1130500274633703462) (lf 16711885013) (lf 16711885013)) (node (lf 2105569) (lf 111063023288394) (lf 2105569) (lf 2105569))) (node (node (lf 10671579283) (lf 1035951066443415576) (lf 10671579283) (lf 10671579283)) (node (lf 106115557105825) (lf 8412670172889455689804) (lf 106115557105825) (lf 106115557105825)) (node (lf 9371954918371161129118) (lf 134706147213416) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3195179)) (node (node (lf 2885984291) (lf 8486484153190006341676) (lf 2885984291) (lf 2885984291)) (node (lf 48933166948361) (lf 1144039658134257764) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121032805) (lf 8781343810401557757964) (lf 8121032805) (lf 8121032805)) (lf 3514795))) (node (node (node (lf 1677795333) (lf 15301640203) (lf 1677795333) (lf 1677795333)) (node (lf 3288719399) (lf 139650862661696) (lf 3288719399) (lf 3288719399)) (node (lf 51133264076869) (lf 1130525562327777302) (lf 51133264076869) (lf 51133264076869)) (node (lf 1693419988264484952) (lf 855785095276511268) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 11879456905) (lf 12885426200) (lf 11879456905) (lf 11879456905)) (node (lf 9076653868811560468630) (lf 981890278997311552) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584816600607743361050) (lf 138000118448170) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3227913) (lf 999917871512141912) (lf 3227913) (lf 3227913))) (node (node (lf 12684796045) (lf 7822239236948668891180) (lf 12684796045) (lf 12684796045)) (node (lf 14161584323) (lf 1026932872340865100) (lf 14161584323) (lf 14161584323)) (node (lf 123709890961569) (lf 693629116385280008) (lf 123709890961569) (lf 123709890961569)) (lf 3359031)) (node (node (lf 827429) (lf 9372062976718496792620) (lf 827429) (lf 827429)) (node (lf 58829979607107) (lf 1130496974085505032) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030076833871) (lf 675621314945531924) (lf 61030076833871) (lf 61030076833871)) (lf 3482023))) (node (node (node (lf 1155211) (lf 1026930675532202056) (lf 1155211) (lf 1155211)) (node (lf 12819226791) (lf 136353133035596) (lf 12819226791) (lf 12819226791)) (node (lf 9002984002601856041108) (lf 134700510019610) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1007725) (lf 792724800862027814) (lf 1007725) (lf 1007725))) (node (node (lf 1220629) (lf 1026926274868150296) (lf 1220629) (lf 1220629)) (node (lf 69823216672815) (lf 8412634141893413404744) (lf 69823216672815) (lf 69823216672815)) (node (lf 6241820749) (lf 16443179088) (lf 6241820749) (lf 6241820749)) (lf 3195157)) (node (node (lf 4228112407) (lf 7527136367765052981292) (lf 4228112407) (lf 4228112407)) (node (lf 117111478853827) (lf 9150593983432754987092) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504007331) (lf 747672310303211528) (lf 15504007331) (lf 15504007331)) (lf 3457353)) (node (node (lf 127005875364007) (lf 8412580088802280210486) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132458688525) (lf 1130485979237498892) (lf 51132458688525) (lf 51132458688525)) (node (lf 1007735) (lf 6493974572352735019030) (lf 1007735) (lf 1007735)) (lf 3441021))))))
set_option maxRecDepth 524288 in
private def p31495 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30a408088ee9eeb10fc25784f71ee91b5636a87a29fa709cc7ca4c3b93e223bc61c82b9204e296c17a8c3b18e60ba47e98341202d3f4e344868518ce0d3c092812318f62f4c2628f0581be01ca61dc8ef021a19f454b8f0b0d121a143148c3b01e23e0c0a380ad03220d3478282e9098a130c53680731542019428c8bf498773f4c47786890d0a30cc61b82e920820d3c6168273024a048c1008c3b179a00742628f08a08321a433e8a971e1619ec0c28145004e06d41008aa1017a146429f8c3c9fa723bc34486870c2e1a1431480ff023e0404545847d090212fc25e82e9069a0d2c5f280e11f1930e67e9903918ea33dc0869047187223bc171811d20820d0464950478cfa2a5c785862901e23e0c0c88d170a323c1455084c305d14106344868519d60d3c8208149195e09640ed89769fa719ec18c90472092063c7e98320a0931a243438c730666059a823d01b18e6411480c8c6ea07f1a2434380b9015a061481f829ca08b19ec1988318a08718f4330504181021a2433e8685050a0d3c0c281450292009c00d81b103ce01ac12a8be70466083c13c8cc4a07f09340b647ab8ffa1eaa81ec2852077176c2fb47eb8fda1faa81ccc751ede315a81bcfc50f093f4e14182751fa540d6808816ca067310c80d8c28a0633154817cf6f18e51e763fe879ca05b037c7ef5027a04e3c2a815cc6b18ea18ac30f8c4305be0ae44f85029866231ca813c2f913e1408e0409022a04b063c1905023846208bc01380b91f053e962d88ef69edf06347d24bfd8246047c616814917f9201e40488071edd408663685c718ed3e3e05680dd1f1d3c0e7818bd2a03f10bc29f501d883e3ffa80dc0f11f65406614290178d0a17f280ac193058e046a2f0c05b0dee1ccc05485e103f51cf63fa873ca0270a147e9501181ae01aa807c67d201b3ccc66e500b8fca1cc2804c0cd018e2f22803c7270dbf1f9436f50058cfa3ccc5f6500380b20442800c12303453ffe7998cc68d9701643654ffd81aa02a27fdc0bb06413fe633e8f329fef03440668bd69feb0abc7f9cf6d0cc13cb60228f2c8eab1d541574ff18cf618ac30f81891f7a0b6c1904fef8fee1b9a7f6c49d1a5d3fae3fb873e9fd306d41a94fe78de21fd43724fe58d121a1c021804502d53f8e37a80a89fc3009c1194fa581023e927efc04500d53f763f2870a8d9702a437a86cb0e1604527edc07900f631b27ecc7f50e0d3eee02c8fba9f4702a47d186da9faf09fc16282009fab1f6438e4fd38d0a17ea7e8c1cb04653f3e19181a29f9b0b1418c4fcb84fe0b6a7e4c18f02d13f1e3fb87188f0b1a2412a8259010609ec367c1c504651b1e38c87f70de5002e09c87190e3a1b1c36786f30f0a02a400583e09f8b062433d8275066e0c727dbc0ed00b23eda7c7c6890d0a19ec7c74fc38cf60c7405f8323082e068c0548fc19f461c8a7dfc0ad05393ef633d818906660c727ddc0ed1f7302a47dbc6f51f6b1b2c38581109f67063c7c14fb181de046a7d7c70d0fb21cca7d6c7250dff1fdc37f41f1810607c278fc0851e3d3eae021806a9f53202c3e8c7fd0fa13e9633e8fa483e309ec11741e983d200740f84fa781023e9607b81449f471fd43784fa18cfa107c7cfcf331a553e7613a85f69f3719ec7ccc0ad015e0c827cbc27f1f2b070c1004f9384fe3e460e182029f1f02bc06f835306393e36024806e9f1718f434f8f899dda197a7c3c01f1f0b00ac0f346d9900e1b643fcc7f90d053e0e33e8f8181020512777c63d1ddd3dfe314861f1efb0ed421584a086371a142fa4319863602e418c4f7b8cf60a0c2f880bb06393de635985e70d551d8e31c83890a1e11ea36bc6d70ec53dde31c84bf0cdd07360e681cf0c653d1e17885131e8d3dd623387a30cc61b5636a87f09ee7024c20a4f7186da10527b7c63d1eb53db63f48f6b8ffa1d52369c7eb0da61dbc1934f698c9e18d435e82e10cdd3d9e32d8f658c6a1ae43354f63839200b2350c6450d413d860cf83288ebf20243af4f5f8aaa3d763ce87fd0f713d6e33a86a08eaf1d5c19486d30edd3d6628886969eaf0ac4792c6831e4a1d5a7aac6bd1ea11e7e3f6879e8f5320243d44f5381c20a727a8c6350cd53d3e0da856c9e9b1fb43ab4f4b85360a4c05f4f49804e00a42c04f478362024c0b44eff8c4e186477f4f4585e21a5a7a1c5550f771fac3f687ba9e8318dc2c94f3f8d6219b279ec64505f20aea79dc01b00520e7a79cc083038a09ec1164f3781be01aa79ac3631e0d3cce042842506c60fca338c64d0ce13cc633d86b705de1a5a797c65707693cb606e806c9e571f643864f29816e00b2793c6830f8a3c963f687fe8393071c0e486329e47195c21283b49e4302145fa8f1f884e0fca78ec64d0cd53c6e2fa85fd04ee3c6621780be9e2f142c2084f158c4218b42504f13883210e2788c0dd00d53c3e06e83d300d91ec63fa87b09e1b142c20a4f0b8cf62ad2784c0df00dd3c1e042842507d93c1630f84a09e072fb426b8bf49e03144c17986968c3718a430d8eff85e23bf628986969df713e433c83db0ba2136434187a910121fe277cc27d045d3bde33085891deb1fa43e1c7fd0f853bce28586969de319e427c83db09bd3bbe330869f1ddb1f9c775c809100d3ba62e184b10cc93b9e320866288971124225802c9dcb198c771c605055d) (ReplayFast.packedGroup 6 0x8646734ca981723e52625c2b70172080410381c30b5632ec10c8d408bbf3dbc0c88c5f2116063c62b81f3189a41c46278267030a311c065816f00ae01ec05486f90f6a1f6c05c85df1896070c101859b195216ac632508d8a9a10ea654c69b0bc9177e7b785de9853027412b45df8432318a0f9c1850322063c7b7816f017602e402b862b0c3e19ec0f982df1852177c6238c5718be032c135908b1952423405486f50fca1cc41058c4b20d6313c0e081fb0b3617c4632869b13e932a67b785df041e31422efc18500ba42542ef80cb1fee32322efd095185204d428b8185032205bc05d80b900ae083c1058c8d1952177c3ec870ca12b02e40c2820b0426423c61481350a2e06440b780bb00ae42542ef87d9030a1c3465050998cfa27a2386c70d02de425e02b81230225425665c9093a0d6339a848cc8b20d6321a847c0cb194140060b790009f9f177c3ec8729034530a60c78c290572084c68d4fc181523f040d44c29831e3dbc614820f207d30a67b7819118be422c0c78c5704d6061462380cb02de02ec05c80b300ae19f484680a90de21fd43728c2917fe00bc04583f507e231641fd8c5a98533dbc0c88c5f2116063c62b826b030a311c065816f00ae02e484680a90de21fd4391814f185204a41058fcea11b01ec03b8c4f20fe2ffa845c67d083e3ccc62c503f99d60ae46284fcf830a3dbc0b78c4b188e3f3c81f45df84ca070403d867b0dee1ccc05481fb0b36177c2f88fa11a79422633d82752049414e076817900f60ae466ac13720a63f7438d47458f6a1d12654cca919aa1b3e04186cea10f09dc2f8506b838a41aa842c3f319d91da60bd80790ed11de63f28778a10707a40f69081838a095283fc07f048e08ba3b4c303026e1c7e3b487b50e3d3f9e7f380a8a0fb013412481c503cd41ee37980a88d8f02a43638136a0f30d04176507784ee17d283ac0cb018632240a48c0ca0e703a40738c6b1ede31327e6c67b1f9941c60419050a0df4164195506d81b60a72835c083048a08c2335c11f0cd541a6162834ea0cf0a5c12a4fd783863f5a832c0ed20c3048c5fe505f80ae030c82f4c37823e30da82fc08900ce415636f86e8a0a703b4087472b81c21caa815c67b031e30ae13a831c8e5706147c180271ede0204315861f1f8a414c16f422780f6089a28bcc3900be30ac395902b0a2e3dbc04086890c56187c0c28149206e0b7c828825501c2414e13980bf040640e62f4831a8e5730ac02f80810a2e06147c18149004e1caa3aac7fd0ea940ce344868704e60a7405680db1f0603c40b64c2b80be3dbc61590331896145c0a39055186140ce02f8c391fa2079c815cf6f0c56187c01381c31f660b7a814c28b06553f4604086890d0e19f400d8051009a05140c2816c98f717a42fa4c2b83ae017c0408517030a3e0c0a4802703b625dc395c68904b2095c13882328b27189c30b85948a2f015c02f8f6f010230e415b867d0c56187c33d8593064630ac05c816f031e064416f8fd111de018463d8ba5115e40a4091903918be313c13383050ed21ed437c872b0152145c0d3502980ae324c64e8c8b04ce0c143b487b50df202a420f8ff9192d31ee0c78191017602e433d8c7b1926327434d8c5d194531ee7b7818f032202ec05c867b024640e462f869b18ca31762d585f09857017c38388ee97fb015c06581730346043c7ee87268e871f643a147078d121a1c7c180f102da021c7b78bfd185219ae0948c468b27017c61c88ef00ba3dbc04086890c2e19f431586270c3e31ec62e866b0e0e04a40918c292066164c62847079ede017463d8c5d01021a2430b867d0c56189c30f8c8d188e047c616901b0b27053c07882df028a09cc0568fd1053a095c0e1805103da042c23c85928cd7086c650812318c5017e80b9053185640b45e9805f2052017c61c862b0c3e19ac62182d90682319c09188ee80bf017c335d05718720b24639405f8cd61c1c477805f00c231d4830805720a630ac621902b024609cc63380e1053a08d482f81b90a8215740aa8c7918fa300420d843b00ee0224831c7970ed61bba82fcc4302fe02cc0c58fd118fa31b47ed826718720adc33e8f3318ee107c05486f30dea1fdc3f2873f0e1608a400881148e0f418402b8c39056e19ec7e2827518ce0c7482f80cb02de064c621812300ce1b6c3fa87070225418603288ee8ddb1d143da86eca0bf00bc0198c0120bb31a482dc0db049a0a72335c6170c3e1a1433582ed18e541663f5876ea0a731cc82c905317a5416661c88ef023e310c164905798d6084c6405055823e23ba829c0ff0d121a1c0b58fe5202141460e582790465413e635820f18dd4136026816aa09709cc10050498cc2411e34187e90ffa1fea820c1a31e173ed439347398fbe1ce264dc04302d931ee63d8c47025e2f4263dc127024a2f5a62ecc5d1936048c5f94c3b815a3f7a61cc67d1e162a5c61d9041188630e4077811b030e065463e8519208e2a8261ccc3b2082310c61c902714b61a1c30b8629209231f48258aa1091e11f463d8a8b095223ba825c6890d0e06d40b350498cfa2a5c7858c39204e296c28a8519154206d4823c6870d0a15a2820cf6f187619f454b8f0b0d0e1a1482080f1028e3e0c0c88c5f0a3215a4550504198761a1c30b8629208211f425f82e9206141065458f6f1876)) (q (ReplayFast.packedGroup 6 0x33541efc28107bd33560318cd5202d33ae65f8c4e99ab19f433d842f0a7e05ec03c86870d0a09dc24e848b0ada038405f808319ba32f466f8c4f04d6106465fc0ed05721b2a65dc27120fd324e031867b04ea324c18e4ca9805e0232643c34119f92ff618d8c8717fa09dc1408ca897fb10b45fe4ca999e6083c6664bfd990e0f7c5fe8ccc994f02fc14c809104b1324e1988d08990f321c140827709ae19f47998c9299471fd43c68436992733b41078cc6991b153442d4c8780c61a1c33e8685190e021421483f107e602fc1ae841501b617f2643c4d7085a0f7c66382131a510f9662b8c5906060f92290c6f70fb21ecc66d8c8b19c633a434d85210a9a337a37dc6fb0151320e62f84d718b1018e031831a98c719f47cf406380c602ec05c83de98bb19f468b8f3309ae3442625c057024604423f1c5172042320a1f2c5c707c91d96344868702d1178615b82008a3b1b7c3c843df8cf63172181c2670026005409e83df045507de1158011026d07ce37880a880c7018c0c3851d1912032c0f98c6b00f20c0c0b7805703ee33346a080a90de21fd43c68cd1199215341e3843a8a3b14740fb8bfc82731bcc3fb87190271177e20f8d228a3b018c0c381f703e6084c6508c810d0e19f434285691a663ccc2a68d2909ae2a42181c0b900c6061c0c981f30d121a1c28e826b04be099466d830319d5147605c8063030e064c0f986890d0e33141338261197a32fc181d07f02d107d60fa826d04de33120faccd304d63472031c06303e907de031819503eb31341098c6280c707d40fb851d0fc60434315861f05ea0b7c0f982131902084c105820f057209ac0b780bb0172015c33d807900c632348479091038227d418187650ece1f943ec87310bc207ec2ef8ca280c70ae4135818b00c62ff228ec51d0fc707dc0fa810d0172084c68d8ff119411c3e3fe87e30c2519ae39a87b50e1e045228ec1f703ea0434315861f05ea0b7c28e866b17fb084c69d466b8316084c650451da04e0ae484c826b064607cc05d80b90cf6018c28e869b190617c41d78c8113c60f1c63c451d8cf607cc343867d1e6631dc1ed8a1f0cd61042031d09901da01e428a810d02de187c33d862913ea147428c86cb13d6128426088c900c6278a0fbc1f5021a07cc05c867d0c56187c6358c891fe2062c16f8cc5199a2ff40fb8c338cfa19ec84c82f9153530b633e8a5297fb07d4644818b199a07cc635867d17fa07dc5294bfd83ea06ac64442f78682330a0fbc4d71ffd07d617b8c2d03ea405c5fe82b7208a330a0fac197019607cc0b780bb0166015c33e8c331896321c39387290fca1f64364870b0dee324c10781f703ea31bc679807901da02a400b841f06aa4212649c12302de015c0028110990f048c065816f0345312e61982b7032e41146848c4b041632b2625c1f318e601e409180cb02de015c8358cd91f6e0994054841f1ff233f2619c1970246032c0f9816f017602e402b820f20ca145c1058c6f18d241ac7e78c6c985b30cc5fecc2d05ee048c1098bfd03e6320261ec297069d2ff60768bfc98670bdc61681f30246032c0b78057057231d4076904085ef0c8c17b8c2d03e619ec15b8319057231d40768123019605bc02b8c331e160692619c19b03e619ec15b8319057204340cc8c3309163452619c5531a2530b609181f302de015c635807901da303609b8fb50e351c3601780888bbf166c2f842f78646066c0f986890d0e05a42ef866b00f21a24343819b03e605a402b812302de0bdc335c1f30172083c105905d18dd177e0f9812302de015c635807905ef03b466a41f382de02ec05c80b30cfa063c0c8818503e6177c17b866b20ea33146668c891f2a3e8465e9023046608d401583f3198e01f46168325197e1c3483f87d9181a1bac0444c2d82463e5483a81a317fa1ca483987d918661bac0a78c2181123032335c0bb017219ec8388c21180a32ec3354c058cfa01ec03e900c8cd741c40c2818f02de015c3358cdb1916032c6168c05015130b683880bb017219ec1378c5d19d130162ef818520e2322c0918c2c8cd7177c0c2818f1ede05bc02b8ca7187a19ac0918c93180a099c01780a90de21fd43728089046a08e46258c86987b063c0b780bb0172015c33d8ca7185a02a4133826918ba3472616c2f70bbe05bc02b8c3d0de93016602814f1859329e0c28ca69897070c7e881e6987b1f943858112984341c417b85df030a06440c7816f015a02e402b8d17193a338c065812300f6099c62580a90de21bd43fa87e50dca1c8c3859001021e0c8c192800501ce33cc61e829d029e08d40448c209897064433e8c4b194b3ccc6934c4b817602e433d842118ba34f217bc2f703220adc0f98ccd195232d410c8d3a85ef177c0f98185031e05bc05d80b90166015c33e8c4b20ea331464481231a823e547d08cbd204608cc11a802b038a0fcc6528cc700fa0bdc3fb86e70112303483f8215197d0bde379872501520bdc0d14fa183e63e546a085df030a3224091818f198a41d40b7805700f6099c05486f10fea1b6c6688067078e33227cac02f006230340a78c329a8319f480e4cbb884631747d04ca78196033c64c4c4b856e02e46258ca71f2a19f47998cb0994f312c15b80bb017202cc33e820100560fcc10c8d28989741c415b81350a2e312c2e38ca9194e) (ReplayFast.packedGroup 6 0x18c632c67b04fe0c84162803318e5318e815908906620b6a62bd0171867044c01980630c56187c33d8275063a0c84198902f05b5178602b86f50fca1c2c2f0810e984b00cc031842919de00a47c1904e83470c940d141138226405a604c6890d0e19f460447e380661f8a181cc4f20c2322a089c31b0066018c34486870cfa09dc18182770066018c34486870cfa10b4612842d022600cc60083df085a044c01980630c56187c7a5861705be3dbc82b4c018d0e19f4040807f010a300420883e518ed30b61358cbc822709dc01980630d121a1c33e8113060731d4040814501e210b4181411384ee00cc03186890d0e19f42168113184b31e4604c081028a03c4181cc25017d044e21683df0066044c0409056822719f460e842d1e6609dc604826700f600cc0318057022602fc339813b01c202a437887f50f1a30b46638d29078e0c0a616cc1d0066145c1ed8f13086e0f1c69d854d1941307601980cb0186033c64c8c1d029231e2604c03300c61a24343867d181241c46368081028a03c42168cd3184b036c070816c914302044504c09981209dc01980630cfa10b47998cf1201e337c6368cbd19ce01f420c808104d60f1c38686730605302606180cf19952ff601980630cfa31dc66e88a19fc20512339c17f0306317c7b78c7c827302a465186f080c333748358cb0806704e4019867d00c2239a30bcc331859177e15c89e8827304e480b41f783ee127462b413986362ff41ef813887cb0fec44341f782f605f468b413980c618ac30f867b027209d418e832106620b6c1f285df093a07da2efc4171a5604ea1f2c13918122ff409c827500c619ec18e8fc500661a1c33e86851a5615a41f28c89199a153444a8f4a87cb3f141f2827500c619ec18e833105ea00cc30b867d0c3e19cc34285df1e9619b4450889d04263bba604c27500c619ec67545df9812018c33d8275063a0c8c2ef8c929813018c33d8275063a0cc47e28c908bbf01e402b826d01521bc43fa878d0e4615340d4806521190f960be8171193907de33e8f330bbe34ba0fac12f034904e609c81f7199104e609c83e503ea105c20e84191a02318a0fac3e5027201e402b80cd1a0207d468e47198fee1e0a1f2c1390066018c1f2841d0832329463143e582f604e4019807900c6015c343867d0cf61a14612853f194a07d405486f30dea1fdc3f287190e7e1e0c3858c6518123ccc24e848b18420f942b68cd501c232e60418271017d0fc604283f0994b19f413b88590e193096215813980f219f45fe813b0272345c662817d1e660c6c031827719e2346c66d83c704ca0c0a09dc67d08361064652413997fa04e40fa807902f6015c09d41398066018c33e867b04ee17c47998cf10272309466883c7075e2992612c17b006601e403180570cfa09ac05486f30fee1e0c18183c71a520f841fd8c2510b2036c05f430380ae02a437887f50f1a10dc109820b1a5234ec6868cb907f642346128ca10682416a09cc17b00f2015c0098303197a04e413380a899e3020c1178cbf853202fa09cc03300f204e2181c17b00f2015c13580a90de6084c10587f71a5232e438c873f0606424a5fec42d063504ee05486f30fee1c640bd803300f204ea019d0171a1219f45fe867b00c632fc29f803319e234b63438685091615b2684cd09063534ae33e867b0a7e1a1c315861f0d0a09d47e2831d064215b4198848f05b5347624e848b18ae34540768179024e3ee2684cbfd006632fc80b8d018cfa19ec031853f0d0e1a1413b8f3309161c342f8856d00fe0ebc7e28c130822346c68883fb078e21d2678cfc51a2533be33e83f3810a0fca676c78d087533ae18e83311a0133862ee8a7a997f2ff4066c42f063500ce5fe80630066030406680c3019e33bc6658c1d00fe10ac6698ff905ea1454315861f1a463fb465f8cc905be0ae408989f10b8e34d2669c273017d332e60e8cbb19bd00ce33e8f33006530361de8434806705ec5fe807900ae00cc24e848b18b234940768127181900ce5fe803308320f7428a848b11de32fc0938d2c822709dc3864111a00e06a2019c03304ce05ec5fe807900ae02a437986f50fee1f9438c873f0e16332c089849d18b203b42458111024e3492665c03304ce01e40bd805701521bd43f2870b17fa10ac63283df1812332c610849d18b1319602b8c65091603b408881271a71332e33e8bfd0cf6018c215853f0a8200cc133807902f6015c05486f50fca1c2c37987f70e7e1bc43fa878d0a2a30240e0822b07b630847898cbf9fda316a632c49d18c930860bd8079197d07de1098d328227099c0bd80790b8e07da019cff919a600cc20e84211a4500ce669826f02f62ff403c805701521bd43f2870b006641c424e8c4f01da122c088812719c100ce669826f02f62ff466a803317fa05ec137807900ae02a437a87e50e16044c604c057093a3134076848b0222049c665411384de015c05486f50fca1c2c17a849d0916083c02b903f19e2314409381128067020c138906b197608bc11a80328e1b1a1c33e867b0d0a10ac29f80bf091603842b6403380f2015c05486f10fea1b94386803304163082386c6f10fea1b9403c870d18113356137807902f632f424e8cea99a72ff466a8d2b19a6106469a4cd399d2020c8288cd305ea07d40bd8079093a32fc6324cd5885e))) (q (q (ReplayFast.packedGroup 6 0x7dc02f80810cfa00540c28145004e1cac82540158ce607dc02f8135002a30e4825801d004e3e0c056806b03ee41c40198bed17be0f742e38bfa802b0f940fb805f00662fb41ee8bfb006641c45ef85c70842099c7b78bd100b22f5c0ba807d04e62fc408780a90de61fdc39f8783060a40cc11a8229002a06fc1f18bdb07f6416c5e443058dee1f643b3826700662f5c0ba82b701020c8c182869b17ea064438641f78cfa017c04081f7030a051400d80e11ede18ac30f82df00661b1c0358be68d8f19f40408185028a006c0a48f6f0d8d17862f08c548de300cc5f246c781c201ac019868717ba2fb45e882b90a2f104428b41f783ee19ce01983e517cd19ae66c85c71a1d185e02286890d0e326a0fbc05f1ede18ac30f82df03ed178615c8cc283ef0f940fb45df83be3bda1f2c0df0d121a1c0358fab008a05b20fbc13518723dbc04080330cfa19ec5ee8bed17ae2f4402d826b00fa05d415c83e517f610842e38bdf204641ac65d8271046608d45ed8bc9004e031401c81f71f060f6c0c88a330d362fd21f2c07d00b600cc13b8bf1021e106405486f50fca1cc41f281fb037607041198bde87cb09dc33d859b085a17c21efc187017d0c6e05486f70fb21ecc28f405f8636017c1eec42d07bd0c0e0418ef885ef09f42f8413b8dee02a202fc05f202d044e20c8ffc819b011c788406d81d204da02fc05f190231ac0198bd3041a31a4030c0471e6d017e18d806100be02e405d867b0be2346c662803317ce08346578047075e3c22031c05b20a5018618d807900be05bc05d80b90cf617c42cd8063198e34a402d826b00da3164066820d00c1033615c80ed04d6016c0e0830280db348c0b78187032a325c0898d27027602a437887f50f1a42341e184931a49018e02f80b901661a24343862b0c3e177c16f806320d632ec11782970c2e01b40c5816880db135c65a8ccd041a34ea031c62b0c3e177c16f805f00f205bc03180cd03161d9417b806d189a3324644805901da106406986c680db062c05c80bb0cf617c4056803307ba0ae45e8804300d90f760e0805b017202ec33d85f10b3605bc343867d0a2e27c44f481fb081a0f7439a804f0f6a1be4054810f079e3c2217bc18b19be322c65e8c4f0832034c61040cd8c56187c2ef82df00be00cc343862903320bdc0d586171e0603340218517081a3c3c25042f78d0e0f942088517019a0ae417b45df80be06540c380bb0cf602e42f880ad0bbe0ebc03945df8d0a1a1c2b480330cfa3c0c5fa8bf117ae153454845178cfa27c44f483db13c90bde17b861680bf0c6c02f842d04e233c21f2c687082219f46418c5b17fe0fec53a41f79fce023202fc05f03ee31d40bf8673093a310a0fbc17b02f207da02fc05f06350c0e33581fa819b135c64182b91999017e315861f019a0b7c019868704ee0f9402f8c7518ee2f4c6358c4318f2037c15c842d017e01fc1818c0087cb09dc315861f019a0b7c343867d0cf61a1421685f107ca1c3429f807f09160ebc208856d0a2e34446898d1b182634541fd83c310e9145e33e867b107e21c442c886910a20be41ed8c8710950f9613b862b0c3e0b7c343867d0a2e037c05f807f0822177c6888c5d1a260f9460945df8cfa20fc42c886910a2320c1ed82b9198d145e315861f05be00cc33e8bdd17a22f9c78185de860710441ed8840819b033418185170a43037c7f2806a8a2f00cc33e8bed17f6171c54b849d1e050c0e33d82770606038421685f1017e127400c851701c201b228bc0330cfa3c0c42c430384ee00cc34386850606017c63b8bd318f2319c06f842d017e127403f8c010ad231f420883db0a9a2222181c277006610b424e830317ea037c05f8019006601ac5fa43038d0a1a1c24e856904ee00cc1818f0309ae037c6918c97191a02fa181c6850d0e12742b48277006619f442c8a91017e124c06f8bf30a922fc2089cd2301a6325a087c03317ae034c5f840cd819a00cc5ef8fe51e21033666e80cd19d2108465e805b00662f7c06f8c6d00c63f6c645810f015203147d58c0e821f1274674842119c6135c29040cd80662f7c06f867b04ee10b42f880bf003201b61d7806c80c7018c13382651989018e6168cda8067406462b8113019a0c6c0318c73010209fc33d831d0d0a1a2419082c506a606c405f842f05a200cc628818119e50336639811318ae018c33d827f06420adc18e83231f8a3024066810e844b1f64381410f8cfa0204031814501ca3dbc019810f20c2060464e410f988e05dc62f4033a02e044c019810f00c609fc181822518110c0e031811318ca043a112c4290635043e0198c33184a0c6a019cc1d0226315c031867b04fe0c841689071021e405c33e85e10102018c0a280e5022619ec19082b7063a0c8c01985171f8a1c1c1818225052e22da2f0c11300c619ec18e80330a2e1f8c636825d044a31bc2168f4b052e20aa087c11318ae018c33d827f06420b1418e80570d1219f43428c730102051480d80e50bc20d4c0d880bf082e043c054807b00fa2ff2087c11300c619ec13f8321058a0adc02b86f50fca1c2c6488c37021d324608980630cf609fc19082c5006640c22f0c67d0102018c0a280e5004e044c33d827f06420b4415b831d064641c402b8fc518121c1c18180b1082e01ec7e180a90bc2311a639c11318ae) (ReplayFast.packedGroup 6 0x32fe1488cbe997b32ec35444df89ee137a65dc5ef0bda32bc2b44cb58bde02fa658d059065132be0d981ad017d32a632986ac994b1a0c2ff86629947411c32f4ca189963d9264ec27d045b07141164c9980fa01ec6484c97a08e198a649c7ad0fd6198a648c5730b95137e21f84de991b09ec8124c8b80fa10840f94c8980fe036405f4c878036079a005c17101da135c0054c8387e20fcc1ae8f0c990301440f64c7d8c6e07b263cc50d02d931d6298844d09d115ae32986aa8acb15ac346856486730ce434b4c73889a140429184e898df05640ab856098db056c34b45a78b42169c3194c6b8b0218ca634c6bb0d2d319e294856286cf0d9c632c3650c65318e285840c8227044c754433f868e0cfc34b4c5f821614440b44c5d888a11ea62dc5ed0d5131661e8806e98af106c0f94c559e4a0aca628c193017d0cf619e8696989f194c35a85290d59313601783bd080a019c625d0550115311e1e280670dc61e5c21d4c43832a046a61cc5f30d2d30de27a86d0986709dc14e4c2d883a04e2612c6b70d5530862878696983b05ec09b4c13832e2ff2606c4bd088a1d8a604c2f304ad30062cd83b497ff06940458fef0e490b4e16982cd0c652ff61418f1897f71c043744089805e030c0444bf9880a022a5fac3d300e12fce7ec8bcc97e3154c0d24bed84a21a5a19ac33505d92fae1ad839e97cf00ac1d04be5850617da5f0c46302092f5e5eb831697bf089436645618ac21a5a5eec02703cd2f6e023806a97af0a0c3544bd38ca61aa25e8c1931f612f360bc80ed20052f262b88ef694670e2c7a0487185e2059a420c6a705060c7a404cf270b1920161c58eff1e811bb61ad83a281130224376822890071a0c3b8832886c30d841af863290031ad432985290d511ffe7ec90028ffb056434b478b81ba3f7a399c78b0f3104563998f2b02290b7632d82d683ef03a40fb42d585aa189416e47fb805e02223fbc0ed0229002e03e800a8feb3c8c25041f784ce07da3f6c0cf18191f9620d908c8fc701dc82f47e18cea3bba3efc6351e3919c631a86708fbb05cc62547db80ee32a23ecc0331e051f5602881e68f8b19d47c546a18cea1a823dfc67d1e41019e02b80668b9b19dc2e645cb8cee172a2e4c6770b91137633c84dc89b319e426c413780f204da046c077011908a603d8228827b01e409e408980ee02221f1c07d07c507ee02d81fa822b016408a43e180fa0f82045c0770115023e03b808e845701ec115469d8cea1a7226fc67909bd136e33c84da8d3f19d434f43518c6a0d423b0c7ed0ec11c563f687148f0f1fb43e247818ffa1e1a3a4c7fd0e911b263f286c88e031f9438041f38fea07ca3b9c7f50f011dc63b987708ebb1dcc3ae474f8ee61d3a39dc7730e751ef63df87bc8f5f1efc3d747a38f7e1e8a3c5c7bf0f151f3e3ef87d48f9b1f7c3e647898fbe1e223bfc7df0efd1f1e3ef87c68c27202430947b590121f3a3b5c76b0fb91e9e3b587a68f2f1dac3cb477d8ed61df23d9c7b50fb5110e3ec84428e531f6439446c58fee1b123bbc7f70eed1a0e40286828f33200c34147878ff61a0a3c1c8010d051b463ff86828c271f8430944438f32110a00bc6d1002d1b3636680168d931b2400b46c58d8a005a3b3c27b046501b60b8806c8ecb19347bb474d8cf63de23a1c6351e7d0fb604283ec813f01fc04f45958c6e16521f7c08507dd08ce0418232845b020c116422f810608ba118c08304611abe33d86ae8d5719ec35546a98cf61aa2356c67b0d5911f631c847c89d719f427544ed8cfa13b2277c67d09dd13a633e84e88b3318dc2cc45978c6e165a241c639090511fe31c847e88f718e423d44818c721202336c6350cd919be31a866e89e319f427840a987ae02a239fc03320091cd63258f648e63011c784472b80923c3a38ec03317e51c5e0198bf08e1b00cc5f6470b80662faa383c03317c11c0e0198bde8df300cc5ee46f780662f6a37ac03317a11bce0198bcc8dcf00cc5e446c780662f4a339c03317cd19ae0198bf88c2f1ad434b45e180863c42290c1871f6101b603c806c8a2f1f7c3a643e58d7e17f21eec2ef04a505960c3811a82c7059434a816286a3131478e41f780f605ec0fb8136834703440d14349808640420fbc1f704550c1629f844d09dd07de3a1871c828b0d44347834882273a1415c8e0c81530054315861f01523dbc63140a98a4202a2087c76b0f0d02a6378801504ea19ec198831d015a02a47d580151f8a1d92054c01504ea0cc47e2803317ba1d94019905b17b608345fc405f8fea1c5a00ac01519fa017c00a8cf680bf017c7b780150152061409a862b0c3e0b6461c810f20e219f40408145004e0804140866a821f017c315861f1ede005416c80a902921a1c2f085168153017c00a80a90de1005600a805f010200cc33e810f030a051400d8f1117da2f9c03e814702923dbc0198be117a240245e48bcd04c201640bf803703ee022437387f70de6044c5f841f7806608d411b902317bd043e02f803303ee005408790710d0a1a241a7805f01523dbc0198be11fee2f445eb817f064a0c145e680e7023a00cc7b78bd100b24102182c03317be2f84344814f1792095411b896683ef02a45f3410f80be00547b7862b0c3e0b7c3428689069e0b8a054c0a90c2e1a243439034815303c461d8f82802b)) (q (ReplayFast.packedGroup 6 0x44ee30882b0a273143c62e51378c0a0ac289ac7e91ed64262899c7e90f3a11b2898c64d09861aec7a846d58daa197a897c5730b9e16226c7c5770b2936166c78d84a25b3dac15a512b8a1e3442894c4e50816058a893c6370d2d449631e869ca247027420a4fbb82f23eea890c7550fd1447e3608f4497f7022c5fd8104a23b13ec2ab511b8d72385288cc64f05c220fa88bc10108d93d563268f549b1708241058d8aa22b426c15751138c9a3d92888c6bd06a1045608a81fa9e7f3cfc3db510f85f21a8419388118ee220426c7c2091b1d3dc61798f709ad708446b5510d8d620d42885cd630422359271cc213043638e2726c5070d2d37c66f88d4d042637aa6b8ce4d042635c23a1c6490e854426107820b1cad36961058da4a0bb1a4c82e51078a0e05b2882cce702151dae021876a97eb01245fa51039e520ed2880c42d076938fe71f820f1c7943fe3598c5aa1fb0d741f650fb8caa1aaa87cc1cd04011fde0bc87f6a1ef113c1b58632a1eb09940fd476b81ae01ba3a3c2290e8e1dac2f150f38982158a878c0f11f0143be214836b07dd43b629486b50976158a875ccaf21b143a63c187cf0b91439e1018023017d43963f487c30b0d19462f386510d51438e2ec8408a1c3111486fc65b0c6543562ea90d4a1bb01140384d4186ea3504234860d0c22163484d82b09a831e843d287c70eba350286dc5730b0d180e3018605210943662868568a0c319541869060a1af113477c84e8a1ab0dcc2de8586a1a706247e150d18b923ea434e50cf8c7a197a866c60d08ba1632865c16902ce012c04f50c98aee3d0269cc5951e82015469c50c789ea146426c50c585e6027412a50c387020e4c01650c185f20ca285cce771d0a171c747509583f23a3242ad05310552136325883f8d7a19b2415d0b910da20fc41590951bce216c42688550fd21e0485fc67710d1215627d84f510aa41cc42c474d8ca21d3285ec6c10bed42ee35e8764a17320c485bc6bd1c2b19343364db7810a020428384ec9b6738546db83f71b6538561fd83fd1c2941062839040a16b3f3c2ab50b38a16424a858c7a308c942be03f802100320204085816aa15b144c208488b8bb2222a847c501211d42ae17a8c4ea1530ac43ae87f30cc5429e2e88834a14b01fc00c80830046428e0f68256a14301fc0418254a13f131c23d509d8b12426e3e38758a0a70bbc829509985420ac26f3c2f100fe02046f34ee981fe05aa426c6411dd2198442685b9075e219284ac5d310d134962848d24906320c41745093810a01fc20850918ae61622847c08501021494276508d816a02cc042867b06420052819c4bb0ad9379e28681b502d1333627d84a70f321b443d18ccc9117174c4454831a06602d40118201107e02141788c5f066600540da83410d7a18d47ac88309bcb0f6c2e4483180fe008400c808300460204085816b09e6141c12a81e7211a223c40e88310202076c6ed8de50572379a846c2a1102e215442d8101056241d4845c4a9211310fc2335073810a02042819072a10b119c83fc2b120eb1d743d24c5f80fe008400c808118be058a839c44709dd419e03f808304ad419600c802303cd418635b86aca0bf0bbc03f80190106008c798905d98fa095a82cc7830f8e161a82bc5770c65415600c802303d91b5e36b8660a0a701fc0419066a0a30214040844d0a6613c236bc6d70fe5413e2948566a0830214040844d09dd40fe017806720aa1f6a81ac0ff056140ce01080b3023540c6177829706a540be6978464a05709e40e58202a04f09cc7c85025809e027a810c1d103a618ca80ec0e106820a72808c3ef07e6403e2828cc4a01b086c746424781b6091c04f50098c861a7a802c0e12003062405f4fff81c2062c05f4ffd831209d419b8316900f201c3f34ef59dea19827fcc5730b1936b61fd83f71b593fc68238ee68cdf0b8c3374fed805e3f9e1fd808a9fcb135c1f04fe180a2042a7edc27505393f467f7808a9f9f1ef43cc4be1807e2f827e1c08304f602fa7dcc27f04013ede380810498db05746364fb581f63e0429983189f5703ec7c04fa180b23ee27cfc05500593e562be86590c653be62128ef89f17063c13d83169ef312ec260839e9eef3d343b747fd8ffa0d327b8c513013a05b27b7c27506413cfe775869c9e4715c42c44f218f7a203a78ec6bd0d2d3c6628486969e27142423d4f118c9e3c3e35c866c9e1711ec3168f4099c713dc0808ce29e13111c3b14f03888e11ea69ec6351a793be61b183b49ddf1e1c3e94e0d813a09626a0c2b3074f183c2c6439d873a007c1d34d3d8d721a5a69dc04f081634e61ae839e9a6b3d4431085949a670a843ae82ae9a5f1e8c3cc4d2b8336159a694c51909ea155a693c503088e11f264cc5cf1931349622284bb08f9348e22384809a3b196c16c4d1b871e345e222847e9a2b1afc2b642bd85420be415e4d138f061f3c2e5435f8c5a16547a0805506be0e7a688c44508f9343e1ca85969a131afc34b4d01836a0d3267ec7b90aa933ce1c78f4099e315ec0164ceb8d1e17d2674c44519cf144423d44dd8a321372671c07900fa137c21f8cdf8f5a1e7c2334cdb8c7a198a66cc38b0829335613d831c99a71fa43314cd18d821a5a666c7eb08ce180c3314ccb82121202664c57b0af200b2663c4a71ee21192662c44d09d5) (q (ReplayFast.packedGroup 6 0x2d7c7d492a08f9342c43e44f738a263dca957c15304ad4ab679390da88cf04042334ee38eba3b8a955c4f709fe2d4a954c7870edd4a9e2b981df0b114a962868562a54718fc64b52a18bba190c34e529f887e40ba669c2a10e1e334a5a4c4f709fe13ec5a4529d89ee13ec5cd46038202180a94dc4a714694a660f09252a4af41dc92b5297885217d294ac50b0ac54a4e83f846ca52302c414e85f8a51f128c89f4fa58ae218fc7d24cf18b3216541cc8cf0a4eb176c93a528da1360ad283bd0770bf9421e84385fca517196416d52898ee240a2943c1d70b294a163178f40a0af196c82b52838ae619dc150864524e21d643a987c70c26116c7fc5121a2423b9a940c19b065549fe32486a8a1d3176c874527d8c8e16c48245277a2e249da93dc5db0be949e62668f64a4bf18fc92f52779a660fba93ac2850bf149ce0f0927185420aba8a5d14b0d0549be35c85f4a4db078415a52698b9e49b28b8c02b003e45c2699c0bd016249a25afc5750bba17224e7cd330d05269e4e785d70baa269a4e7c9cf0bb22d7a936c5d30ba2268a935c62309d549a614e9262a2e30dac1ae9170a4cf1f243e5875d0f46499c15951d1894e180e30191d0a4cf184423552658ba2173c5aa4f6d9eda197a931c4290bf549860ef8f22a4bf16c4330525d8eb61d743d186830c1211aa92dc5d521c944ee89d846a9a5f34bc236525986c610941f75257885217c292aca2105f22dda929c6770ae6173c928cf270b1144861509120a49f19dc2b985cf21d149362bb86570c65490e33d9242a49748243315249820e00b2923d245163e12dc49e5245896212d448652438ca618ca665c50f072e332a920c1470acd32a63598ca8a47f1ac48ea51ef85f247ba91ec027005208cc05e83f2a43302e405d92189dd33e04774523b831e0c7291cc029003e042a663c4a7198e199291bcfe11f0205aa91ac2a1056548ce1c59122a46304041584c698c6a31a27bac1011ee932462e78c90a45f0bb4655522d8c220aba915c64505f21a7a914c6410cc1489e1b583f2998f144c3f4879d198d489635f85f4a4471adc35452218f461f2290fc42904fa486290ec3f324370dac1ae8f4083a7074c0e28594a43308cc01583f2992718f42538c93218d47b68f6880ca42f0e2c86451d18cc61fa47b5879d23a148563088466a427448433251e38cea478a908c7e90cc146fe31e91bf0fa544de3c086d10fd23d3489b8660a41f10a487b83f2a41b34bc235520b9e9a0ad2904d12d0fd1431e21f90c6a40f11443195205822e114407e52038a32201a578c05503d9177e2df85de94072bd457890951405480600f81eca3ff1afc2b451fd8c2a1a5a8fdc4a708d947e614a82589e3b18d478e51f7817206e23ddc7bb0cc917362ba85dd0b991b5636a8464a3eb015420a51f3871a10528f8c75d056144d689a8ee6a3df32c477351ed8fd6410a8f5cf4d056147a60c280bea3cf0a5c85e51e5873210528f1c7810fd2410a8f0c6750f021fa486751df894a129c59651dd8d9e09628edc46d23b341d415a51d784fa17da8eac6490d59474e54f85dd1549344e33b85cf1a25474689d84669a2715cc68951cf8cea473631e8c96a08f411c332519b819e466a872c5b121c938fe06291769c7338e471f50958b7242520fac0cb03e93ed60cb8fb4860f099c18351a38b9e468a5fec07f17f9023601c808ca2bb016c8ae508b89ee422a870c63921c12fe60648bf8a00b09d4802504f8d6a413a26ec4f509b931360648c4c8fcb034c3f247e3805e1f8a84fc509213d464e20c9192a32306448c851238a26448a818c6c120613fe62e78ff8a3970be43504841832e21023edc0c30fb51efe01987be98ef01e433e807d1e6631da8dcc6b7237144fe358913ea14f176485346518d6619428e4c4bd18b9471e217827d017d471633a8782a38719d433c889ea383131c2b151bf8fd619828dec1b521b146ee29190f2a3730c3487d51b78b6a07742eb8f22a36b09cc10351b3804e006c0f64c258ca630928d8c1c3040946be31882daa35b0d048c751ab885e065c353853ea1eb070487a51a98a6633128d3c6b50d59469675f8ecb0b8e3a6a8d1c3771ff14686284847ca33f03842b2519d8cb6127416d4bfd81ae2ff28cdc3c50aa610ea8ccc44709d5465e3198361232b15fc0164f898c7a3e2434e519386ae0fdc1f05191884e139429f518f81c206e414e918d8a1a0bcc684518b84e6080a8c4c5d50b0d439631f857121ca19828c3c5d51ded46162b885b10cc21fa43e1870f0cfe161a8c1c51302d946068b184cea2ff1444240517d89ee10fc232517b866217f28b6c4f7087e45b28bcc69d1dda198a8bbc03717fd45d636082eca2e703fc6924fcf9f9e15628b8c1e70b2d45be2898412a2db1e74232516b8d661a5a8b4c0e72005459e0bb81a4a2cb349c1cf51638a2245428b0c511073d457e2828410a2bb01ec0e086c4a2b700dc062808aa2b314446884bfb806e03145fd51578c5a12028aac4cf22a7143c8a8c4450901453e2898480811b08ec04644698fde19921a1c79d08d10cf61a1833ca29b1bec3cb8438a2971d7415a51498cc2451e7b682b09f7b3ef400a51458bae078415a9143a136163a403c807208545062228f12a27f19247a841a9824a05cc0d4513d81521c326a3cd9f07fa351a844c4f72111) (ReplayFast.packedGroup 6 0x1e744f3917d13d14f6607980f50c654f5e05880bb037133662898cd8a7ab062418e53cfa79e39e41098d88a7a73e040b14a4b8a0e13a2524ca4b142216dc52449f5a4e227d2684c50d1a114f4622a84eaa79f08449e6c21b1af947b68f691248e7b1cf439153cb8122095295bc2f90f894aae95592b688bf18f477a845f23c520460f0881087cf0f9c78b498d88220f9e64183e71e3d22f645e84ab095e22ea45ec98d096e22f29e4d3c9095612bc48853c9961e12dc4964f0986ea4ab23b1cf090ec54f1e32b85aea1ab15cc86a47638a1a0e243b184830892105420681551e3e1592971c1e125c5088e11183d70b954f1617682daa78715cc2e4537f88524dfa9e0c4f9192d4efe13a831ea77b19d433b8b90a7770be419350e586da43929dcc5290ca14ede260856ca76b0b8c3364c678d6a319a9c2d38522f94ece2868d3ca763133468a53af8c9e49e29d6cfef011d4eae325927896a32d4427b84f916892d465ba84ff16a11abe29686ae997b1ad42868cbca753144423e53a78a32155a9d2c6c1069d3d5e1508f571fe14e8e0748768a7431b047a583529eaf128c7ab847c9de319dc27c8ef09eaf03fc7ab52dfa5be16228cac6570c6615f62be9194a73f0e2420653998bae4e629cec7970e594e6e2348588a733078436893758f0e3d3415a82af01fe183c9ba8480a72f128c6885283897a34424e7d283139d4e563a4876ca727175c2e789daa7231acc356538f8d66179c2fa538d8d661aaa234c7c708d143ee35990fa99a71904669538b8bae173c4da53898bde3d2c97a80bea70f0ddc1ba8afca70b48847fc53838d724dea94ed29d17014e0604c9182a6ff021405f5231854248c25bbc4fb09ea2dda9bec4bf1a214dee32684bf1ea14de62549377820248563688f570f3e48528a5c4fb0202452a9bac36d0b193cfe79f8556a6e713ec4d7537189ea1e023a5c1e10e960902848c1df21214ab633b92aca12349c484d9090a22b078488a9090a6df03740b6536d9ec23ddc158459f83f2167a9b5c5b31e454da684d858c88130f6c20451a381ba01ca4d3d269134d3c9e33b8f2723454d9e250842b0a7d4d960b381690096042a949c10125254d8e7a0805503cd4d863318eed0d3d4d7e2598b10a6bb176c28a927e917f067c45f5289833e4a24341535b8d720d42976c42707e146fe97691bea6b30f5c1b6840ca6af067c85a535586e210c42528f5f9ebe45f29a9c7ad0f3e45f29a8c61125e14d3e17a923ea69b4cac845c04f02d541fe080907f21154d2e2838d3ca6930dc48175347a1863d029a2c0551f0a0e7a9a1c5131a794d063c0880b0d394cfe33a8677178d4cf62268632a677109c1f7533989fa478a99bc10121151d062f685f48d9306fc3648741044d4cd64cf91cea66712bc30153318a2a1ab25b6c19f06552d265a48b6ca65f10fc1ed84a506e210c423284090f121e827a1cf430cc54cb699685d90ba226d2996cb430ba62672995c16702d6036404f5329933616dc4ec5327803a00ac1cf4b6d96da13f427a8b3a96db2cf427c8b6ca2db45b44cf50578c6e415a57ccaf909fa2c22649c3db19252e9633b8ba4a5e732943ae82af0c16181464b499fa5e617442e9899e93434c9c2e885d313414c9e5ac85d913914c8e2dc9322a63b4c744975325894e12ac257890a9dcb11943d287a30eba1fc477246d58c22181436a53238b862c32990c57b03cd4c7e028816aa3cb144c04c91e4a63b12a42568b24a6372e042588b12a6332e0425a893085770a8432082baa62f13ec27b8b98a62b13dc2e9929ea6270a2c193509593fa4254572492f9286244c252892ea623174c64b51fb89f647ea987c63d0c8218fc524530d87e2109c214927ea61706240b35309815602cc0dc8c5ea60f020403f816aa60b06e40b4530389fa13d448c4ba38cf219dc5d14ca58fe63292980c1051f5a0692778c7f90f523bc297fc63722d54bf61ca90e386ba0fba399c73321c54bee97d85d10ba626aa97dc9dd0bb22daa97cc4b50962245297bc4fd239d2da65b485d10ba626a25b4c9db0bb22da297ac1b1069d4bce4e085d9169d40d621e861120694bc60ed82aea5df144496ac44525a94bb62db904323c61f9c77592eb89a64a8281ad0350901482e0e481e68e97482c3a54ba58cea19e45d252e983b649c294fc679253d4b9e87289d4a5cb0d74783527f8d6249fa8f5d1eb0bfe182c85452e3a0864b8677b87e90c1e1d5296fc60522291e662ea8798a5bb482433252dba1363c8a96cc4fd09ea2d2a96bc4bf0e694b5625f847aa5a709cc2fb52d1a5a213e427a8b5aa5a32e6427e8b50a59f0ba41a652cd8cb215fc31952c98a1e02641cb8414a37b1b048de4b53a59213d427e8b52a59728d427a8a2ea5932d7427c8b9aa58f10c42aa52c589463172961c36d1de946fe2db91bf16bd4b0607f9098a3d7325c368860523d54afe31f8bb096cf18f431f8b66a51b4a347fc51978cae465a948c0bd2521204684e82b48a9f10a42fc454385f24afc2a785430652204435052bf85f23b9c8f787e70a8e3bac35052bd975a13f45b152bb80aa014424052b996e213e45a052b796ee13e45a352b58ba2173c59f52b387e23c1c21491e722e14ac636085f4935f26b427a89aea54f173c95346d38da61982940c5eb195d3bd62e78ef521b542c614292809f53))))) (q (q (q (ReplayFast.packedGroup 6 0x1c1c00a870d04ba3f5c19983570df2059c7fb8fb3051a03948ae87508ce71bcc178832303861be4132931d02ce1b1c19982e90ce60adc9d1531d8056009c33e8f811f6602ec98dccef002945e61b483eca17b013404f80db22c242f2867cf410c5a15e492484808eaf1d5c157506d99c217648e784ff09f22a0a7c2c26727453b7e29191fe974b09fc101471f850617c2183c0e9183a1c7c18349b788560ed2322ca590b6e2932089cedf009a26dc08981e70af63d0215ec64505792dde95b8b7688df2d242374b7796ee2e9497d9047156d3ca63138f40936f26dc08990c91dbe093498d4edf822616626c6c50708aa050c4dc89c3a67613ba4dcc507149613ac1f781431e5126de08985791e8112360a084ea88df29445268a5514a6296c9978a4e88cb16e44ca41138226363c23286bf20da09342fe44658226363c027807f0c6e26dc11a846f091a013c4e1839f012626dc11a81131b1e18dc0f38027038e070c4dc829d0bf217f42ed86851a76013c1b6876b00fe195c8cb843d093211345d28465151a24bc98e446588ca4c944f4c63d19b61f9c775869f05ea0b7c4f490ce88cb4adc23282ed279d270e4db82350226363c0278f84936f044c6c7804f00fe18dc23793fd136e12362888395070e409405680b101b64fb42fe8027038e1a1434792fd091a3e049958473232d26de23793fd0226363c027863703ce00ac1cf809313720a744db49b99b1e070c2bb85eb278d26de02781e70386075c1b6876b0bf217f42ed8685280210f424a844d137245e44db89c31b1a3b7a8bccec90c7a198c8bc880e9373277c4dc92b716ee3b92a00c04f03ce071c013807f232d4ff60898d8f009e01fc0f193fd070e4fb29fec09d009e2faa237c1131b1e013c03f8637099e0e5423793fd204a036c2fe868503ce009c0e39196a7fb133c23783870226363c027824d27fa17e29ffc659139618ca9eed3dd14b94ff66c7824d0bfa1a142f5857703c618dc3b5807f0cae00b431982ed05520804722506d8bfa41dc83650cf8c7a198c40787e90a2a1e747bd90cf14a245f42e18abc93d318f4331880f0fce14547758f7b13d14f8e2e185b914d54a8e992892e964f2c4c59b8b35164e13ec33b85d325462ce2884c19f2051433e86793e29b1336246b691091c914fe62238a4aa7e7076c10e5325a64a2a142588a62a63b4c5c94ed02f178f174c5594465974a2ddc2328bc7263a2e4a232c66508ca1fa25bbcb77253911963ce84650f02174c5c853ef815e02b418e531d8ba640ba089c04f02264c7406d809f053a0e1405e83b493af170c4eb53618cb6481a4ebc5bb13ad4ca699489dea63b044c2fc804f22c2027c1c2931ba20217e2868c9db101d3b0e9878c9693970a9c76149b79332272c25289b693b725d42ee897687f325ec1fc8af513b617744eb43f98cea3e244ed89a913ae29244e58b690aea190c1fc90d0a2f31fa43ce897126e6146423289aca2c302bc05885f09ef711345254ec9917a24ba4e1c9cb0a32270a6c4d3f31b113b0e154802c8227044c12681e31d8539f62f885f89b1b363473e821b1b05363610882131b193b0e176876b0bf23914734c281040539169e793ee978b3dec00a4af3a636241c25a8b0895d318f49b04a498d3a190c557480f8c7a45e21fcc80f0f7a3bac27e855507f21fe2089c09d009e01fc0898d3b06ba144497e8f07084e111c2758143005a28f62bd859482270bcc3b5863702263424501c2ed0de11236288844709de053c693411395e60a445748387009e02748b0876b00fe111450184a308f2123417685950c5e18842bd820326be0ed424980bb27ae0b6c18e8113147a39a434d8a48947b3a2c1068e648227292c0898a3d1d923b0c2a68e44940716544f2c57b27d9123628a8ae9088a2bcc1488387009e02748b0876b00fe128c23c848f091a0bb42ca862f0af6080c16d831926be39a40898a4913ca4ff450149e593ca4f72524ce5f041a3a024f2c63d0cc61f9c3f88eeb0f7a472c46489e513d6278c0cf84fd2639044e01680fd02862e945a98a4902262f149878c970b8a16e45e14e699d1e0834734535f9d1a36541058e6695e7013c04e91610bf128f651e8af302254c76218855895cf1454525492fa63a24bc9af8b7e95cb2b9c2ee8ae49737064c18e4af5a0863e243f887bd19c2474c27e93f90aa92bce5da8b5d07b62e6a574c04f013a2b361cf85790b291b6633a93ff15ea2ba45798acd254213f42e886d8a7ff3e2452d93fd8bba29629fdd043100e1f9c17c8eeb13e24a844f751d3a3a62a829fcc6750c7a328c67084310ba229b2670cce114f94fde55985dd155d4fd627d84fd168d4cbe2e8932ea7e708541048d7ca2c30bcc31b93f304a617cc2ca86270af2458434b53f384fa074e0e98232a7e3196c22882a90c6527a64f4869ca7df3654751820f1d194fb6288844b005a041c23e53e5a64a4c8a98dc4a714cd2f1659c85bb178944ce331913326454ade9f292b726354fae9f58a8c93d348ac4f5851913d14fae53f837114dd4fa604e90aca7cf196c31882d6a7cb2ce45c984a5176d4ade25584a7164d433e95b90cea7c7294486787e90f3a45f45294d899cf244246c453e185560d829efc05302154f7617c89f2a7b72a3454c8a7f15464d54537480d94a613e452747618ec2203295bd2b70fd2) (ReplayFast.packedGroup 6 0x4fe48b8802d0af6165c0eb92dc8a9f19d40a6836d15ea25e45b48cfd14de2a8c53f84310e6613f41eb87810a9e4fe267ec67519c32acc5518a7f15320f6c3994af5829a19d467e8a4927f214544078af508ca333667091d30bb213f48e64a49999a4f8c57a8a4913422a845488a9f237e299a524ca490a3229d2666c46519993dfe2ec85d3159533f6031814d178f4bf45bfc42925211cce5378a7f0862176427e87329493176499c46458cae481a2a7c51519f90d7e0c493ef037105360a68ab706be053499f8637149243246c7836d0732321c70781e7004625e4322854e94930d7c0a6933f133e044c4bc8a4908260f5c5bf4a4983b60db499f8a4896ff2a3455184fb16bb2acc2e987f90f6a2d7c5574a49951a2a8c27d8a49245a4a72524c75d178e1a0a2a7ca8d262e4a7421f8a9886bf053455b814d267e2da45ae8781101634ec2a7835f16fe292c28a93f714912e06347816c96ff3e145aecb5d16fe13f45a24b5d89f613fc5ad454fa2e23c1c0318f89267608bc2a749e9815602cc98249d7a7ea2e0427f8b5c87f3021485e414d87f2267c089814d1a763dfc20846d98b86266a0a6c14d0db20fe40a6811312f6133c4eb414d87f2018c31b814d2192363c2bb8d3b0732321c70781e70046070c7bf93c70bb62ba417a801506da195c8cb849913d13dfe6c78d3b21920e640f380231c1e321c31b906f0c8b19f4322454f86be292c2a78f88829b0fe40a68515101e176c2fc414d829a3be47bd414d8c7a0fe44cf811320de10440a64ee98d1e17da4ebcea51bb208ec11b8e711efe3a7a0a6c3f9133e044c2fe8b490d1e05344eb80b9017639f24ebc9d70b323d04643857b1f024c7c0f349d786da3cec774913288cb275c232506fa2e2153c1f94f298cfa47b2666cf2912e1156627d8558964f02ac05a829c93b70fbc2bc8d3887f3018c117899f022618dc1fc8b272192363c1c28399190e383c0f3802313b61042593c3f9133e044c77c841095cb16e44f74a5f85da0b5a4fac97b03b627d24edc3f319de1916226919688df03840dc43f980c608bc61e8285133e044c69d8f890f0a11bc1af8ceb07f2066c32292fb06561dbc3b887eb194a198c9fa92be8c8b41bc66d43f982d205b407880ff1f02292c28a864507f21b6699485c3164d0fe61fc81db25b9191633a8af5101e4c8c67089db23a61764666446f80c634ec3c2822f1f1230f44cf811314be336c3f887bd06be33ac322819b08de292c28a880f0db22b9488e93228c8b297c0b4816d01e23e0452585150c8a1b628f6c9cb1f7d437e0a193d09f7f113486f4305860a13b27c4d17107dd08be05e822e9d934adc9f291ed1f1134ee86493451b1d2dde0248070829b05345bb499f933e3b220a6cd3b1f0a2bd434d814c9f0b2da454693eb253e2a62764c68d0bf9388e2dc8b20987b02e47df499f80c6144c288868d133e17d43c293452191267e031868d1b1e17d43c2d161186508be058829c80c7044c31b82f10d82018c28681b51a1205a40b6822f203630f2031c6c105e2044c31b80630a221a5c33e899f052e1e146fa499f8d8218dc17885110d2e08bc0d881ab00e6267c3794bf9a2e20fca4cfc6c105263f1400a937f0be91b9e01d8bf8845f18dc17886970c4e4acc4cf859680c71b0417881130c6e08bc03186970cfa1b9c14b878504aa005490c923d246d1b9e4cf84cf1c46033438e87070dce3b2411b87031eff07141184e238cfa3f146facf330029267e178816902da4c743ea4063845e0bc40898063052e078c12a823302b309f48f340638d82018c2fe414d933e3e22031cf7f045e03340a6815903560d0419b92a30646321c83584cf00c60adc6fa4e0f8c5e071c9b14df59c463a646fa8f851d59018e7e9811b1b26388c7448e991bea3ab4707811f00c53dfe11786c105e2044c99a829703c63dfc12a53a3831e3e0299ac22f190e3f842838513045e1b040898163190e3e0405d80b90bea17c4864932b80aa2faa643c027190d398e02a8f40845f1b0417881130c6e41f473186970c4e165c95981b1099e01cc38e86e70dee3b2411d82390e0e1c0c149822ea56705a40b68081263a03c480d8053002a42f61ae802c9cc742f40d884f302260bc483e8d8f1cc64adc4978ec92792174c9f291e29cc74acc03984cf1d8a398c10c8d92a5671b048aec3410bf93e264d091e2933f3e2428c899f23c534ee69d89a123c22a8a69dd15d1a762a628f6c4a7265a478a8aec8070a324cd285ec1132562363c28985070d8216542cc85fd0af23cec149839f0be202ec02993d2a0fb0a5c12c501991d20a3625388e48227044c360863705e20a3428886970ed61bc48bd86c10c6e0bc42888697002a3fde1eb873e9a7714649ed428d82260a3469d85130b32013c5664fb38d820a5c1298f7f8ece0d3a794c9db12de14648f64d3b8d820bc43b586370d2e189c37885971a76005419886f3a0321c1a146c11305e21dac31b828d0a1a34243798f288ea3171c114428d809a044c360876b051a1bcc289839f005619cc0f346f39a761b0417886370d2e1bc48bd8014851b044c36082f10c6e432414681610d2e133c7f0802901de3dfa146d0c902261b043b5828d0a2642f4339c2970bf90a3683e804d0d820bc419186370d2e19f438586f10e061bcc01f867303ce08d404e82972566)) (q (ReplayFast.packedGroup 6 0x52c17981130c6e0e1c07b85639a1219f495990371e0e005207bc56300c6052c17980892612044c28883870efe0e6c016810702d603dc17687c5017a0a4412a82f70bf11f1691d820305a9158e031814b05e6022498482e50296044c179877f16ee1bc43e282550ac609623e2c5110c6e052c17983870736044c3bf802d020e05ac0b6818500c60a448c7477f8af6078c2ca42a3a0e2101c2d7408982960bcc08980891b1e15dc0f182a304aa101c83893c6880f17ac11942a38112101c2898d8f02960bcc03181130c6e0a4439882ed0b921bc415180bb231d101e0a580891b1e07945f590c88113052c1798063022618dc17680890a26101c0f285c900e21bc468481e305e64f5c3bf82a383c6079428986370522463c0c593e922460fe41c290df07e5022603182ed02960bcc08986370546101c0f281e30b9201c43788d090d2e4f5c044877f84aa08cc39ec0af23ed1cce0c28f808113052c179863703ca01c43788d09046a044c12290270be6276c04445c982da05a40788fe08113133c044892f27924f948d242a380c60bb40a582f302261a3428684cf0b9207940f180710546409c9518e891b26084c76240899d323af47448dcf1b263b1c13281c10b8e022236cc08102c51b560c481628b930bcc2034563a0d608cc13e85f8880f28f40c142a384aa475c119423184ae09642cb82910af608ca115c65b18c906b67388da704163a4a0c1c25704b20a44119414da6a6431a0a5c14b219205346c7805500c618dc64381e71c1e008c1518406829b052c8648d8f029a267c03181130c6e128c9a292a30d7e060c2b685fd20ee1a240d6918e83071afc684867d131a158a0a5c1830d7e0534251899f0b9208c455b863703061afc0a684a3133e052c118822a8b9342cc1ffc56d0367158c0d981ad1e3508c631b81830d7e0534251899f00c6044c1188f0d1e2e15b41c28d33035a33bc83b918f0bf908c631b8063029a128c0c182310b921afc1ff463b8a2a34ac19445c99a120a8c3148f12829719f468485230296153a118c231030618dc35f80631e82189c1ff8d088297052c2b3454f8a463312118d345029a018c08988bd05da16542bd823127c6399c6e882391d35060e0c1814d0946267c2a7899f029a060c49784a3264a153e1ca8c5c830705340c18ab708cb4be45524183829a128c4cf818308ca3c0c95144658cea018c524818300c605349929073070e0e6c5e393f90a2a119425189e488cb01c4176867d0c6e165470781e703863efc23293fb279e0a148878ae488cb425425884b511e9060e0a684a3133e119462e818288cb1194031868f07fd1196031814d133e044c0c1839b070e128c2a7808113ca11922a7c16927ae0ed2232c595190e3e0405c80bb187a39f2151cb771405060e5a48ec90e6625e20a6c99f00c6044c0a686bf030642cc78b90771a6632bc76f8c828307060c6c790c900aa15dc31b814d133e044c9a28c8703ce383c01181c305461a24203c445232d0a8e684861f20724acc94085ae830718dc0a686bf133e018c08981831e1a3c5c1c28d33190633bc684852305450ffe1e58cea854747fc0a59010830705340c189df25f61afc0319277156e31cc15143cb8f0a17f2151ca8115622a6c31f93c0845708ac4bc418380c6053435f9277030625e4639822b953229fc27c854e8307018c0a686bf24ee060c22b8541045631cc1518cdb0fe61dc43f787390fd23dac3a4863d199a4f8c145931320520bf40ed924b055e090c11082a5018a00dc094930085473dfc40691ce8457434428a93f912ee25bc4b5897512d217448df4183829a1afc031818324ee31ca0c1c22b00c605342a082a307960ffc31e86630fe61dc43f787390fd21d248368ccd27c6203c3e281db051640a48e78183249608841218129080e38fa1ffcf7f0c76473a1e5c96d12d60dc44b4422b84560a8e5a88f848457053403193e30d7e49dc63985410c7a198c3f987710fde1ce43f487d10e920a8c23283cb0d0241b414581db20524c4c12182210456492c9098175018a04a4307917707fe1722151c63d0cc61fa43ce896d22fa25ba115c68120861fcc3b887ef0e721fa47b587490c7a492c15782a3051640a49898243044208fc0ba82fb018a08ac094873d03490f2e8f085d919b61fa47b583cb14e51196232863b94a213fc527446599b61fa47b591e10bb22b1c1e5c6d525e10536232814d133e044c1e58415156e4bec4ef863b0efe111c2408f410b320424990463b93561b644e684fd208d0f2e2328063029a267c1b6839507962adc1ca92fb07360e1c31b877f0cfa41cc2238bc709de050c016857b0b2a072431d86630fd23dac32d89f493bf19dc55a477f96a6076c97943cb93be26ac36c89cd1336199421887ef0efe0f2c03288c688cb053431b84652192363c1b683950736321c70781e700462d7433e8447232d2d7633a8b5d19c225e25aec6750c7a2d746668c9719fb2dfc54884f914ed33362ec85d314f92dfe27a84fd14e92d764bb896b12e2174497b4465829a267c089846515eb0e5420a44658cea018c2328a4992f22da452e8aa314fe23c427e92888e674b442a7c675156629fc54c83db16b911960a68063149211942a793f90a2a203c33a8ccc8a9f2dfc7c44465933e153c0a68a49088e1204084810701fe41cc23290d10a2a) (ReplayFast.packedGroup 6 0x2f4e33e8a96979314cc5e94b1187820f1c9948d1e95e7130463347558eaa183c2c5492b8baa465a488c6411fe649c222cc1df03b627121ffc58b071b183c15742ad96220ab40958c9f055a2c4449584af096a04b409580ff071a244422c86370c72077c5bc438d855a2c4449584af096e12d4096812b02424bfc07f86370c6a18e45f18bcf05da0ba40c383ff16122de40ef8bd903d2045c31c863716f2077c1d783a907562dec1c6863f0ae2461c59e492b820218e431a8a8c9223033465b44598c6a4cd41ffc1b502960d245ea42ad855a18d447842ad96224cc422c84a325fe18e40ef8691055a0db4488892b075e241c25883ff1cb9244631c8bc90b9e24b2156c63903be2444495863f055a18447fa4911894618e41d789070962249c8c289310c7a3bd449644598956118c9988b1108b22bcc31e8ef5122111669988b112672116423182ad075e4c0299cc4a316221a4468a8635036a4cd61768d0aa66318dc4754af3894618e45799185122939fe2eb8e7ea30b1a4463342ad8ae218fc33091850fd20ab43e1858aa6530154376531f9fde456a98bc17f22d1364e0678d92a55b173c9564c5d8c8231728efc53b21fd2c2e58f91df16151bb631b86390dd94c1e29390f2a60b2dec25a892aa603129c257893ea5ff03fc3488693260d0ffe348868b07fd2e0e5a985f496232c445c185b50b7e170497f83af0c6a04044a852ff8c6a04044894b8d8bd617da5c1cb110c6e18d45c184ad0956252a5c1cb110c6e18d45c1810112952e0e5888637095e243458884af0b7218dc1d78946962318dc31a863916222e1c2dc85c317052c4631a86390b6a16fc2e08b8d075e2c425c1c6370c722c2c1d78b82a5fb196416f4647894212f4880459f8c8e167a8dac281236a17da7acc63905e63d621b4c36909c60fca73fc1e1232d397672e84ab1cfd2f9e00e8be6a4ef49dc68852f983be465a97bc1d71ded4b8e287839508f539fe23d892695032a040164b53885e2d4a72ec4ab088a249a729c6530a7a1ab26c2ce531b0a35da729ce53041e082c72e4e539ca6085473f43358cd20cd20d3c54d034d4b8631e85d725c54b7e31c867d0a061a5a95fc51922494ade073817326014a7e34a8254a1bf144486f49e58086279294ec1df12e54a4698d835d00294a066928509097649de029847a81eb03c407a84ea9c3f01ec03c8e1e8df705d406986fa84fb09f41194e579cae399c75182091d19395e72b8217041a39e272bce570422392291bc6b716a21ab2903c50f090547e635d84c91ea147de0ef81db12c147b6023920a915322a40f088368597081c10182cb03994786076813ca3af0bc40b450fd884e139487e51d5805e019a6eec3d709d1353600d91d49037377440d8d4c83df0154016838703dd475601483a0a3a700ac01493e0a3a31df43774bf1808e3d040f6427981a62fc20e5c1cb04f208028e6c0ef1876046a8dfc045021546a65d38b83094e2ee22aad16d09de13ac2cb842386ba4cea15fc423083a155202dc05900b60afa140c281040d466628191a8a32f465c30092dea32f4b843304bc98c7e2f228bbc419086d07be02a81ee9a7734ec4d485b90b8626941d7898a9a774e0c9ad898b0b7617044d28d3b134545c628486bf238145be31f85dd0d3945b631684eb09de0dac99d51338cfa4d2a887c42707d943b631886250941437e225847aa1b70bbc14b93a4871b32fc8629123013a0bcc1c68259038a00b2868c5331ef542d689f84a30f0242d43b68515269e0ca2867c1cd0409431e0c091688a97152c0bb81f4865f0cec1978696a17b118c1bd4ddd8252048c6ee50958a064662843c30d05d141be17a9330a0db13ec8e84fc989fa1e027dfc0d506553d162888f448ce71b043394f3d80c60e823b0d22b0ec23cf27ddc11f023a359a7c2c62f0c420b6a7bed1570b2d3cee1c790c89e0740841194edf813a45ba764c5cf27853af6287939e9d3319ec97f4e7d8d7217f25fec5cf21b5031e0cb8bfc811b031c04646a98d621aa22a7c5010a9d373e28390de93bf19d44ef4cbb8d6632ea3fec2f10ff9002e20f800a9b270ef401a80669aaf01e47dd428f852a0a3c05f4d338d6a14a42b44d2b89f21b42670c50921d92be635a850115f11aa632486a90506475265acf3b27bd32c6022806e98cb14bc2b44c5d996219825e3c5ed19692d761f484e88a5b14b487f4b5384ee3ffa5a8c311061e02fa0dbc1b7069d2be6292856895eb421c2fa46a18a321a82572c09123f127a6040807f13d12b3603f808508252b1e08b8f7c956b045c16d4a8193964d82527c6311a3929262f585f893eb0a042fb49e581ae027a4edc579070e3d024cfc4f709fe221a4c6cacd0b3124be27b929e904702d4016481b825204746ab47c58f8a12c425a881a8f8b208c25b887c8b533f1400a45638c5e188416c42318b5218ca0a5c2f1036a31e2089c7e922da4cb207bc1970639022657c84fb09fe2bf2031c1130112144457a808901ee43241c3851102960bcc08986370ac6052c07b8d8f03c60224864839b070e1444179806302264c24118847927d908c6179816b02da06140dc82990bf2101c12a40f782960bcc03181130c6e03dc11881e505da1f1468480710de1203666a81891f911f160a5811305e603dc11881e300c6022498481e50a22433a07bc0890a22))) (q (q (ReplayFast.packedGroup 6 0x10d41fa8f3509a2147a15cc0cb025e019a0fdc2690ea10036135800c822b03841ef400f86ce0ed2006c17f00b20ae40068fe30d96402c00881fa801b003400781149c7307ec7d787f69c5b037c05f4dfb82ea09840f94df980f6099c7f14def86c23e7a6f5c189231d36c606a843a8e8f09a43a34369884e0da26d7c3cf1f1936b62728f329b0b1ecc3ca4d3185e602440b64d1fa6263ddc9784d1d8d662f1c2fd4b118cee2c4267fc5d70baa26aa323c4450c8d33e625784b516f1326e52b82f913d9325652c82f913dd124624884870c6530d69ee8ab6984f3b9c5224c1f8a6a123260dc5490062106c6234c1193963472605c119180f196c250448d8a0e12325f4c6b31ca52c4633c8a968e5736b46fc42ad855a37ec1fe8db0855b10141fb8dae848b0a5c1228df10c6a0a5c1768be916221a4431b8639052e323c61a806119560ab4681872b069230446058d0b19fe10542c28405167e040448e42ad855a2fa668f8639237d2c4612282971be2347c31c91bf052e066c12286910d260a6464d8be88c330ab46814245848a18d414b82ed1b09091630c8b11052e091460847e388520fba122cc071622307c1228def0c6e41543f18d1f05320a4414b8235184e306c2028c0b8c6a302a60dc0cf0c6a18e481f87db0dde0bb47f08c1a984f033c31b86350c7201541d283f5207e1f6c37782ed27be306e6988797023e10dc629841707bd3056061903e982318d41768c10980f0a5c6034c0b85da33e2603c63505da33fa588c24d052e2c4465b4c038d1617d238cc3f71de2171c3c7871907c51f8e14882970fc6032c0618c8520b6300a3f1c619180e347c14b82351836305c3f18c951c8e30523f1c635052e37ac31b805503da070c68f82971c7208d43f18c0b0426308a60fc297182d301e6038c1b852e093460bc635245d301e14b8e2d006a0db468f86910d26105475e8c1b180e0ef41228e391bde019c37187970fca307c613842f1de2305c1f684e502d13bc61fb9176984f309c20e933b086e0fdc60b4ebd9a3e0a5c11a86190c6a48bc723c7e31c7318e40948fe11a6138b631a8deb85da323a68fcd1f052e18d41768637236632ac6c2c2191a1534c631a82ed1869311e0678c46855b0ab461a4d1f852e0a6400d8be897df1ca48b34be980d637c2588c635043248ba376d063086d18663768d851a622fa41db86930d1617d45f78d1f162237ac30c82569a430bb468e46ed9a620edc34982911a421bb46f5801d00aa08cc12b4d3197d238b41e08d309c5b2fa46c28bee9be318d41768be29bdf00ac00f905c9b0b0edc7824be9876e2fa41dd83bd1e0a2fda5f4c3b71b0a1dac6f58d21078e2fa26f5c04f0dd936161db86910c6e1a4c31c82911bd60e746c2841104ae0d741d1801d0465186630c861506b61bb4880801d054537ae1db8d21078e3c145f44d858d2218dc31c839d00aa10441ae83a29af74d7c6bd8213041a35b26bdce49043235f26bcce392216359a6b4c20d042635e26b1ccdf1ac338b41098d6099bf08641068d62933f10fc66f84d8916314fc18280be912f37c444b8d51041e37ba44bcdeb0422352a10bcd85042e391c6b4487d84060b7a43cc2f913c5085e6c28217043208346bd487581be3e32416c5d11de11f7e2e785d710691b6633a867711610ca6194808500fe008400c8081105a13cc36c937f02c6042c75e93a511111b66416832900fe020436c87df26c621e23efc4f909ea21d4859887c8db320b419487df0cba009401080190b7a1b640859353112e222422284bb19c23cf47894897a166468445184f5112d20b640b87df273e0ca44168511094612d468a885a90c301fc040851123ad20b6194807f0102058c9cf882d23420ca43ef80ff266a267a416d39f06521f7c03f808102c64cd407f882d10c14e962638d14905b16f441685d723d520b63ef8085105a3af44cfc99f23d54e7e194807f00420064040810b02c546862878395159942ae2868616a083216442883db10d135ae33c8858911335ac44484f5110d35ae27c84fd11290ca605980ab065206e482980230032079c3ef8d6b0b7e21826b5cd8f0fbe16e4432487f80fe020c604484b898e4682194c3290fbe212c2e187df0b7e21fa425c329075e35aa194c6bf016e0064011832920a620ac42581e71b1e2bd2425c6370d7e19ec830855b067e17f2194d39f033641043b6884b21560ca2820d0b30a1a18dc9cf861705e6267c0ab90bf20821e046928882a73f18dc05980b7016a009418e931b231e0f924cfc88b214e34ea441c99f111e13e4441537f80fe02049b1c16326a741cc010801902151b6603f86d88fbf1f7c436534f871e4722881c08500fe0e2c20743058cfa02dc059808501020c123efc0250042006401187df26b6440a3efd34f015600640599353037201fc040816300424d843ef84bf02154d86346868f13d137ae109821b1bd54d4e88c883110994d3e898886ca69714345794df3823e37ca99cc2e32235391e109821b0432391a99ac2f318bd4cc635c8af4a65302d4059882b062d35ae43285b510c135a66b58d68a5ff02d405b85f0a5f332841d24f0f8c963c3a904c5bf03be482482151f1805600a415551978a220bc474c51578a1e0e548ab8d0ea123173c848518597fa3bd43e5860523e13fd63408e5d8b7e4be230bc67b0c2d) (ReplayFast.packedGroup 6 0x359c1058e3c87db13441f654358ba24122695c6791a5549761509434a38311e49ef508b8a1247026c0c2151b012ee6029908a966749745dc85c1166549762dd85b51659483613d941c9e174974158860b0c224832265c38f09963d443468f0aa8a31a048ed544f8c724f642398f62a89b15ec0e18594a8970c545f4509ba1362d4472a544997fa511e7778ec8a3d30bcc1295179810247a270bc68d0be936ee179825897e32fc46d24d8580ee01f46dd44e389c6109c8bc45e5a882361420e82630bc92a061ed899e8907131c28484828897112c240422b84562a025f8c3cf03862fc40e194469c2719f4319845508a600b25f8c04703da15dc5f84db39b66384c6da84051c2d4eb69d6878ea88f462ca22ce690bf13f9e01b8fe6a88700549ff5441883a10ea114c1c104ca08a26f9cdf31b21471e04191c6984318e46104eed9dce3bb49154f15936e3c525c9cb9309522edaa1fc6ab16a61ab2a1ec163220e06329a3d3470efe430aa1dc191084e3e0c0148ceea727189431785ae977b4e4c4e885d317794b6e2da92daa8731a3c6c7824b0bf950de28a8efaa6ab14649aa54358c82452262dc65306b6316c1da487990f229c2a19c5bd255950c631f85b90cc141be3dc876d033e3d848378556a60310a4980504f8ca614a4356904f285f06245eb542d8a56302a5f2c31d04ea2f92a15c28306394d1e7a08cc903ca1662920c77f268d3f2e7e58726982302d44e58c109f973f745e64c118cb63f2c6085009897649046924e019dd640226f1cde31f763802a14c62f279d509e34a916d0b2d466629991990ca61ab40c78bd684d709ac1338e76a84b0bb49e75423a0ea0aca64dcc9b155949062a7852324815076312861d0c5618c47814c5b8a76316a151c62f0c4a18ac318902105454fd60b8941c9f5b00d47d6509782e6425a4cfc4f7133d4bd617892f49b1b009c6c64ae585e22b923b1c4c70ec54036107900ca50314249fa4e758d8239d28eac0c323a90f7614b83dc9a3712f468d4fa7888a4a020c6c18d1f4d4e26360938888bf173c22f49cf8cea273a65dc50d197519be35c866e9e4f17547934d8d80363632183c17b060d4ace34492b2a22b174c88a474b8bae1d2a9aac4fb26a941f6177907ca76f142c9db53738a824dca997c4f7265d50863598740a59b0a9c966436586b60d94240541f8d8241da7b1c0511ec5507606281a48ff708dc3fd541b809e0d7420583a08673063c7e1432d865a0ce28d7c623235d506608481070af9505e1c5840ca52b1afc94a427f84fe081aa0ac4bf2781504e29990d6a8230e544ed8f410c5a15ec8bf8ccb2491401e35b9006a81f080c8138a3ca81b1b04a05c29b0bf950262f391b8a80f465c0315405838a09f287fc53721fd500e14b908320f9500628891c8a7fb0bc436092dea7f70bcc69e52a9a36e4aa48144e0d85e6383288ec19f095244720eac1fd03a94fd6264847ca7b71b0c9ed4f4f8a1a3d3a9a4c4ff26914fae3298cbca54b1afc9524d718c7235c29f1c6bf0a1615a29f0c395219148be17786c1245d2e0e5c185fca7bb143c23d4e4d8cfa39329edc50d0ad94f460af8414a79f0b6416d827f1d794f0e71d8e09024635f28c4c5712311401e80386aca7831114688847b274b014c1ad83a0a73f1904824421f8e6e087a9bcc1df0b11474601d837b23a2022a2c4c7830d061f1c3ae8588a6c7175c0f087c31ed616261c68588a3570d44470501f89f64de2668cf4b0d823162071c42f05061a9c8d5819726c64e7c178816d203e33440408f4b0c7203c48df80e299a30a0c0cb86a723564d8c9cf82f102da406c66852c789fa4b1a9cfc2830d4e03da9c6c6a7085e1c7a9bfc17303494d8e8eb831ca357141c28691aaa03f1a9c0cb82831826020418e91d71bce141c80f535f8c5e0aa415393469e13173c784509b96a22fa45e3504d87161662803c6b7069a0d2c5a986aa9fcb109c9804d999b320fec6cb4e139b66384a5ebcbd70d593eb61df854b8a96401c15c4f3f825609e47d68be09e33107c7f24ef382d2012c0b34e9780a241322c3c6d10c0e161a74ac6b90ec93a462ea85d1177d39d617792de965f16fc5974e6fa63618ca72ac6532719394628c8f3e9b57077c84d82b49947129c6514da5808e01c26c3c6bf1de535c635f8f189ad317542e78b4e9ac3358474b8e75041636aa6b0cd691b0e086472a4cdf9b4a337c6b08d7f0a9a35c26bfce51042635d266fccdf043208346c1854d1afd36966d28e371ce615347374da59b4a3a441058e3d0a9a3a52748cd670a9a36a26d2cda51d2146261bb9188a6a70e5c8a74ef78c0e3bda982c2f302cd426e84d858aa6030d741f952e3a6024c1248dc9171236129c4914d018d860bc4680522f852e0d2a8b3c44525c5442e1c49206a0c718846794f259e4a4ba282ec36d224540fe1c1917ea00318bc31082d69fa70a0c8004fafa23e0a727cfc0db009a027c289911f20b53dde1e993ec9e7b232447982f911bd3166178834e87c3011462c4007883603241fd84d7027a1c847ea810f0dd60f84003808a97031a345c046d5831e1b5262bc0d318ad3c4e2078f330a0a10526f7c1c31bdd072e0e58fd304ad3af60e6820290830c8c42045ad87e60fbc28284ea8b4716942d686328463168c1184e47804e08ca3a8c7971b61147e2918f8087bf)) (q (ReplayFast.packedGroup 6 0xbc4a24934d204a02b47c043979a4e122c07b86c1211e4fe41ae867d0c72111c966865906520e5c2fa89cb0b42384a847d25927f139be7a585fc88fb18e4319868708f9385e31c867d088e18ca595d13d0de52bfe93b802c95d30c4c05f4603869230222d2c68b0bf903de1d780f6859f0b3c8478b2a8b471444316941908f90d0e2ea8a9c81ef168c2d583430b46176c07b85e7165e19741768ae905ea111419483b105aa400424985111cdd168e9e383430762197419482ed0c0607fc2d189cb07661114288810919d612045dc804f02da45e407085f88b47197417683430762180c34c84450c7203dc2d1863907661694248931b0de24fbc03945a39a0a168a301c65927262bfc16d8117235d0d0e70b80f7271e2cbc31e946528c6180c1a18a9ca78f4e3c597519d89ee13ec5485125848a30f2875d0050bf142a686e86f09c2f48942f585e90bb64ee435f80f70652385c28a852b0a46203c05f90a907cf17f406d83e69c2f43ac9124aff8cb24e4c18ec49305b50b3e84785d115fd03de251865d224a2c2c167831d0bce17ac2d582ed01ee50b218ec3b1088a0ca4176831d0b4a385c737c63908fa49dc86e86f127fd0c769c9919c859f449458584450c72128c32c83290ca2302c250811707660ec416791af0bd6168418e931b27fe0b462889276859f196416782d10b4a39ba8d7c44506524f1c2be8e1724ed2c2e32e85c30b7e2c2a892c4a328ce44947d3914107620e82892c5c328ae4ee459784a328ce1afc32e832905da48942ed85e90bd64f248d785150a56449405f880b170617f42b6829909e649a43c0542d893a0b528d7c5eb0bd20ca48cf80bf023250b42d591aea33f1afc8cf85fc965f170c59754678d7e0ca4a2ed295170640ca854d45d21513d0e31e84f50a323d0aa32ca870b7a298aa31c8e10b7a23aaa30cfa709765182a2ed45d25564ccaa30c3a1228143ae2f585e90d7e0ca4875545f9ec61202a2ecb130b7a2e22854c94d0b7a24521a1c1010cc6492c85487e90b0a18441a1545ba0c210bc8dc5459820e3d8aa2ac7810bb6202c892460389f6180a225c10708954f6e27d9332a73319d433b8bbea61719dc5545195861602fa81ed22b207a4eea227c44f23294ade04b83a0a4fb047495b524f9b9a29ba804c509201149161b6912189764502819c6bf1f4b142c2b64dcd9b9a29a453685730b9e18f42ef4f4583be448275dc4a311753ade28681b50d8240ca75ac515237937363cd8a709b970bcc04e851302d12f2653384fd14c12cb636181b518b1281650284af119522ee0da93da90f321e4526479b91761e6c594c6b326f52c7e2eb928894131acc4c8c6391e8922ee45d86b30f3618e433d8f44917722ec4c88912920b19ec3598f5891772644359879b0cf6243450488bb1cba175448282f31841282648685d728b23e949c7890e933316e45944991a61626443cd8a6914de1acc33d8f5912d21a043598a6703c213d47d28bc914c9264698586b30f3619ec7ac8993132219ec3cd86b31eb214444cc8dcb088a282425a927c933319ec3cd86b31eb2515c58f86830f021d743f48ee724e6266258fd4571fe22cb24c8c67b0f361acc7ac899113273b449278992932319ec3cd86b31eb214444c88dcb088a282425a8a669413515c9cc899893231e6c504867b0d663d6428894570ca6111458f939913212c7ea2b939912f92646a2b94231321282635994571582282458f86552845372e5969245163d372613e82548a7714ec05f4d478d6e0cdca1f4d459b9a35141fd83f71b91351675a84051b95350e6a18d4707ee10146a24dcd9b9a3aec1fe8eb6a6530c349948b50a89351540b5508798b2421c1a95437a746316268bc36d1a2d42c6938909903ae03fc858503586da40d466954238f0241ba858cf7121623832614c2f318512bc60e48af0a61733843cd46af831e4c2a0dbc6b70a5e1abc0db8bc6a51f3fd49bc46af85361adc357509ba842426a357cf4b178e1aba93ed45724fa4a3a633c4c318cd4fae1bb89048f371e6c28385330ca2435a847c5d50b9e2c0a65ec65519791496847852527d52f2653585e717914d7633d932585e24d0a58bc1d720f91e6e5318b170c6a1e6c359867b1e02515c5348a6512d24e3c27b85d714d61b443c391b6a55b13dc21f81012846119a947d38f16412c5e58b8a62a49f174c595513f8d6619ec7808615048a43a670690c5038a3bee119827d04f61aaa768c5d70b9e265a58bca6f14ca13dc99988e08f372984531879b162e3b4477d938f16313bee7688b1b06ee13fc2da92ac9da30ddc2ea8ed0962f2c5c21f90e90ca2145477d8b2aa1d32c5c21f84ff16522cac2ba90e9286e49fa874c3db0ba2515c874479b8f36298276ac6cf04a924be1ed94488f3729a45378a6514c60ddc27f85d514da0f6c4978ed5249d13661ed84f906ee10fc89f84a322fa1e843cd87cf0f523b249ae84d89dab176c40093249da34a3c4974e279daa3b4426b8e26a8b3078448654578cee29b2a2ac73302d937ae1c193dc9b330cdc6f543e9813a383414882990a263dc40b5917927d20fa40c180270e65350e6cc8d42a0eb41d491a54538d8217f27f4c5d51a55399636182f11fd139863608f589bcb17446f24e2f9c5e39942a68e609797048c08e8bca9c7b0c3416f4d238a06348a6b1cd631c6e) (q (ReplayFast.packedGroup 6 0x1fcc3b88eed24ea4eea4b0cd3b12c2173c4b14d3b8ba6175c5204b0380a200b2580c5d3177d2be69c589b10ba62e121f3d2250bde1afc2fe8f53053a4f8c57c83e6931717642e889d4921f243c6f4865d0a222c0c487865d065234eca088063131633842e18de9160213f4711498b8b8602244878d3b0a220ca4a08898b28ae278c3688f571e9a18b4943927096070bcc07b89979d32018a487cde92646265c257890e932f37a42e18997264644d4080890e932f02242dc8a0a93172c0c4c585d1132d2c0e2e985d916053ca622293749dcb45cc89a4ee389fa3fc271eca9d09fa29e26f4cd3b0cba37369c78062950304045404d4f896e12ac4944d3b8b863732678c67712ed26be9b989af09ee26ea5bdc04d00a205b221ec5b912010e2e7bf8d3b0ba2262216cc511269d0226771843d0716195433d80890cba0ca4359944b28420c4c9af80bf281a17f406f8b7b072633c417682d899e318dc1948117199212649214b7b9e8216641ea862d0af2124c5bd4cbb8a66140c86b443d9dc60e2c33d80890c6e197419486b3087a11144ed8faf0736272c870857b19923d2408b86550cf638f4a12443d87160ca465d8ee31f5e4c8c044865d27ca10f49938cf1131a014c02484cf121e04046a782191bd133c61c5942128961acc02a880f03cd10f677193e507161acc7d7836d26465084a258329062602fc04486550cf618dc32e8399070a272c2fe85f501b633c40eb85911e5218cc907843d082213cc7724cf18b2a33c431684cf158d32ee400852919753ebe0448ee3071650847cfcf410af20ed2189c3130bde43ea771d38f071537be92c8c729bbb2d7c28a8ddc99df0404257924a87170e2c6f783af0756329635f8af497cb0cfc2b44bc580360e6c5e28fae960316e45804bc593b618dc1948f410c5a189c310945e849f1afc31b92250bfa2f9492b82971e2e2f141278d8697cb1afc2fe8297244a18dc8648d8f0bd250e41c28d8717ca4c6a5a0c10722fd0e5e0cb853e871737bc0448637065233bc1c5838f19e6276c31686270c4251648bf438b8cba02246f7838b072e16bc0d78cef03ae0ca49af865b16820bb416c8117268e277c5ab92fb192e3b8c6524b57a1da473c9968101199a22da5a0cdef072e3e7a2d7c5af0b722d022d7c5af09fe16e45ab51078b722ec2876c63d249533be1cb865d011237bc6778595022e3bcc1768f9f8d820eac57a4b7b86524d7c31b8b7b28493d261018e6925a533be1948599147a430a5bdc32926be3d2416c833128a516be2dc8b7a875b16e45c74397811237bc8648d8f079e0ca49af865d0b5e15dc0ff90c907020e4c1d68d8f1e760ca49af86370d8250341788397061606ac98d8c5921b63e7c0f38c871fc25134a1e92fc8b5f0bb43788cee83ff19642f581ff0b5d3c4e4d084a726590e2e51986210c4e18b41c5921706524d7c31b90ed284a124c1ea83491e2543b690b86c10bea415e2168af4958f196c5634fe5831e50aa7a7c9cb21c13d2636083291e923d0402a89cb1e9e0b7a7a4c62f1e913bce3178ef29f5f0ca42cc859507363322707c62f1c1d3d6e6d28b770b31243e2dc85c3121d3d3ea268e6923ce079a7a4c57b05be39a481385f69de7188416c4e6f870a3d02678c3290b320e146784e0f9c1e165216cc2db1cde0b6275ec65d00c50b2e13982ca9cdf51345d24def8cba018c0444cef8aee196431b832920ae4fc46f7849927892f96342868719de2f942fe8411049a30f260fc655062a14bc3564b4189f613f45a04b8d8baa173c5b24b2f9e924fc2585c93d094e24a2527c37f27d926662ea8fc887cf1afc1f348718a021a5a407c3290b7f32fc2fe4089811214c62df85b9154d10365278ebc867b06ac178850702823bcc04f91d68463113460f41af8b724b8a07bc5bf0b862662044c0f7011246f429585308113022407b81af0d8217f42fa829b0bd20e5c185823105e2144c91c931b1872187408c85ab25f908c636085f50bd217f414d839706160ca42878231081a4ff479942318a1e18e432c805308e60e0c94889cb067a08c416b408981ee50244ef8673134e0ebc597863d101e2c2c33187eb0b860222407c0f70ce614c418580bb015a06bc1948639088a0bc428894190356042404f816902820fc41d894428a6303dc36083291cdd022604486d0872f1b041948f4b171a02fa0d7c53101ee1b04194941f0bfa17d414d85e9017e0e5c28581af23fe0644438439781ee507c36085fd05360ca42fa85e9017e0c2c2ed83972812196432e83af165e2c2c267880f0a2a046487685ab05bd14c629880f70d823d3c07b94090a620ca425184c1165e18f466d87e7237a06d477585150a4e14ac7ad82f519a114c607b8673134e0e5ca04853116920ebc5978b0b239d14c61cb80f728120ca47d785150a6214d47a585f90bb60ebc5978b0b101d3ebe92c8f7a9a9b0bc48834397872e458a34fc2ef28050e5e31c80f70d820ca433983970d3e3f946a6850f283e17f42fa829b18263eba6a6c69f072e0ebc07b86730d82269c28a9409165e19d46a68d1109e651542fa4d4d88ea353234fc0f70d3e1b041948445181639be1d98e6e8d3f0e5c07b86c10ce60ebca048b2f0c7a18e4251847519b61f9c7758d4d0706507c2fe85f50536176c2f4869f07e60bd47d7c0151f5d35366a680f70ce6) (ReplayFast.packedGroup 6 0x1fa47b5865d1e8a2bac113923115b112ee7b5819d83be49c200bc0171192067400b89e1000e19943f987710fde1ce44ad828b2052076c110812925b906762a1800705e6005c32e82eb033a4c2411386d3097617442ef93331425177e17985130bbd12ee32e80170a86001c175819d05e64c2411384bb0da70bcc2798de90bbf48cc4cb4543800e005c4f685730b9e077c9cd44d58c8249c43698209057510de039876b21ba4dba0cec6371a1a463200bc007086e005c32e82eb1b1e18dc00385951a1a18b4310819c889704240838cc8833b433c0ce4443a2ae343c08481072342332221bc1d712210f9e6c7819d0efe0812113c2f30a22265c0729347071e1dfc0f2844a833b3b142cc8bf51af5005e0ce8017086e001c320865f0fe61dc43f38eeb0fd23dac938822708861afc2a1903d07ce13545c445438c8219dc9348b65192d110e22c88eb27b62a1a113c67721622d947f885d1256a48c448e419d88ae005c21b80070c82197c3f987710fce1d7c3f48f6b0cee49c484c80ff007a34941138905216206747f885d124ca24745b182f91ec1067695e82bd0a8647bc93e819d1279005e00386410cbe1fa43e1912f17fa1f442e787e70ebe3dac33b8c9724e6110c00b44bb8cee411a21bc0070cba0bac2ef843715aa1d1456485d109751d1622288ff181a332c560807100ca365225dc65d05d6177c320865f0fd21f0c7b5874505e612ec57186771dc5177e32085730b9e177a3a2d2a725d2261a366c23118e6148c7d887f4897735c425d8d0489ab48c44a644438b9e3b9c3f386770c820a8421e8c96886f001c320865f0fd23dac91888fe844f001c320865f0fe61dc43f48f6b088619dc320909901fe34944758227262225ca113ca9d086e3d841138c9a88871444003880e844f1acc8cc4017808232642b986770c820a8484c81d919a6016c1ac80eb002e1b343a2844309aa3b246488269044d14ee29e853a9b0b1e6c589422383ae0db41114b33999a25da1f4c2f307d103de07b8b329a7703247f340d581aa5102151c61d05451fee06187fa8cff17fc33f41a781a6069a663c0291b19329634392b2983f1ad460f4ca38af239ba64ac0791b09315e224903e97d31a240c14bd780361a24343867d00860114a244b4389f6331a38cc4190e312d061789388939f173c4e74ad789ea394255dc4fb194528fe0248f7694470bbc7d949ef84e6503a33fc67f1ded03460688dfa926305dc62b41a782ee069a48bc4ff1e4d243e8d09410844730a41118ede901f19943f48f6b0f8619dc2b9903517f91e163c284af095623d23c2c8f9096e2aea331c00716222d2482343a580a60e92309c37506e6245a2d7c889208d14c6003904888b712ac25b8930887b15cc77a845b0c2510de54e84f51525105e8ce8a8309ea2a121e9c6b50982413a1c5c6b5209d0cf6a1791a6863f130445d41af898e45020b7c0ad067904fe51184a7096a233a003c90f000e2d0477640e5871e1662003c0070716243c9198eec800f0e2c11a890f076e022432e83290ce60b9469d8eed0c6e4d1c3bf8029040a36347838007017a02ec20b9421063e00548c680e5027e416c3c28eab1d52371c1fd80c9275a10da09fc089017a02ec18f8599035e02243c28ead1d02397c1e9820b1b2103961c586731a763bb4044800728421dfc102865d0a61001e487838b06523bb49a380291b1a18dc69d80890ce6001c33d86b3231a203c2fe8285035e2fa417a85b901ca19044f740e58cc61fcc3b88327087a2b747ba8ad6800f02241c58d3b1dda243c194934700523634783877f040a039432e867305ca0bcc57a8ca506321a3451f8291197e17cc0d7816f027e16bc5a1905b02d2062c3c28eab1d523abc71080071b8d2d0e1c586730cba022469d890f1dda1dfc10282e50b320f4c6bd4a3f871619cc32e80890efe0814298c2e501120c642dc8531147d2ac61088ea0947f3a841088e809403190431f8a3e92c749945d448d78baa2d0a3c2c5b90a6116be18c8e891d5a3b1c2ce8531992a2ac21c5c38b1a76243c5a08530875b0ba41789421213602b40d893a087170e2c48783ad1dda1e141c5890f0d6634ec0448e55015a17f406d8cd90b5e06bc3298bd70a662c4404485b912c63fc43c08a37140241bc46b4e5587161e1472a4ec3879a128272ac6b3065233cc7ed85fc99e71acc7298bc71ca92f16a06909a96cb2a1c27f8a7893af08c42998bd68f0b0e2c35983292816426a1d6c3290a52508440084c1189e467c7e98564836f1a9c0db438b9a761e144878eed16820e2c7bf92fb13ae277c69d8089075a3b0a5a0c3290a2233cc1c78bc50c5a2d04664438b9a760e2c3c2c6bf244a0f9457a842f237a1e125abc5d316c90e2e69d81af0715288e46984af14450e2e776890f071650343608f7f011234ec32e85af05d246d45ab81d70b320e4c0358d7a87173dfc69d85af07153dfe776890f1eaf41348f2932114653bb669d853099f32e3c2578952976b19dc9de84a7176929ee5c784a71761286651b84a7144d258e4c58a7a871734ec04491cf0716258c2dc898b14312c2e67c8b0a875b441c25383ac935726ac27e89cc9c4718dc88f4de99bd2285427f8a229bd313f427d8a1286970ba41a54321815e02b405881b10642334269dc3af121d25864b091ce8bcb03542f249639dce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x123c356493b92760f6c4914ad58cf645aa11ed39504792b4e0e48c6a851b12d41464a0da08e28348244ac1895e23a255fc1dd24a10826a268204835b3a4c73881ad041240b47524a7b9c6e381c0918d76948f11349214a41a84e165c0408cc8947319dc5594a3797ce0d842c04303860607c43554a2d83121ab224bc451092e40543564a298daa394a246c5390919206e40d8de11aca047c6ff4a278246376a50dc63f128d236667f88d894334ae427b84ff1699283631f86411431281e51284ff142d281627d8a9c93ff295427d8a5093fb13fc54249f98baa1a0a46ccb630bb2274a156c2ad1a86047c6d946458c8a23646a8490d920e4fac48649f7a7ee2ada364d39f0d9127c63c18d2f205e1f1c86649e1803e00ac0428e1307e1275e33a9340933f275c2ea85d7133926264c4899f170d275e4d885d9167d270e9cf8a449117222c853882e933f0dc41ba8b6093130dcc1ba8b4489e313c494b85ac92a34b8c4a848718cfa21c24c0c67517692516257894492b32e4c4ac495f9b2a390c0918e1092af4c3c330494189320b6a496c51915f524a66f98e0a924f4e1c584491b96f20dc45aa490386e60dd459e48c78d0e19f400a9291118d23f628c899e91f3122c84745c79db2171c74f48f584e643e246fc52b0a4e3d2a395c4d71b4119166f181290246377a227c645089e00b2156c2ad0e5637da46ec5110a260e7246ccfbb1ab1234e2878412824f3a240938e08869f412c7dc834e919f233c6c58d73041e396a467ce7b1b02393a466c0530745232e0628fc0918f10541f845c78b8e3b8245ed447225d22d605e8ffa91132e9416d48738e6e0882407cef921a11fd62948cbc8fc319f428391268f0b33247a747638736042469147458f861f445fe93591d9100f6223803d06ba13ba387c63f0c7a29ea369c68116be4a841eb8ae68d9b19549c840eb81d612d42578ad28d934a6c51245878cc21fa43f587c30b0d1836306846a8b3f1dac6be42238ae63bd4111912e8a87194c4eb45098aea17742cf44d583f22e72269c4fd2091118643f8ca688bf4d1c4cb43d38ba229e2134cc991d92324413486c88717189413e920d0d550d662e8896a85cf1a547be42bda0e62222113c4fd14e5076604e8b42807b111c4e19094802f005c01e81d911b212dc25784b5141a28a451c8c0d0a1244841d78a1b269e0db4523925b1481076601e80170946001c32081d9120619843f387f31dd61dc426a892d094e250411389572182472c0cd85150ac9089e0038529189e0bd462e819b0ac9076600b84b5095e12dc01e84a3000e135456c8b0f16fa4d2c2868b9105f231740cd8d14807b005c003803d03b2089c15e88d5119e12ac465813f09464d2c46e82e723c619742e985d1116a177c46642e789ee13fc46888cd0a9e148c66c81490ac90af60ec803d002e089c46784ab119604fc003934b08be2372113c03d03b219dc00b84a3000e089c8b388cd0ba2128c8b388cd088a1444688934f08f603fc4658387226e12c427c88d30d9a2342113c03d03b2005c251800711aa11142888d11057a11ea0ecc017096a12bc25b803d000e19740ec8227027e281417383590ba617444af85df14250d66003934b145a410c3f591e306b2289c90b8def142634ac5104359a0861f9c77587e90fa217745af92a10fc20f5c2698c7324a90b9e003803d002e04fc9a58a2d144a173c8f18ff51449089e00b803d096e1444113934f13c5089e00b84a30a22001c01e84b7096a089c68880ff22420db48c289ec857b03fc1b69184844f28d450385cf075e47248728a3683b327dc4fc89fd26960ebca00930f06da0e3c77a89fe807b076426a803d0c82005c00382270cc21f9c3f98eeb0ee2406447284ab057a238428683d31e7a4c4a15ec8bd2696231c91585dd075e230a113c8df03b313540ec8017095e12d40038a850a1a190433087e70ebe1fa47b582bc83b3005c25784d5007a190400389810cc21fa47b592e881d723e425388fc807b001c00b822707160b9c2a186410cc21fcc3b887e70ebe1fa47b582f3054249c484c90b100b600f407586372156239447188f308c217448f140eb8cee24a448e84610ba24e7a01ec03d0cc21fa43e886770ae6326477a81d90e1e03ac1ac8bdf17c1150e32086610fe61dc43f48f6b0cee197484c90b1123617449cf846109fa249a173c0070a220b9a1c5c641000e089c33087e70ebe1fa47b5801709aa0e2c28682bc871712d42578a84857b12bc251909902420af41c58a8e89ab144400b800705cf190433087e91ed6128c9608d10844f19741738017000e089c26a88f90f0a129c47e934b06323cf467a8cf72319135632e82e70c82135431c8905231a0c6479e8cf689ab144447e84b111ea4d3ca0092c311fd089e00b84af14a2005c25a84b70cba144426a82270a220bcc2a1899689ab005c25b865d249e13542a1c7630c7224148c69171063219f4976801489ab005c25a8a54844f4d3c55f4017802e27c400b88ef044e001c320865f0fd23dac00b92e912ed0f9e18c8cf6844f001c320865f0fd23dac32e927103ae089c17583e6844f001c320865f0fd23dac1139231002e13540ce8b8489ab001c320865f0fd23dac3f3875f120a13540ce82f9177d089e00386410cbe1fa47b58017044e4ba44c44227802e21cc00386410cbe) (ReplayFast.packedGroup 6 0x64c35681911f021394208400b9666144c178800b013a038c357833b066e40dc8628e0d1e0232340e28e9718f91abe005865d0b5b0ba4917434d95823d8a071cb330016027428991d7052e436c64690c48017038c005434b8d823bfa071c0e3051a06c441586c1069622d419b8fd30bf50d2e36081ab105619741a58f4b18f62ccc1a68513261e197c3f487450bb64ac21a6ce7f12ed002e59985130d8219741fa861b0015064e30f91fc80170bc4174834d06a607c445a8f6f0d5e065c0c78193247230ec2d693650de2009c34b834f191e335c6838c7118a62f8c67d8cc104ca032c00540e3836a2ccc81993e30946038c33287e90f864d8c0ef912f12ed038e04e90db01c6479a560c02b24010a361468ac1150917265f685c89667160c3398af383d205ba55fc5d7157d120e14283e486d3142c1c4908b098e427c241856d06d2055420749c39e4638043e0490da3c6270a134c3d704d111ae1bb846a8b0f161c30085ff20b1184e309890c958f44dc2ff860b229129062c18a4087171ad463241d183a20e2a01ec5030079281e7e28a068b271afc2c94a098cf628220eac57f03a911262248dea8997418c2654a3f8cfa3ccc2d480150cf610ac6968396947b1b0c5f2471986ae1c6251ac5ed1681281e13a8d98875b0dfc51f432d82da03c49d141b78ca6488a0b7c32d05e20eb4186945b062605bc86d81ab08c105be173832d000e0eb4a2d91b928120c340db816f140e286e4d38e5c940f2c4417389a7153a4b648239049096a286a0b7c2f102de141c5a09073215d0eb619686b70cba0eb414b905315ca0d2c18889ab978e479a48dc2e906a50eb632e832d10560eb2364c6c9208d23669359222836f0cb44008de705e206dc8de487f8946345a403c5d51cb91f1627f87c4865b0cb483e834907ba0a5c83882168f8b17543c0470da0764afa33fcb2d05ea3ad440344d387b61c32196c32d10fe3972196c2e7155a0cb404482e70cea18f44b989a7209238f417384d30112410c3f48f6b0cfd134e04484d28cff076c8b982b489a72ccc5b291e2865b001c173832d09a61f1446c81df1cfe19fc4d585888f8b0b9c19684d320861fa47b587c50cea4a3a269ca0720861fa47b584d31236268a269d0430fd23dac31e8675147a1764269845924e228d251ec9c509fa28f2503ca4516fa274a196c50d05ce281c32e8ac703be0ba46808e65195632b41964ac7948a274c75d8b8494830ddc1b98d84940f3adc1738a4125c2410c3f48f6b123617648f192e9140d290682187e91ed629043e28e5c948326c44d184ff147b269c8f1491ba5d2285a481c4b1258d0d2e178834a90ff0b9c4d347c5833a2de23b1c90312351c3e8f890f68cc70bc472645938a0246ea217c2f30fc10b9e6c7811385ce044c43f93470b2a164c5c986370cba1884639411385ce0b642cc8b9302260b9c2c9865d0d6616541c9842f164e17f2217c6550c6e31cc6644113885e0b9c1c9836d000e165451e862f0c42198c5a4870f0225198e31b8cc70a0e0c145a242e79d7a0b9c33d86b31eb216be51e82f30306025c4c642e797263af432a842f000e19743318b890ec62c442d7859705ce112c07f82bd111644da2d7cb931d7a198c217867b0b5e128c3e28ac68b5f19742c982ed07360e1c75e842f1726001c2d789cb0caa19ec31b8445169a203e08b93ce8b5f222c2d74763998e41cc3b18cc91482385c1c389ca8cc710bc00386630b321974951836d0225198e4078ebc822719940898662885f329c2868af3085d329e2178ce1172610bc3fa8019131910be286865d00c61afc2fa8af5085e43ca639c11705da31ca64bc6771515260654585d114e51c3e3878f13130241222c9cd8f0b25233e0fe82de8b27164c16c88ce889718b4225917e919f19cc17885931726233ca298331066e317c178940d0b3228f462e9025218603bca1e48cfa8a62e4c32d82f10d821654a068599147a233c7a4862f204a0d0416f943d022e4f7a639c62d0c4e50a2467c6c10b2a28f47a490008b272e4c32e88cf09463af433d859325461f1428892c51a22041c3c24ac7888a0e1c563878587360e1c3c248cf8cba0bc45c488cf052e2e4c75e88cf0caa0c3435b82f11b1e28f414d8f4918e616642ca8341204a32d4317943d05bd3246288801b02125122639c30d237239a48008594919f363c46745afa0e642fc2d741d5854e07525dac3b10059233e32e8bb5119d31ae31b85950c4e1a5a467c5931726197426786c1147a018c189830d04064bd403988ce98bb3bcc2ca459385e2164a627c30d0caa401a5efc2e90de12ed61788b889727005c339801717260bc432e8b889727363c5da8b9316922c44003835914192ed62838017174b19f47114b9d950604044734b938b260bc400b4b898a2203944cb45938c6e164c6844b8781be09625c2c6411eda4ba25bec1db12212516253894490e31afc438445b88b62c4c2578914969b0e6c1c3878501662c9c5a64b798baa175c4ae4b3394f217644b94359966633341ac4b619afe08641068d828a77508429d8cbf27952d3605580b5016e439c0358216939327242e789c4839f073c66480b504052d166648e12967f1a348b644978caa4f9c24b82de967b29fc1ed8a989613008c012858095d73c5c6448fa495d30c545744ae7800e199256cc65505be)) (q (ReplayFast.packedGroup 6 0x41c418981d128b6418477d830305be06540e290db191241f22e4c1b50a1a0bc483e8b7b0d3d0e668d98b7b0b920e640f64861820251446a045c98b9207a2425cc351236326a3efc031188d1396272910e8e8f33440d880be8d2b077c0ed89d08c532c044e945f3803e00ac2d185f31fee2caa2f9c685209627d410045a38cf61dac03780b11f32231a2c3c2f10c6e19ec35b8efc8afb1444a0a456f85420be49b6455589f60404254906f05633dac3ce82b08a8b143463344f185c22e12273c5dd0b9e270a270c1d702dd0ac6158861108cd131e04492e08937001c48844558c62188c46744218cc2410c31f8b3483c7486c783921b03c61f8c2fc41e38c6e078c0f3c6c10cc5078e22a81e708d210848c8921b010a373c0f1822f07dd078e0f281e3005911ce171864f05d911562ca90ef243649bc2bd81e709ce11a4210919100c616641c989b883cf11cc22a868f0d2a079c6624473a43618b499d8b3f09e104fe46d813f145612a451d44718676256222ac4550be61f8222ad21b1e8202142fa83ef0d1a1b0405e80b1084e00f42758d3908aa490414e41e789ca138c27085550cfa17d489390ef1e82015412586370936079a234c6bf0bea43bc21490e31e811086654853325d90fe678285fc869705b40b480f1237d0a560ef81db130d026600f851301321044117853725921054430829507e6160c46683d720ee3d4c89490d900920db41a5938f18b50d2e2fa85db15ea0fe40ef85ab08d20d2c210860f055e1d643e385c10b1d11a62c185d719be2722210c9df1012151455043f99d921f4c3c381df1ff10eb632593b48697337c5914295803e30f42c188cd0d7e11bc5c04215800e07f648d81d58cb201c20a1c055009e060a038c1430b0607f4179829500e205bc360829700aa420c7ac83490cd501c60fe81d50cba0bb410a82f30c72463443886290de22d144258070842b050c0fe8905052a0db40ea82150696144447c8d10869719943f487c317fa1fc43de8ff50b0e17546b48acb16b224845b5819f274d0a560ea9162842b14449cb41fd8b06050c50d41f18b0e21fc82341d58cba075417882ed0b060bcc0f481fc83ab041c0848143123618e42c1865d03e211cc0ea82ed042a11a496681ed07f2246c2cd8e67052a0a8c5a042959d963afc2108e9b234a06fc73f8746842b19742c1891b028607c423981d505da18e408485111a1a4b3461c81ed052a399c75182151b290a56084806b00e202ac1d641d5820e042431c834b0bd617a40ea41f199d2050c48d85830cba0a541a582ed08e2144401280b5016e27a462f81f10aba1942238c58308e2246c14a865d02860d2c176810908d2041c31c92cd176911a61d790a8869705bc8f381e8852b18e448d8109020e11c40a185830cba17ac2f481d505da179c2f485eb0b0607c456081fd83be399a0f8c4710a2207c44f484c728c107c608381090c7250644e5802d27fe07f498d8b9b251507560b7905503d20d34560869f263602448ca41438c72075433e844727fa41cc665801702860ec49ff414383aa41cc9fe8017088e332c2be941902862ee20eac1d50c5a15bc1a581f10b4650648a7836d094611a40ef858a83e342cc98482f30fbe39720eac445199607c42889093088a332c2c1891b03aa0a5425186390c664ffc14f8c5701fe451c33241f18d0a19ac79b85fc83ab18e49668f33002a4fa40f881e903a931c688085f4976711149ee836d22ce2eac89580ff03be4a345d94c65800e198246dc13f11b5126e24d849503912ffe05780ad062d1fb620c83f70fd9225e0c4818b247d206e0b68bff02d50f2e1a48b8700e5086e1e5926e8423206c32288971af2086c108811d1aa91cbe0618fd10e5d044e2218112989f3fcc15a4bf180d62fc47c782d6987733546158254956b409c12a444b87260e0455a90c288270e3c2258f4084a31a541288412982318dc31686270af2203e32d89cb101e00b255ac117156a30441014bed97da34a25ffc18508dd2fb67ae9088956b196c55a4be58c6a19ec3588f0097bf4c1c05f4bb9855248125c9c38f213d2e26360880493af17742e989d6970b0bc4627422b9e82165402a822a87334c749b24385870a0e644e54b79a2464fa41b683d702992d760f0914a8aa30bcc899454783be494a2a2c5510a8e151471845519c6a1544736440d8c9e18d420682d4956b0aa455a4a4f897a0e445274b4d8a2204245dc917e872304241c8917e969319dc47749f1895a445a3e4cc8904a9181e4f886070c121f242c64b45812e32425a0c76720e20b5a599c0b9017617c2527ca4f21bd251617990831c19246e005801690c3144c04c91f48d5f027417985131ee22d040b445378a2602648f94389818a2ffa19dc9452631002e003800a852b11249f640e38a6e2d72005c00b16660bc407181b10d82308430d8ccb052a0e2403786f106660d0400a926325210a56289914f02aa1052071c0e300162ccc32e8c0d05e20a5443086c1064230840378bde852b04249c040e3801618e459982f10a262b52005cb3300160cec17885130d6e064c82f809d21d20a546a38f7123ae03c43a08b5101c50cee00586b71666144c178833b035606c485781931a8e347219dc00b0d6e0bc432e891b00160cec14d86ae968303c49ef46afa8424ca219dc00b0d6e0bc432e92ce81c7) (ReplayFast.packedGroup 6 0x47546e080db1c8904467438003093a38242458e89083a3a3c74682a3018208b46be81270222025471d87111fba154c3d38727097206a404488408007000c2458e888007000c03484a3045a35f4113812f024e04b471d82cd0a4237b2116c06905463a1c05580df01ba012473c8e3b0aa60d6c1e789cb136e3e642cd86990d4e17947474227800635f411d8e87022238ec04a87110f2e466a04ac1111c7605cc03482a31d0e030484b87dd179a0adc0028e1b1f6a0c8c04a411180d20a8c05880ad015e32246e091d50db63f640888e09179a386c7d581b10a6648ea088c069059a03e46214003816202bc05580031c7603747ff83a280073a040cd81111afa037c0a2800317ea3a22001c1111afa037c73c832504c205d40018dc11d0e154c12480771032232a088c175000637041518e87005e122c744855301a30ae4046c6e10e5207d2001c2a31d0e030406b80db01b235f473c8e3b064a05d42458e89012a000c04640958aa604bc08882b880d301a46e080db046e3912046c05701a2089a034c2371afa0254034808d014b1274093408d838a02ac0588069015e029471d8fff1cf208dc6be82a3011a30520e2c0691d0e0fd40e240a5846e35f401780951d1201a41518e870aa60ae409786dd0dc23fbc39493f51c360a1c741822d07ea0fec0524287846e35f404a8e89005e0a8c15c86dd1fde09763738e86846f035c6e08e87046e3a0c20280951d12037471d855300d20a8c06086e70dd61bbc3948797086a029c13c8249824a08ee24e8e08846f037c0348cc119860d6c1e789b7092a169c2fc422d8182022a0e2c3fb1d0a10142118e8281eb386c052d0fd1d09025624580699d0e3a2c034854d1c76037407083a2811b08d411d8237045a3922034ce8b00d209247428363011a370406b80db1cf2098c12e8e8f1cee1f8c04a8c9d1b1102367458e8708360234377879706350236745806904923a141b180ab014a35f406f80dd1cf238ec131825d1d1e39dc3f183f51e6602348ad85051c9237b407a81c5160502961248e85050e39e407080a4850f0d8c1318e8f0fc60fd414387da814b092474280a51d0e106c15180c1060a1b6c37187b10f2e0f7a182ce3b005e0174151830484933a1c20d82a307521e443c786df1fde092473c80db01c2037c6e08e3b1afa00bc182d1d50572127a124ce871982330c130826304ba3a047478e77049237041fd808d1c9207143738e8300aa40346be80dd0b420c1471d45a1816202ac1ad83cf005a0ed479785a127b1092673b80d71afa3a3410c8e4904923ce21d4c2a31d0e030421a83fb1b82036c6d88e7880d33a1c745841b00d2370406b80d9063635f471d8e87054603041d48565825e127e9e1849989263a221d4c0570f221e3436f89310006019a18dc2a31d0e030421d40699d0e3a2c20d82a3018201dc0348e0900b2060418d4069816202bc05580691c76037408a83a3874635f2116c22d1ced01a6745817700ee3a1c20d82a3018201a418dc1f306361e34268843507ea0fec43f406983360a8c0558cc11986015c6be80df10f60f440348e890aca207c0958e57075e0ea424f84991bda072440791cc90f721ec249856485473a1c1518e8907870f0c74642a3876e3a1c0588cc119863a341e383bb1afa3a0c06f80d701ba0d6c2458e791b8238ec1da8493090e3a2c2a681771c12016446d82631d1e0a8c2d348db9d0e106c03b80c1229a0c6c1fa83fb09a221fe79a8e84854709741518e76882f0f0474643eb87923a321d1d00d1cf10c168ad8dec847f38ec6be93c302523ec46f642278f1a466a10dcc41187e1a5a04cc099056e27d400b841713921ae42a1809913ea236c15089ff0436261c68f409993ce08fc04c841684372a9427d8a8e813313cc182887f0d72089c46d823513ea02641c2821a813326bc43f91331cfa33ac4fa887f11b608d411386b91866024c04c8f7322be0fac1a883a290ff21fc04489c890ff089c46d823510fe3d5c031487f935e272473f88da847f08fc20b808910fe272211fc23f1392105c43fd38f09e61cbe9ad9412847f089c1fa89f511b608fc4ff40eb81d6199211fc1db0d020a2c3f986612862181497887590e72145c9f98221047e090c87a802f0e5d1fce14581db0d021fa43f987491ed621fc12149fd93d2002a4fac9fd13ea1a0472e89ae93fb105c33e84f31c4527d627982f1082e19f478e89c893cf279c27d89ea93d3022473f49d192b2479a4d7ca05150d248614b8e7c89370b9c0eb849a91b7089c49089c911b63fd40ac8a9d09f626ba4e4ca8d09f62a8a4e1c313017d26e690b8062935f05645434227844e27f453b422789f6089a4c3c2f913fd225e44b81b892b33834a0290c4924318d427986b9124225649fd867d082d256672689ae92430bcc46dc96d09f625c2467c4f30d0237748b743858c9e18d433e90c90aee0e1499e487fa5e20ad4152828b0ee21cec9899029044204a40ba8bfb09f638fa188c3111ca50b764e582dc87e719f42ef929707e5177e00a8b2b1fae1bc20acc637013a05642ef8f010c4e32947a045df8d0a093e28982f31a7a177a0acc159013a144c17986370bbe34f456a9133206e328c00a83f3049e4f5a34fd2191f0505660ac8297218905660ac81d289a71dac269460d8566499c3ad858d06071e8c30641d18d82))) (q (q (ReplayFast.packedGroup 6 0xfd41fd839f009e3702052c003032a062c704937f1c75012e6c9851d0fd900d601a82b8805f3e346be400599863304002802f1b82000402580a5005e3704002815f1982330c6c340a5a31a027a04acdaf1af900be0028541014a3a0c04a8d7d005e38ec0538e1b01e23a1c07783c523823a22077c0c30006475407a86e117de3a2a06cce770ff639e2053c02f010e0014286813502d21a3c286856d09164362017c0951afa00bc0528e8300a6001400181471c36029c704854f1d0e0d6c060804507ea0fec7838e8481833a1c6be83c50931029e076817900061ffc7438d7d005e030c00186e50db63fb404591d51d0a0fd41e2835d1ef23a2204ac0a51d0600040298094814b00040538003189a3a1a022d1d50186312a002c04501823a0c02980ef014a38240938e8701823a0c06c812d1d12154c71d800500d239e41e793cd1d1903660608e831d0e049c02280d90242382408884191d0a0f3c04280691c89048602980ef81de042a088c0d9000b0014745818b01823a0c7438127000600041e7842b1d1a35f419480cf017e096c09040d981823a0c09383cf1afa3a1c71d80051d160304741812d1d12049c1db800301ea37040a78e1b02e209e43938fdd0222036207ac0d3000600bc8ea86dd0dc23fbc394808b1fda4fd41fa80f48223001424e8e8a800b01140028e0901de03049ef8e82800b3a1c0968e89024e0edc0018181026635f40958fd90222400c71d80050a9504ce0608e83079e049a095c3b70255044600181108257033c20d854919d903060968e8900020304745812b1c763f7c7d68d7c825704ac74340c1826638ec3c581331c7612747048e87000635f40608d9282233f640884133847605cc743812d1d12000c13c87251fde1b9c6e0814f1f96386a096ce87000204b4053800302663a0c6c986e10e5238ec0698c4d1b82053c70d8171034a15340a2c48b1d1504ce1e68126825b3a1c093812b079a3a0a095c12b0f1635f2095c00302aa04aa093d11b024d04ae6268dc0824f049c02284ce824f3a240228671254503060a386db17e6386a035c2791d0d01160018e8700d63a24060812b12163a1c0968d7d00d63a2406081271c1204ac00185531c76051c70d8bcd1e561b84022412d81820004658412b80020ee41e28e831afa014c037412780d63a2474383c300d63a2474380c1000612747458549121504465e681108243355c088c1471c3503665e68e08818301ac3388c0d28020e3c7468e891d0e000c1d780c124b23a141fd8dc102aa38ec2a9893d127e16c44a140c1923a248c2d8891e80d712f403540a79fbe35f2035ce87014e12fc03540a79d0e11e474180a708ae000c000890b196235f401a8d930db61b747ec877706f60df400985830f36122c48a84931d16146c8018e08814f00041de83e11af901ae23c8e83094603fc0018401080a100c6e0876b1afa0ef48f58912808b47540aa8dc08073355c70440039d0e00e40018e3b000205540ae8ded008a35f408f8e09030e01ac0dc8cc119860cfc722406b8072000c71d81551bda01146be812d1d12056c0ae8cc119861582022c3490073330466180391d0601ac70480450176029c6be8127023e37b423c835b079a233479783b50aee4f648e040a780723a0c0008dae808b01ac70480391d06000c71d80451d12049c0908d7d1bda0f3c796404580723a0c022806b1c12000c71d8cc119862fd46be811f1bda029c637846e814f01140018e3b068e01ac7048cc100723a0c5fa8d7d023e37b45038cc30ff902961948e8c80d7000c71d818700723a0c000806b02363ec400d8ded09263a240968d7d012b0f3c037406b808a000c71d8cc1140e3a3419480391d0601ac6f6835b09260b747448049025a35f2035c0391d0601140018e3b19823a34194835b00a6281c16e4047a0aa0d32022c00100723a0c6d78e4480770324376808a8073000401c83b7077a01cc6be40399b8210141b680390076000c71d8069080a032437686e680770214207885080730e8c6e0806b008e01147248ded1d1a161401c8405007602543bc83d106fa118c74440958dd21b9a046c713026501a620e841b1d1e2d4c74540038002000c6be808d1c120474034406b800201aa047c40523a1023624980031afa0004744812b00d33f7c6f6405d8692370201cc00100e5000e0cd805d0ac900060008dc101b639e40018e8b012a38ec743854d08360a8c01c87510e5900e60008dc1011a036c73c80d700063a2c04a8e3b02ee3a1c2a68069018202b40d381a5064a3a04166823e8003000c74580951c763a1c2a6841b0546030403b81c5086a1e3c3c687931fde1ca40d3808b000200e401789311c9235f40308e790512023a04ac0dd01c23912046ce8700063a2c06c8e3b0a9a035c0608e0927864dfc39386df0351000e74380031d0602340528d7d1b261b6c3708fd90e52122c24e8e891c1202545e68e811c364c5c0bf8ded014e051c71d40a78aa607d2052c08d00063a0c74380c101ae03746e08e3b091612747448e090aa60974375872926fd023604680dd1c76122c24e8e89024a3822046cd7d09160292001c003014e122c24e8e8902220b540a28d7d024e02320a2ce8106b60a8c06f80dd079e05144db874d10f1023605880af0156023471d8fff1c8902366be8e870aa602340d4cd7d0546) (ReplayFast.packedGroup 6 0x35f406781491c363a3419484190002062c21580bf093a096c01c4005800600ec6be8011076e00146f680311d0e033c03386e30f2e00bc8bb8e84802700441db803b1afa00bc7428003079a3a1c74180cf1b261b8c3cb8ef0802300ec6be80111d06105c0098e8b00223a0c01d8d7d000600d407a8f2b0dc2364c743403580223a0c0178e850182000c00280111bda3a0c7448463007600bc74280131d160d5c6be8031001238ec1bd87750efa1dcc3718f1923aa049c70d401380223a0c01d8d7d000a37b4001848b092a3a2423f8463077e241a008ce871d1a00146f6803b1afa00c40178e850006106406783c700ce1b8c3cb80111c121274249843b1d1615247444011800600ec6be8e8d078e00146f68031019e019c36d8fd90dbe0ca41ad80091c7600048b48bcd0302386c745842b136e00dc8bc400980123a1c2a680d30026370401a8e83000200fc1fa804f013e004428a819b005e3a140028ded06b6029c22b851127f24c140c68e0924fa00c42cf403f80123a1c2a680d3005e3a1420f8177000610e49ce81a4806b00440098dc100123a1c2a6802f1d0a000c025859e80230024743854d01a600bc742841f000a37b400183b700223a0c01f835707ee012c21a8d7d0f220f443bc90bd1d1100461db80091d0e15340bb80051bda0f341e78e891afa00c40684009805e3a1400484191d0d00260a28e8900120fac6be801301163702004c0091d1e01a47408175028a3a24745802f1d0a01f40028ded000200446be803101960ae401a86e104d61ca48e380a50aa63a1a008c0051bda3a2c0048e8f000201a4740804300be015c13591c70322386c0748175028a3a2474380131e7e00446e0405f9d16016411d405780d23a040a28e8902ea00bc742807d03e61c8c001806a8013002402f403580ae00d2004c1451d1200241f5808b1af900260348e8104de05d40a28e89005e3a1403e80051bda00246be80570062032c01acfa30571002600480119d060f3c3b5400980d23a041378175028a3a240178e8500fa00146f6800308c600d46be80110012023c6e0808b012a03061fb8e86812b00bc7428357000a37b401f800306f61dec1128104811f0ff45fd4011805e3a1403e81451d1201a4740817504de00d46be80051bda00440458dc1018a0ff498f907a8023051474480691d020044021c0d31d0d00460178e8500fa05d413780351afa0d5c0028ded08c600fc0018fe320f6322c38087791fd61c8c1bd83f507fa370402189e5046a068c5f08e790022091c0fd8e76806b015c1df80cb1f4600d2034c1451d1200146f680031d0e154c03487df1af901a60a28e891d0e3a2c0098dc10116034c2a9800100fe304c7478197005e3a142158069017e3f0c12d82751cee39e406a87950e321ecc74185e306b60f3c600408b876e1daa034c02f0002031c0cb8fc32171017e0098dc080bb46344f2402f805e3a1a01bc0b91d0e35f40678057000200dc740817f149201a465c8df91ced00de14190ea805f022c7418003005e1b6c6c9803b1af900be0178fd9006d00ee009805c805f00140098dc1011e010c0178e8308160f3c01d402f811e00bc70d805f1d1605f40028ded01d2004c6e08e891d0e3cfc04a408f80be0114745405f8026370402f809d011d02562f08e3a811f00146f68e890026370402f840b1d06118c01f8e8707720fd40178e1b01d2000c5f087050efa0df42c181e9000a004c6e0805f08163a0c6f6802f1c3603a41fa8e8700063a245f0803f0772118c382877d06fa39242c28e8c80bf022c74184e3084e00146f6802f1c3603a40098dc11d12000c6608cc317c21bf402f808f1c7605741f88cc722da134409e817902f6382474082d302c9023e0028ded1d1200bc70d80e902e23cfc743408b802604446e0402f805e36b4745402f9d0e004c6e08e89000615240a48e3b02ee034c0d2872d0f2e022c741802f0fc9022e0698549000605dc0d2872d0f2e0ee43f240459afa3a2474380051bda000c60d403b86ba459479a4037891603d474540139d0e03240028ded006e000c0458e8900763a0c1dc84630dce023c37480131f6d00ee0458e891d0e00146f68037008a3a141fd8419078600ea022c35b01163a2474380051bda00dc001802f008a3a2c2a4841b0076311c1fa8d7d1e6a01241e79164808b00bc0458e891d0e00040228e3b0aa603bc04a4045805e0d6c0008095010a00146f680370006475402283f51e6a139426880d91c35022e74380c1019200146f6803700060f4424584931d16382407a80e70e123fbc37f86e70116041474183f508ae01245f540c19d0e00146f68037000635f46268e83024201141fd80c11d09048674380031afa313474180c9005e122c7428e8b1fda1ba47ee80f5800a37b4001849301e904462059258818300146f68003005e122c2498e8b1c1206048b48f2b0dc247545fa8d7c805f0edc00080c1022200ba060c3b700023a2c0608f8d024103060609258824f05246e040c1876e109400083f508163a1c6e080c90836049c7048f8d0181049e03b80051bda000c00080e703023e848b4825b0e1245e47f7915b1c7504866be811106ba1094808411189160fac74440d9800a37b407486db0dba017c7f7813d000205f40bd8e8b1d02109c869900501b103d68638e0881e317f43988594814f)) (q (ReplayFast.packedGroup 6 0x3cc2068c76b16ee1052067c0cf075e0342067c0cf01a22a7c9ad80e6819f0344067935b1545033e04480cf01ea2a7473f812b12e21fa49c787c31ed62a9431e811303ae0abc307810481eb033c04480f50132034490b938f14ee2a9409091e2819f022407a8099153e18fc06789710222412433b8aa0819f022454f863f0cc21fa43e180f5150a0344096812703ae033c82681df1539033e53b82e7019d049e04486610fd23dac07a8099055e182c824913f024d04b60448a9f0c7e19843f48f6b0f8603d404c8aa523c6044c0eb82af0c1e041454e8159024f29dc090c5d11541044e07a80990112478c54281130f3a3dac1f4912301fe0db489d411394ee0b9c1a140f581a2044c5518121024e2a7407a812b8112497c8218a9f271e2a92093c0d102262a8c0448f3b01ca2a7c0eb863f189d0486068885b0242104c54e412181a2044c5518ff501a2044c551808901fe12f4068910b1a4e29dc54885d50cf207c2089c64f194104462e98aa0820b162c8c3836d224629da068c0d1154604140888a9f0c7e044c5428cef11d1044608880d1820a03540908a9f01a2363a090ca670b76044c47480d5020a299c0328f5b01a235da089c1d70226035408281590b5d044e0ed8970820b03549c18aa3024204140eb8112820b0414482938300c60352082d3831546299c0828121153e03544b881270516501c52a41278b8618fc32f87ef0e72088403288e882434e0c088cdcd01a904160828aa30946444a082ca67096e23a206ac0d511d103d63f480d983be44b206ac0d514ce2a7406c8aa30b7a39fc4b880f5227e2a9207ac0d514ce2a7406c8aa3096e16f433287e90f3a041428787c303be482490980ff0c1e162c1b6915081b3036407a4105950a02641ba89f081b32a7488c80d881eb035454e8a6714aa23a42e081df00ca03bc4b886b901ea1cdc110828512b217da07aca9d14ce17040ef87c3225e2a82077c1df05164d8c43940d581ea04140778aa314ce2a7453b837303be03547b482e1094623a443090bb1509035653b85d506e62a942e081df0b1e1f1c33a8a550f0633f433e80d4820b03bc5518a67153a29dc1b985d510b619ec07a84f114aa03562e081df0b1e1f2c39d875d056a23a4032810104422a14145851101a903d65338a9d14ee27ac078c3730baa17040ef9143033903be53b88071539039e0738aa30b7227ac0fc859b05ca244400081df04122a72073caa30b7227ac0738b7d12e1039e55189eb03f219042dc86d705760bd42d640d992362a8c9ad8a670b8227ac8488aa081ab4fec4b840d181322a140eb935b2226299c25188e91b4a04048ed836d06e2432453b88e900ca2a7c2dd88e9150a04046a880511fc205645ee40cfa3122a72065c2ed111102965a4899911c5023e3b58f2d23ad00fe01f80a50d7e023a01fc6bf014a00fc86c40c992762552062ce630b2900fe29385290192032c35f80c525da2bd432b90c90aee363c06286bf007e0ebc9a28d2513b6513a065c5270a5632fc1f240c9a26214a40319225075e4bfa062c0a50a1634cc89880a50d7e4edc03140a5814a18dc35f80c50abe17f483b80c9019e3d4c12586970c2e4f5406540cf81921afc06285fd0abe157431b8337147a032e234801481931afc83b85fd02b206d47a940c5814a18dc35f92a50ab62e0c2fe85f5010a16a419f8c3904962c9a060cb3d1565029635f80a51a6a17f4070855d0c6e1654313855f147a49bc9fd8c32814f15e42cb40a587ca41e491283e50c6e281c1f28595036a363c310862704ee18dc35f89ef231e40040c5833d166502562ec86d0811f140429185688117196c52f406b8c6e4932034c1df03b6274a033c695195500c60ef803080c31a54733405f88922bfa02bc0bb016202dc78d404b83423efc2ac404583f20002021d1b51c8900fe8648d8f0aee177c1e780f0807736941e54039a1924cac6c740378d720eb201ac29705de0c34a2d90610caa0c4c86d818b03a21f22018c1db118100be35b861b091a144c0718acd1e963dcc68e401180220ebc01780050de2196c00186370062112c9af831d07a900c632d81c712820722017c08506523afc03f8dd122063b041fd885080230ebc00191b11f2202d40e1844b1e82000c8d88f91016a070c7c990270ac630440268051017202bc73483e50bee3ba436081b92879000e00285990b2a363c1c98011000635ec62e8117039d000e2ca857b1b1e00140019445042d000e001802f26b641341738d8f155e1654313862d000a18dc1658031016a02dc45685f10bba3582018c5950b320e4c664935b1b1e165431686270c6e0b2c31780110c42045c16f833105d900462ca857b1b1e00149ad820505d235ea001c005209a363c017801105ce4d6c2ca857b0c4e18dc4598bb7006208146bd8003042e35ec05e80b101760bac8d686c11e36337a018c3ab0b32363c2ca8393209a0b9c9ad802f116615ec608917515e900be2ca857b1b1e4134173800526b650843598f491af6085c017944b10da3d2c176402f800a363c2ca857b0d663d246bd82e30027503442a909a80231afc82b9224801314a49524005800a0f3c2cc4005800a0ebc5ed80df0bfa1acc8b0400580c217e2001caf50d820baa000c00300023a2a001c03b00260112000c0091c760014743802f1d0a0fec6e080030076) (q (ReplayFast.packedGroup 6 0x5c48868285a0a235ac0be832910ca21b443488510c7e50d2042c329010a410475f42838d061d7415a81db12f105c6886817104f30c34176801082e305c4317857b0aee443432a86b319e63d24a068a5e82e305c47a041c3811219920b8c1c3221a05c42ca41c38b22000a0b8c3930702272c33d865b0c6e164411586330386004417686b7061a05c213bc2e9200d09be0058b0a84d741a41a942659a9608346a4426186921e2c1a5425d9fc2321c0ac91b284b713ec784424b895a2182124c1df03b6268a123c4ff03be17541bb860c847f069459084a9161908ee37c8bd70b4508de8d98fe0845b13cc23d8098845304048ec40dd9e5a03749a9806e844b4014a1f42238be64c6a104c96324ca17545ac41fb8d6a14bc516838a83ef2f1c05f8f9d0d55003e3a0800e83eb1ac40d6c2910bde17da0d1c37510c105ee341880902f31d741c6413782023c2a096cca10d72187c7ac40e985e64aba061cec5056e020404180851c563a7c0618e1905920b1c7498ecd038205ec0968dfd01d207dc09b83070b8e1c6c34c900b25fe166c87a412d9d8a030c70c82c3059200840118d37035a3f84288844521c211ec2c88c80818702047158ec5056e1fdc07687091f8e04b46fe80c3058a307476640c3810238ac3fb87091fde3fac0bc80ed010a3b6403f8dd901063a7c055807500463a4c13281ad0faa3f7c11a8da70452030c3ed83d90d9504b615b80811c561fdc3848fef010a3b6403f8dd91a763b6a01cc8ef03ea04b447581a3019e00e4052854709ea154447341f5916e04b447585d703ea068c0a688f30cea00e4052822326f104b60fd88e30346033c0a6812c83f707ec2bb81f50946068c0a688f30cea4f847a088e50132363c1b681d702b222dc47785d30d0640bc3ae922c83f723b40fd88e30412053447986430346033c01c8513044a239c28c869d101608b4475874511dd08b60fd88e3014a1ae49ad8ca318e108960fd88e30a2623b4112814d11e6190c052867d27f622dc22688ef0ba6275c8e285150f9e13a41eb8b5e844f15c455f422583ea068c0528223897e0262104c8ed029a082447941fb91da053447981fb0413177447741fb8346033c0a688f311da190c0fa84a3014a131447081fb0a2a1a7479092c683f707d405284c51df207d405284bf11ca068c067814d11e6131447093551ef6239a0fad1130149068e89880a4829b053406781a319c223920d1c14d019e0294324927911c200fc475852511ce00e427b8f0911dd0536477938f11da07d447384f50b360294358814d221a2384937937b11ca4cbc4718ca32201053605288eb029a238c26c81a311c907d62cd80a50a0e1cba0a6c0a517ca22dc94c8039814a00e40fa88eb099623840a685bb11d905360fa88eb0072029432593e123f2238c067938f025b23cc0a688ee807300e446480a52262033c0fa88eb11de239440b86b9222646ac25185bb11da4e3c86488f306da05344718159070a22dc98a88e68073029435c81f511d646ac9ad82b70b7623b4096803883eb029435c85c1235502960d088eb012a23cc47888ef014a00fc06741f3a27603fc1f481d707fd06860d085cf11dd068672e88f0812b23c404a88eb03be06820ead4212896270a0d0c0071cfe24ac45b913f11c50256478809503aa0b9c0eb87eb1e9a068415788c90c0a07c6044866083ab1fac0d088c901121984332863f094623b48b3921711ca12ac47041a18c82075204ac8f1012a06842c3801683430254464849b11e102564788089012a239c29280cf0342238c17384fd03ae07c445b85d9158e4bcc07f84a31a4e0a320f8c63705e61acc72641a1834207c445b41a1812a239c4778b490a66403c28285250ba61b4404c83950342053c20a40958cf200fc06784f5012a07c445b86d10ba623ba0f8c67b049d025601f80cf09ea512ca1086b30cf2238c04a88b7102e16fa0eac7eb18c9073e2b8819d03be16d484e414d829a0754473414d814a23c435c85d10a320f6c7d488ed0e6a4324251836d029a073a0eac0a511e21ae421788b709fa174433a86d11e9a029447886b9222646ac9bd84a311ca4d449a441cfa6f62392052c0a50b9e07540e781f303e222da0f9c5d111c502960ea87d103e61f0c31e800703ea088c05241f583aa073c45b41f383aa073c32e85410d3219dc0f988131182041404c878083e707c40f9865d03aa150434c867700c607d4981878083eb10bc66386c126c24d1a0f9c1f103aa19dc7e4891c83e3056447541d58c7a001c90841cf8fa2174c31e80070cba1a6433b81f102561f9c7758817039e2aec3c088e5088e1b4c08288ed03aa23aa0f8c8c90ba6001c2a08677273e026431c801703ce073e2e98b4926e2239a0e3c1df056a36ac181875a838b0bc469e41a98cfa3f346fa41a78baa13f49bc41a5896612b454241a3a6b615f20d0c395240e12f48aa41878cfa1a7a0c0c4ff08d5057627c815c82ff05e48f040e38a0a038a0bec2bd013105de179853a82e719dc21e41718c62125a0b2c2f308c105762e8840882b702ac19041459e0a4bd4039413d807e29a2099c5cf044504b635c8e150a26328c7ad82e305e24c941f98c6a825702248214127813a1722090c29705de436c0ae8dc8822715d46f24111a06248bc3788513065d0416209806281eb111452740e78c6e) (ReplayFast.packedGroup 6 0x8c17984450c7201540168299039632c41718e95132e005c17186f11af6011c32b80f7063230d4758402d8052053c17982590212041c0408059005a095402a80231f16010435c803d0a22265c56040419eb2061c00a40298082021401480559cea1b0414b8054810b00f4222917f0a224df417980850192265c1d040c9888a45fc17980c1803a050a042c041052e1114665809d02b22512020c0410a223494179809b010a02747b8881b0e7a4774862409b8a224df401e82f3132d0216288844522fe349401e82f30742014c95d881b1b750106222835b22fd00f601e80411cc10166840825880ab1ccca1b403d85e601046b8812d007a50041c784bd004611149d4890501fe005c576894b14862eac2b78bc0807b5004096802305d6303402a803d120a4b9418c8c3501823aa201ec2f325be1acc25e8d2700aa500401182eb181a041c118811b007a051c18c8c351c82382c7568125034101560118016809f0114423404985ca2abc6a2804514390106011867b181a19f434391c925ca005418c88b5075e1c7c8f34023888a021404d80230082303425e940106fe012433e8f07002a0ebc33e867b0cb63e4c0278ec305b610ac0cb853f11760bb2027c0550cb6045c0aa82c717e10126011863901920104a00865b088a2bc2020c639088a196c04280c90046010404d804901ee3694335404995822b4a020c511008218e432d8023088a072406492bb03d9010633e802307620ecc799931b1b4a1bc41628b2a80470324042865b088a18e40248023120a0102011c02300fe2c245f4863280830124020940106fe11141c88059020e013c04d865b0c7200b407a902b039a0bb430186f081eb1114020839128020dfc02c8107005a013c25e8c0d0cb618e40b68ec318160eac92c80f5204232fc8f4416d809e026c042865b278a01046069401084611141c8837f00b2041c016804f0136021432d8639023203d4810865b14be30ac8f440f582aa00549f78fde80b312f48ac404f8c72013c32d8041010a111402480c921c22c2407a902107b9013e02084bd181a021432d82f3088a1a1433d86270cfa1a1c833847d08f64b9400a810715ca0c2c1848bdf26ce3f7c0aa4049875e01063398041088a45fc28882f300920214064809b088a18e402c82590ed6013c0b686851f2a38341d0416d94061a5a02cc2f3019218e402c876b283605b434b86f1227a0b1400a416d809203240278085088a18e43428f95013a0e8202cc4450192196c31c8c0904e23c0c33e8be917ce3ccc2084053a56e45fa024c0410192021432d84450c72014c62b804921c206242c040498082032404d804880a70104222917f0082032404d808500a6012607b804880a7196c31c8a3721c1012617984450d0e19ac24080490509010608482f320ce196c22286390082016402981cd2491014e02c80850082438402980c90136111431c8f8502da16042d391e705d905b6029865b010a0b7c02090e11f0a016417986390afe3c5423b83350d2d016604280410cb618e41b3404180a60bcc142816d056e1bdc38586f5008201640dc802b06aa060c0a78c770d8e1fdc07687090d8a06f40df86f920e21c0a0dcc6f10cfa1a140dc82171e3e0054162938d227a17ea10bc6f10cfa196c3238f33002a404c162913d0e0d06e637a86f10cfa0adc2cd8f33002a0b1480d86f9227a1b1c0de870704be38e20b6c2f320ce0324042844508f2301c1ad8515085626dc1d0816d0d0a19ec33e8a3f26361efc129827b072e065c575416da8324382029c2f320ce0324042865b088a18e408b816d00a60a140aa8361074200b40c4d0211851055633e8f3302a905b6222849319cd055637890150029032616c851105e6265c04dc4bf0cb6025c3428f50812f0bcc2888d3c810b025c0429284812f021404d9401012d026e04292ee812f026c04b82f318be0a9c1548445010a45fc084802d0c7218ac32d80470a2210dc673849324b223e41d880f702aa032451182ec8193257c0648ebe82ab05bc176895f0071026e04282a9054e143c566809b005a0d8c76f408582aa0a9c154808500fe0d6c0164085854e0aa40b681890c5606e4889878520e6414c04241b9854e0bcc0c1815503d9062617984450a1e017c8d09055030505b61798475012e11e40b64085855218ac3c282ed0109055615382f30285025e1538155031212fc25e8fa705e6050c04b818300a2460204dc2f3088a026c9a980510305062622282d082ab05543158f5882ab18ac1798d7105e605544e590a1068e4c220aac6c1054e009414482a905e60a7410b8155037202e408c8189283a0b545da8ab4842f1a341b241b9837211bc0578216853b1a3415382f305390a2615482a705e60d14984828900590a760c1815506c90a261a2868d05124df41764289854e009434680f5055218ac14483830f0a11e49e042898d1a0d1496a82ec850f067c3ab42858ed62e1c0374279960a24b457e40cb822e0aa4013865b019634820b8d38f28421acc0b88c5b1f3d085ea0e8254803319ec13c824f050a02ac00c8023062605c40379065053a363c101821681870ca426780c2850b414ca049119061a09e48d0832900460c4c3598171040641942ca862f15b2030e95180c284f31acc2fe85f50bce0a140559119112e4cd45934171a21a09e40b8874d2206))))) (q (q (q (ReplayFast.packedGroup 6 0x48404c84a30d6203d4542892514422b4425d906e81eb026c07a8a9b0c920484251811681eb2a6c32486b1126603d454d809b04b616cc9c7893682433d54337411b895a4a4a08bc1df034503de25681a281cf1d9425f8f5505c502860f0860681372a6c04d80a10f364d6c54c40a18d6619ec01f80a101ce515c58e8abd162a49bc2f68b1b243a03dc484819f022e42d427e890f15f5045e2e885d315f6263c6108443072a094207bcb150c921acc583855511c1039e32980e726b62b8401c803f17321acc2aa841316e903d65cb8adf16e6155449c40e7807e440c44e889b112a221c3248ca10cee174440e901f111d035e35981ac817b1dfc0e9827d052217da050c0a1003300fc5e280191055028e415909a81435084a0680e720a6479c3bf8b510241026e04d8a6501422a4c53a803f075e33f454a863f000e2c44a1a8a96814335a472e409b8136001c5498e7f227e25ba04dc51314ca28cca0b9421244d025e067814d0aaa2a0a047c1f90b7612ec0ef821e80fb0404158407b800e1a5203cd12327d24c042fa40758b6a4982006c29713a10026433808f001a001c64c87d30fd61e1c3328bfd09460db40048ce900f500260068007011e32643e9878717fa0db403a8323002e1fac09587d70f5e025c03c807d001244846f780a2812f023c00680750646005c003886719321f4c3f58787025619945fe84a306da44e403d8009112212bc412407b80fa01ec04c8d12811f219c047800d00ea0c8c00b8007012e1f4c3f5812b03e21994455863f10c60284251800d242e459c44084ab1121025e047809710c6026c42f80a1801a01d419180170aee363c0ff800d000e01d4191807d00f61b3c74e8e1f2476078a04dc08f012e218c42f800d0cba26e204bc07d00f615d42e685cb1156174c2e8883902b22232047c85f001a01d4191801700ef00fc0b84009801a001c33284a3001101d6006807700ea001c047809724522112047c00d000e028403b88490016023c095809b115d028603a800d1092028400588450c8201dc63240a183be025a04dd4090135025e00680770256022403a8849115650240504075817a00fc03b800d0cba01d4a1888631e76025c2388ae680eb2124a068075213502f603b800d0cba50c46e688628147227c26f88908143198431f88628137497c4314097801a01dc003904280ef212403b87e90fa2217c64c886680ef18dc3f487ab00f201f404b86c1007e033c03b8035013621ba03bc74900ee01ec41481db0482174c4334097812e18dc3d5807900fa21bc360803f019e026e26e866310ad025e7b5809710524ba441e40978d6e1eac03c807d141210bc42984df10ad023e8978eef19310036006886a8103331c22f400d8102025c424800d019e20a403b807b0072067c14581db047a40a2006c07d00ee01ec047855101ae026c6e28c95001a48fc3548e472745003605e808f0136325403b807d00f637140068dd327de0ce2006c07d013601dc047800d1bae035c07b8dd4801b02f42a8808f0136325403e80771fca374c03e8077192a06346da807b1b8a0bdc05080a300fa01dc2cd85ab001a370a05ec551011e026c64a807d00ee01ec6e280bd0176228204dc09b00ee023c03d8c0f0aa20bcc9a18f348137035c2a8921f24fe03d466a809b01ae49fc047807900ee36f46df8db901ef1a6c43740f58aa2486206bc551011e035c0c8818b192a372c79a40d78aa2023c06b92ed0c9a01f403b807b1b8a32547c08027085614fc3588efa81af2f9429f842721590326179825704aa3f8440d408f811e31dc064850727f5032606486b1011e31dc04e80d71eb20264429885700f201f433c84df0f5e1e6442740d790be0324047809d0efe1ac4324807900fa01ec9868efb1c39032643782f32266470c0478c770d723d6404c809d019e03243db80d7110a1fe42e8889881af212428c8853223a2052064c8570f5201e403e84dd10dd023e0a9808e812f143404b808f811e4fea04dd219247a3e02047c07d00ee01ec33e8c770136303c0478c18813731dc98e867d013a30143b38233002a02f41f840978d7601f403b807b012e31dc8118c0f19ba0524a1d90d8812f130c9d98815013620a401f80968137214c28686bb26fa055c2b6409780ee01ec080874b10bd023e91e818681030204435808589863d52040c081010a21ac42b808f1eaa12fc429408f80fa01e426f87ad0f3e4cdc40a40858102229c4498f55094612fc5428ce31041020643582f10d7a18d4726406f8052026202cc2f10d6e1f8202ac4bf1ea9014e0cf8d28808f041404c4041842a271a016c9fd13d2005a014c445005a00a428882f302d6027401e809b06ca014a016c44500b20bcc01e851100522d34023804101fe00b448280231cc235c4175801700aa0c6461a8ead1b220f2475840598082241401180591cc20c6202cc0411cc211e4179803d0a2200a42228b4d008e00b4482802305d6265c927884b1d4e36441e08eb080ab23845628b39164a15bc50740479e5a01bc06b8168808300b40148511120a00f40118445008211e402382eb002e30d41f340478082023c38586c70cfa124c2458f330e7e1bd43ec817f0e421c5c08791928083423433e861f1e6600547cd8bd11962128451f8c1320261c1a016c0970d0a4dea014c029029e041c2888905007a) (ReplayFast.packedGroup 6 0x844d3844d149620ac00f81410ca228040db90ef085228d406783ef0d4a2aec8f88e17144a02649cf4021a0c211340718dcf0a0e0bc441586b70cf626440c992370362024c6a693df005d007e28386b709d62364276862308a610a435683ef1e8e2d42008d35b004239f435c801106623852008c0210022383c00f8f550d7231c41d98487263601aa010c011003239f435c822f2672193c7888f511c1e13147ad801f15ea18dc2bb80a90921007e00f8f8713b6328c4c6401180224e0c0ac8f410d7203141a88bea802315dc2bc86b906a231c2001c6730efe0014008802505ca005c1028aaf009e0c643298bff0302063ca1080d718a224141798e990cf6008431b8367076a40449a3800308a203f4761825d02c20122012c2e5040a000400b8aaf009e32a461a8eb101561674759842d197e2ac2010c2f30efe18c4312862f23e20aac7a080f91d8631c434689968023001432880ea800b1dfc3398637000a004401080b3017202ec0ca81970a6a487400a8025009a005c61a82e50402000475880ab0aee031422740ab96662abc2ce8eb2809b18dc115808b0aee080a012c6b90c9a444c70a848505c601ac43e40218022001401f8021076614fc33e80f4804300842ca8579000626da010c01105e600143bf867303ca01340558021004a01fc43681491876022c00b40ab802200fc33980050efe013421580810a7d013635c864d222619b47a4848f05c60b7c615938d0bed00463bf8673007e1acc06b80bd02e214f400b82e304020c5c3a1874d155e013c0bb4005800a1acc008862523be14f42df4011800a1dfc01f802102e20aaa002c03f000a02ac05980b5016e14fc28388b0800b19cc02682ed00c64d1c008800501e603e400b8319186a24a4052404d8c5e031431286730d7219b417189cb0762013209fc04112ad036e29c86cc810319f4283824f05e6020202bc905014d014633c8c36809b1ae402b933080870bcc01d401980a201dc00c80170ca61acc171866d02be4e3c557804f0002508401f804d06da05fc70780a7013218dc0218d7b03f230f411281d7190e1644515818123b6291c06d80ff27a5014603b8019002e194c35982e30cda057c9c78aaf007e000405381f9027d01362cc90651e82321c664804d0c6e18b4310805123be057c9c780770d6628a40c0818705c6150c3368bf923ca05b20c3c66303624f4a0c0d1df0d6607da0bfc6b30ca600140bf88750bf905fe33d86370b323d0431691ec82bf5134359938f1e91029e0af94211f1243448cb803f02e2005c0af938316d24b445d180a7108e3c9441b40a7830205fc1c380a682ff4e3c0bf94210769060622286530cf618dc0e48c8700a207bc8bf417f888a194c31b8d1b00a203920b6c0170091057e9f0867b0d6630841ca942122a6303465d8bf902be234a028c0510cf6482a0b5c0410fd202243c091e30cf22a6a04acc0d15e5010602086bf0112199425180952166517204ac16d02fe0254044904302d601043328def03024aac53884ab168e2e445209432830302240fe417f812a010401f80890cca410c53484b7129905b61d7816b812a010401f86bf03e218fc2ff8601011219948218bbb1786173c0b583b70b26026c67c912106d20db45b384f920b105ae0f8863f011219948218b35095639fc5c7802313b10256020803f0112199425181f10c7e17fc300852527724d2c2948ce10f364a546a784b71432184c5c690588083022433281f10c7e010404a830d28b60c4ca048171289605ac25a81f10c7e181404486650cba25444a7894700464454461416b914a1d1a04ac0890cca410c23280890cca07c431f9043075e05aa020c04103e218fc0448665208602540b5cbb1096a254a04ac041012a1974075c3af00c5025604a8023011219940f8863f208603ac258816b075e27640168bba82d729a4016899a81d72eb401689cc812b0224332904306750106044866503e218fc0b880410132025454284ab0f360ebc5d38547175d025604c8171011219940f8863f2086197425384b11b0a0ebc8d485471715010604486650cba010425a80948083008c0b881f101d618fc3028041138a2e9c3a682f51a3d0106016804081d705c4044866503e218fc075802302d62b8c016898482d712d4480821511fd03ae04480ea82af25a41ba8583253a092c01c415592d229bc3cd8a69098e29c20a7c68106560c9c1218175071100260048c2c8277002437d4139801204e2095c009027501c60ef85830f3602240a780710fd21082038c6590b061e6c044814f0fd204ac0e1807108b5053e3e1912f14d905369f18c130bf5052641182028287113c2bb81ea8153166c15b873f03524c6c05486f9058e1c1c37a825f02861b1c71c901303760704203870282873f94809412d86ee077c2ea82470c1e18442c69221030103d6226806a815f260c45f89ba812f02bc52986b10c924dec8988096801f1ac4324867b0c6a003a057c74326ba03d434c80ae81eb44c40fa86990b060bcc8528905284204b4056944b213603d2096c583214a1ac432481f7197e039e0b280911da902be04d8a9b0d620b8407380af06ea077c2c181e9076e0e74092c5c11cd502be7aa8a9b013619ec492888f21360194057812505c241841869409091e1032092ca9b013628840478b710916194207aca9b0c92)) (q (ReplayFast.packedGroup 6 0x18d412286910c6e07a460b8df105da1a54018829500e203846478073824604bc0cf8c531a06116424791fe80e3185430e8fdb05ae005a000c6350c6e09140f482930096185430e800100e2029434a8bd9195640741988c8505be04bc2498cb280e3091402580010c6e07a40448cb7048a012c000808917ee0224025820b199d000631a863703d20ba45f18cab04160002037c2450c6e18d41949055115232da025c2450096409c13986370c72081c101801d004e042c0378bd917c600c4164901d179e2f2c5ea406f848a01c4044806e80e3091431b86350d2a029460b8cab185e04a408f834105923112037c2730c6e342c65b82c9203a1914018404ba316007479b40378cfa1a1403c402f80e244c40378a6b005e4b5c038402f805e2a14038807300ea29a404c94570e6a238425181011646173c90a402f80ea29a43cd9457005e2c4c59b88e10b9e407a017c07300ea00dc04c802f00e2012c5838519017229a4528807128ae1cd458788e10946173c9ab404b80e601d45348037013200bc0389457015221dc05e8abd0e6a2c6c47084a303be173c02540bd817201c2054c0a900e601d4534802f00e23c3c39a82e111c2128c08088fd17da04b41eb819f27d22ae2054c075006e02a401740b985c22132054ca6314d2515c4708101095202cc4c78bed033e02a2059c5d716b902a6038911912f901ce47080750f3601bc59a803716322c340178b2100e208fc0808bed033e44645614037815201cc038802f006e0b84470809900e2515c39a80bf0946033c059928912d102cea2b937714a102a62a8807080e701bc5354037805e3c44038402f80e202e403880371eaa12fc04c80a903be160c47084a30d7a192c05e86350cc60bc403980c50a2a039c0758f1d01ae237428980e3106200bc2fe83410766334413c80ed091202cc47a8d6319be04a449391db150903b60cc815102a60ab2075c0a92072088a073c03700e21af48bd80e280e701cc7cc8144818b01c401b8f55097e18d435e82f10152160c0ef80c51e3a144c07188dd11c2192c06b85fd06820a4c07380eb01da121487c8d630166048c1098e02816702cc6b740ed9aea38d40918e0481d7123c24490f916c1039e739848f14f5035e06b80e380e23c3c05440d780e200dc7aa84bf0b0607a48d98fe111c2035c86d8331202a3e5c10840d780e200dc35e915c818b0bc434385f3086e1bc43df86f7002a0ccc1cc403780e200dc054404b833e1e044018fcf26ae245c3b687b905fa0bec20d804b027102fe0388011132502a605e806f166a282c590807514d202a456180bf00520be403789950542078414388e0817f01bc505807514d202f459a8b0d00de077c4e78b30815301bc50580a900de2c3415080710d7a2c8431a8663163241fc470406f80e2004453485b500de151c53640b785e2264428884370ded01d6008807080df01d405b80bd00de026c27b8029162501be27980710cfa01bc1798c68817b01c4008879a816f02f43cd8077016d02f605b807513360adc05e40b780ea02dc50880190f3501d605f868100e20044534896900ea1f0477587b500e213cc34093fb0cfa29b453292eb16bd02fe05b80bd80e2004453491b70f961d740ee823509e60ad40f489e3017a29341708cad038902f62da80ef255204a447040b780e202dc05cc01114d102de34081ce816729841bb8a6281530154038ca6f015204f42c18071123502a60598a69015229bc53480b5806a018a059ca6f28ae246c02087eb016a02e43688ed10b9e2c8c48d80410fd21e747b587c3000e027405b8b0f20da02cc5a140b994de246c2c18155013229bc05bc023123502d6537891b00821fa42c19457059e2f243c040b388ba07ca038c07114d102ae6708060815301dc03140a392360264364406180c200d2049c08903b10246985878080d733c4016930a80c301043f4806100d601dc3ce809901260a34048409381321e0457c9333012600b42e788c4812723042e989488123182464b8467169101ae1898061003e0bcc98481d52842512c14c80e680c300d402087e900c20c4c60f86530a5a00fc286867b05e605948c690a5048a32bc05f8b7b0122420a030c5250fea42cc4418d6b11161e02024c50b0a4a34cc6448c831e2d00d600f8016804307a4030401f8ce6006435b83110042007c579402f8e1e3c1a00fc01f004200d401780a2806b0bc40d88f47012643c48c14021806a00bc005801f0d6e01ac0038021033606c40248c250ca61ab428a91c70052026405588a3015250fc86240ab8f76155a054cb9516aa24f45d48a81150901ae010802f1ffa06c418782f100d6434c5a88c89253e00a4857406b804206c405b89aa809300a413740218092008405889aa80b327b45498a8711d619047ba404f849a05ba026c2f1065a475a024c2f121490086147865d004100d632e802f10020bc46f391bd0d4e1a8c13b402f806a282483091b9061a516c32a8089056e0bc435b867b06462bcc28990af005e31640e88cd1187206540c88ce51a32318463f826701da1da2017c1ab146900966a78d25248d008617886b7210d007e2998653003e001c83086b70d5a488c28380251b6e0082012c42918e90086283800b00b22d440d880911a6203fc4f68641054219843f48f6b162e0aca00fc52500b2418400580072616) (ReplayFast.packedGroup 6 0x34ac05c40e3a6c625aa035c583005a01ac067899912d503863f480411235037e22b806109a213dc0b540d786e200ba068c297202d03163438183263a05a2061c6c1009902fe131826d043902f66ad84d71b2d02e6292800c8003000438740b58002050a02ec00100b902be000839881530004331409b800221c2047c00115a9021600089e080f70004597407380024632037c0011e0501b60008d8680cf000461c405b8002474a02cc0011e0101560008c6c809f0004966404d80021a5a023c00b0cba02d2012c90512e5002e00b8025008e002c02c40478002079a012c00b005e011c25b802511aa03fc003925c808f011c772804c808f002c00f93fd008e491c0278a4525962582027c02f0016011c9fe800d248e013c00f804b0fe21ef43f3875f1dd61fa43d587eb0c820a8402d80cf00a218a427a85190d424afc7a18d2912060c0417f82bf086604ec095810f1faa01b426e84db0b8a11041f1404fa26a013600589ec8097336c61340478016011c00f8aac808f011c005865d00960ba4923802919b61f9c775865d005e0e742678eb900761d8a025c0010a26197417480d10221011e0038047024e06d4177804b01fe31e4027867e8097001c02390430fd23dac093800b13da138491a40478016007c0008bbf0a1a06d46f386c305de0a5c438918d21b600340ad804d116a05341f884d316c500ee00082f10d820a5c3868e4d001b0034008805500762b6c01d805511f6012c0178065008e27ec00682e3011e3c3c56e405580aa012c0178067001a3d5425f809900de011c008807b16de01cc1b882a1023501ee025800d1eaa12fc02a83f500220e74017837300f607a40ef812480f72484006406f80de011c468406f801a004402a804b005e03c449a4067810a003202ac05500ce012c00686bd05e2011c2899325086e1bc4335806f2072088c038d0450de501be0068011008e012c01791b50b8208ec26a8a2e80cf2cec00680111696012c7aa84a3005e045c48c405580aa0032023c00d2232294c01dc0470072019c0cf803b00de175c038851103c2175c8148f290edd01c62a0867501324a22033c047019e01c401d81e10072003403393ab005e03dc541406780e2003401d81e10bae00e403d8067099a00bc07b936b16e1019e01c806f00760784286800d0d7601c403d8067013603dc01793af2762210c0d9409ba36e2dc203dc7cb0eba2e7415a4071801a1aec286803b03c2175c03784c900ce01c432791f880e300342648735024228c431185712502339c07f836d26d20ad2033c07b24e500ee01c800d00e2019c014804700762a149ad802f034a045a01dc0a900ce00a400682f300de19d401c935b005e170401d84b3034e1c7408b809a81530034262802f094600e4038806700520264179806f0cea17042a38117034e2f4c04dd3431675025e259802e80cf019c4de8039001a025c25184c5097e00bc08b89ac812f01c419180af1376019c01c800d137a4d6c01781df03d212cc0328e33234635ca038d131001901be0068a9b012e011a033c0110019012e9ad800c808f019c006ca99001a2a6c03080571526011c006809b153216dc54d8061120a39fc4b74047801a2a6c54c8061120a026c02385bd042a39fc4df4047801a2a6c54c806100ae2a4a006c00d1532005c54c804b098e2a5c02585d315321a640b5807110b2011c549404b952e2a644b7806f00e22a4c067815916fe012a037ca97153201043f487c301122ff41b685cf0c7a1f444b781330d3219d40378a7521aa00bc0b581af19f901be53a87c51505003654c80a900de003405480b90ae22a640058089003e2a6c31e816f1ad24bda05cca990152002c02087e90f86022400f8a9b0cea02e40b781d7225e2e845a782150f8a2dca05cc0b9153202a400580410fd21f443e18089003e2a6c31e8133152d02e654c80a900df002c00f8a9b00821fa43e180890b06077c897806e81532a6400f8a9b000e2a4c339863d0cea00fc42c8a97019e25bc08285d315762a0a041c5d50cea20240bc89f880f70be43a98f6b1dd61db431d91ca80eb0dd40174073802228ba038c03f152501be4e084c7173d019e0088a928097001c8f185d114e900c67488b63225e2daa000c5a5006201bc30e80670c2a012c16b834100e2046400086910d1618d431c83af0766124c24e856701863d2a025c07100620cc40398be301be012a039c031066e0cc40388493191e18d4681812f014901c6033806f0062000430a861d05b60cc497e406780de00c431a806706820b240388c9f18c2029434886930d16048c08e8bf7205a086a038c06f00ce0b2401883410c6e18d404480a5048a07a434a8c851892048c08e8bd9205a30ba033c06f1a16022412286370c6a07a4033406f8c6e09140f4863500de342c03d8caa80df18d4174403180620914892863505ca18dc31c81e919561a5414a91f700c24efc03482f919e900c689286150c3a18d4018827504e6297a018c245045e3d4c5938e2d0c6e07a4348863505da37c460b8c8f052a01cc01840018c6e18e41228001010601fc194905500de32dc6728c2300c208e497f8835107620cc2ee8d3e8003000406f8fdf00e21a44349868b1e6e0d2483b8c03003638b42148c75289101c600080df048a30f484d80bb0d162bd2025cfdf09261862000c04b0002))) (q (q (ReplayFast.packedGroup 6 0x1dc00b8313271e1b3418a8e2d005a0b14160802b26b6003a016c1e90cda02ac0518e2e8057000c03b81e9002e337c055401f8d6617f400190510532195487f8ae901b632fa009c02b003a4be45f3400380061924359801327690066150803a80074e3c3598003050209fc2b54003803244fc0014019804a000c9c780a9003200b4022801f05c900662e9803b271e02a40e78019000d000e023808700060062043c00703be001c2ea938f01524b6c003819d00750126017839d011e3964725820f1add005e024801680c307842e7928d24da0db43ac8f0d0a2e021c2418242802f151402385450a4a003401283db0a8a009401f800726964ee4400802f002e02a42ed85b31179005e012802f0b06149440093b919c200342ed80a90b66005c024808f125e07840304049900217bc32994210a1607ec02440c9886200ba05fc5b50b11001e0038aaa8043001c01040b9800e0a0a055c007154502a60038aae8147001c34a409b800e2eca04ac0071471024e0038bbc8123001c4fb408f800e2622045c00718690226003933e8103001c5b44079800e2972030c0071351015e0038b5a8097001c55b4047800e29fa020c00712f100ee00389f2806b001c5464031800e21b2016c00712c900960038ab2803f0bc4289808e802f19ec039400b800e01dc5de40099b9e0032003c017000e14440048ba5005a0024003800b019e115c00b801f0cba003427a867300c600d4012402d8012001c16c8046800f001c01683af008d001e003802d002e00245c48046800f007c016800b0132005c33986c1006200ec020809913be001c6668a0c8083001c4bb813f0fde1f344bd850912b500ee01d89b313aa26944ec8c93017100ee4ef8099000e28344c58b568063277c98789a10a6100b600b86c1001201043f5800b003e1974016806301522014067800d199a0142016c009002e002c00f86c10ce6197403180a9100a0034067897712da25ec649896a802f007c004865d00c600b40058017006a0bcc0ac8031130100d67ab888b00ae4cb200bc01f00121974031802d001600d400b83590112413200bc01f0012002c01680350cba018c00b80410fd21e740409347001a033c253917d06da432406540358cba018c881888b05e64c22016c0170cba007c005800900c600b40124031a612015a012c0410fd23dac003865d02d61e048f186d901020092016c09900ae30340be40258c1619dc97889dc801700fc004c02d001601043f58025001a00240308d2b14f1002600480250016003401880350d7e01e201ac0410fd600b40538d2b006900c60168025001a002c00486bf0ce625cc05381e915e6037c0ed8a87181a02da012c00b0082002433e8073004a0bc401883f5006b1fa4003802d014e00d40484031805a002433e8073001601043f486bf134e02448048b64804b026c004400b8012002c18f80168013033c004800b00821fa4012803b03ae00c4016800b00821fa47b582af0c22024c0254031805a00c201dc009001601043f4802d00620024005802505e6007c32e809d1852144c83e818320e22034153808a801300940168009019e00ec606809d07d2144c83e841501fe005c1b680410fd21e748fd8a8680770024016816f002e01043f4803180622aa453c85d1012100c60168e3c8013033c00f8025006200ec02087e905e600b4004800d0a0e46cc01e80990122025404e8537210641ac0644095805a01861e98aa8801301043f887bd0fce3bac3f787390fd2075c1db84f5005a024400484a7009700a45434009800e00b402592bf1a52480c7a180bf02ea034c554885d0ba20022025c02d155900ee02087e71dd600b436082970152033c006870d155900c600b802904de005c014809903ae00b49cc800700961fa43f387c31dd6243406886c100b2001c018803b0411009601680250132018400b80410fd2029c0484061804a0264016801f0d8202a403080a702d50186016801f2732001c05380a2804b00940058095002d009601680410fd6033c01293fd001a029c028402580821fa4016801f004a0fd403080a79552174c4b940618fd200b400f9399000e1e0401ac02d01b225ca012c02d2732269c71e8780803f007c05580ce803f0184482802d014e007c01285d3155100960538061005a009200fc06101aa0fd401a80410fd200b40488025006a010400f800701b300b43f98a5681ab150401a80410fd200b44d38e3d0121029e0538060811328cc64391e51991015e02b8104805b39742e785d514fa246c02087e90f86022401680d507d2075c891836d0ea9035648d80410fd203fc06c40b98152003203fc4e9001901ae84a800c805b00b406a806b005a01fc4ef891b00821f9c04480e10fa21f0c3c0809912f625dc413896d0c7a2ff489787c502e60db41b7837912d60a941348c6280ff00b410a891b011203843e1807f01aa491405c407f80d6085448d80410fce3bac3f580e101aa01fc0068051019d03562e7897680ff111c4ef87d10f0225ec4bb88cf12e901ae48d80410fd6022407087c300c214440359073001a01fc7f49363105d01fe03f8415005a0db45fe883480d7246c03080410fd6022407087c30b0601ac60687f5005a03544bb85cf17fa01441b6800d0a22023c9e88d2281732ff4973406b923601043f5808901c2038c2c189a700d6) (ReplayFast.packedGroup 6 0x17635c800480b70004567405780022942028c001159501360008ac88097000447b404780020b8a022c00111710106000897e807f0004577403d80022bda01dc669000900de0008a56805f00044b3402986a20012008c00500ee004401489b0805b128c7b280048053021c9fd402580020b8c010d11b0009007669e80048037130c0024007a2620012000c0052262001400d9325000a000435e85f48003033c002802505e23d54017801b28a6019c14d8341002200e433981e905c21af40008161013e00741a7802d091e337a000c005005e006c35e94530042000401283410072001c01b8028800300147aa802f00360b843338000806f001401780110ce607a41788f5500360b84333800d0d7a004c02d83a5069e50f40164029800a00dc6a14007807219cc0038005005200441248f55094619e401d810120ea422201dc0050022003404c899f1e4a2672014c0050022000c01782e10052287a01bd11100c900d60088004806301d40e3402fa16e0012014c675001a285450b895d0166284a012c00522221af41fc401fa6b6001200dc0052222001488c86870c3e20fc00f8689086e006a00fcb770e7e0f5c0388014803719ac38580d90e2d005e00b801b004a00a406a801f1ab900a676784d71c49009606f80d90179006e00d80df01b2366a00dcda301aa3b4a00bc0851c4e00bc01d400f820201f4046400980ca0882002c00d006a00a4002400785e201dc04380c2800b000c00286730112001c04c80170171001e01f80050ce607a4051801b05e214340618c3104c21bda002c0070132001400b8035026e0292003c035007e001c0028003002e00243ac87c70096003c02081e11ff20092014c1010149002603c803f000e001400180170096003c02081e100120abc3e583a6801f00fc33a800700e6009403b857309ee077c40440098e9e1dc401f8675000e15040f0926d02f6040408184ff0516053a002c0350006022400b8009001e02643fc87b520ba011c1b6800306ee001c86480a9004a024401881130009003e01f800706ee00dc0234009802e0024007800706ee033c0528101004a01040308046801f00fc05540098006022480f80a4800b00140049347001d005e00b805d008d005e00b80070b9e009200bc159002e0102011c00d0131008617880870099006606b80d122f900369c180190046003406d8006801b00a401181e927060034174803d00464e0c3398020807b00349c182eb0046000c045831901c2397a01dce291dba135c76b402380324e0c0074019a70600342228c0d007a12f4001802317260e3c68d80e5045a03fc0eb808101120062011d383007a028c9c18007097a1114a0093a906da03fc9468024803f367c26b8da2801b0034008800d003e0e3c007401f803e0034288940105e2011200fc01f0212007c006839b22c5007e006800f088a003425e83af1a360e3c0659104801b144400684bf1ecd0036036802301fe0034a00836d004a001c051928c801b0034036802305da029405181e921ba038a006c00d280201b4178802321ba028c0f486f7018500360368eb70046024c003844506da00ec0a3805100ae017c1bf933b004a02540068573003d017e02b93a500d9015e03682f11d6e00ec23c80a5088a303404d805f012e1c740614051828e066c0118479014a001c07f865b088a1284830806b021a0224012857300ae303404d809700a21c54098405786da001c00fc057003d00ee01182f100da11e408384450076302c03d925900fe023ca0690ca80f7008c03d403b85e200c40368479020e00ec0588077018500ee1788023088a02b405d830b0322432c9488c0d070600ec02789b6816301b40838eb7011e475c0588a09018902c601180b1204a01ee606807a80db3494067937d000e01b42eb844525060294011807b03c24dd43b7910900f101ee36080a303d202da036d37d0046010202ec5d10049012621480be800310a4000401980323152013c4ff01a6035c236400b8ae2002c113401b9176006c17880ff036a14340b391bd0322147a00dd1bd01fe06d428682f102ce1b0c0738353029619cc59680c700da017401f80031bce45cc013801b01f6027c7cc82e104d6130403d80b501460122063c6f3018e17ea073cde711bd038e0328d6c810b36a43958d5e80ff021403f40e18052028a02bc4f509f2015a000c00107d900be1de802e81bf0f1c017406580ca00ba06ec5bb005d036e2e0802e81b30eec01740d5878200ba069c4ad005d0346252802e818b134429f40bf89a20fc2047c4d11f010036277800c810f141c00640858a06003203bc67d0019004e008801280c70bcc0624037806e01ca02fcc0d01b9011600889968077143c02f402b86d6021200bc5d30049003e001806280171a0440840038d6617f40018077001e00340018655002e1acc015803b001644647a884a3008a2a1c01c80cf0aaa295a022c045013219e4067897714b62c7c47740458132077c06785cf007219e4a118a5104524cda005c03b002e00ac04c800f001a19e4001938f0152001c00580a3017d00ee001829905e642940ea402d9ac619140168129023a354c1068d54805b099410c8a26805724140018b290016001c9c780a9001e003433c8017014602ac27a80be803f028c404400f8a661acc001865521fe17f48288225003e)) (q (ReplayFast.packedGroup 5 0x24553400d801a08da00ec00d1509006602e800d015d005602e8058802701742fa4011801a25b2007c00d150d002e0068a888003007c006803700ae01d406d8001012200ba000c00d00ba00dc06d80010016001402c86af0066004a000c0090001002e00f8007001a00dc02b80750006026400580cf01a2032402d867500a2173c00780470081003e006805700aa077c9c2400b819e003401b805700ea002c006809900ae01442e781370095002e01b80030016003402b807500aa003402b80d1013200643d0878902ba01ac01e400b801a00dc2ea8057013201d400189df001a015c09b80448013002c038800d0012002c00e8003006a00e4013809900222a1c5d6819f095200540074011801a08d43218029007e2a140cf802d15ae004201fc02d001a026403e87b9019e014c02a4027804a0024039807901ba010c3354015803e0192004c00d001600540128061000600d44e9894d150e00fc034810105160ad43ac8f6b0e721db45b68bad00da03740044015806a01dc00589ed002a00e4080807f0016005403080290c8602143b6880b0d3a145404082b50eb61e8c4b9828b20522db40cd80cf27c601b40138a78810b3dac15a808183b64a7203fc035001600da03bc02900160a840fc876100e300d401b40158016003401a8a86801701c403b867500160034038801500fe173c46b407f801a01c403b85b5002a19d49bc8a7309f2015200ac05d001a01c403b80290b6a077c03f80591516139c45e82f507ae005203fc07100ee19d4005c00d0b6a015c4b6800b007101de038800d00062a3a038c08f003e16d42b880751b5501ae28c8f5e80ab01dc046404f80ba17f2022c045008f07840bd4013801a015c021866b1b3a0164009403181b600c201dd2150c12182c842400b81de4aa4094800a805700344da402980ba49ea010c00d000e026200ec08500410016010806700360224002901d007617f2002c02100ce006c038803b00060204002912325220162002c0210036019c001808100e2022401d805f000a0154315802b1f790016010805f00ce00ec01a801b011201c4023800301020014179806b0bfa0454463801d010e00a40c18455009d00a60108067003601c405f803b0bfa01fc0c28b83019a00a400b400585e6001494880c104660154851402b80564c6a00dc01b00cd02468a2808f820200e2046c08700f5022e2eb80a0809b00341ce401380ea035c026400580260012000c00114b10226000873c810b0004239408180020d7a03fc00108dd01ee9fd800480f34ebc002407180024f5a036d279000901ae000930880cf1cd400240618c9e001202fc64b0009) (q (ReplayFast.packedGroup 3 0x75c0018067004a000402a843f000e128c00280090232013c12685ab02c61b5497e813515520a7c41692ad1239002600185e905e6429465f804e800f000403a800300ce128c003805522fa1e843e387a50eba036c0ef83fe800f000403a800300ce128c00380210115001e0ab8001801e000400180050072036c03280ef000e00ac021866b1ace01cc0cf801c800f000406d80ef03be000c002854709e600441798043003235da001c0030012002a001c0030012009c03a802912a6077c06d8091000e230c011893f00aa020c0688b79123d00a60138075020200a402a800912ea036c8a240298202009c27b8030804f) (ReplayFast.packedGroup 2 0x3e00d4001800100ce128c00380050012008c01c8101014e00ea004c01b00050016001800500120bcc2898015013a00640314009809a0154001806700be010c00985eb00920024027848b0b56121c00b913d00f601bc0744009801a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31495 : (runProg 6 (evenMask 217) (s31495,get4 s31495 0) p31495).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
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
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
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
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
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
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h29 h30 h64 h76 h78 h84 h90 h93 h99 h104 h107 h116 h117 h118 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s31495 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3877,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z964 u67 67) u84 84),Z5438,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1935,Z6040,Z1935,Z1935⟩,⟨(R u57 Z2939 57),(R Z7200 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4511,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5541 u29 29) u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2187,(R Z6288 u116 116),Z2187,Z2187⟩,⟨(R u62 Z3191 62),(R Z7588 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u26 Z456 26),(R Z4833 u76 76),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1572,Z5658,Z1572,Z1572⟩,⟨(R u126 Z2377 126),(R (R Z6552 u28 28) u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3415⟩,⟨⟨(R u7 Z723 7),Z5237,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1741,Z5773,Z1741,Z1741⟩,⟨(R Z2556 u117 117),Z6814,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4023 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u20 Z996 20) u28 28),Z5465,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u7 Z1993 7),Z6092,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),(R Z7353 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4648,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R (R Z5568 u29 29) u93 93) u117 117),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u107 Z2238 107),(R Z6344 u116 116),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3234 u64 64),(R Z7688 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z550,(R (R Z4855 u76 76) u117 117),Z550,Z550⟩,⟨(R Z1605 u93 93),Z5688,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2425,(R Z6622 u116 116),Z2425,Z2425⟩,Z3449⟩,⟨⟨Z778,Z5261,Z778,Z778⟩,⟨Z1761,(R Z5828 u117 117),Z1761,Z1761⟩,⟨(R u99 Z2651 99),(R Z6872 u116 116),(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4328,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1101 u30 30),(R Z5495 u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 Z2100 57),(R Z6164 u116 116),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3022 57),(R Z7444 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z334,(R Z4778 u76 76),Z334,Z334⟩,⟨Z1368,Z5592,Z1368,Z1368⟩,⟨(R u107 Z2273 107),(R Z6410 u28 28),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z4885 u76 76) u117 117),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1649,Z5712,Z1649,Z1649⟩,⟨Z2454,(R Z6712 u116 116),Z2454,Z2454⟩,Z3521⟩,⟨⟨(R u1 Z823 1),(R Z5288 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1834,Z5862,Z1834,Z1834⟩,⟨(R u20 Z2682 20),(R Z6961 u28 28),(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3775⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4400 u29 29) u93 93),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u7 Z1137 7),(R (R Z5521 u29 29) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2149,(R Z6226 u116 116),Z2149,Z2149⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z7526 u28 28) u104 104),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4814 u29 29) u76 76) u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1427,Z5630,Z1427,Z1427⟩,⟨Z2323,Z6480,Z2323,Z2323⟩,⟨Z3355,(R Z7851 u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z696 78),Z5216,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u65 Z1695 65),Z5741,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2499,Z6779,Z2499,Z2499⟩,Z3575⟩,⟨⟨(R u26 Z882 26),(R (R Z5418 u29 29) u93 93),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1893,Z5988,Z1893,Z1893⟩,⟨Z2842,Z7071,Z2842,Z2842⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3881,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u20 Z971 20),Z5448,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1945,Z6048,Z1945,Z1945⟩,⟨(R u57 Z2943 57),(R Z7217 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z268 u14 14),Z4528,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1184,(R (R Z5546 u29 29) u93 93),Z1184,Z1184⟩,⟨(R u107 Z2219 107),Z6300,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u126 Z3199 126),(R Z7593 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u78 Z484 78),(R Z4841 u76 76),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1584,Z5665,Z1584,Z1584⟩,⟨(R u126 Z2386 126),(R Z6560 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3424⟩,⟨⟨(R u71 Z739 71),(R Z5243 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1749,Z5778,Z1749,Z1749⟩,⟨(R Z2582 u58 58),(R Z6829 u28 28),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4199 u29 29) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1046,(R Z5469 u117 117),Z1046,Z1046⟩,⟨(R u71 Z2019 71),Z6104,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2959 121),(R (R Z7390 u104 104) u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4688,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1277 121),(R (R (R Z5573 u29 29) u93 93) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2255,Z6360,Z2255,Z2255⟩,⟨Z3258,(R Z7735 u28 28),Z3258,Z3258⟩⟩,⟨⟨Z557,(R Z4862 u76 76),Z557,Z557⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5693,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2433 107),(R Z6668 u116 116),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3472⟩,⟨⟨Z783,Z5266,Z783,Z783⟩,⟨(R u107 (R u99 Z1793 99) 107),(R Z5839 u117 117),(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,⟨Z2657,(R Z6881 u116 116),Z2657,Z2657⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4371 u29 29) u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1108,Z5502,Z1108,Z1108⟩,⟨(R u121 Z2117 121),Z6178,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3045 121),(R Z7491 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4799 u29 29) u76 76) u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1375,Z5602,Z1375,Z1375⟩,⟨Z2280,(R Z6432 u104 104),Z2280,Z2280⟩,⟨Z3321,(R Z7767 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4890 u76 76) u117 117),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1653,Z5725,Z1653,Z1653⟩,⟨Z2459,Z6734,Z2459,Z2459⟩,Z3528⟩,⟨⟨(R u65 Z847 65),(R Z5294 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1838,Z5956,Z1838,Z1838⟩,⟨Z2740,(R Z6993 u28 28),Z2740,Z2740⟩,Z3782⟩⟩,⟨⟨⟨Z180,(R (R (R Z4408 u29 29) u93 93) u117 117),Z180,Z180⟩,⟨(R u7 Z1145 7),(R (R Z5526 u29 29) u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2160 u58 58),Z6240,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3116,(R Z7530 u28 28),Z3116,Z3116⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4819 u29 29) u76 76) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5636,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2342,Z6492,Z2342,Z2342⟩,Z3375⟩,⟨⟨(R u78 Z702 78),(R (R Z5223 u29 29) u93 93),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u65 Z1703 65),(R Z5748 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2504 u104 104),Z6793,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3611⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5423 u29 29) u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1899,Z5998,Z1899,Z1899⟩,⟨(R u120 Z2857 120),Z7091,(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3886,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z977 20),Z5453,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z6062 u28 28),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u57 Z2947 57),(R (R Z7255 u28 28) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z287 78),Z4587,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u120 Z1212 120),(R (R Z5559 u29 29) u93 93),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u107 (R u99 Z2223 99) 107),(R Z6312 u28 28),(R u107 (R u99 Z2223 99) 107),(R u107 (R u99 Z2223 99) 107)⟩,⟨(R u126 Z3205 126),(R (R Z7625 u104 104) u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4845 u76 76) u117 117),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1589,Z5670,Z1589,Z1589⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6580,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3430⟩,⟨⟨(R u71 Z746 71),Z5251,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1753,(R Z5785 u117 117),Z1753,Z1753⟩,⟨Z2596,(R Z6839 u28 28),Z2596,Z2596⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4224,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5483,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2041,Z6116,Z2041,Z2041⟩,⟨(R u121 Z2963 121),(R Z7406 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4720 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5580 u29 29) u93 93),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2259,Z6380,Z2259,Z2259⟩,⟨(R u126 Z3291 126),(R (R Z7739 u28 28) u116 116),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4867 u76 76),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1637,(R Z5698 u117 117),Z1637,Z1637⟩,⟨(R u107 Z2438 107),(R (R Z6682 u104 104) u116 116),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3501⟩,⟨⟨(R u78 Z798 78),Z5271,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u107 (R u99 Z1805 99) 107),Z5846,(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨Z2668,(R Z6896 u104 104),Z2668,Z2668⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4380 u29 29) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1119,(R (R Z5511 u29 29) u93 93),Z1119,Z1119⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6192,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z3055 121),Z7498,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4805 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1384,Z5609,Z1384,Z1384⟩,⟨Z2295,(R Z6444 u116 116),Z2295,Z2295⟩,⟨Z3325,(R Z7806 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u78 Z685 78),(R Z4896 u76 76),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1657,Z5730,Z1657,Z1657⟩,⟨Z2469,(R Z6746 u116 116),Z2469,Z2469⟩,Z3546⟩,⟨⟨(R u65 Z854 65),Z5301,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 Z1853 99),Z5964,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u62 Z2780 62),(R (R Z6999 u28 28) u116 116),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3803⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z4420 u29 29) u93 93),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u71 Z1158 71),(R (R Z5531 u29 29) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2166,(R Z6254 u28 28),Z2166,Z2166⟩,⟨(R Z3121 u116 116),(R Z7562 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4824 u29 29) u76 76) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5643 u117 117),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2347,Z6520,Z2347,Z2347⟩,Z3382⟩,⟨⟨(R u7 Z707 7),(R (R Z5228 u29 29) u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1723,Z5763,Z1723,Z1723⟩,⟨(R u57 Z2509 57),(R Z6801 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3619⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5427 u29 29) u93 93) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1921 u117 117),(R Z6012 u104 104),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R Z2877 u117 117),(R Z7126 u116 116),(R Z2877 u117 117),(R Z2877 u117 117)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3997 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z986 20),Z5459,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u7 Z1981 7),Z6080,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2951 121),(R Z7288 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4635 u117 117),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u120 Z1224 120),(R (R Z5564 u29 29) u93 93),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u107 (R u99 Z2230 99) 107),(R Z6332 u104 104),(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,⟨Z3211,(R Z7648 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u107 Z538 107),(R Z4851 u76 76),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1601 u93 93),Z5682,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2404,(R Z6594 u116 116),Z2404,Z2404⟩,Z3443⟩,⟨⟨Z754,Z5256,Z754,Z754⟩,⟨Z1757,Z5821,Z1757,Z1757⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6858 u104 104),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4251,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1082,(R Z5490 u117 117),Z1082,Z1082⟩,⟨(R Z2054 u56 56),Z6136,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7412,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4771 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1358,Z5587,Z1358,Z1358⟩,⟨(R Z2267 u43 43),(R Z6396 u116 116),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7744 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4879 u76 76) u117 117),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1641,Z5707,Z1641,Z1641⟩,⟨Z2443,Z6700,Z2443,Z2443⟩,Z3512⟩,⟨⟨(R Z809 u76 76),Z5276,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1829,Z5855,Z1829,Z1829⟩,⟨(R u20 Z2675 20),Z6923,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4392 u29 29) u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1128 u118 118),(R (R Z5516 u29 29) u93 93),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2140,Z6212,Z2140,Z2140⟩,⟨(R u121 Z3059 121),Z7514,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4809 u76 76) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1390,(R Z5613 u117 117),Z1390,Z1390⟩,⟨Z2316,(R Z6456 u28 28),Z2316,Z2316⟩,⟨Z3341,(R Z7838 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z691 78),(R Z4903 u76 76),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u1 Z1668 1),(R Z5734 u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2480 u64 64),(R Z6762 u116 116),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3568⟩,⟨⟨(R u26 Z873 26),Z5306,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1874,Z5974,Z1874,Z1874⟩,⟨(R u62 Z2792 62),(R Z7032 u116 116),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4484,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5536 u29 29) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2177,(R Z6276 u104 104),Z2177,Z2177⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7578 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4828 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1560,Z5653,Z1560,Z1560⟩,⟨(R u62 Z2356 62),(R Z6538 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3388⟩,⟨⟨(R u7 Z716 7),(R (R Z5233 u29 29) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1732,Z5768,Z1732,Z1732⟩,⟨(R u121 Z2541 121),Z6805,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3635⟩,⟨⟨(R u20 Z926 20),Z5433,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1927,(R Z6024 u116 116),Z1927,Z1927⟩,⟨(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R Z7147 u104 104),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120)⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3878,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z5439 u117 117),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1936,Z6042,Z1936,Z1936⟩,⟨(R u57 Z2940 57),Z7202,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4516,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1175 71),(R (R Z5543 u29 29) u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2188,Z6292,Z2188,Z2188⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z7589 u28 28),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u26 Z460 26),(R (R Z4834 u76 76) u117 117),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R Z1574 u29 29),(R Z5659 u117 117),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u126 Z2380 126),(R Z6554 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3417⟩,⟨⟨(R u7 Z725 7),Z5239,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1743,Z5774,Z1743,Z1743⟩,⟨Z2560,Z6815,Z2560,Z2560⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4024 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,Z5466,Z1023,Z1023⟩,⟨(R u7 Z1997 7),(R Z6094 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2956 121),(R Z7358 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z310 7),Z4652,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z5570 u29 29) u93 93),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2242,Z6348,Z2242,Z2242⟩,⟨Z3254,(R (R Z7695 u28 28) u116 116),Z3254,Z3254⟩⟩,⟨⟨Z551,(R Z4857 u76 76),Z551,Z551⟩,⟨Z1606,(R Z5689 u117 117),Z1606,Z1606⟩,⟨(R u107 Z2428 107),(R Z6656 u104 104),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3469⟩,⟨⟨(R Z779 u14 14),Z5262,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1762,(R Z5833 u117 117),Z1762,Z1762⟩,⟨Z2652,(R Z6875 u104 104),Z2652,Z2652⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4340,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1102 u30 30),Z5497,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2105 u43 43),Z6172,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u57 Z3029 57),(R (R Z7451 u28 28) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4779 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1370,Z5593,Z1370,Z1370⟩,⟨(R u107 Z2274 107),(R Z6412 u28 28),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u126 Z3306 126),(R (R Z7762 u28 28) u104 104),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4887 u76 76),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1650,(R Z5713 u117 117),Z1650,Z1650⟩,⟨Z2455,Z6723,Z2455,Z2455⟩,Z3522⟩,⟨⟨(R u65 Z840 65),Z5290,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1835,(R Z5865 u117 117),Z1835,Z1835⟩,⟨(R u20 Z2686 20),Z6965,(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3776⟩⟩,⟨⟨⟨Z159,(R (R Z4403 u29 29) u93 93),Z159,Z159⟩,⟨(R u7 Z1139 7),(R (R Z5522 u29 29) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2151,(R Z6228 u116 116),Z2151,Z2151⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7527 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z386 u104 104),(R (R (R Z4815 u29 29) u76 76) u93 93),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5632,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2332,Z6484,Z2332,Z2332⟩,Z3359⟩,⟨⟨(R u78 Z699 78),(R Z5218 u117 117),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5742,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R Z2501 u104 104),Z6780,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3579⟩,⟨⟨Z897,(R (R Z5419 u29 29) u93 93),Z897,Z897⟩,⟨Z1894,(R Z5990 u28 28),Z1894,Z1894⟩,⟨(R Z2848 u56 56),(R Z7080 u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3882,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u20 Z973 20),Z5449,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1957,Z6050,Z1957,Z1957⟩,⟨(R u57 Z2944 57),(R Z7248 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4540 u117 117),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u20 Z1193 20),(R (R (R Z5547 u29 29) u93 93) u117 117),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u107 (R u99 Z2220 99) 107),Z6304,(R u107 (R u99 Z2220 99) 107),(R u107 (R u99 Z2220 99) 107)⟩,⟨(R u126 Z3200 126),(R Z7594 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4842 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1585,Z5666,Z1585,Z1585⟩,⟨(R u126 Z2388 126),(R (R Z6562 u28 28) u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3425⟩,⟨⟨(R u71 Z740 71),Z5247,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1750,(R Z5779 u117 117),Z1750,Z1750⟩,⟨(R Z2584 u58 58),Z6835,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4200 u29 29) u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1049 u29 29),Z5471,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6108,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z2960 121),(R Z7393 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4691,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5575 u29 29) u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2256,(R Z6362 u28 28),Z2256,Z2256⟩,⟨Z3259,(R (R Z7736 u28 28) u104 104),Z3259,Z3259⟩⟩,⟨⟨Z559,(R Z4863 u76 76),Z559,Z559⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5694 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2434 107),Z6672,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3473⟩,⟨⟨(R u78 Z787 78),Z5267,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u107 (R u99 Z1796 99) 107),Z5841,(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,⟨(R u99 Z2658 99),(R Z6883 u116 116),(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4372 u29 29) u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1113,Z5508,Z1113,Z1113⟩,⟨(R u121 Z2119 121),Z6180,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3046 121),Z7493,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4801 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1376,(R Z5604 u117 117),Z1376,Z1376⟩,⟨Z2282,Z6436,Z2282,Z2282⟩,⟨Z3322,(R (R Z7768 u28 28) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u78 Z681 78),(R Z4892 u76 76),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1654,Z5726,Z1654,Z1654⟩,⟨Z2461,Z6735,Z2461,Z2461⟩,Z3530⟩,⟨⟨(R u65 Z849 65),Z5296,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1844,Z5958,Z1844,Z1844⟩,⟨Z2744,(R Z6995 u28 28),Z2744,Z2744⟩,Z3783⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R Z4415 u29 29) u93 93),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1146 7),(R (R Z5527 u29 29) u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2161 u58 58),Z6244,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R Z3118 u116 116),(R Z7544 u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4820 u29 29) u76 76) u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5639 u117 117),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2344,Z6500,Z2344,Z2344⟩,Z3376⟩,⟨⟨(R u78 Z703 78),(R (R Z5224 u29 29) u93 93),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u65 Z1704 65),(R Z5749 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2505 u104 104),Z6795,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3613⟩,⟨⟨(R Z913 u84 84),(R (R Z5424 u29 29) u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1902,Z6000,Z1902,Z1902⟩,⟨(R u120 Z2858 120),Z7096,(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3984 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z980 20),Z5454,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1975 u118 118),Z6068,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R u57 Z2948 57) u58 58),Z7266,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u78 Z288 78),Z4623,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u120 Z1217 120),(R (R Z5560 u29 29) u93 93),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u107 (R u99 Z2224 99) 107),Z6316,(R u107 (R u99 Z2224 99) 107),(R u107 (R u99 Z2224 99) 107)⟩,⟨(R u126 Z3206 126),(R Z7628 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4847 u76 76),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1597,Z5671,Z1597,Z1597⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6584 u104 104),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3433⟩,⟨⟨(R u71 Z748 71),Z5252,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1754,Z5788,Z1754,Z1754⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6844 u28 28),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4236,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5487,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2048,Z6120,Z2048,Z2048⟩,⟨(R u121 Z2964 121),Z7407,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4732,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R Z5582 u29 29) u93 93) u117 117),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2260,Z6386,Z2260,Z2260⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z7740 u28 28),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4876 u76 76),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1638,Z5700,Z1638,Z1638⟩,⟨(R u107 Z2439 107),(R (R Z6684 u104 104) u116 116),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3503⟩,⟨⟨(R u78 Z799 78),Z5272,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u107 (R u99 Z1808 99) 107),(R Z5848 u117 117),(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨Z2669,Z6909,Z2669,Z2669⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4383 u29 29) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1124 u118 118),(R (R Z5513 u29 29) u93 93),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2126 121),(R Z6194 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7499 u116 116),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4806 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1386,Z5610,Z1386,Z1386⟩,⟨Z2297,Z6448,Z2297,Z2297⟩,⟨Z3333,(R Z7809 u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u78 Z687 78),(R Z4897 u76 76),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1658,Z5731,Z1658,Z1658⟩,⟨Z2472,Z6750,Z2472,Z2472⟩,Z3563⟩,⟨⟨(R u65 Z856 65),Z5302,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1859,Z5968,Z1859,Z1859⟩,⟨(R u62 Z2781 62),Z7003,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3805⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R Z4456 u117 117),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u71 Z1161 71),(R (R Z5532 u29 29) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2171,(R Z6256 u28 28),Z2171,Z2171⟩,⟨Z3124,(R Z7564 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4825 u29 29) u76 76) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5645,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2348,Z6524,Z2348,Z2348⟩,Z3384⟩,⟨⟨(R u7 Z710 7),(R (R Z5229 u29 29) u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1724,(R Z5764 u117 117),Z1724,Z1724⟩,⟨(R u57 Z2512 57),Z6802,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3620⟩,⟨⟨Z917,(R (R Z5429 u29 29) u93 93),Z917,Z917⟩,⟨(R Z1923 u117 117),Z6016,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u120 Z2913 120),(R Z7128 u28 28),(R u120 Z2913 120),(R u120 Z2913 120)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4004 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z989 20),(R Z5460 u117 117),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u7 Z1986 7),(R Z6082 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2952 121),(R Z7322 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z292,(R Z4636 u117 117),Z292,Z292⟩,⟨(R u120 Z1228 120),(R (R Z5565 u29 29) u93 93),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u107 (R u99 Z2232 99) 107),Z6336,(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,⟨Z3231,(R (R Z7650 u28 28) u116 116),Z3231,Z3231⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z4852 u76 76),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R Z1602 u93 93),(R Z5683 u117 117),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2411,(R Z6596 u116 116),Z2411,Z2411⟩,Z3445⟩,⟨⟨Z758,Z5257,Z758,Z758⟩,⟨Z1758,Z5822,Z1758,Z1758⟩,⟨Z2613,Z6860,Z2613,Z2613⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4252,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1088,Z5492,Z1088,Z1088⟩,⟨(R Z2055 u56 56),Z6156,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3018,(R Z7413 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z331 71),(R Z4772 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1363 u28 28),Z5588,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2269 107),Z6400,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 Z3302 126),(R (R Z7754 u28 28) u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R Z4881 u76 76),(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨Z1642,Z5709,Z1642,Z1642⟩,⟨(R u107 Z2444 107),(R Z6704 u116 116),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3515⟩,⟨⟨Z811,Z5285,Z811,Z811⟩,⟨Z1830,Z5856,Z1830,Z1830⟩,⟨(R u20 Z2676 20),Z6926,(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4396 u29 29) u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1129,(R (R (R Z5517 u29 29) u93 93) u117 117),Z1129,Z1129⟩,⟨Z2141,(R Z6216 u104 104),Z2141,Z2141⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7518,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4811 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1391,Z5626,Z1391,Z1391⟩,⟨Z2318,Z6460,Z2318,Z2318⟩,⟨Z3351,(R (R Z7844 u104 104) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z5208 u29 29) u93 93),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5736,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2484,Z6771,Z2484,Z2484⟩,Z3569⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R Z5308 u117 117),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1879,Z5976,Z1879,Z1879⟩,⟨Z2825,Z7039,Z2825,Z2825⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4485,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z5537 u29 29) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2183,Z6280,Z2183,Z2183⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7584,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4830 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1562,Z5655,Z1562,Z1562⟩,⟨(R u62 Z2360 62),(R Z6546 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3390⟩,⟨⟨(R u7 Z719 7),(R (R Z5234 u29 29) u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1734,Z5769,Z1734,Z1734⟩,⟨(R u121 Z2542 121),Z6807,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3637⟩,⟨⟨Z943,Z5435,Z943,Z943⟩,⟨Z1928,Z6028,Z1928,Z1928⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),(R Z7158 u104 104),(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3879,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z967 u67 67) u84 84),Z5444,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1937,Z6044,Z1937,Z1937⟩,⟨(R u57 Z2941 57),Z7212,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4523,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1182,(R (R Z5544 u29 29) u93 93),Z1182,Z1182⟩,⟨(R u107 Z2216 107),Z6294,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u126 Z3195 126),(R Z7591 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4838 u76 76),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1578,Z5662,Z1578,Z1578⟩,⟨(R u126 Z2382 126),(R Z6556 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3420⟩,⟨⟨(R u71 Z733 71),Z5240,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1744,(R Z5775 u117 117),Z1744,Z1744⟩,⟨Z2576,(R Z6816 u116 116),Z2576,Z2576⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4047 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1027,Z5467,Z1027,Z1027⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z6096 u116 116),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z2957 121),(R Z7372 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4656,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z5571 u29 29) u93 93),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2253,Z6352,Z2253,Z2253⟩,⟨Z3255,(R Z7728 u116 116),Z3255,Z3255⟩⟩,⟨⟨Z553,(R Z4860 u76 76),Z553,Z553⟩,⟨Z1614,Z5691,Z1614,Z1614⟩,⟨Z2430,Z6660,Z2430,Z2430⟩,Z3470⟩,⟨⟨(R Z780 u14 14),Z5263,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1763,(R Z5834 u117 117),Z1763,Z1763⟩,⟨(R u99 Z2655 99),(R (R Z6876 u104 104) u116 116),(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4347,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1103,Z5498,Z1103,Z1103⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6174,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z3031 57),(R Z7452 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4780 u76 76) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1372,Z5596,Z1372,Z1372⟩,⟨(R u107 Z2276 107),Z6416,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3319,(R (R Z7764 u28 28) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R Z651 u93 93),(R Z4888 u76 76),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1651,Z5715,Z1651,Z1651⟩,⟨Z2456,Z6725,Z2456,Z2456⟩,Z3524⟩,⟨⟨(R u65 Z843 65),Z5292,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1836,Z5868,Z1836,Z1836⟩,⟨Z2722,Z6976,Z2722,Z2722⟩,Z3778⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4404 u29 29) u93 93),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u7 Z1141 7),(R (R Z5524 u29 29) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2157 u58 58),Z6232,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7528 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z387,(R (R (R Z4816 u29 29) u76 76) u93 93),Z387,Z387⟩,⟨(R (R Z1442 u84 84) u90 90),Z5633,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2336,(R Z6486 u116 116),Z2336,Z2336⟩,Z3372⟩,⟨⟨(R u78 Z700 78),Z5220,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5743 u117 117),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R Z2502 u104 104),Z6782,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3609⟩,⟨⟨Z909,(R (R Z5420 u29 29) u93 93),Z909,Z909⟩,⟨Z1897,(R Z5992 u28 28),Z1897,Z1897⟩,⟨(R Z2850 u56 56),Z7082,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3883,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z974 20),(R Z5450 u117 117),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R (R Z1971 u104 104) u118 118),Z6052,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u57 Z2945 57),(R Z7251 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z270,Z4551,Z270,Z270⟩,⟨(R Z1206 u56 56),(R (R Z5549 u29 29) u93 93),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u107 Z2221 107),Z6308,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u126 Z3202 126),(R (R Z7595 u28 28) u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z493,(R Z4843 u76 76),Z493,Z493⟩,⟨Z1586,Z5667,Z1586,Z1586⟩,⟨(R u126 (R u78 Z2390 78) 126),(R (R Z6564 u28 28) u116 116),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3427⟩,⟨⟨(R u71 Z742 71),Z5248,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1751,Z5781,Z1751,Z1751⟩,⟨(R Z2585 u58 58),Z6836,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3689⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4208,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1072 u117 117),Z5472,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6112,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 Z2961 121),Z7398,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4716 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u26 Z1296 26),(R (R Z5576 u29 29) u93 93),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2257,(R Z6364 u28 28),Z2257,Z2257⟩,⟨Z3260,(R Z7737 u28 28),Z3260,Z3260⟩⟩,⟨⟨Z561,(R (R Z4864 u76 76) u117 117),Z561,Z561⟩,⟨Z1634,Z5696,Z1634,Z1634⟩,⟨Z2435,(R Z6676 u104 104),Z2435,Z2435⟩,Z3475⟩,⟨⟨(R u78 Z788 78),Z5269,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u99 Z1797 99),Z5842,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u99 Z2659 99),Z6893,(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4376 u29 29) u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,(R (R Z5509 u29 29) u93 93),Z1114,Z1114⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6184,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7496 u104 104),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4802 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1379,Z5606,Z1379,Z1379⟩,⟨Z2285,Z6440,Z2285,Z2285⟩,⟨Z3323,(R Z7792 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u78 Z682 78),(R Z4893 u76 76),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1655,Z5727,Z1655,Z1655⟩,⟨Z2463,Z6737,Z2463,Z2463⟩,Z3531⟩,⟨⟨(R u65 Z851 65),Z5297,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 Z1846 99),Z5960,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2745,(R (R Z6996 u28 28) u104 104),Z2745,Z2745⟩,Z3789⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R Z4416 u29 29) u93 93),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R u7 Z1148 7),(R (R (R Z5528 u29 29) u93 93) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2162 u58 58),Z6248,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R Z3119 u116 116),(R Z7558 u104 104),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4821 u29 29) u76 76) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5641,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2345,Z6512,Z2345,Z2345⟩,Z3378⟩,⟨⟨(R u78 Z704 78),(R (R Z5225 u29 29) u93 93),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1712,Z5761,Z1712,Z1712⟩,⟨(R Z2506 u104 104),(R Z6796 u28 28),(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3615⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5425 u29 29) u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1919,Z6008,Z1919,Z1919⟩,⟨(R u120 Z2859 120),(R Z7097 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3995 u29 29) u76 76) u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z982 20),Z5457,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R (R Z1976 u104 104) u118 118),Z6070,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u121 Z2949 121),(R Z7267 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z289,Z4624,Z289,Z289⟩,⟨Z1222,(R (R Z5561 u29 29) u93 93),Z1222,Z1222⟩,⟨(R u107 (R u99 Z2226 99) 107),Z6318,(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,⟨(R u126 Z3209 126),(R Z7630 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4848 u76 76),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1598,Z5680,Z1598,Z1598⟩,⟨Z2401,Z6588,Z2401,Z2401⟩,Z3434⟩,⟨⟨(R u71 Z749 71),Z5253,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1755,Z5817,Z1755,Z1755⟩,⟨(R (R Z2608 u116 116) u118 118),(R (R Z6846 u28 28) u116 116),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4240 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1076,Z5488,Z1076,Z1076⟩,⟨Z2052,(R Z6130 u28 28),Z2052,Z2052⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7408,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4769 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R Z5583 u29 29) u93 93) u117 117),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2261,Z6392,Z2261,Z2261⟩,⟨(R u126 Z3293 126),(R Z7742 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z599,(R Z4877 u76 76),Z599,Z599⟩,⟨Z1639,Z5701,Z1639,Z1639⟩,⟨(R u107 Z2440 107),(R Z6688 u104 104),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3505⟩,⟨⟨(R u78 Z800 78),(R Z5273 u117 117),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5849 u117 117),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u20 Z2670 20),Z6911,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4384 u29 29) u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1126 u118 118),(R (R Z5514 u29 29) u93 93),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 Z2128 121),(R Z6196 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3057 121),Z7500,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4807 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1388,Z5611,Z1388,Z1388⟩,⟨Z2300,Z6452,Z2300,Z2300⟩,⟨Z3337,(R Z7815 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4899 u76 76) u117 117),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1659,Z5732,Z1659,Z1659⟩,⟨(R Z2475 u64 64),Z6751,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3564⟩,⟨⟨Z859,(R Z5303 u117 117),Z859,Z859⟩,⟨(R (R Z1870 u104 104) u116 116),Z5970,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u62 Z2789 62),Z7024,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3806⟩⟩,⟨⟨⟨Z194,Z4472,Z194,Z194⟩,⟨(R u71 Z1163 71),(R (R Z5534 u29 29) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2173,Z6260,Z2173,Z2173⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7566 u116 116),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4826 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1553,(R Z5648 u117 117),Z1553,Z1553⟩,⟨(R u62 Z2351 62),(R Z6534 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3385⟩,⟨⟨(R u7 Z713 7),(R (R Z5230 u29 29) u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1726,Z5766,Z1726,Z1726⟩,⟨(R u57 Z2518 57),Z6803,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3632⟩,⟨⟨(R u20 Z919 20),(R (R Z5430 u29 29) u93 93),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1924,Z6020,Z1924,Z1924⟩,⟨(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R Z7133 u28 28),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4020 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u20 Z992 20) u28 28),Z5462,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u7 Z1987 7),(R Z6084 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2953 121),Z7337,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u78 Z293 78),Z4644,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R Z1229 u84 84),(R (R Z5566 u29 29) u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u107 (R u99 Z2233 99) 107),Z6340,(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,⟨(R Z3232 u64 64),(R Z7676 u116 116),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z547,(R Z4853 u76 76),Z547,Z547⟩,⟨(R Z1603 u93 93),Z5685,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2415,Z6600,Z2415,Z2415⟩,Z3446⟩,⟨⟨Z775,Z5258,Z775,Z775⟩,⟨Z1759,Z5823,Z1759,Z1759⟩,⟨Z2620,(R Z6861 u116 116),Z2620,Z2620⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4315 u29 29) u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1097 u30 30),Z5493,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2083,Z6160,Z2083,Z2083⟩,⟨(R u57 Z3019 57),(R Z7421 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4774 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1364 u28 28),Z5590,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2270 107),Z6404,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 Z3303 126),(R Z7755 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z625 u29 29),(R Z4883 u76 76),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1643,Z5710,Z1643,Z1643⟩,⟨(R u107 Z2446 107),Z6708,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3517⟩,⟨⟨(R u1 Z814 1),Z5286,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1831,(R Z5858 u117 117),Z1831,Z1831⟩,⟨Z2680,Z6929,Z2680,Z2680⟩,Z3762⟩⟩,⟨⟨⟨Z141,(R (R Z4397 u29 29) u93 93),Z141,Z141⟩,⟨(R u7 Z1132 7),(R (R Z5519 u29 29) u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2145,Z6220,Z2145,Z2145⟩,⟨Z3071,(R Z7520 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z365 71),(R Z4812 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1392,Z5627,Z1392,Z1392⟩,⟨Z2319,Z6472,Z2319,Z2319⟩,⟨Z3352,(R (R Z7846 u104 104) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z693 78),Z5211,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u65 Z1692 65),Z5737,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2487,(R Z6774 u104 104),Z2487,Z2487⟩,Z3570⟩,⟨⟨(R u20 Z877 20),(R Z5309 u117 117),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1885,Z5980,Z1885,Z1885⟩,⟨Z2836,Z7042,Z2836,Z2836⟩,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4488,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1171 71),(R (R (R Z5538 u29 29) u93 93) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2185,Z6284,Z2185,Z2185⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7585,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z436,(R Z4831 u76 76),Z436,Z436⟩,⟨Z1563,Z5656,Z1563,Z1563⟩,⟨(R u62 Z2362 62),(R Z6548 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3412⟩,⟨⟨(R u7 Z720 7),Z5235,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1738,(R Z5770 u117 117),Z1738,Z1738⟩,⟨(R u121 Z2547 121),(R Z6808 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3641⟩,⟨⟨Z958,Z5436,Z958,Z958⟩,⟨Z1931,Z6032,Z1931,Z1931⟩,⟨(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R Z7168 u116 116),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3880,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z968 u67 67) u84 84),Z5447,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1942,Z6046,Z1942,Z1942⟩,⟨(R u57 Z2942 57),(R Z7213 u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z247,Z4524,Z247,Z247⟩,⟨(R u20 Z1183 20),(R (R Z5545 u29 29) u93 93),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u107 (R u99 Z2217 99) 107),Z6296,(R u107 (R u99 Z2217 99) 107),(R u107 (R u99 Z2217 99) 107)⟩,⟨(R u126 Z3198 126),(R (R Z7592 u28 28) u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4839 u76 76),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R Z1579 u29 29),Z5664,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6558 u28 28),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3422⟩,⟨⟨(R u71 Z736 71),Z5241,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1746,Z5777,Z1746,Z1746⟩,⟨(R Z2581 u58 58),Z6817,(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4197 u29 29) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1044 u29 29),Z5468,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u71 Z2018 71),Z6098,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2958 121),(R Z7375 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4667,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1276 121),(R (R Z5572 u29 29) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2254,Z6356,Z2254,Z2254⟩,⟨Z3257,(R Z7733 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z555,(R Z4861 u76 76),Z555,Z555⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5692,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2432 107),Z6664,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3471⟩,⟨⟨(R Z782 u14 14),(R Z5264 u117 117),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1764,Z5838,Z1764,Z1764⟩,⟨(R u99 Z2656 99),(R Z6879 u116 116),(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4364,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1105,(R Z5499 u117 117),Z1105,Z1105⟩,⟨(R u121 Z2115 121),Z6176,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3033 57),Z7490,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4783 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1373,Z5598,Z1373,Z1373⟩,⟨Z2279,Z6428,Z2279,Z2279⟩,⟨Z3320,(R Z7765 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u78 Z679 78),(R Z4889 u76 76),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1652,Z5716,Z1652,Z1652⟩,⟨Z2458,(R Z6726 u104 104),Z2458,Z2458⟩,Z3525⟩,⟨⟨(R u65 Z845 65),Z5293,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1837,(R Z5871 u117 117),Z1837,Z1837⟩,⟨Z2735,(R Z6992 u28 28),Z2735,Z2735⟩,Z3780⟩⟩,⟨⟨⟨Z163,(R (R (R Z4407 u29 29) u93 93) u117 117),Z163,Z163⟩,⟨(R u7 Z1143 7),(R (R Z5525 u29 29) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2159 u58 58),Z6236,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3107,(R (R Z7529 u28 28) u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4818 u29 29) u76 76) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5634 u117 117),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2339,(R Z6488 u116 116),Z2339,Z2339⟩,Z3373⟩,⟨⟨(R u78 Z701 78),(R (R Z5222 u29 29) u93 93),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5746,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2503,(R Z6791 u116 116),Z2503,Z2503⟩,Z3610⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5421 u29 29) u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1898,Z5996,Z1898,Z1898⟩,⟨(R u120 Z2856 120),Z7086,(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3885,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u20 Z976 20),Z5452,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6056,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u57 Z2946 57),(R Z7253 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z271 u14 14),Z4560,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1210,(R (R Z5550 u29 29) u93 93),Z1210,Z1210⟩,⟨(R u107 Z2222 107),(R Z6310 u28 28),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u126 Z3203 126),(R Z7596 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z514,(R Z4844 u76 76),Z514,Z514⟩,⟨Z1588,(R Z5668 u117 117),Z1588,Z1588⟩,⟨(R u126 Z2391 126),(R Z6568 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3428⟩,⟨⟨(R u71 Z745 71),Z5250,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1752,Z5782,Z1752,Z1752⟩,⟨(R Z2586 u58 58),(R Z6837 u116 116),(R Z2586 u58 58),(R Z2586 u58 58)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4212,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5482,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u71 Z2023 71),Z6114,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2962 121),(R Z7401 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4719 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z5579 u29 29) u93 93),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2258,Z6368,Z2258,Z2258⟩,⟨Z3261,(R Z7738 u28 28),Z3261,Z3261⟩⟩,⟨⟨Z564,(R Z4866 u76 76),Z564,Z564⟩,⟨Z1635,Z5697,Z1635,Z1635⟩,⟨Z2437,(R Z6680 u104 104),Z2437,Z2437⟩,Z3500⟩,⟨⟨Z794,Z5270,Z794,Z794⟩,⟨(R u107 (R u99 Z1799 99) 107),(R Z5843 u117 117),(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨(R Z2661 u116 116),Z6895,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4379 u29 29) u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1116,(R (R Z5510 u29 29) u93 93),Z1116,Z1116⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6188,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z3048 121),Z7497,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4803 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1381,Z5607,Z1381,Z1381⟩,⟨(R Z2294 u76 76),(R Z6442 u116 116),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3324,(R Z7803 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4894 u76 76) u117 117),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1656,(R Z5728 u117 117),Z1656,Z1656⟩,⟨Z2467,Z6744,Z2467,Z2467⟩,Z3534⟩,⟨⟨(R u65 Z853 65),(R Z5299 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u99 Z1848 99),Z5962,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u62 Z2777 62),(R Z6997 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3801⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z4419 u29 29) u93 93),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u7 Z1149 7),(R (R Z5530 u29 29) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2164,Z6252,Z2164,Z2164⟩,⟨Z3120,(R (R Z7559 u104 104) u116 116),Z3120,Z3120⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R (R Z4822 u29 29) u76 76) u93 93) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 Z1541 126),Z5642,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2346,(R Z6516 u104 104),Z2346,Z2346⟩,Z3380⟩,⟨⟨Z705,(R (R Z5227 u29 29) u93 93),Z705,Z705⟩,⟨Z1720,Z5762,Z1720,Z1720⟩,⟨Z2507,Z6798,Z2507,Z2507⟩,Z3616⟩,⟨⟨(R Z915 u90 90),(R (R Z5426 u29 29) u93 93),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1920 u117 117),(R Z6010 u104 104),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u120 Z2860 120),(R Z7105 u116 116),(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z3996 u29 29) u76 76) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z983 20),Z5458,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1977,Z6078,Z1977,Z1977⟩,⟨(R u121 Z2950 121),(R Z7278 u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u78 Z290 78),Z4628,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u120 Z1223 120),(R (R (R Z5562 u29 29) u93 93) u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u107 Z2228 107),Z6328,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z7632 u116 116),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4849 u76 76),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1600 u93 93),Z5681,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2403,Z6592,Z2403,Z2403⟩,Z3441⟩,⟨⟨(R u71 Z751 71),(R Z5254 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1756,(R Z5819 u117 117),Z1756,Z1756⟩,⟨(R Z2611 u118 118),Z6857,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4248,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1079,Z5489,Z1079,Z1079⟩,⟨(R Z2053 u56 56),(R Z6132 u28 28),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7409 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4770 u29 29) u76 76) u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1341,(R (R Z5586 u29 29) u93 93),Z1341,Z1341⟩,⟨Z2262,(R Z6394 u116 116),Z2262,Z2262⟩,⟨(R u126 Z3294 126),(R (R Z7743 u28 28) u104 104),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z4878 u76 76),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1640,(R Z5704 u117 117),Z1640,Z1640⟩,⟨Z2441,(R Z6696 u116 116),Z2441,Z2441⟩,Z3509⟩,⟨⟨Z804,Z5275,Z804,Z804⟩,⟨Z1818,Z5852,Z1818,Z1818⟩,⟨Z2674,(R Z6912 u104 104),Z2674,Z2674⟩,Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4391 u29 29) u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1127 u118 118),(R (R Z5515 u29 29) u93 93),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2136,Z6200,Z2136,Z2136⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7512 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4808 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1389,Z5612,Z1389,Z1389⟩,⟨Z2310,(R Z6454 u28 28),Z2310,Z2310⟩,⟨Z3339,(R (R Z7835 u104 104) u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4900 u76 76) u117 117),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u1 Z1666 1),Z5733,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2477 u64 64),Z6753,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3566⟩,⟨⟨Z864,Z5305,Z864,Z864⟩,⟨Z1871,Z5972,Z1871,Z1871⟩,⟨(R u62 Z2790 62),Z7026,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3808⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4481,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z5535 u29 29) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2175,Z6272,Z2175,Z2175⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7568 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4827 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1558,(R Z5649 u117 117),Z1558,Z1558⟩,⟨(R u62 Z2354 62),(R Z6536 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3386⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5231 u29 29) u93 93) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1729,Z5767,Z1729,Z1729⟩,⟨(R u121 Z2535 121),(R Z6804 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3633⟩,⟨⟨(R u20 Z922 20),Z5431,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1925,(R Z6022 u116 116),Z1925,Z1925⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z7146,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4021 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u20 Z994 20) u28 28),Z5463,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u7 Z1992 7),Z6090,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2954 121),(R Z7341 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z296,Z4647,Z296,Z296⟩,⟨Z1235,(R (R Z5567 u29 29) u93 93),Z1235,Z1235⟩,⟨(R u107 (R u99 Z2235 99) 107),(R Z6342 u116 116),(R u107 (R u99 Z2235 99) 107),(R u107 (R u99 Z2235 99) 107)⟩,⟨(R Z3233 u64 64),(R Z7683 u116 116),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z548,(R Z4854 u76 76),Z548,Z548⟩,⟨Z1604,Z5687,Z1604,Z1604⟩,⟨(R Z2423 u43 43),(R Z6610 u104 104),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3447⟩,⟨⟨Z777,Z5260,Z777,Z777⟩,⟨Z1760,(R Z5824 u117 117),Z1760,Z1760⟩,⟨Z2635,(R Z6869 u104 104),Z2635,Z2635⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4316 u29 29) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1098 u30 30),Z5494,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2089 57),(R Z6162 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3020 57),(R Z7442 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4776 u76 76),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1365 u28 28),Z5591,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2271 107),Z6408,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R (R Z7757 u28 28) u116 116),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4884 u76 76),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1646,Z5711,Z1646,Z1646⟩,⟨Z2451,(R Z6710 u116 116),Z2451,Z2451⟩,Z3519⟩,⟨⟨(R u1 Z817 1),Z5287,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1833,(R Z5859 u117 117),Z1833,Z1833⟩,⟨(R u20 Z2681 20),Z6931,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3763⟩⟩,⟨⟨⟨(R u20 Z155 20),(R (R Z4399 u29 29) u93 93),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u7 Z1135 7),(R (R Z5520 u29 29) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2147,Z6224,Z2147,Z2147⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7522 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4813 u29 29) u76 76) u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1393,(R Z5628 u117 117),Z1393,Z1393⟩,⟨Z2320,(R Z6476 u104 104),Z2320,Z2320⟩,⟨Z3353,(R Z7849 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z695 78),Z5212,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u65 Z1694 65),(R Z5739 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2493,(R Z6777 u116 116),Z2493,Z2493⟩,Z3572⟩,⟨⟨(R u26 (R u20 Z879 20) 26),Z5312,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1888,Z5984,Z1888,Z1888⟩,⟨Z2837,(R Z7051 u116 116),Z2837,Z2837⟩,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4492,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5540 u29 29) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2186,(R Z6286 u116 116),Z2186,Z2186⟩,⟨(R u62 Z3181 62),(R Z7586 u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z440,(R Z4832 u76 76),Z440,Z440⟩,⟨Z1571,Z5657,Z1571,Z1571⟩,⟨(R u62 Z2365 62),(R (R Z6550 u28 28) u104 104),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3413⟩,⟨⟨(R u7 Z722 7),Z5236,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1740,Z5772,Z1740,Z1740⟩,⟨(R u121 Z2548 121),(R Z6813 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3656⟩,⟨⟨Z961,Z5437,Z961,Z961⟩,⟨Z1933,Z6036,Z1933,Z1933⟩,⟨(R u57 Z2938 57),Z7191,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3876⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31495 ok31495)
