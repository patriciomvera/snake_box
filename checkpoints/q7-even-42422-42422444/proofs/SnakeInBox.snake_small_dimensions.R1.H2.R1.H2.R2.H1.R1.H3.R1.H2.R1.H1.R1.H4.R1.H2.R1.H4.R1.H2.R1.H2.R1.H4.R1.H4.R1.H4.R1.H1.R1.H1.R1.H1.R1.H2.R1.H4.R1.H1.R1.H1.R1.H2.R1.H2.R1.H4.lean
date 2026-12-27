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
private def s22546 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1117018059967332396) (lf 57349) (lf 57349)) (node (lf 21072527386) (lf 1130496976098770982) (lf 21072527386) (lf 21072527386)) (node (lf 15101321435) (lf 108863999836230) (lf 15101321435) (lf 15101321435)) (lf 3506533)) (node (node (lf 1400971) (lf 1026930673317609544) (lf 1400971) (lf 1400971)) (node (lf 1646665) (lf 7305577260705321746440) (lf 1646665) (lf 1646665)) (lf 7047258185) (lf 119856096297004)) (node (node (lf 10805797005) (lf 1117012562409242714) (lf 10805797005) (lf 10805797005)) (node (lf 6376005711) (lf 7453340364479616499720) (lf 6376005711) (lf 6376005711)) (lf 136905708437688) (lf 1008926169741606923)) (node (node (lf 125355399856260) (lf 137998642053140) (lf 125355399856260) (lf 125355399856260)) (node (lf 1108004269683425430) (lf 6125057705276382412822) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3195179) (lf 1026932871938015256))) (node (node (node (lf 1204363) (lf 7822338321638029361206) (lf 1204363) (lf 1204363)) (node (lf 1597507) (lf 138000118448170) (lf 1597507) (lf 1597507)) (node (lf 53332690051105) (lf 972886378143219782) (lf 53332690051105) (lf 53332690051105)) (lf 3424633)) (node (node (lf 1695903) (lf 8412697194487219961932) (lf 1695903) (lf 1695903)) (node (lf 57729259970569) (lf 675614717875765256) (lf 57729259970569) (lf 57729259970569)) (lf 974947) (lf 1008906381149601846)) (node (node (lf 2214846487) (lf 1117019159479009382) (lf 2214846487) (lf 2214846487)) (node (lf 12396644407632502259728) (lf 74773770665992) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3195139) (lf 1117015860944044043)) (node (node (lf 162730271342600) (lf 1130522263792844822) (lf 162730271342600) (lf 162730271342600)) (node (lf 14564368585) (lf 8191210137324945391642) (lf 14564368585) (lf 14564368585)) (lf 3440955) (lf 1144037459110920216))) (node (node (node (lf 13221568645) (lf 1008906379203444790) (lf 13221568645) (lf 13221568645)) (node (lf 97926090784102505085681668) (lf 1130514569895690302) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 6913040483) (lf 3408255)) (node (node (lf 5704458261) (lf 1144026463994724428) (lf 5704458261) (lf 5704458261)) (node (lf 1663051) (lf 720650714149552136) (lf 1663051) (lf 1663051)) (lf 1859795) (lf 1026930675532202056)) (node (node (lf 12819095703) (lf 1130507969201946632) (lf 12819095703) (lf 12819095703)) (node (lf 51133264076869) (lf 6051207677487115059220) (lf 51133264076869) (lf 51133264076869)) (lf 3195149) (lf 136348502524010)) (node (node (lf 4228243499) (lf 134700510019610) (lf 4228243499) (lf 4228243499)) (node (lf 12765570287955624935450) (lf 8191102056431446442020) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3195211) (lf 954873077803057196))) (node (node (node (lf 1122313) (lf 8412670170690432434248) (lf 1122313) (lf 1122313)) (node (lf 7822338331541218279556) (lf 138002266128458) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 134155788370084) (lf 119852807421963)) (node (node (lf 13745439023113) (lf 9150621005030519259220) (lf 13745439023113) (lf 13745439023113)) (node (lf 59928820162635) (lf 8191102041038283653128) (lf 59928820162635) (lf 59928820162635)) (lf 2040055) (lf 981901276059746388)) (node (node (lf 12013838499) (lf 1130496974353940492) (lf 12013838499) (lf 12013838499)) (node (lf 9002984002601856041108) (lf 972878684514615316) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3277079) (lf 900819985864507416)) (node (node (lf 135802102669479) (lf 1103473179177041956) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305051) (lf 101166210678822) (lf 15101305051) (lf 15101305051)) (lf 3359067) (lf 981901273039798316)))) (node (node (node (node (lf 548883) (lf 1144040757645852716) (lf 548883) (lf 548883)) (node (lf 8523341871) (lf 1130512369261789222) (lf 8523341871) (lf 8523341871)) (node (lf 15101321423) (lf 7305793463174249873470) (lf 15101321423) (lf 15101321423)) (lf 3391851)) (node (node (lf 9887797105876965343236) (lf 9150620998433449492552) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 40136939708425) (lf 5682272789415183171592) (lf 40136939708425) (lf 40136939708425)) (lf 13355929156955920744490) (lf 125353654517804)) (node (node (lf 14832328845) (lf 1026943867457142880) (lf 14832328845) (lf 14832328845)) (node (lf 13893198023) (lf 7305793433487435923464) (lf 13893198023) (lf 13893198023)) (lf 893021) (lf 1035947770391609434)) (node (node (lf 3691372583) (lf 1103469879702585366) (lf 3691372583) (lf 3691372583)) (node (lf 53332287332425) (lf 972878684648833046) (lf 53332287332425) (lf 53332287332425)) (lf 3375413) (lf 1026937269984591896))) (node (node (node (lf 1597587) (lf 9371864823832450269238) (lf 1597587) (lf 1597587)) (node (lf 13356277955) (lf 138001461477438) (lf 13356277955) (lf 13356277955)) (lf 53332287299617) (lf 3539321)) (node (node (lf 5435957261) (lf 9371927886321861476428) (lf 5435957261) (lf 5435957261)) (node (lf 57730333745161) (lf 7010456377123196321800) (lf 57730333745161) (lf 57730333745161)) (lf 2023669) (lf 1035927978913873974)) (node (node (lf 4228112411) (lf 1130484879457419272) (lf 4228112411) (lf 4228112411)) (node (lf 1745107) (lf 7231790286609372577804) (lf 1745107) (lf 1745107)) (lf 3318163) (lf 1035953265466703883)) (node (node (lf 7181017131) (lf 1130491477735243802) (lf 7181017131) (lf 7181017131)) (node (lf 16711885001) (lf 8191093047033168429088) (lf 16711885001) (lf 16711885001)) (lf 3547567) (lf 1144039658134208536))) (node (node (node (lf 11074183301) (lf 9371981917422762115126) (lf 11074183301) (lf 11074183301)) (node (lf 117111747289283) (lf 134702925938750) (lf 117111747289283) (lf 117111747289283)) (lf 15369789635) (lf 126452897726475)) (node (node (lf 116558232961156) (lf 981901274113589332) (lf 116558232961156) (lf 116558232961156)) (node (lf 58829979607107) (lf 7305649318299359805448) (lf 58829979607107) (lf 58829979607107)) (lf 2040053) (lf 1117002667811340360)) (node (node (lf 1318945) (lf 1130514566271811592) (lf 1318945) (lf 1318945)) (node (lf 12544200349672429731908) (lf 675621314945531924) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3162383) (lf 139646433312779)) (node (node (lf 100067571941522) (lf 1130494776672829472) (lf 100067571941522) (lf 100067571941522)) (node (lf 9224371956933029675210) (lf 882795693897973796) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3490125) (lf 1035937872303685676))) (node (node (node (lf 79791760533807327459983364) (lf 9371900862525073948744) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8412670172896167501956) (lf 138003608305758) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 57731273252903) (lf 126452897726488)) (node (node (lf 48929945346057) (lf 9372062998708729348180) (lf 48929945346057) (lf 48929945346057)) (node (lf 59928820162629) (lf 7453250292487068925960) (lf 59928820162629) (lf 59928820162629)) (lf 17114783927) (lf 1008922874092453972)) (node (node (lf 15235080355) (lf 1130485979774369812) (lf 15235080355) (lf 15235080355)) (node (lf 14564352199) (lf 891794095449096212) (lf 14564352199) (lf 14564352199)) (lf 3195163) (lf 1035927976698888216)) (node (node (lf 135802505322647) (lf 138001058660388) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101305045) (lf 891803992664358950) (lf 15101305045) (lf 15101305045)) (lf 3211615) (lf 116555346772012)))) (node (node (node (node (lf 1138821) (lf 7822320307239519846454) (lf 1138821) (lf 1138821)) (node (lf 17114325151) (lf 134701315325990) (lf 17114325151) (lf 17114325151)) (node (lf 140202833862815) (lf 7969885260326791331908) (lf 140202833862815) (lf 140202833862815)) (lf 3285391)) (node (node (lf 385041) (lf 8043735291414593568844) (lf 385041) (lf 385041)) (node (lf 57730333745223) (lf 828744803935240200) (lf 57730333745223) (lf 57730333745223)) (lf 7315742765) (lf 136348770959404)) (node (node (lf 14832279693) (lf 9371981940512506298464) (lf 14832279693) (lf 14832279693)) (node (lf 1695943) (lf 882780300735184904) (lf 1695943) (lf 1695943)) (lf 16779215068) (lf 1144034161180262490)) (node (node (lf 100066766635142) (lf 1130494776001740822) (lf 100066766635142) (lf 100066766635142)) (node (lf 48933972287513) (lf 882787995705966614) (lf 48933972287513) (lf 48933972287513)) (lf 3506485) (lf 1144030862041055256))) (node (node (node (lf 1409359877) (lf 954863183674900534) (lf 1409359877) (lf 1409359877)) (node (lf 13624729795) (lf 138002266783818) (lf 13624729795) (lf 13624729795)) (lf 12986944727638820388896) (lf 3391869)) (node (node (lf 1204243) (lf 9371954907919625748556) (lf 1204243) (lf 1204243)) (node (lf 119310502125705) (lf 693629114774667272) (lf 119310502125705) (lf 119310502125705)) (lf 2007219) (lf 1144014369970962486)) (node (node (lf 6375858207) (lf 1103469878763061256) (lf 6375858207) (lf 6375858207)) (node (lf 1794259) (lf 7453160222693544607756) (lf 1794259) (lf 1794259)) (lf 3547567) (lf 1117018061242564708)) (node (node (lf 11476942986) (lf 134702523695130) (lf 11476942986) (lf 11476942986)) (node (lf 136904298930377) (lf 7305793446681575456800) (lf 136904298930377) (lf 136904298930377)) (lf 3342661) (lf 136347495776280))) (node (node (node (lf 73735) (lf 8265060189303468556360) (lf 73735) (lf 73735)) (node (lf 125907840344261) (lf 1130514570432561222) (lf 125907840344261) (lf 125907840344261)) (lf 1876069) (lf 100064618266648)) (node (node (lf 84022336846697872777953286) (lf 8486511196778003169364) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 113813212455107) (lf 6272640657369000624136) (lf 113813212455107) (lf 113813212455107)) (lf 8523817079) (lf 1008918476045942860)) (node (node (lf 15100813471) (lf 1130522262853320712) (lf 15100813471) (lf 15100813471)) (node (lf 12544200349672429617172) (lf 7010483405318030360596) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 3326223) (lf 109955994976280)) (node (node (lf 20669825044) (lf 1130507970812559392) (lf 20669825044) (lf 20669825044)) (node (lf 9224371956382669815962) (lf 828755801064947750) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3375445) (lf 954875276826345516))) (node (node (node (lf 13422895238) (lf 981894677043822664) (lf 13422895238) (lf 13422895238)) (node (lf 98531217785703672605851654) (lf 7010393326728413020168) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1108012517094375590) (lf 136348502523928)) (node (node (lf 48930482233353) (lf 9150593986731289870426) (lf 48930482233353) (lf 48930482233353)) (node (lf 120960038027460) (lf 891813890416492552) (lf 120960038027460) (lf 120960038027460)) (lf 2039929) (lf 1035944469373550603)) (node (node (lf 1351717) (lf 1130493676355878932) (lf 1351717) (lf 1351717)) (node (lf 16577667271) (lf 81370840432660) (lf 16577667271) (lf 16577667271)) (lf 3244321) (lf 1008916274136809496)) (node (node (lf 9076626847213796245654) (lf 1103490771363348516) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810645) (lf 909828291207708714) (lf 1810645) (lf 1810645)) (lf 3342687) (lf 119853881704492)))) (node (node (node (node (lf 1138823) (lf 8486403093894271664182) (lf 1138823) (lf 1138823)) (node (lf 12819308705) (lf 1130507971483648042) (lf 12819308705) (lf 12819308705)) (node (lf 140202699612319) (lf 107759119499332) (lf 140202699612319) (lf 140202699612319)) (lf 3424627)) (node (node (lf 1302667) (lf 954875278302806092) (lf 1302667) (lf 1302667)) (node (lf 57729796874309) (lf 7453160220494521352200) (lf 57729796874309) (lf 57729796874309)) (lf 2089191) (lf 954863185621057590)) (node (node (lf 120956615032972) (lf 9150621013826612281444) (lf 120956615032972) (lf 120956615032972)) (node (lf 53331750363153) (lf 8191246156226359771144) (lf 53331750363153) (lf 53331750363153)) (lf 1720444884563509310) (lf 1035951066443415563)) (node (node (lf 2617548809) (lf 1130507970141470742) (lf 2617548809) (lf 2617548809)) (node (lf 66526963769369) (lf 82470352060438) (lf 66526963769369) (lf 66526963769369)) (lf 3424567) (lf 1144034160575987736))) (node (node (node (lf 4630683653) (lf 981884781439172662) (lf 4630683653) (lf 4630683653)) (node (lf 46734412161093) (lf 138003608961118) (lf 46734412161093) (lf 46734412161093)) (lf 1013431976714764448) (lf 3506557)) (node (node (lf 10134659219) (lf 9371972922318135263308) (lf 10134659219) (lf 10134659219)) (node (lf 110514207752328) (lf 828750301493461000) (lf 110514207752328) (lf 110514207752328)) (lf 2023603) (lf 954873081494143048)) (node (node (lf 14966595743) (lf 1130494775062216712) (lf 14966595743) (lf 14966595743)) (node (lf 14698569875) (lf 909828289194442764) (lf 14698569875) (lf 14698569875)) (lf 3227913) (lf 1117019159478976523)) (node (node (lf 1351139264859291684) (lf 1130512368456482842) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 51133398212635) (lf 891800694129475616) (lf 51133398212635) (lf 51133398212635)) (lf 3260743) (lf 918834384642424876))) (node (node (node (lf 1122439) (lf 9150503904843137646664) (lf 1122439) (lf 1122439)) (node (lf 125908377247941) (lf 138001997692998) (lf 125908377247941) (lf 125908377247941)) (lf 13134550210374361710628) (lf 112159246352408)) (node (node (lf 12282159251) (lf 8486529211176512684116) (lf 12282159251) (lf 12282159251)) (node (lf 981896882577490058) (lf 7305658325498614562824) (lf 981896882577490058) (lf 981896882577490058)) (lf 8523800631) (lf 1035940073810214988)) (node (node (lf 2886000675) (lf 1130484879725854732) (lf 2886000675) (lf 2886000675)) (node (lf 119311307415701) (lf 828753600833699860) (lf 119311307415701) (lf 119311307415701)) (lf 3326229) (lf 125351036813336)) (node (node (lf 1396180759832092694) (lf 1130522264463933472) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 6241869901) (lf 909828290939273254) (lf 6241869901) (lf 6241869901)) (lf 3490133) (lf 1035940071326973996))) (node (node (node (lf 352267) (lf 8486511190180933402696) (lf 352267) (lf 352267)) (node (lf 15503794375) (lf 630578719991365640) (lf 15503794375) (lf 15503794375)) (lf 8121032807) (lf 109960223064108)) (node (node (lf 14698143899) (lf 9150612001129799385178) (lf 14698143899) (lf 14698143899)) (node (lf 120960037978252) (lf 999900281473581064) (lf 120960037978252) (lf 120960037978252)) (lf 206716307161176) (lf 1117009263874179083)) (node (node (lf 827429) (lf 138001058529300) (lf 827429) (lf 827429)) (node (lf 14966907031) (lf 828750302432985110) (lf 14966907031) (lf 14966907031)) (lf 3260711) (lf 1117002666804314136)) (node (node (lf 16644513974) (lf 1103503965503078436) (lf 16644513974) (lf 16644513974)) (node (lf 69825498701855) (lf 972870984980430890) (lf 69825498701855) (lf 69825498701855)) (lf 3514795) (lf 123152416636972))))) (node (node (node (node (node (lf 155653) (lf 1144039658134208556) (lf 155653) (lf 155653)) (node (lf 1564735) (lf 134702523793446) (lf 1564735) (lf 1564735)) (node (lf 123710025195727) (lf 108864000032838) (lf 123710025195727) (lf 123710025195727)) (lf 3539301)) (node (node (lf 1663115) (lf 9150611991234194735176) (lf 1663115) (lf 1663115)) (node (lf 44535120453701) (lf 666607517010395144) (lf 44535120453701) (lf 44535120453701)) (lf 8121032777) (lf 123154362794028)) (node (node (lf 14832378011) (lf 1144034160576118874) (lf 14832378011) (lf 14832378011)) (node (lf 5302214727) (lf 855758701360300040) (lf 5302214727) (lf 5302214727)) (lf 136905573990584) (lf 1008926172627337306)) (node (node (lf 15302172804) (lf 134700107366420) (lf 15302172804) (lf 15302172804)) (node (lf 1108007568620961942) (lf 8191093041535610290198) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3260715) (lf 1035940071326973976))) (node (node (node (lf 1335435) (lf 8043699250522946633782) (lf 1335435) (lf 1335435)) (node (lf 4765294659) (lf 1130525563669954602) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018385) (lf 999907975907491910) (lf 53332690018385) (lf 53332690018385)) (lf 3449251)) (node (node (lf 113260301992070) (lf 8486484170782192386124) (lf 113260301992070) (lf 113260301992070)) (node (lf 57730333810761) (lf 6051225685288554807304) (lf 57730333810761) (lf 57730333810761)) (lf 974931) (lf 1008906381418037302)) (node (node (lf 4228128799) (lf 9372063008604333998182) (lf 4228128799) (lf 4228128799)) (node (lf 1728595) (lf 8191327221019652587528) (lf 1728595) (lf 1728595)) (lf 3219847) (lf 1117015862219309152)) (node (node (lf 1333122666856742920) (lf 1130525562327777302) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 16711885013) (lf 7305793443383040573466) (lf 16711885013) (lf 16711885013)) (lf 3473723) (lf 1035953265466703896))) (node (node (node (lf 10000375941) (lf 1026920777712959542) (lf 10000375941) (lf 10000375941)) (node (lf 97926681115943860034904068) (lf 138001460625470) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 7181475939) (lf 3539327)) (node (node (lf 10182981044251920580612) (lf 8265123246295321624660) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 50033081294923) (lf 6272631650169745866760) (lf 50033081294923) (lf 50033081294923)) (lf 1859763) (lf 1035937874518523976)) (node (node (lf 14966579351) (lf 1130511267736879112) (lf 14966579351) (lf 14966579351)) (node (lf 51133264076821) (lf 6124994653782087483412) (lf 51133264076821) (lf 51133264076821)) (lf 3244301) (lf 136347495776267)) (node (node (lf 4228243495) (lf 137999044902938) (lf 4228243495) (lf 4228243495)) (node (lf 12765561280206010400794) (lf 7453250307880231714852) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3244363) (lf 981894675969933356))) (node (node (node (lf 1677795333) (lf 8486457146985404858440) (lf 1677795333) (lf 1677795333)) (node (lf 8412634141899923931268) (lf 138003608223824) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1099004218327990436) (lf 123154362794008)) (node (node (lf 48929945346069) (lf 9371981933915436531796) (lf 48929945346069) (lf 48929945346069)) (node (lf 44535388921869) (lf 747672311913824264) (lf 44535388921869) (lf 44535388921869)) (lf 16712130743) (lf 981901273039798283)) (node (node (lf 15235063971) (lf 138001058463756) (lf 15235063971) (lf 15235063971)) (node (lf 9003002017000365523092) (lf 7305793440084505690132) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3293463) (lf 954863182198259736)) (node (node (lf 105015642841239) (lf 1103475378200330276) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832853205) (lf 7305793449980110340134) (lf 14832853205) (lf 14832853205)) (lf 3391835) (lf 1008922871206674476)))) (node (node (node (node (lf 548899) (lf 136347495776300) (lf 548899) (lf 548899)) (node (lf 8523341855) (lf 1130514568285077542) (lf 8523341855) (lf 8523341855)) (node (lf 17114603743) (lf 891817186803892286) (lf 17114603743) (lf 17114603743)) (lf 3441003)) (node (node (lf 9887797121270128132100) (lf 1117002666804592712) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 48933703852103) (lf 6051207670890045292552) (lf 48933703852103) (lf 48933703852103)) (lf 1630361895557480490) (lf 126453166161964)) (node (node (lf 10805747853) (lf 9150612004428334268512) (lf 10805747853) (lf 10805747853)) (node (lf 14966972619) (lf 7453367386077380771848) (lf 14966972619) (lf 14966972619)) (lf 25502253148) (lf 1117012563415990362)) (node (node (lf 6912663591) (lf 1130491477466808342) (lf 6912663591) (lf 6912663591)) (node (lf 66526963769429) (lf 8191210135125922136086) (lf 66526963769429) (lf 66526963769429)) (lf 3391797) (lf 1035944469373550616))) (node (node (node (lf 1597603) (lf 8265096208204882935862) (lf 1597603) (lf 1597603)) (node (lf 13624713411) (lf 134703463465030) (lf 13624713411) (lf 13624713411)) (lf 12986944728738600517712) (lf 3187075)) (node (node (lf 2214731785) (lf 8412724216084984234060) (lf 2214731785) (lf 2214731785)) (node (lf 99135754527527676485861384) (lf 7231817306008113594376) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 2056437) (lf 100064618692662)) (node (node (lf 6375596059) (lf 1103464381204840456) (lf 6375596059) (lf 6375596059)) (node (lf 14698586323) (lf 7453151215494289850380) (lf 14698586323) (lf 14698586323)) (lf 3350935) (lf 1035953267949748324)) (node (node (lf 7181033515) (lf 1130493676758532122) (lf 7181033515) (lf 7181033515)) (node (lf 123709622493385) (lf 738678306798600224) (lf 123709622493385) (lf 123709622493385)) (lf 3178821) (lf 126450951569432))) (node (node (node (lf 13221666949) (lf 1144014369366818870) (lf 13221666949) (lf 13221666949)) (node (lf 125907840311491) (lf 138001460822078) (lf 125907840311491) (lf 125907840311491)) (lf 15369789603) (lf 139647037456395)) (node (node (lf 1237015) (lf 9150566961834990714964) (lf 1237015) (lf 1237015)) (node (lf 99739700883462732043010058) (lf 738665111048454152) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2007269) (lf 1117002668079775816)) (node (node (lf 1297054836638023696) (lf 134699301863432) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 12544200349672429731860) (lf 828747003763834900) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3211535) (lf 1144050653854679160)) (node (node (lf 2523172) (lf 1130496975696117792) (lf 2523172) (lf 2523172)) (node (lf 9224371956933029675162) (lf 90166933454884) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3178833) (lf 109958276907052))) (node (node (node (lf 9195012228) (lf 8265123239698251857992) (lf 9195012228) (lf 9195012228)) (node (lf 1630279) (lf 5534653800828964536328) (lf 1630279) (lf 1630279)) (lf 108203214755541699262988326) (lf 126450682494987)) (node (node (lf 18143619751945) (lf 8412724223781565628506) (lf 18143619751945) (lf 18143619751945)) (node (lf 44535388872717) (lf 765686708812726280) (lf 44535388872717) (lf 44535388872717)) (lf 2023655) (lf 1026937272333533268)) (node (node (lf 12013887651) (lf 1130488178797658132) (lf 12013887651) (lf 12013887651)) (node (lf 14564352151) (lf 7969885233938512265236) (lf 14564352151) (lf 14564352151)) (lf 3277083) (lf 100062672109592)) (node (node (lf 7010591510958326464662) (lf 1103486373316771876) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305037) (lf 91266445082662) (lf 15101305037) (lf 15101305037)) (lf 3244383) (lf 1117009263874179116)))) (node (node (node (node (lf 1204357) (lf 8043681236124437119030) (lf 1204357) (lf 1204357)) (node (lf 140200551833759) (lf 137999850209318) (lf 140200551833759) (lf 140200551833759)) (node (lf 14967070927) (lf 891820485338775620) (lf 14967070927) (lf 14967070927)) (lf 3482023)) (node (node (lf 647185) (lf 8265096220299510841420) (lf 647185) (lf 647185)) (node (lf 48933166964745) (lf 7010438362724686807048) (lf 48933166964745) (lf 48933166964745)) (lf 7315693645) (lf 900819990092513334)) (node (node (lf 87971266199692) (lf 1117015860944126048) (lf 87971266199692) (lf 87971266199692)) (node (lf 1827023) (lf 7453376393276635529224) (lf 1827023) (lf 1827023)) (lf 2089087) (lf 1144034161448697946)) (node (node (lf 126455045701766) (lf 1130496975025029142) (lf 126455045701766) (lf 126455045701766)) (node (lf 66526426865689) (lf 7969885235038023893014) (lf 66526426865689) (lf 66526426865689)) (lf 3522869) (lf 1026940568519524376))) (node (node (node (lf 4630585349) (lf 9371900852629469298742) (lf 4630585349) (lf 4630585349)) (node (lf 14161633475) (lf 16845832272) (lf 14161633475) (lf 14161633475)) (lf 123710025212065) (lf 3416479)) (node (node (lf 1543675923) (lf 8486529206778466173004) (lf 1543675923) (lf 1543675923)) (node (lf 119310502109321) (lf 8191047997842755108872) (lf 119310502109321) (lf 119310502109321)) (lf 2056439) (lf 918844284206678088)) (node (node (lf 10805829787) (lf 1130491476527284232) (lf 10805829787) (lf 10805829787)) (node (lf 1728707) (lf 675616915288408076) (lf 1728707) (lf 1728707)) (lf 3383707) (lf 1144039658134208523)) (node (node (lf 11476942986) (lf 138001058578458) (lf 11476942986) (lf 11476942986)) (node (lf 1117015867454554312) (lf 882793493264105504) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3162439) (lf 139646433312792))) (node (node (node (lf 188423) (lf 8412634141893413404744) (lf 188423) (lf 188423)) (node (lf 125908377215173) (lf 138001997496390) (lf 125908377215173) (lf 125908377215173)) (lf 57731139018789) (lf 100064886702104)) (node (node (lf 10256524826167014998022) (lf 1008922871877861460) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 8043708269824413548682) (lf 828753600028393480) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 8121147495) (lf 1026932874287022156)) (node (node (lf 15100813471) (lf 1130525561388253192) (lf 15100813471) (lf 15100813471)) (node (lf 119311307530437) (lf 8191075026037589147668) (lf 119311307530437) (lf 119311307530437)) (lf 3178773) (lf 112155286667288)) (node (node (lf 1499191) (lf 1130512368859136032) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 855785095410728998) (lf 1810525) (lf 1810525)) (lf 3391829) (lf 981896874993221676))) (node (node (node (lf 1138699) (lf 9150566955237920948296) (lf 1138699) (lf 1138699)) (node (lf 12027736546106405347334) (lf 7231754255613330292744) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 66527500755045) (lf 136348770959384)) (node (node (lf 1269787) (lf 9371954915616207143002) (lf 1269787) (lf 1269787)) (node (lf 112713499443340) (lf 909828288926007304) (lf 112713499443340) (lf 112713499443340)) (lf 66528440295513) (lf 116555346771979)) (node (node (lf 303139) (lf 1130494775867523092) (lf 303139) (lf 303139)) (node (lf 14564253847) (lf 972858890352525332) (lf 14564253847) (lf 14564253847)) (lf 3277089) (lf 1026930672914726936)) (node (node (lf 9076653869361651826838) (lf 1130514568150859812) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810637) (lf 972878685991010346) (lf 1810637) (lf 1810637)) (lf 3408225) (lf 1117012562409111596)))) (node (node (node (node (lf 1204359) (lf 900819988146356278) (lf 1204359) (lf 1204359)) (node (lf 1564833) (lf 1130511270018580522) (lf 1564833) (lf 1564833)) (node (lf 17114587295) (lf 972886377069412422) (lf 17114587295) (lf 17114587295)) (lf 3252619)) (node (node (lf 1695883) (lf 9150539935839179931724) (lf 1695883) (lf 1695883)) (node (lf 44535120437257) (lf 675614716265152520) (lf 44535120437257) (lf 44535120437257)) (lf 1892559) (lf 954863185889493046)) (node (node (lf 120957017686156) (lf 9371981942711529554020) (lf 120957017686156) (lf 120957017686156)) (node (lf 101553310987325458780586000) (lf 891787499989942280) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 17114587327) (lf 1035951068926492768)) (node (node (lf 7046750245) (lf 1130512368188047382) (lf 7046750245) (lf 7046750245)) (node (lf 66526426767385) (lf 972859989864153110) (lf 66526426767385) (lf 66526426767385)) (lf 3522871) (lf 1026943867054456856))) (node (node (node (lf 9463472261) (lf 9371927874227233570870) (lf 9463472261) (lf 9463472261)) (node (lf 55530505183301) (lf 16443179112) (lf 55530505183301) (lf 55530505183301)) (lf 123709958095008) (lf 3539325)) (node (node (lf 10403094675) (lf 1035940071595622476) (lf 10403094675) (lf 10403094675)) (node (lf 972888033719779464) (lf 7305631303900850290696) (lf 972888033719779464) (lf 972888033719779464)) (lf 2056419) (lf 981894678989979720)) (node (node (lf 10671579287) (lf 1130496974085505032) (lf 10671579287) (lf 10671579287)) (node (lf 1744981) (lf 7969876222341210996748) (lf 1744981) (lf 1744981)) (lf 3260681) (lf 1117019160754192486)) (node (node (lf 11068532857727317475340) (lf 1130514567479771162) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 52232909840411) (lf 87967910199328) (lf 52232909840411) (lf 52232909840411)) (lf 3293511) (lf 1026920777309929516))) (node (node (node (lf 1237127) (lf 9371864833728054919240) (lf 1237127) (lf 1237127)) (node (lf 117111747289221) (lf 138002265931850) (lf 117111747289221) (lf 117111747289221)) (lf 13134568224772871192612) (lf 116557292929048)) (node (node (lf 12282224791) (lf 1026937270387376212) (lf 12282224791) (lf 12282224791)) (node (lf 981897982089117834) (lf 7453232278088559411208) (lf 981897982089117834) (lf 981897982089117834)) (lf 7986798647) (lf 112159515033676)) (node (node (lf 6644097059) (lf 1130485979237498892) (lf 6644097059) (lf 6644097059)) (node (lf 121510330671253) (lf 7969741118750436147220) (lf 121510330671253) (lf 121510330671253)) (lf 3162391) (lf 126450682658840)) (node (node (lf 105015777091751) (lf 1130525562998865952) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510321749) (lf 101166210482214) (lf 6510321749) (lf 6510321749)) (lf 3539285) (lf 112157300195372))) (node (node (node (lf 614411) (lf 9150593976835685220424) (lf 614411) (lf 614411)) (node (lf 15503777987) (lf 6051198663690790535176) (lf 15503777987) (lf 15503777987)) (lf 7047274569) (lf 112159514787884)) (node (node (lf 14698111123) (lf 9371972930014716657754) (lf 14698111123) (lf 14698111123)) (node (lf 1695823) (lf 101164197412872) (lf 1695823) (lf 1695823)) (lf 206716307046488) (lf 1117009265149542484)) (node (node (lf 6778363941) (lf 1130507970007253012) (lf 6778363941) (lf 6778363941)) (node (lf 1108007568621060294) (lf 7969714098252183502870) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3309863) (lf 1144024264971190296)) (node (node (lf 4228210715) (lf 1130525563267301412) (lf 4228210715) (lf 4228210715)) (node (lf 69825364451407) (lf 972881985465417790) (lf 69825364451407) (lf 69825364451407)) (lf 3391845) (lf 1117015860944044076))))) (node (node (node (node (node (lf 548869) (lf 126450951569452) (lf 548869) (lf 548869)) (node (lf 4228309039) (lf 138001058676774) (lf 4228309039) (lf 4228309039)) (node (lf 140202833862875) (lf 12348883024) (lf 140202833862875) (lf 140202833862875)) (lf 3457383)) (node (node (lf 1155085) (lf 9371972920119112007752) (lf 1155085) (lf 1155085)) (node (lf 48933166964805) (lf 8191020976244990836744) (lf 48933166964805) (lf 48933166964805)) (lf 1630362445917470794) (lf 123154631229484)) (node (node (lf 10403094669) (lf 9372063002007264231514) (lf 10403094669) (lf 10403094669)) (node (lf 6375989323) (lf 8191210127429340741640) (lf 6375989323) (lf 6375989323)) (lf 2089211) (lf 1035947770123173978)) (node (node (lf 1368103) (lf 137998642249748) (lf 1368103) (lf 1368103)) (node (lf 1108007568218308758) (lf 738672809240461334) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3440941) (lf 1117004865827602456))) (node (node (node (lf 1597579) (lf 8265060179407863906358) (lf 1597579) (lf 1597579)) (node (lf 5033730115) (lf 134701583761450) (lf 5033730115) (lf 5033730115)) (node (lf 53332690018337) (lf 972888577166475338) (lf 53332690018337) (lf 53332690018337)) (lf 3473785)) (node (node (lf 1140957193) (lf 981896876067078220) (lf 1140957193) (lf 1140957193)) (node (lf 48933703852041) (lf 6125012661583527231496) (lf 48933703852041) (lf 48933703852041)) (lf 811091) (lf 1026920779659116598)) (node (node (lf 6375612447) (lf 1130480481410842632) (lf 6375612447) (lf 6375612447)) (node (lf 6107603027) (lf 972852293282758664) (lf 6107603027) (lf 6107603027)) (lf 3252619) (lf 1144037459715145824)) (node (node (lf 162734700544008) (lf 134700241584150) (lf 162734700544008) (lf 162734700544008)) (node (lf 15101272265) (lf 972862188887408666) (lf 15101272265) (lf 15101272265)) (lf 3522875) (lf 125351439925272))) (node (node (node (lf 11074117765) (lf 9371972910223507357750) (lf 11074117765) (lf 11074117765)) (node (lf 117111478853827) (lf 1130522266477199422) (lf 117111478853827) (lf 117111478853827)) (lf 7181492323) (lf 9059893259)) (node (node (lf 14295408787) (lf 8412697198885266473044) (lf 14295408787) (lf 14295408787)) (node (lf 50032947060803) (lf 828752500516749320) (lf 50032947060803) (lf 50032947060803)) (lf 1728691) (lf 1035937872303685643)) (node (node (lf 14966841503) (lf 1103490769484300296) (lf 14966841503) (lf 14966841503)) (node (lf 48933972254741) (lf 828744804740546580) (lf 48933972254741) (lf 48933972254741)) (lf 3260685) (lf 136348770959466)) (node (node (lf 12282388643) (lf 1103472079396962336) (lf 12282388643) (lf 12282388643)) (node (lf 122610245066955) (lf 972878685588357156) (lf 122610245066955) (lf 122610245066955)) (lf 3260747) (lf 1008916274136809516))) (node (node (node (lf 1677860873) (lf 954873079279550536) (lf 1677860873) (lf 1677860873)) (node (lf 8412670170696942895236) (lf 16442523728) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 134155788124324) (lf 123151744958475)) (node (node (lf 18143619768329) (lf 1117009263874359380) (lf 18143619768329) (lf 18143619768329)) (node (lf 42336231399437) (lf 7231889363602151653384) (lf 42336231399437) (lf 42336231399437)) (lf 17114783975) (lf 981901276328181844)) (node (node (lf 11476983971) (lf 1130507969470382092) (lf 11476983971) (lf 11476983971)) (node (lf 9003002018649834291348) (lf 7453367392674450538516) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3326231) (lf 1008906378532012056)) (node (node (lf 100617327796375) (lf 1130496975964553252) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832853197) (lf 891803991053746214) (lf 14832853197) (lf 14832853197)) (lf 3440987) (lf 1026937269984591916)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139646433312812) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12819292319) (lf 137999850012710) (lf 12819292319) (lf 12819292319)) (node (lf 15101321375) (lf 972881980096708670) (lf 15101321375) (lf 15101321375)) (lf 3457387)) (node (node (lf 13758472325) (lf 1144024264971468872) (lf 13758472325) (lf 13758472325)) (node (lf 57729796874311) (lf 6124994647185017716744) (lf 57729796874311) (lf 57729796874311)) (lf 7315742821) (lf 7113900043)) (node (node (lf 14832378005) (lf 9371972933313251541088) (lf 14832378005) (lf 14832378005)) (node (lf 1695947) (lf 882780299124572168) (lf 1695947) (lf 1695947)) (lf 2056413) (lf 1117012562409111563)) (node (node (lf 88859811120685952352403462) (lf 1103472078725873686) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 53332287332377) (lf 7305793441184017317910) (lf 53332287332377) (lf 53332287332377)) (lf 3424565) (lf 116555346771992))) (node (node (node (lf 7158066364012550996100) (lf 8412670160794827784246) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 14161584323) (lf 138001998348358) (lf 14161584323) (lf 14161584323)) (lf 12986944728738600517664) (lf 3219847)) (node (node (lf 5435957257) (lf 1008918473831350348) (lf 5435957257) (lf 5435957257)) (node (lf 119310502125765) (lf 7305604282303086018568) (lf 119310502125765) (lf 119310502125765)) (lf 2007267) (lf 100064887128118)) (node (node (lf 4228112407) (lf 1130485978969063432) (lf 4228112407) (lf 4228112407)) (node (lf 14295916739) (lf 666609716033650700) (lf 14295916739) (lf 14295916739)) (lf 3416479) (lf 1117018060974129252)) (node (node (lf 90068884478223274941366282) (lf 1130494776270176282) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 136904298930389) (lf 828753601639006240) (lf 136904298930389) (lf 136904298930389)) (lf 3195205) (lf 1117019159478976536))) (node (node (node (lf 13221798021) (lf 7822338331533634011208) (lf 13221798021) (lf 13221798021)) (node (lf 125908377182403) (lf 1103490773510832196) (lf 125908377182403) (lf 125908377182403)) (lf 15504007363) (lf 9060057112)) (node (node (lf 30238247673875) (lf 9371927890719907987540) (lf 30238247673875) (lf 30238247673875)) (node (lf 99740291179273090748661770) (lf 8191093033839028895752) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2007253) (lf 1144024265575612488)) (node (node (lf 10625756950164884619280) (lf 137997836746760) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12544182333624451366932) (lf 6125039689778361270292) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3244303) (lf 1144050653250650123)) (node (node (lf 2523156) (lf 134702523744288) (lf 2523156) (lf 2523156)) (node (lf 9224371956933029609626) (lf 972867686445547556) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3244369) (lf 1117002666804314156))) (node (node (node (lf 109960357789828) (lf 8412697192288196706376) (lf 109960357789828) (lf 109960357789828)) (node (lf 56629748359235) (lf 5682227753418909384712) (lf 56629748359235) (lf 56629748359235)) (lf 15504007367) (lf 9060565016)) (node (node (lf 48930482233365) (lf 8486511200076538052698) (lf 48930482233365) (lf 48930482233365)) (node (lf 100344827939107644646129676) (lf 8191120055436793167880) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16577781943) (lf 1026937272601968724)) (node (node (lf 15235113123) (lf 1130491477332590612) (lf 15235113123) (lf 15235113123)) (node (lf 14967054535) (lf 891794097059708948) (lf 14967054535) (lf 14967054535)) (lf 3178785) (lf 918844280247222296)) (node (node (lf 9076653869361651925158) (lf 1130507971080994852) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843421) (lf 972868785957175334) (lf 1843421) (lf 1843421)) (lf 3277151) (lf 1008926169741606956)))) (node (node (node (node (lf 1335429) (lf 8265042165009354391606) (lf 1335429) (lf 1335429)) (node (lf 139650796011678) (lf 134702523826218) (lf 139650796011678) (lf 139650796011678)) (node (lf 17114587355) (lf 7969903274725300846660) (lf 17114587355) (lf 17114587355)) (lf 3359091)) (node (node (lf 647199) (lf 8412670172889455689804) (lf 647199) (lf 647199)) (node (lf 57729259986953) (lf 7231799291609604079624) (lf 57729259986953) (lf 57729259986953)) (lf 7315693613) (lf 918834388602028086)) (node (node (lf 120957017735316) (lf 1144037459111002208) (lf 120957017735316) (lf 120957017735316)) (node (lf 53331750412361) (lf 891787498379329544) (lf 53331750412361) (lf 53331750412361)) (lf 210015244697694) (lf 1026943869403299936)) (node (node (lf 1035927981061849222) (lf 134702523662358) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 66526963769417) (lf 891795196571336726) (lf 66526963769417) (lf 66526963769417)) (lf 3359031) (lf 119853881704472))) (node (node (node (lf 1409392645) (lf 8265123229802647207990) (lf 1409392645) (lf 1409392645)) (node (lf 15235375299) (lf 134704671424600) (lf 15235375299) (lf 15235375299)) (lf 123710025179297) (lf 3441021)) (node (node (lf 1812111379) (lf 1026932872340865100) (lf 1812111379) (lf 1812111379)) (node (lf 118760746303684) (lf 6051252706886319079432) (lf 118760746303684) (lf 118760746303684)) (lf 2023651) (lf 918844284475113544)) (node (node (lf 10805829783) (lf 1103472077786349576) (lf 10805829783) (lf 10805829783)) (node (lf 1728659) (lf 7231862344203410636812) (lf 1728659) (lf 1728659)) (lf 3178761) (lf 126450951569419)) (node (node (lf 24741897609229) (lf 1130507970409906202) (lf 24741897609229) (lf 24741897609229)) (node (lf 1794139) (lf 891800692518862880) (lf 1794139) (lf 1794139)) (lf 3211591) (lf 1144050653250650136))) (node (node (node (lf 319495) (lf 8486421118188385828936) (lf 319495) (lf 319495)) (node (lf 117111478853765) (lf 1130525565549002822) (lf 117111478853765) (lf 117111478853765)) (lf 13134568226422340206660) (lf 109960223064088)) (node (node (lf 10256632915856673923078) (lf 9150593983432754987092) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 927853687049044106) (lf 7010510420318724866056) (lf 927853687049044106) (lf 927853687049044106)) (lf 8121147447) (lf 1035940073541779532)) (node (node (lf 1843361) (lf 134699302060040) (lf 1843361) (lf 1843361)) (node (lf 121510599237829) (lf 720657311219318804) (lf 121510599237829) (lf 121510599237829)) (lf 3195157) (lf 116553870049304)) (node (node (lf 34638307581975) (lf 1130514567882424352) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510321755) (lf 882806693175001126) (lf 6510321755) (lf 6510321755)) (lf 3424597) (lf 1008918473160097836))) (node (node (node (lf 106507) (lf 9371927884122838220872) (lf 106507) (lf 106507)) (node (lf 12027736546106338197510) (lf 7305541231908302716936) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 7047274597) (lf 139647037456408)) (node (node (lf 6107127827) (lf 8486529214475047567450) (lf 6107127827) (lf 6107127827)) (node (lf 120960038027404) (lf 101164197216264) (lf 120960038027404) (lf 120960038027404)) (lf 1693419988264484952) (lf 116557561544788)) (node (node (lf 368677) (lf 1130496974890811412) (lf 368677) (lf 368677)) (node (lf 16577667223) (lf 7010456384819777716246) (lf 16577667223) (lf 16577667223)) (lf 3326241) (lf 1035937872303685656)) (node (node (lf 9076653868811560468630) (lf 137999715794980) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 101166479114282) (lf 1826911) (lf 1826911)) (lf 3440993) (lf 1144034160575987756)))) (node (node (node (node (lf 1335431) (lf 9150485880549023481910) (lf 1335431) (lf 1335431)) (node (lf 1515681) (lf 1130512369530224682) (lf 1515681) (lf 1515681)) (node (lf 9371954918371161129118) (lf 108858631127110) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3375481)) (node (node (lf 1302663) (lf 9371900864724097204300) (lf 1302663) (lf 1302663)) (node (lf 57730333745221) (lf 7969669054559328321544) (lf 57730333745221) (lf 57730333745221)) (lf 2089167) (lf 981884783385329718)) (node (node (lf 1302559) (lf 1117018059967381604) (lf 1302559) (lf 1302559)) (node (lf 12396576851988690042896) (lf 909801896888844296) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1148555360443547838) (lf 123154631311456)) (node (node (lf 7046750217) (lf 1130514567211335702) (lf 7046750217) (lf 7046750217)) (node (lf 12691792317210304249880) (lf 828753601236353050) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3359035) (lf 1035951066443415576))) (node (node (node (lf 10000343173) (lf 8412724203990356328502) (lf 10000343173) (lf 10000343173)) (node (lf 55531042054213) (lf 16845832296) (lf 55531042054213) (lf 55531042054213)) (lf 123709823844512) (lf 3359103)) (node (node (lf 10403111059) (lf 9150621000632472748108) (lf 10403111059) (lf 10403111059)) (node (lf 118760746303624) (lf 7969714090555602108424) (lf 118760746303624) (lf 118760746303624)) (lf 2056403) (lf 1008916276754251848)) (node (node (lf 12819095707) (lf 134702523547656) (lf 12819095707) (lf 12819095707)) (node (lf 48933972369429) (lf 972854492306014220) (lf 48933972369429) (lf 48933972369429)) (lf 3326217) (lf 1144040758250029158)) (node (node (lf 1351139264859242508) (lf 137999044706330) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 12765570287955625001034) (lf 828753601907441700) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3342663) (lf 100062672109612))) (node (node (node (lf 1368199) (lf 8043735289215570313288) (lf 1368199) (lf 1368199)) (node (lf 125908377182341) (lf 1130522267282505802) (lf 125908377182341) (lf 125908377182341)) (lf 13134568226422339960868) (lf 116557561364504)) (node (node (lf 819742003734659206) (lf 9150611997831264501844) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1679437) (lf 747672310303211528) (lf 1679437) (lf 1679437)) (lf 17114800375) (lf 1117004866834595916)) (node (node (lf 11208532131) (lf 1130488178260787212) (lf 11208532131) (lf 11208532131)) (node (lf 9003002018649834406084) (lf 855785094202769428) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3211543) (lf 7113900056)) (node (node (lf 105015777091735) (lf 134700912672800) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510321741) (lf 972878685722574886) (lf 6510321741) (lf 6510321741)) (lf 3178841) (lf 1117004865827602476))) (node (node (node (lf 1155211) (lf 9371954905720602493000) (lf 1155211) (lf 1155211)) (node (lf 15503843527) (lf 6124985639985762959368) (lf 15503843527) (lf 15503843527)) (lf 66527500738633) (lf 116557292929068)) (node (node (lf 981871590588432522) (lf 9150621008329054142554) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5436465227) (lf 7231979435594699227144) (lf 5436465227) (lf 5436465227)) (lf 136905775325369) (lf 1144030862645379156)) (node (node (lf 11074289796) (lf 1130512368053829652) (lf 11074289796) (lf 11074289796)) (node (lf 999917878626533526) (lf 8191075027137100775446) (lf 999917878626533526) (lf 999917878626533526)) (lf 3408169) (lf 954875276826345496)) (node (node (lf 21072691242) (lf 134701181108260) (lf 21072691242) (lf 21072691242)) (node (lf 12913153249393756454942) (lf 104465953521726) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3424613) (lf 1144037459110920236))))) (node (node (node (node (node (lf 548871) (lf 1117019159478976556) (lf 548871) (lf 548871)) (node (lf 8523341879) (lf 1130507971215212582) (lf 8523341879) (lf 8523341879)) (node (lf 123710025195679) (lf 118759604682840) (lf 123710025195679) (lf 123710025195679)) (lf 3359083)) (node (node (lf 9887652990688889487364) (lf 1035937872572366920) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 57729259987013) (lf 666607518621007880) (lf 57729259987013) (lf 57729259987013)) (lf 1630362445917470762) (lf 125353386082348)) (node (node (lf 14832328853) (lf 8486529217773582450784) (lf 14832328853) (lf 14832328853)) (node (lf 6375989319) (lf 855758702970912776) (lf 6375989319) (lf 6375989319)) (lf 2056411) (lf 1035947767908483083)) (node (node (lf 3691307043) (lf 1130488178931875862) (lf 3691307043) (lf 3691307043)) (node (lf 1777753) (lf 828753600967917590) (lf 1777753) (lf 1777753)) (lf 3457325) (lf 1008922871206674456))) (node (node (node (lf 1335443) (lf 918834386655871030) (lf 1335443) (lf 1335443)) (node (lf 5033746499) (lf 138000118644778) (lf 5033746499) (lf 5033746499)) (node (lf 53332689952801) (lf 118754235842640) (lf 53332689952801) (lf 53332689952801)) (lf 3506553)) (node (node (lf 2214731789) (lf 9150566957436944203852) (lf 2214731789) (lf 2214731789)) (node (lf 57729796874249) (lf 6272586614173472079880) (lf 57729796874249) (lf 57729796874249)) (lf 203417570787410) (lf 1026920777309929483)) (node (node (lf 2080595991) (lf 1103463281693196296) (lf 2080595991) (lf 2080595991)) (node (lf 5704933395) (lf 999873891047030792) (lf 5704933395) (lf 5704933395)) (lf 3285391) (lf 1035953267681312868)) (node (node (lf 58826892337187) (lf 137998776467478) (lf 58826892337187) (lf 58826892337187)) (node (lf 16711950553) (lf 6125057710773940551712) (lf 16711950553) (lf 16711950553)) (lf 3350935) (lf 1117018059967332376))) (node (node (node (lf 13221601413) (lf 9150620988537844842550) (lf 13221601413) (lf 13221601413)) (node (lf 125907571876035) (lf 1130525565012131902) (lf 125907571876035) (lf 125907571876035)) (lf 15504023779) (lf 100064618266635)) (node (node (lf 14295408773) (lf 8486484175180238897236) (lf 14295408773) (lf 14295408773)) (node (lf 58829979623499) (lf 7010501413119470108680) (lf 58829979623499) (lf 58829979623499)) (lf 9224480056518695862450) (lf 1035937874786959432)) (node (node (lf 8191210140627843104918) (lf 1130512367248523272) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 51132995510293) (lf 8191029990041315360788) (lf 51132995510293) (lf 51132995510293)) (lf 3326221) (lf 139647037456490)) (node (node (lf 12282388627) (lf 1130493677161185312) (lf 12282388627) (lf 12282388627)) (node (lf 122610245001371) (lf 101166076461092) (lf 122610245001371) (lf 122610245001371)) (lf 3457357) (lf 1026930672914726956))) (node (node (node (lf 4899151881) (lf 9150539933640156676168) (lf 4899151881) (lf 4899151881)) (node (lf 8412670172895966150788) (lf 16845176912) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1892455) (lf 125353386082328)) (node (node (lf 48930482233367) (lf 1144030862041235540) (lf 48930482233367) (lf 48930482233367)) (node (lf 51132727140421) (lf 7305676339897124077576) (lf 51132727140421) (lf 51132727140421)) (lf 2089207) (lf 1008922873824018516)) (node (node (lf 12013854883) (lf 137998105182220) (lf 12013854883) (lf 12013854883)) (node (lf 14967054547) (lf 882786896194338836) (lf 14967054547) (lf 14967054547)) (lf 3162395) (lf 1026920777309929496)) (node (node (lf 105015642742935) (lf 134702523777060) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810651) (lf 7969885243834116915238) (lf 1810651) (lf 1810651)) (lf 3539291) (lf 1035944469373550636)))) (node (node (node (node (lf 1106053) (lf 7527172402059630149686) (lf 1106053) (lf 1106053)) (node (lf 17114325175) (lf 1130525563401519142) (lf 17114325175) (lf 17114325175)) (node (lf 140202833862863) (lf 891820483728162884) (lf 140202833862863) (lf 140202833862863)) (lf 3539307)) (node (node (lf 112159649513604) (lf 9372062992111659581512) (lf 112159649513604) (lf 112159649513604)) (node (lf 44535120453641) (lf 6272568599774962565128) (lf 44535120453641) (lf 44535120453641)) (lf 7315742797) (lf 9329000492)) (node (node (lf 14832377997) (lf 9150621011627589025888) (lf 14832377997) (lf 14832377997)) (node (lf 14966972615) (lf 7969876220142187741192) (lf 14966972615) (lf 14966972615)) (lf 2007261) (lf 1117012563684425818)) (node (node (lf 127005875298467) (lf 1130493676490096662) (lf 127005875298467) (lf 127005875298467)) (node (lf 66526426865737) (lf 7453367393773962166294) (lf 66526426865737) (lf 66526426865737)) (lf 3473717) (lf 1117009263874179096))) (node (node (node (lf 872488965) (lf 8486457137089800208438) (lf 872488965) (lf 872488965)) (node (lf 15235326147) (lf 134703731900490) (lf 15235326147) (lf 15235326147)) (lf 12986944728738332016672) (lf 3375485)) (node (node (lf 5436088337) (lf 9150593979034708475980) (lf 5436088337) (lf 5436088337)) (node (lf 110514274869385) (lf 7453178234893030866952) (lf 110514274869385) (lf 110514274869385)) (lf 2007251) (lf 1116992772206690358)) (node (node (lf 6375596055) (lf 1130488177992351752) (lf 6375596055) (lf 6375596055)) (node (lf 14295916691) (lf 7231799293808627335180) (lf 14295916691) (lf 14295916691)) (lf 3514795) (lf 1117018059967332363)) (node (node (lf 1400970) (lf 1130496975293464602) (lf 1400970) (lf 1400970)) (node (lf 136903762026697) (lf 747685506053357600) (lf 136903762026697) (lf 136903762026697)) (lf 3227973) (lf 1144040757645852696))) (node (node (node (lf 1105927) (lf 8043699260418551283784) (lf 1105927) (lf 1105927)) (node (lf 117111747322053) (lf 1103500669115629636) (lf 117111747322053) (lf 117111747322053)) (lf 15504007331) (lf 9328492568)) (node (node (lf 30238650343447) (lf 8412724220483030745172) (lf 30238650343447) (lf 30238650343447)) (node (lf 99740291233317385788735498) (lf 738665112659066888) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2023543) (lf 981896878281670732)) (node (node (lf 1319071) (lf 1103500665089097736) (lf 1319071) (lf 1319071)) (node (lf 12544200348022960848916) (lf 828750302298767380) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3260687) (lf 1144050654123114616)) (node (node (lf 20669825044) (lf 138001058627616) (lf 20669825044) (lf 20669825044)) (node (lf 9224362949183415074970) (lf 999889284209819684) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3342673) (lf 1144024264971190316))) (node (node (node (lf 109960357789828) (lf 8486484168583169130568) (lf 109960357789828) (lf 109960357789828)) (node (lf 12027628456416746422278) (lf 6272523563778688778248) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 15503777959) (lf 7113736203)) (node (node (lf 48929945329673) (lf 1008926170412744794) (lf 48929945329673) (lf 48929945329673)) (node (lf 112713566560397) (lf 855785093397463048) (lf 112713566560397) (lf 112713566560397)) (lf 2023607) (lf 1035944471588290644)) (node (node (lf 8338730055520019054755) (lf 1103472078591655956) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14967054487) (lf 909808493958610964) (lf 14967054487) (lf 14967054487)) (lf 3211553) (lf 954873077803057176)) (node (node (lf 9076653869361651925142) (lf 1103489671851704356) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832804045) (lf 999890383721447462) (lf 14832804045) (lf 14832804045)) (lf 3318163) (lf 1026940568519524396)))) (node (node (node (node (lf 1597573) (lf 8412616117599299239990) (lf 1597573) (lf 1597573)) (node (lf 1564857) (lf 138001058709546) (lf 1564857) (lf 1564857)) (node (lf 14967070879) (lf 972885277557784644) (lf 14967070879) (lf 14967070879)) (lf 3391859)) (node (node (lf 81605370723245044590002182) (lf 8486457149184428113996) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 48933703852101) (lf 7305586267904576503816) (lf 48933703852101) (lf 48933703852101)) (lf 7315497005) (lf 918834388870463542)) (node (node (lf 120957017735308) (lf 9372063005305799114848) (lf 120957017735308) (lf 120957017735308)) (node (lf 53331750395977) (lf 7969885227341442498568) (lf 53331750395977) (lf 53331750395977)) (lf 210015244697662) (lf 1035951068658057312)) (node (node (lf 126456052375686) (lf 138001058545686) (lf 126456052375686) (lf 126456052375686)) (node (lf 53332287234073) (lf 909809593470238742) (lf 53332287234073) (lf 53332287234073)) (lf 3408183) (lf 1117012562409111576))) (node (node (node (lf 4630618117) (lf 8412697182392592056374) (lf 4630618117) (lf 4630618117)) (node (lf 1613893) (lf 134705074077790) (lf 1613893) (lf 1613893)) (lf 123709958095064) (lf 3473789)) (node (node (lf 1812127763) (lf 9150611993433217990732) (lf 1812127763) (lf 1812127763)) (node (lf 972888033719779464) (lf 6125039683181291503624) (lf 972888033719779464) (lf 972888033719779464)) (lf 2023635) (lf 954873081225707592)) (node (node (lf 12819112095) (lf 1130493675550572552) (lf 12819112095) (lf 12819112095)) (node (lf 14698569923) (lf 828753600296828940) (lf 14698569923) (lf 14698569923)) (lf 3211529) (lf 1117019160485757030)) (node (node (lf 59926403964965) (lf 1130511268944838682) (lf 59926403964965) (lf 59926403964965)) (node (lf 52233044189211) (lf 7969885240535582031904) (lf 52233044189211) (lf 52233044189211)) (lf 3227975) (lf 900819985864507436))) (node (node (node (lf 581639) (lf 918844282260521032) (lf 581639) (lf 581639)) (node (lf 125907571875973) (lf 134703462809670) (lf 125907571875973) (lf 125907571875973)) (lf 13134568226422340206628) (lf 109960491499544)) (node (node (lf 10256632915856606773254) (lf 9371954912317672259668) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 981897982156300426) (lf 7231871349203642138632) (lf 981897982156300426) (lf 981897982156300426)) (lf 8523800679) (lf 1035940071326973963)) (node (node (lf 1335331) (lf 137997836943368) (lf 1335331) (lf 1335331)) (node (lf 121510599237781) (lf 738671709728833556) (lf 121510599237781) (lf 121510599237781)) (lf 3227925) (lf 123151745122328)) (node (node (lf 1396180759832092710) (lf 137999447359520) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 6241869909) (lf 891813892429758502) (lf 6241869909) (lf 6241869909)) (lf 3473749) (lf 1026932871938015276))) (node (node (node (lf 221195) (lf 8412724213885960978504) (lf 221195) (lf 221195)) (node (lf 13893181639) (lf 7453115184498247565320) (lf 13893181639) (lf 13893181639)) (lf 66527500755017) (lf 100064886702124)) (node (node (lf 10404368998033136959498) (lf 1026940568922259546) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 990904631520952460) (lf 972878683709308936) (lf 990904631520952460) (lf 990904631520952460)) (lf 206716307161192) (lf 1117009264881107028)) (node (node (lf 6778363941) (lf 134702523645972) (lf 6778363941) (lf 6778363941)) (node (lf 14967005335) (lf 8191048005539336503318) (lf 14967005335) (lf 14967005335)) (lf 3227943) (lf 109958276907032)) (node (node (lf 16711622839) (lf 1103500666968145956) (lf 16711622839) (lf 16711622839)) (node (lf 69825498701915) (lf 909820590197129258) (lf 69825498701915) (lf 69825498701915)) (lf 3490145) (lf 1026943867054456876)))) (node (node (node (node (lf 1597575) (lf 9371846809433940754486) (lf 1597575) (lf 1597575)) (node (lf 12752191648) (lf 1130514568553513002) (lf 12752191648) (lf 12752191648)) (node (lf 1843297) (lf 8191327255104513048646) (lf 1843297) (lf 1843297)) (lf 3408249)) (node (node (lf 1695879) (lf 8265123241897275113548) (lf 1695879) (lf 1695879)) (node (lf 48933166948361) (lf 8191029983444245594120) (lf 48933166948361) (lf 48933166948361)) (lf 17047535822) (lf 981884783653765174)) (node (node (lf 2214846491) (lf 1144039658134257764) (lf 2214846491) (lf 2214846491)) (node (lf 12396644407632502292496) (lf 972852292208951304) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3187075) (lf 1117015861950873696)) (node (node (lf 7046733833) (lf 137998776270870) (lf 7046733833) (lf 7046733833)) (node (lf 15101272277) (lf 972878684917268506) (lf 15101272277) (lf 15101272277)) (lf 3391803) (lf 1117015860944044056))) (node (node (node (lf 11074084997) (lf 8486511180285328752694) (lf 11074084997) (lf 11074084997)) (node (lf 55531042086981) (lf 1130512370872401982) (lf 55531042086981) (lf 55531042086981)) (lf 1859683) (lf 3383707)) (node (node (lf 1220629) (lf 1117004865827848268) (lf 1220629) (lf 1220629)) (node (lf 118760746287240) (lf 8191075019440519381000) (lf 118760746287240) (lf 118760746287240)) (lf 2056371) (lf 1026930675263766600)) (node (node (lf 14966579355) (lf 138001058430984) (lf 14966579355) (lf 14966579355)) (node (lf 46734814781461) (lf 5903633724897170210836) (lf 46734814781461) (lf 46734814781461)) (lf 3178765) (lf 1144040757645852683)) (node (node (lf 3154468903) (lf 1130525562596212762) (lf 3154468903) (lf 3154468903)) (node (lf 12765570287955625000986) (lf 747687703466000420) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3457353) (lf 918844280247222316))) (node (node (node (lf 1630343) (lf 8265096218100487585864) (lf 1630343) (lf 1630343)) (node (lf 8412670172896167502018) (lf 1130525565817438282) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 134155788370116) (lf 119855827861528)) (node (node (lf 18143619768341) (lf 9371972926716181774420) (lf 18143619768341) (lf 18143619768341)) (node (lf 44535388921925) (lf 7969741112153366380552) (lf 44535388921925) (lf 44535388921925)) (lf 16712130791) (lf 1117004867103031372)) (node (node (lf 11476967587) (lf 1130494775330652172) (lf 11476967587) (lf 11476967587)) (node (lf 9003002018649834406036) (lf 909828289731313684) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3227927) (lf 136347495268376)) (node (node (lf 101717107859607) (lf 137999447556128) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241820749) (lf 999900283486847014) (lf 6241820749) (lf 6241820749)) (lf 3227993) (lf 1144026463994478636))) (node (node (node (lf 1269899) (lf 8486529204579442917448) (lf 1269899) (lf 1269899)) (node (lf 8486430125394151096454) (lf 828743704423596040) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8121032805) (lf 116557561364524)) (node (node (lf 10805797013) (lf 9371981937213971415130) (lf 10805797013) (lf 10805797013)) (node (lf 5436465223) (lf 7305766411889671651336) (lf 5436465223) (lf 5436465223)) (lf 136905708437720) (lf 1008926172358901850)) (node (node (lf 15302172834) (lf 1130514567077117972) (lf 15302172834) (lf 15302172834)) (node (lf 1108007568621060246) (lf 720658410730946582) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3457321) (lf 981896874993221656)) (node (node (lf 21072691226) (lf 137999715991588) (lf 21072691226) (lf 21072691226)) (node (lf 12913288357382577569822) (lf 891820490707484740) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3457381) (lf 125351439925292))))))
set_option maxRecDepth 524288 in
private def p22546 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1eca4d0c14b196a15c24b8c2070d5614146508d0f02ea33e43d9457f8c2615fa47bc52d0d56141447b820712e226a40c1898b03aa272465089c712f305d440649718e8e25e429686ab12e204cc64a801300d6347c10e893f01c2345a4b8c52d040e1d1c28684ab0a0a12f44d989a111ce25c41af49a18a5a030468f4971874607e247bc8f70e8e25c44bcc21d12f125c62968d1f12e2038410e8d1692e325c410e893e92e31d1c29688318d56143425584bd1a3e01ac01f8041193a0d8c421883102f203044b848f78e8e14b4355850d135225b40c1898b11ee24cc03589158076046a47bc0e10ed51d1e29686ab0a0e1414675807f0306041405d8c9501fe028409f8d1f1a3a1d1c48a80e500ce276c47b86ab0966141425e820703aa22344e4838504f2065a48ac925122a075449c8ca102ca24dc49d81b51a1d24564a985070a0a23de425883910830fdc47b88408e8f26843a384b30a0a12f44c589a3125a019c1c28915040e206c13c849e922b141444683a5122a109c4cf49a19342262c078892c934303a407389328e8f26844ec80e512a11aae2828747040e1aaa675c52d19d6261c68f8d25125e349e02c8cc69a4b03944d9821d1351347e282876b040e1eca68ec09d198d33ae296850500b602e406e8135028626a44df88f7137a109c48a8207108123de286843a8a5f0c941c983d70a5d14b629684ab097607fc2ce863f0b12072c0b8817908c2210a3a0c4d109ed14b6296817119d5190e03f850701fa178e013801302f9166631985e28a5b347c26c852d03fe16742d085a50c7e188c2d485890b32190c0e581d903ae05e40cc80cb11ee1d0448e81f9127e327403548f7990612ac25d846107ea141c25984bd11ee0fdc68e89088a5b13642964d2381d624b2690c03f18ad347e0ff859d0c7e162425584bb0a0a072c0b8817908c2247a68ec3a706fd346e2168c7509f1188631186209a3326d40c189989a2f265c68ac1831365174e31985d29a270b6c5204d0f8a0a343a688c2171365343e40682070f79343603f81ae9a1704f410a41838276060a684c02f00622594082897a9a0f081c0ff495981ca03844b6810112b1341631f863d1915313e627892e9a070c4c20e4ced860e0c146764d0188de0e1267fc5050282077410a4cfd817632ca67dc15d02f933e64b880df131d337e66f8987023e262a67bc507143e31c450e4cf58ae214e630d853899e7141c4a48c71128d33c602980d299df03940a54ced941631c4504452580a61492675c1cb190207fa674c63f0b39339e050821499cb141c6388a5299c7072c670cc8909ed337e09081271351337601e8c5299b7162c0e54cd98a0a12fc2598137043207c410a45418c5a1502621c4a70a16310c30a45338a66146266bc50d007600f408c452b8b7a025c295855099ab153404b4cd3812e09c42a68cd18c3616da667c05500ae2822666c22704e9332e01381b2830701fc0c14cc998e22952663c03d00d5330e6618096998b186c2af4cc38abe186c2a64525812e1534292855f01ad330603b8079135d32fe315855a994b025c65285348ad718442b5416582ca06ca28fc51f0ab6034a65ec62d0ad132ee1dd80f68b8b18ac2d94527812e153429285b704dd148e316854a800f03dc2b4856b0a46149c2a585c5012e001c1654cb7816e014c65b4cb981460bec0a58097194a15b2651c4bf0966016c02e81f1194532de2a68cb58a4a157c0694cb3827a3252658c0b901b932be2b785558c5a1552656c1db042932ae04081ae98bf020c62f45298a5215ea653c03b00d5182631986088307141c653417f82fe00540c14ca980fe329e05e80fc994b18ac2a44ca38a0a027410a4ca182ba064264fc3590191327625d84ab007e01042314c9b89a2145c61884f49933005c64bc02b02f914ce31e85330c5f18bc2854c958a0e324e03f80fc986b134461a4c91897a12cc13f830f06fd166e25e84b30701165e266824f07de0d72298c5310b3514b60ff859d0b3e14cc29685890c3a165c0e584f70336075a640cc810b39059e0b38169098d14be1a585d909f214bc3134c8f899a1442646c4d308ee13d2645c4d10a31322630f8c878c66162a642c1630059320e26c85188b2b18fc2ca4c818c7e162263fc3f10a21318e0e6858d8a16318c2c646198316075a2f0c619094d175631185d48ba3174431f85e089ff132427f4c7d82aa10f263dc6230b1931e625d84ad189131de2158c758c42188c2fa445f8996117a639c013005209821c1c231070531c6041830904620b6a637cc6f163e0a3458b4c6f98de2c841488b1498df0a8c1458b1a80030014001800105fe0a2c1378c6d81a631ae2dc8c698c221582633c09b013e00b2632c50b0bfa318e311863482c705840b184c698c3020c4a98c5f86160b6a62ec4e109fd316e18980a298b30fac17a4c5780b201aa62ac3eb05f1140e264850298a701640374c518c56172a1c1c08306120b4a1bec383096e0df2627c9490776254a626c4d5073213e2625c4bd095e31261f98510988f0f64163848f188b0ef428585e1188718fc3174c4189ee115c61fc61f0bf718cc2fd4c3d837230ee28585870c2618da61cc3eb0a210fee1fd8514986f0f6416383c2986b13dc619c51718631874617c63f0c7930b626084b7032211c2615c4d509f130a6196832f0059) (ReplayFast.packedGroup 6 0x52c4ad896913a2290c09a8999016e09cc2d985b50c5618b42e58569063a0b7416b85ee92d3085c09b89ce92b7256c523813713b5052e14a80a10a0a127c233811d00a226441fa814512d2039405b814b18da09c20a5c005029526464c88a47042e28e24c8c2950142141424f8467023a01444cb8141132225b605b896c932f028404c85071486109c19085cd0c3616dc1388221044e344a4c8c149010e051c10b8996931f14e42e6496d80a203940698c6b04e51676282859c92d3291c0a189989253021408b48318a92025a28fc51f026a25a44e480ab010e26b403b896d023a01444948a0f1062025c2a4862b0b96284c5068979884e0a9c1904973860a296a4b4c969010e06640ce89c313fe19bc4b8c1fb144d25a628f814112d125b628f81350282021c286896d038606fc4b58a1892db147c09a8141010e143450381c1140225ae321811692bf332452f461782be06644fd451f8a3e185a494c51f0286185e4c8819d134d147e28f89290c2e021c0ce89c30332257c0fd896a92bf06640fd821d142e19bc4f4495b827205144e846179252147c065819d149633644ef45ef997629022bdc6330c2e129a2b1c57b0bde158c06b49298132156c28f89c901963364503808703f626b228fc51f1252085c5024959816e034a494c145042e28e4494819913d124a604389b300ee0394055811d00a219bc50b8cb7037e025c1808305060e3394518451f8a3e2564072819d1252021c4e14929816e24a228fc51f12b3281c04389ad013207ec2adc1af1401147e04380e50156047402881d5136a02dc4d0414b810e26d405b80e50156047402880690a3e14d2043c13f010e156c0a58a0e8b3b11bc24f414b82963434500414b810e2564418814b02662724072813d140e167408e805100f2070404b85490c5614d45098069054e28324acc02f0062257c08289729063141c67647b3815602b44eb414b830604fc4d187b3027a266404389910b02264c0e08133131602ac08e805100f2025c2a4862b0b9602740a5898f02ba064c23789a71336267c14a8579884e0c820a5c183033e269a043c0f3012204cc09f813d030604740288579131626644d180ab03861ecc418814b012e256c2a4802f0c5614fc0cc898f0cde264c0d480868af306640ce8959014201444b685790c2204cc4ef8561023a014407280d492db27fc3378a2692d7272c33789c692b304f44ac81d512d306745254959830604fc4d187b3027a26640e18133131602ac08e80a1013201442838831012e1524315853f0296256c017808905ba0b5c4ce82e3133d052e0c1813f13461ecc09e8999038604cc4c580ab023a014441880970a9218ac2b6810512d203ac0a5483180f201d44c9864312b51ece2838305060e2674638899a829704cc0c1811d0296262a2bcc1bf02b214142bc818d0f2b119c24f468d8a0a342a291c00d012e148c290466f82be06c22d7c61b0b5d16f62d385bc8c8701f40d7463d808a057c0be459f812e0c8462885488b3b02ac05289c90202257a2c0c08102c906c604081b087f70394494420b8a72150a0d6c133192a006c013818300fe12fc259821b03ea028c24d819282e718cc66d4091835a05cc4f4821d012106b6355852d035a05f40c184bf0966009c0ae8cb303e906b603f850d0a0e004c024804501fa04cc08d41738a0a25e40ba8507033e16043a0861d0c7e18f430f86330b3e134402887f10d1a05cc0ff8201041608240d683fb00ca1d722c0c6ab030614b4048858102ea07dc4054581897e12cc10d81ee87f71604316854b07f6025a2c1c4bb09561182048c6ab030614b425f84b3012204f40fa855b830604fc05084b30a0a12f4680849e812314b42ce81f700a21aac0c1807f03a6141c25f84b30a0a325405880bb10821ecc33787950f6220c4494896d12b203442b0855b0c2202442c182170c8607d44e3817302ea05940d689ca92b304bc0968c8b03fe19042c5c6330b3d156e01880510ab6158431586110a6a154c2c180690186120c1eb87410c3e18cc318858b0b3e142c0e581ff040206dc0b98209035924a602880ab0242052c06888f7998a15c2418c59d0d56210433785050f66060c4c580ab0d56060c4c5807f0a5a12fc25982170c8607d468c898f024608240b9817502ca052c4c988310ae521062868c950176046c04281831081167635581830a5a143425f84b303de33f409e8643023602142ce884192b225a4075898a8b3b12fc25986ab030614b40f784ab040614143d981ff0b3a18fc30e88410a021ec2420c741033e27a2355c6ab12d6349c4978d110d5625ac29684bf09661414420898703de07d40fb821d135203943d987b1039a164c2d486290e82067c4d5804919f521063b5852d03be26ca41cc5cf0b4e151a418c6110b0606b23b5c9ad033a270a3a3ccd700d51aae4d980bf0a1a087408a452d8a1a1d1c47b8149022a14b447b81490e8e14343558839023602143b58d1f10622564494476b8a5a1d1c47b88390d56037c3b548398a0a1aac42585071072060c0a489710c8604fc42089a292e3060c4c781750f791aae0c186ab0a0a081c4b88cb5132232844bc898e996b060c4b889690292143408d8cb5030601143558d1f00d6348a65ac98f0336269a64ec4f713b3142c30f86330c6125c60c181d50a0a081c4b8897301be)) (q (ReplayFast.packedGroup 6 0x109c38181648957021c28282170406006425585070966059428087130e1e067461a4963842e086c4e7400b8ab6085c519855b04360c4c4b18311042e002c51649638256047c4ed400b8ab6085c50283130ab6085c51c855b061a026c10b8077001606fc5318a31044e258c30b4a6388d206bc5134963842e006403b85b50c5a170416582e3142e190c4b1400b851e021c282821503a6014404b85490a9a18ac30d85cb0b6e15dc531895900160632531c21b08d215e44ef497385f6141c28f8c7112e6298a52cc0f10299156e2ad8ca1141925c62348a668ab725c42ad831319f128f631685c092e3156c04389711479294e04182d6947b141c28f8c7103f629624b8c3130ab701dc2ad895f12e2291c503812b1956292c50c82a7037e27fa4afc50706020bf44af4971995625c40fd8a0092e304a403b81c313fe0a9c4b849ff80a2025c2a4862b0b9606745348a3d0af208744ef455b84d6147c2ad8a47140e04ac17f801900ee01441868a41044e27fc30b8469149527fe2da85b70c5a186c2e0854d0596025c17181bf12ca190c50c455b861a04a404d828f05fe01dc02889d3012e07040e1855a93a701442a6861b0b6e052c1374795825201dc05880f68297089c0fd814a80331e544e98cff13fe141c00c8505010e336c20e879519da1434529836d087933fe3ca8cdb13fe33fc4e3c59d138e28fa680c5070a0a107428684bf0966086c10a843d042e0dbc0f84cff80321e5466d8cf98a0e1414043841d0a1a147c02f8c7106da314424f843d00fa09e410d896505ea292c52082e3054e1ad24ffc79519f227fa66fc0f30a0a047c66f89d103ce085267cc0870a0e00642828cdb083a107c028828f04e70bfc282849f08ce09ca676c21b148533ae28382db81060b6a139c2730b6618ac672c5cb0641336e189801898db00bc11382e30112150c30d85b718d91e563ca80a5015a33660fd8cba999301740514cbb92ce190c510451f897612cc282851e996f0a6c18d4cb58106141c0af479583f61e5252ac12900ee2952650c19d14cd31b60288c6c8f2b00643ca8ca10aa20b0467b82ff144132862a885070a0a021c185841d083e020c16d822b04420b5c16e82c119ee286c65082890b6618ac2e5831b144132860288a2118db0a3c1374c51861e028a3cac019010e141c2828313083a107c62885810b3a28746368795144e16cc14a862b0b960c845104c6d98da294417e8a5298db0c0c17f8a5a98a3021c52c47958a0a0c4c028814b044e1e5413a4a598a0a0c4c0948077097612cc24f847100be0de40518081143e2804510899303860bf452ac0b71427075429249ff948627ee10b8a3293a702ac0568a430436275a4e3c2171459057e0af82da93430b7418e4979843a28c230bc2fd00a2089c30b495980a2185e14782708bdf18ac2e5831c82cb028c10b8ca281eb0c04028828f04e5006607a86170032268c043850502ca291c10a81d307f6276c10c8a3882bf007c05140198032020c283830d05b6007c4b6401980320eec30b80f5010e14145098a41042a074c1fd89d5043228c200cc3bb0a0e07ec0af801d0032007c04f81b30bdd185e4ac8165148e33fc51c416583f6288c04081650366185c507495980b6057c1dd895901060c3402d896d810e028a4acca4119fe28c22a8c081036600ac283830d05b5057e0fd815e8a3f11c424f415f8776021c0a58083061a028a0a5ca1f010205940d98a0b02be06644f94087810e052c05689bd0aa204dc0a580ad12b2147c0a580ad0b0228823d9c59d14a515463d9814b8a3e021c050814b0aa216744dc45518296021c28f8581198204740508051138e154409a8137027227ec4d080970a9618b42b480f712da03dc05b81fb13311546050851f13fe147c0a589a1010e1604660811d014201444bc89d30b9e05042d389fb0aa2025a4e3c14b0a3e16044e381370272265c0fd89909427268c1dd899c938f147c05089c713ff16740a2814b0a3e16044fa49fb93f607042ce8a3e93f716042ce8a1c93eb28740fd8a3e938f271c4e9c51f010e051c10b814b0142167451649c78a3e052c2c089910282269e0fd8996934302842ce8a550602294a4bcc14b0a3e02842ce8a5513a629644bc8a52932f141c51f8a4718e20eec520499199ee0eec511496d816e264a069c0e101a525a602880e501a5256e0e981908297147c2c0808702960c1c17f8a63144226f40a2895983f6290a0a5c0a10a0a127c233851f010e1604660811d01320144283814b12b2289c53381c1051e025c4ad854d063a186c16e85b705ae09c41138a6092b3052c0508505093e119c043851f0b02014414a895904e6330408e85b70b72186c308854d0ac2025c0e089cb135e04d44c980b7040a035a4acc0510142047428f8581010e3304282849f08ce052c14a896912da16dc2dc861b0c2215342b08097038226bc5118143132603944ac496d80a209ca4b4c14900a20264050811d0a3e16040438cc10a0a127c233814b052a256c101809d07ea051c2bc819f13ea28cc0ef8ca092b7141c2e685cf0c36169c2db855104e2025c1108227038217be16d8a1e8b3f109c2cf414b810e052c68889b482970284282849f08ce04740a58a4b14ce04dc0a0828f13be25b44d3414b8142141424f8467010e147c2c08cc1023a02640288507052a) (q (ReplayFast.packedGroup 6 0x15242a5854d0c5618b430d85cb0ad215dc00c831300b6002c04381d301a2034c49740d180b6002c068894101a701ac00980dc81a3016c00580dd00261e540358c4e810f0c44667831305f6016c06881fb135a26f44df8087137103461888ccf06260bec02d8a071486291c51f8087801605640c6846913be15e44ab828100e100662a786110bda0bec50f89af1442288c4e583bb084e0ff2005c2c90032021c282821503a6086c06983130a0e01fc04380fd0162060c00580d107f604bc4ed40d1931604944d140918626147a005c9670032052c0438505042a079c2c080f50a0e0b5c03f808701fa02c400c8505042a074c0058091043606ac06842d7801602440d589ae81eb052c164850700fe021c07e80b1004e0064282821503ce074c2c0805d00a2086c069884101a20bec03c8cb9012e03d44c542c98032052c0438505042a076c00589b282cb1a3410b81f0829700640058087097e12cc2828215042e34540f840f580a2153430d855f12b5034e283816481a3264c1fd89ca8033002c043850712ce03444da8a4300fe03f400d80a3001634644da850700fe021c07e80bb12f60384684805105f60c341888a41147e089c00c40d18016021c28380d105ae034407a800b04e6034c068814a84e71434283807f00fa020c4ae82f5041226ea069c0871991034600584b3097a0c4c18880d101a609cc4de40d180160c4c2f7831105f6027c04d8967010e01442838959137201e40e0818301fa025c4cd80b1017615344be861b01c2157c068897f03aa2822069c00b06260c4418684b3097a034c4dd827383060e12069c2c90b02002c18985ef05f6027c04d8967010e01442838527030603f401380b10176064c233861704e616e40e08611132625d42b080d28a4f0b242c0800b062617bc17d809b12ce26bc0e085b305ba0b7c17189b712ba011c04742c980160c4c2f7830d05f6026c4b380870a0e0b2450589631376070c03c89728593002c18985ef05f6026c0438507059203f401381b30a4e07043b5c1c31401149e113807b051e259c02885268593002c18985ef05f6259c4d681c304e611a44e140f592ce002c043850701ea26d4521807f01fa006c051800b1a3226d4283807f010e03f405d897b01c23424048805105f60c341888a41139e28fa07ac9670016021c28382c901ea0b5e4de816580fe03f400d80a281eb259c164800b010e03d40b2859d137201fc66441658016059403f876a82cb259c164814b8a3e017c4b640f58a0a259c164849f08ce05940e080790016014428382ff051e052c2f780970f6615242a6862b0c36172c2db80f5063a26fc52f82dd00fe0b5a4b3c00b0156029405689d712ce04044de42c980160c4c2f78311061a0bec04f809b02ca070403c808700a2141c04b854d0c36157c164897f12e226f40c180fd133e02c405d80d3130125fe005808700a2141c4dc818301fa266c01380b1017625f4070895b92b603424b8c00b010e014428387b31376060c07e899d016202ec069897e8593059403c81c100160c4c2f782fb00a2025c2a5862d0a420c44186809b0592271c506897114b50b2603c800b0122021c02885071372282452880fd02b20b2405880bb001a00c44be49c780160c4c2f7830d05f6026c04385070f6626ec5058973830603f44ce80b1142505960058087138e25cc2c08a21135e059403f8cc9001626bc0c189930a0e01fc04380fd017625d4070803101220144186831112c625644e7c2c900330a3c00c80689393171429a4973938e002c04389730a3e017c1358cab19ee28844d78a01144e01ec17e807f03860a9c62885ef13fd25ce4e3800b01360c34189831112e625644b185ef038625c24e3c0a5015a32ea4b8c07b05f6014404b854d0c3616dc3d989711999256600580870a0e26e44ac8a1c92e7002c0438507135a256450049638016021c28389bb143e256666580fc8f67002c04882c70b6517be09681311346060c4df45b380f60a3c028855b812e17bc2a4452b943e19bc4f9427380a201ec2958616801709cc00580ab12c509ce00580ad014a336452140198a6a18ac2d9826e8017021c005801905f605943d9816505f60c0c65a8a5a82cb0bec17f82fd0b3a32d45284019803227ec00c800b0b02290c0fd8a208033002c02e8077010e059400c8129024e337c10d84ab1332028c1bc807d010628fc4b28c6d148100660b2800b0032080c4e3801902ca09cc10b814b147109ce00c826b0016021c282821503ce12cc25e83f50709006600c8165001616042ce89f482970a3c04380510a0e141420e841f04e500660b2800b00ba0064043850d0a0e052c051807d0106259417a8a4104130b8c367414b80160594282849f08ce017400c8077010e014428380a301061c4c0a58209012d05960b282170ab60c44516455b897a059400580870a0a08540f384b304d60c4c1c24165801616041898311095605944fa44ab825204ac523416580ee0144255809702ca156c0e08a288ab7002c2c08165142d12ae0b2830d051e274c514416586220c4c005805d096612f424d819703be0e120a5c54d0c3616dc30b895902962902005c087097e12cc282855b042a085c0f8800b05f6059428f837912e5059617d82ff1a02257a005c55b13f6002c2ad80870436006428685071a0210ec25589c9141e) (ReplayFast.packedGroup 6 0x188e0568cb68af30c042bc461b8386295230bc3051999185602f8c908c27132462e4611824225a2306c00b189d181e024817c859b141c630406980a201a2045c075011503de03b80f684eb01ec166426f80ae09ba0c6c05704e9015602a818c81af014c06b40d580a60352165c07b0595022603a8088859f01ec16741b3899206ca2fec05b198d178631185e08bf3188c2fe45b78c6616da2efc61b0bbd155e30d85568b5318ac41845a58b5216922c9c5a90b2517de2fc85f68bb317e42ec45c98bf21722302c6130c1917fe30986048b8f184c2e345bf8c2616fa2f8c6130bfd129e31f84a68bdf18fc30345a78b4e17c22e7c5a70b9d16c62d385b08bdb18442f645738c2215ca006c62d001916b631685ac8a1718ec28545c18c72142a2dbc6310a1516ce31b850a8a4318d428544a78c2a129a006c52100190b4e04182d2811f01f40474461899611820c8c05d03210b5604182d485b3020c16c419580ba06520c9c05d0325065e02e81968a3b141428e435f899a0d7a1e5c50707950f3628383cc879f141c1e743c98a0e0f2213fc05f04fd037602d80dc80e30164038446589961192231c4cb08c50d96266836486c313341b0435d899a0d721b1c4cd06c51406264850087a3141c1e84165858205922cec00b19e5161e26f84fe8b03002c4a94577801625422b4c00b1299159e00589488ac7002c4a345618016250a2afc00b1275153e00589388a9b002c49b454b801624ca2a4c00b125914ae00589248a4f002c497451f8016250225fc00b12ad12ae02d8ca685af04d4164c05b196109c630985868413016c09a80dc83670ea462e41ad8076315a0c1c41d06620f3a0b2c019097e12cc0d6818302c906b607e80970032328c3a340fd8356025e10b801880d718ac2b3401980d6017400c807f0a0e025c09980fd004e06b40c8409780d6025c005894103660b2204bc09703660b2403540d38052099a04bc06b0032002c4a4800b1266048c03d858100ba01fc283850501a60824233849f0326028401380fc80d7006404b850700fe04cc07e80130036087403581ab801624fa04bc097001606ac4a041b3807a143448a40978032025c0d5c0590a1a01ac653803d0235025e0c1807f001624e44a48933125a070c09181d500f60154005894d01ea0bf404b854d0c3615dc0d5818d02ae05640d9893a8357002c2828467093e0c444ab8469128d00660d589bb0032160406989b9044e0c0c4da89af0382002c4978cc1137a270c1468271095626a2138c0570a0a048c05780970a921534315861b0b9616dc1388467093e0c4c2bc89be83570b5c00c800b0356250216bc1fb05ad12ae10e805d097e12cc1648015002206440c981ef09360bee09a80a285af00642c0800b1276335c005858112760b2602e806a84e709e41c04209801624ec07a894d128e255c0e082fd00ae089c0d7c28d19a506ae02e874681a70c442ce4087801607ec49d406f80b200fc037406d8a9e025a00cc019138626b4005892f033634844d5401980da00640508505093e292c503800b1282034c0cd89ed007e09e4629406d81a601dc00c811d0142141424f8467010e282c5308055038606ac4ce806d033614aa036c1d5016e070c02a815900d906ae52d826b023a04d40a189d50592297c4af80970a9218ac2e5857905460dcc52e4087803202640d781ab0032021c10481fb027228844e58a0113260bf40578a54841306ac00c814f028d06ae00c850d026a25ac00c8143026a034c13581ab03f6143421d85070a0a28844e589911446109c41a820711e506ae06d801881a70064050851e803332ac00c40d1803a005403540198032034c4da812d0bde03444c340d38252049c255899901a30de4048406d8ac6063200cc4bf096600640fa800b0a1a034c35589b5137624bc4d68987137a01640ea806d0622028c03e80d104e5034e00c850d0a0a034c036805f04d60c4424f81ab18a201f41b6827905ea07ec5208a431496259452282e305461ad20d5c50d0a0e028c03e82f503f629044cb8a4304122592069c4bf096607d4005850d0a0e24ec50c8a1f1402264c02c81d500da0c44051807d0d5a1a7c068c2f5058e1a5a036c4b3097a02441c2401981a2016c00585050032147c24f80a3002201b40a5892e80db016c03640198032016c00584bf096606ac497821d03da034a0d5c313003225e40d5821d147106ae1888ccf05f6034402d808719820b5c316854b0b6a17a404b874707760c4466782fb001625344a3822703560ff216bc3bb06220bec02d85c1029607ec5218a3f044e0b2c1718ca712c9052e00581fb1281006602d80870a1a052c35589bb137a26a405780190a3e028c1bc807d04e610ec4df82f5058e109c368414b81a2016c0a5851f06f20b5c05180110016254c02d806a85af0de413589a70a1a0de421d805b0a0e07ec52189d1084e1c0c051414b81a2021c00c81fb02950b2652d80af13a906ae18c826e8297290c05789d081eb002c49980af12990346005893b00b61414068851f093e028c008806d84f201b2068ca1f14420bf45008055001624ec0438cc106260c4406880970152329c4b040d1943e287411389af14460eec17e800b127633042a5862d0b820b2c16f8a1b008201aa043c087038206fc50340878ed6286200cc311199e0c4c17d8cc1012e)))) (q (q (ReplayFast.packedGroup 6 0x1b96372808300fa0bd2372ca390a1628b434886770df61c8c04086e50e8a06a452d8bf50372066c5e84a5b87b630ea520c17708b928b651c89bf89c2140238ec44118850f361f383cc8deb1bd459982df165d1bd617182e517211b9601181908db70f9c504469f937e10b2327c3a70a05142e51c8a3f0c9e142c34f46ad87d6291234fc65d0b82020c040867f07e60f9c36887030e3a1a060d482c717e119fe03e8021002201fc06481188a17193c51f850b0cbb0fc4647450b8a1619741e983db07aa2824372465d883e19741c5867e8cbb197424886f48cff020c03e8c2b0c3e16dc24b86db05eb0fcc17a4677892e1b6a285c41f0a15193e51c86770c9e1a0433f468587c22902340c4d50b821a1434f83250d5a0f9c340469f87160f6c041807d00fe13e430f86270ba617dc34f834b0692052405f843102320fcc33d897985d60b7c59c464f8cee0fc4327807d00fe170408c8685017e3134374c61f190e0732356c08300fe0c8c19283cf0d011a8e0e685930c5213e234fc07d00fe045c08983e7017e28c4340468f891e1a3a34dc3ab06b9194e2f8858e8b8301f403f86e884e713ac139452387d225e2285c6ad0d46194c51681cd0b82164c34d850b143e0f5434f42c598f6072a161c2c3058a148a52ac2071869294623c847f0e55292e0ba858d8b1a072a523c1730c3d2916041807d05e9290e22184569483020c03f8405079928fe04c80830a0a085400c498b873e10f2374c3ed02aa045a2e0c3db0716170429085d91315197632e869b0dd2276462646db89221b6a51cc21d129128ce1c68a31864a0d2a516c07d00fe02fc060811907e21a6a50fc08300fe0f8c50f4a29969a2cfc0ea821716a1289e1638bc294470d2c510c1cd0b26176a4a4c07d0042004403f89490225287e19583ce943b0044011817c943712440d48201090e18142d14a198b6617c422a4a178c0a121a509c011004606024bac975090d283e041807f066210541e84a0d89aa076427c85318a6218a2356c4910d59282e1fb83be9413020c03f8331079d281e010809901b91ca639483489403011c047416d892206a43178ce903f905ae0b5816d098d27fe0ae819293f70b5416d89f587ca25b226bc4d70a2d27ce09b80a293db04e405149df9a0a18724edcc3f09ed274602d89d093af110c22d49d585c60b7c59449d393b230aa4abc95704dd274602f837c939f00bc4e5c2e30111271e02480c8937f17dc2e0468d80721a322abc557018526e608785108e730c244dc47358242330c06a4719873e0e9413047078c5a087a378c207185630c428c466b8882115a2eac3e906b90d9639a89bf0e0e0d9439c86f10e32271c1c383d50baa030433546f186ca1ce44df8707070e0eb433586f113930f5c06085d4938f0e8c37849c386560d724dfc3e70a0e0d9439c89bd899214424dcc23104fd09a62fc860a84bf097c00b82688e7f011c177822b04c11cd61b286130e711ca62ec85c08c930f8c195835e86cb1cd430f86490e7e1d041b2847f0e511cd61b287290c121cd44b5c48d12d526de252834892f30ca41cf835e86cb26b41b246c584b20d8a1b2c9790d8a192439f84d106ca1c641ca84f8935313bc1c249798c921cfc268897906ca1c644d486490e7e134427c838b0de226d6129899786520d821b2c9a9136a0fb44db83650de2265c1c9866a86cb094c1b249b78c921cfc2688978936b192439f84d10d8a26d427c422d8982118422f804d045a09824dac9a9070e0e3c37883e913670ca41af49ad8c3e162c4b149ab84b2118a4d4c0bf134f258c2d08c7b0399268e0aa821e933f08dc1ae499d84a6117a4cdc3f106b926661fb83c08bab01dc03d86d7064a17942ea834a932f192439f899389a213e24c8c61f09f117d62f985f50ba6262e310834b094613e24c3c0c706c526062258449005925b619883ca8c9319242f3c5e70b4b16944b1c07700f2080236bc3d712c5192636b8719081625b4324807312ff12744bd843a92fb0e7c21c497b82a2028a4bcc38709f125d630285b292db01dc03d83d307c20fa44bc46d792ea25b41f986d7091e1cd24bcc70712c61bc24bac96d12e61ca4246873492e714144b8c4cb0a2125b6282896d07a60f6c64786f092db01dc03c862f19d208021d7c3af09fd25ae03d807912c925a64ec84f892cf179431084f892cb110c2444963864a0f0a003c11f016e0eec003496187ca0f3a4afca5305b608ac62a495d92be049c4ae495f92be2dd40978ba092bf04b4094813116ed257609581291715256e2a085b492b30fb408d4957939201a24a9c41306620f224a8c33107c210041e4494d881610da4a4c0c9128f0fc408b494386520d724a0c2b118a524fe2c681ce9277139c205851c927300bc14d82eb00d2082e1058088926f0a94034853d0b9e0c82499c14301b924be1ea852085f7016c17d492d828a316a492c3a10b2f0ca42cb491588520c6a47bc22304dd07a60f481e3098d2106175808890630acc62947b3997e18e23cac42902991dae11482608e8f00ac13146ab884a053434bc8f719e11a361a280c28c7f129c2c4463b82820b2231cc127016e33c231bc441188118d6128863398f2117a117c22f045a131a318ccbf19e118b608685108c5717042fb842a83e713bc0f641eb83d612e40f940d7816e035a003c07b000d) (q (ReplayFast.packedGroup 6 0x24438f8b6d06b2096438a847d17cf0c54048871f0e6a1c945f2c6e90e812db6140801f001e09841ac8b6d199613bc2758cc896db017c02e8be719b22f925b4cb69054a0a9c6104b6998360aa460e44a7894e017c02c8a8195022da41538b6c968711dc5a144a7894e0a3c5b84bb783aa1a825b5c4e1074e13fa5a1c47d0e2e17fe2928714894f01645a18a8282b7056c2534581894e187218ac059083e01d42ff8a83176e107c2c080910bfe0a0402f8059062a25145b58b16976f107c04885ff013e027402f805d00b601641c3839507122edc37b873706fa1cd4665841d09de1924357831503162b62647c28716193236668818c983f110c2468456982719c427c8c8d09f6133c334847d19690c562ff83149813111c2304c05898212d41c0431580ea024402c8c05062a2c7a602c05900ea0a040488ced161a0a1c5904bb7872a0e2437b8ba389d6332a52bca57050202446768b93051230625c9c05f1839295e14082a905420a5452b4a7580be307c24c84eb198d295e02f8b928bff17fc03a828100be29d452b82a905422e4e60d85810122017c6768a4d16d5295e1408091062a017c52b8581012230845b5c3b306ae144257fc5150ce929d603a8289052a306414982950bfe01d4140809119da309a2ffc07516e201d402f8b6886330a54602407580be016467b807515e204361538c0280eb01d414d82a519ee0a04048805f00b60c6453a810d176e33b45c680e5176104362c08091021a25c464785fe8c37302430d8ba294eb0c6403a82a519ee0a04048805f00b62bfc0708a7517252bfe67b8075054a0a04048805f16d629d61d984cd0b0231fa2ffc05f003e003c1d9826518210c6603a829b054e0a9467b83170502024402f86710cb213ec30f86250c3a17ec2ff8c2f063229d433346c586520fbc3624a759842304c12c83b28a4b13ac6364319863219a424c867508d7134428a431989a61104235819908b101d60488075062b0e541cb867080eb017c67b805900ba2b6402d8a97062a0c6467c8abb04322bfc09681d50386186c556810101fe29d454080750166149267cc2810122017c67b8059162e0ecc02d8a97062e2c6c14c8b0919da2a0406f86710cb211f412c866699ef0a3c146828b0502024402c8b2507660164146828b051e2c941418b1106aa2554679c5810a2133b61ac83b299bf32f407b4cbb844e0b2a39ac4e71995191e02781d50386191c39a4581813e027402c85050a0e10742c04c2382f2072a5dfc6e909f52de602f805915e20a3457d4b4380be0164543828d150128a602f805b00b22a841468a968d27017c02c8ac1051a2aea048c6130d2602441d4865481231a4c3318bbf0992017c02e8a29062e19640488c48948312545204b0780b601645bc453387aa14ca4adc95b01111a4e30984e307521a4a271c4e303ee1402349c613177e1a4c4df805b16860a3c02c828d15420a0c58884fd003e003c5838c6d04ca0d6454380df043a2b02583c05916860a3402e828f15c6006c0078b0703160e8c0648cbb0d312c1e02d80591542017457186a903aa085c5834b4380be017402c806715b22c6c0cd8ca3159128a602f80591452308c1538b1894530a3c1468b268d27184c3498a2900ba016c00d800f09c20e8c35b80c90182337c5a14a2980ba016c02c801b001e13841d185010d6e03240608cdf14fa039410e8a2899bf0164007801d03161b0c63686bf030205e453d819d16ad2ede02f805b051e2e4c0728bb699b7161c3614cd980be017402c828b054a2b6266bc05f00b60e0231fc63f0395334e32981ca998f027c04e805f00b6331c20e4ccf89c2332a666c05d00b601646668a8d01de2d0a666c05d00b203a40718a7c9997017c02d832907013326350818b0e2d32e665c8650998f0cc41c04b79969e2de453f805b00b2330e06f8a9096f3016c5a7805915712d3e5a780e501d62d125a7cb4f01c22de2660c01b001e032255fc5070992329a542c05b00b22a7c55f80df15092e6614a8b9896e30a545b84cbb81822a1a5dfc00f003a05f45df4cb9831619a265bc05f00ba0a540ce8be4996b31b43334cb182ea05e43434ca787ce1442651c00f003a05f25dfc05d00b2328c6538acb977e06745654ca780ba01640cd819f15b9328e02e805916422fac0cc8bca99431a4c0c586c2992306645904c6d80be0174630c44708e1317602e805b041e07aa002c53b0b720a3c137800500d131561f3811a98a3088c142826e9337266c0644c4f8076314a418c041106109fe633827e989b0c4413f4c4185de30fe11582d2987702d407b4bf582ce064206bc12701ad2fc61998235098d2f0e1e3838280ab06fc02a4ba18096098c133835905792e46205839f086d2e2e4bd8b3296ef16cc30284848bdf17bc2c447698ed211cc3b344558c3e17ec22a4b7589de131a5a8c23d169a0d34252845b0ca607325a6c5db167f164c0e74b3988861152511c4a314452cce1f6843a965f13a4107851c8e730cc41e4873907092ca6252833f08b529a608b81150086023a300c44708bd17262e4860094cf13bc1bd4a6387aa0fdc1de4a61848e095c01640d38026034a52fcad317aa0a245eb4a3f888e1b9613c84708d03137c280450b8b82142c51c8a3f0106020451686910dca287c3878a5d0dbe1a043a24a5d87de323a52dc4451885) (ReplayFast.packedGroup 6 0xa5403a8c1884db075403a80590b35056e1f88362821b0f5c192834880eb01d41408293021a0754142842102b6038414e826d06aa0a0453a851084db007c00782650a4a09b214ec059053a152a136c05d00b209b4155846915b90aae06086ee84db0164590415b8526056c1d1810d0526056c27e842100ea08dc1c3805f00b6196c1d3866301220f6c1fa838506460d242e985f30861056e322842100ea0a0411b8293070e0a1405981d5003e003c338835304ca0ecc32d8af10c5a13e430f86250c3a174c2df86930cea10bc636866904da11dc155803102b604bc0968b2282b7013c678855d001a017c02e805b17d62eec0ad843506460e12217c671003e003c140835304ca2bc4149838709f2187c64384b508572a042304353884201d41498387050a02cc02f805b06a614543318c130c3e189c2c585f7085e10c41fa812f0dce0f541c2855d09de139c65e86510cea03dc6834421846e0a4c1c38285017e0a0406f8697083e10841d986711826187c2fd842b0d8a199c23e8a410c9910ae34b828501be0a4c1c384211826189c2fb86250b7e19c420f828107660d4c03a823703aa017c02e805b0cb20f7421583f5060e0c641c2851909de139c33484770556129c5f544218d2e107c14280df050208dc1498387021a017c02d801f001e13f404883f508420e8c18c838504ca196c23083230692176c2c98a8182e2072a34bc28501be0a4c33183a7050a037c3318281024208dc14983870166075400f800f0ce21454132865b19e215942d38af10d2e13e418383fd0c3e0f5c1928a8095e3133c2698c6d0cd11a5e1408293050a037c33885150cb6007c00782650c5a08dc1c384f90c3e18742e98c2f15fe1a4e02f805b09ce102c63683850e720c8c32f83d70691145655d828486b7145461884f880eb0a141ad80df00ea02bc090869686b707541478281052604343498a75003e003c14e8af106b60982578c29d14ea312255dc0bf0a452a5e25784a907092a0e0be84628d2f053409080b30d2d2a062e9834885270a4c0ea473580b6017c1be809f013a192439a841c949f13140fa4a4d8ae20532515c121129f02cc678494b824a0532373c12f19e10756373805f03aa300c1538c008dff192413041d5843a075218ac3f1062907560ea86e700be2ed402f82a71771075602f80590ac6075451586ff128b0fb428841d5842e075203ac41f00e907563738945054e253c142894b016607524a7c05f00ba2fa24a5c05f00b62e520eac05f07f6075460549458dce017c65b8c1c8dff1b9c14280eb00be300403a86628dcf017c02c828515e2087455d86e7162a107c02c805f00b62a5c09080b301be33c46628571015e0532373c05900be016c54b828515e2087455d81210166037c6788cc50ae22c54057814d00eb109c03a4647806a029c044462d803e003c1f48b1c8c370fbc18ac32906c50a1618a828500be01642cd8b09162a0a6458d459b869a1bfa28cc05f00ba0d5e2758470869b0a3464742a187e60d8a142c28505420a6c1a68b92864f13ac1c24285869a002c18a8357050a017c5ff8b63149a303c1538519064e18b45d8432780be303c180805b171a0394193451980be303c18080ad00b62e342cd8519084e0394331459b80be01745f1805b171a086407f861a869b0c54144828f052a3062193c12f070e107c1d3839f0ce2196c27d861f0ba60d34193832519e20ff42d38564894f02ac07286710c8e326c33a431586ae006c0078c9f094e0c545b880591505129e18a8059051e0a34543431580be016418a8a8086b70d542884315862a0d5a18cc05f00b6130425a8384821b0164086835b06322bd21adc10d051e2de2086c05f1802016402f810d15e10d5e14283f513a10a7604f801f19d6086400c429380be01641498c6f053a0a2c590429385260d5a14ec05f00b231bc59242858502129c14e86e7050a002c2cd828f05120a4c4a2851106b6305a22ec65308b9251653a8a4e8b371b9c142805f16d10a16373829d094e0a0402f80590b360a1458b8b15052e2c2402c805f06b62514288428580b2166c1408285129e2c7c1418b0f06b61442142c0590b360a04145828512962c32591c9df0e81252e1ad8059129614421adc01f001e0d6c58ec3eb04c12c4617282ca8bab0ca42ea4adf89ba13fa2cdc05f00b6166a53ccce1039929d600f800f099a132c1324a57813e017402c801f19d6159e0b2856694632c741728a788e2b0f5c518410d80be0a3c08646e7894e0a741cf8cc08a332ec41478bb2862b0d64660429d8a320a7418a84a70dce024438f805914ea2d0c37fcb1105062c82373c28f14ad146628c831501221c7c5d1871708ee2f9a28cc29d062a024438f80590dce0e3c38a8519161e0a1c592451980ba0c54048871f0dce0e3c02c871515be016c54e8b2300be08dc63784fb0c3e18742e98c2f06a20d341eb832309461bfc20a83810e4a13bc5db85188e2b0c54048871f0dce0e3c14e8357851e0a54613429d862a024438f805f00b21c5414e86e7071e0d5c6088b1686af024414083b2853b129c14e8357099a33ca14ec71500be01645b68b1716120a745f34b6d8e2a017c5b68c1198220a6c60d4b6d85522f9a53ac28119d91c5618a80910e3e129c14087150dce0e3c67680910e3e017c6108a7508ee1c5a38ac315094e))) (q (ReplayFast.packedGroup 6 0x7ec5d2435b89a20d6a5e3c44b08c12bee5f08afb03322f1a64fcc9f18ea340446a4d4584c211242304d4387b60f7444e4d4187e230a401680c506bd326e6a18d411935350e44788e90712245a6a0c38f071621f2117c1c9045d34fe02580c89a7b036c4d44d3b9926044a1e4c3e70791316623c871697c70ce41e5495f8f320e4443a48a991522f8a168cc5912be0b4462f4d399a720e3c1c987509a731f041cd875490cb21941c783930eed2196432839b0f19164e26a859288bb11740e54933870224cc1bd4d37857a2c7462b4d358f2e0f643c2448588861212699c30d02bd34c61d282b49a5f00440648c6e9a5b03045a84b4389be2d0a520c23b09022902695c23f047a213a4bfc3ed12fd322e1f8835e93a7322c4e94d29817e0d7a31fc3f70c7d322e1c38c8b06bd22b61ec88ac991702fc631445799a6115a14ec44d0539267e12782f08de3173c2ba463f8c3a189c61785f7191610b41018149181518a626886f08b2705ec24a863f064605ec26a81cb0b1e164c2f8862908b6267c27c4d25874226ca15ac2790569348e19889609a3f1254246880a937720e418d499187160f6c2c685b71746114c4dd434789aa26421a0c34706820d0c5f44d19892a12343f44d17847e08f44284b999732235a0eac08d03a9057e041815e9a2b0f6c1ea88cc9a2703cc08a4d1189c20e8c27f4d0f87b61f82686c443090d285e0bc8a16982f0f6c1ea88c4982b0f6c1ea885c948705ec50bccd3148522d62d98443142d1f6e45a87da967708e460b8c1505c62cea685c115022e342602180c886a303041a84d0588be01340be4c33986613e2680c39710cd33fe19984c699f30b0411b82f099ef15542da4cf3818228843224ced94c2117a670c04d192f325c1304cd987e626f2667c30b05a933261ee86aa96d3030432246e589d61b9244fc2790579224e1c98b688baf227c44945c78b8e175a660ccc1092e123c3de4cc1904e12443dc4c7798ee13e244cc899092e123c3f44899913212443e84c37864a30da449c89307ba0f54448489391260f644614cbd909a0f7442f4a0b858e259a3fcc32514151f563fc848f09221f523fcc8ad092e1fe265ac4791969327e64f8c74996f0e2c1c783930ee132d62418862993f0e341c8887a9937235c1ca8868991f235c1cc8790991313540eb48f187b60f5c4784c758f3e1de41c4878e8cab01d432a48cb87aa232a424c4d109aa134c4244137826e0452637c07f00fa0462411c3dd07aa208a636c4d10d452306460848f09221f7a460c80d092e2302632c3dd0d1d30c61cc83950eed3086610848f09221f72610c80b092e22fa464c175039513961ed83d511910aae27282aa983b08ac16c484b89a213544254c1b948e1d0260cc3dd07aa2292335c6530cd5304e24a8c0297cf05ec5f34c1187ba0f544504c0f8746161a457cc0f07b20f544574c0f91e20f744534c0b83f2087a601c17b0b193006276844f098d2ffe41e83d5106d2f9e2908c7b0bf2073c5f3845a97d3180c1664be7846e02fc1b148c7921a0f7445c4897918e0f6444b4be3919a0f6444e4bbb861a294a3f0c7e107aa1f8a4edc48d13b62ce25dcc4950b6d2ede6328b38869703041a54bb587ae0f6c47748a987ae0f7c4544bb387da10da5d8c4d312d12e8e1928728932315ec4c8489f87ae0f7c1ed889e97330f5c1ed88f296d303045b44b95871620f25c9c3eb086d0d46510835095bf0e1c56f4a678662299a5c6c17b16f3291c615434789f2187c2fd8c87059a0d1c0e84b7189d609e41bd45c985da172422d4b43876213fa59fc4d316852a0e0bd81ca916b123459f47ff8056005c54147db8ffe125424987da8fff1ffc24b88b4967f124424787d6950708d41158a828c072cfc3014b6d87162da651186a296c70cc44d44b29991213d21a4cb2906912d0e23984f69643124c1444b1f84620c2416a4b1d856a010415e4b1b861a127a58bcc6508ad2c56221848d16ed2bfe2238af589d6131a578c0c5005929d653a887707361e6a53ac39507321dca531c42d18ea13d24c3c3ef04b6261a4cfc387133d1b2603a86c894b300a400b80c8946703040e6452f818214ba4b2c48d12c928a626a84f6935f13ac1bd496789a20e2c4b389ae93bf094430049d78c3e13da4ddc61f09f526be1928a62866b0cd4263499b89820e124ccc33501b226a24a1c3f7164524e600b8180908312a42884735840232040e546f193be13e2362c6e918551ade09980a28d5716dc30f87408d370e241c588828d2f2d341a8469380ea1ada347c4d112d1199e4ec84fa8cc71364378464d824a1aaa144c473051100160568004869b02ac52c4295852a0d32322c3d7146518b605488408c2f0f544cc45db815224e22bcc0af0af116fe02b86168b370fa434d45818a461cd2166c48d13ad002e00582cc8aa301dc03d89bb00f215444d7454b8746333a292c4970d1d14561d08942894f05ec0dd4477875610da22ac155166510d60ae8190885f11d40bb84950cd5108626281f082b30c4c0a2851b083901560ac805486a70cac1e542ab898e08bc14ec44f00590a4e00b822b13350a26269844108aa13da142c44108e6160427b426d8cc6017c02d838b0ce20df41fa809083ab0fcc08d407580ea075402d805914522a6a0eac1d500ea016c1478b9880eb07541368289051e) (q (ReplayFast.packedGroup 6 0x24566b2822b00311f7610381fc875b0eb427f479582f205d43dd41e18e6205ec3484167832e064c0f081668eaf0c2c1e38c3e8eab2c641dd8b128e6f0ed4396c30b187d1c9e01780688e4b004c0148262845f00ac014822e8a8f16c42a3471f815e1e5238bc03d01911b56145891488af338c25084568c6f134c31b452b8a561f7423c847f09061f643eb87bf0da709e427584470c021b4c604452b9a2206cc29546d384ae33ec238452b8f7e11ec24087d90a561f5a23bc3e908ed1136226827b08e108d626083cb079e08d466746c386160b4a25cc4c509720dfa359c6b30eae0e2c3aa46bf8fd61fec1c6875e8d670e641c987e28d5330a41ae46a5809a185234ac12f129d1a1e1838c508cf30bfc628461b8606089c1374425884a04941a64581868a09021a9c3e306a5135e2fb83f50859133e02d8a85099e2d4c0728b46899f03840758b7c8527080c314428989ae0a2427085ff09ce027c04e86c9074224944e885810dba107405f83dd0526094c396849318c50a2626b84e709d613bc25b85ff013e027403a82890d521b0c1d0892513a21b5420e83dd05260f8c12987270926274a144c4b709ae133c14486790c360fbc05f835d070e1a8a33cc4d7051201d434385ff0d660f7433c8075096a125c601845f0d7d0a26273868709c20a2400f800f0016098a144c23700ea096435f8289092a19e2343c5ff09ce13bc04f809d074224944e88581083a02fc149823704a61a5434386d30dd22cfa343c3e3096e0f7459089d3092e1a1a34ac69516421a9231fc3db0716346a26bc09f09ce027426b89d10e2e107226bc4e709d613bc270863f0e6e1bdc33880c10d5e1d2c0e682070b1230bc26b463f899e0e1c2ff84f909c2139c27787170e3e187c2e9863f0dfa2da433a463f87aa18fa38fc4cf070e13e430f8c870dc228cc32f47178952295c65346a189ce017c02d83310d411af61d08cca8d4310541c2468381c2037c56043a9875227422ffc5ff0e3e01d40d986bc8bff17fc38b84d318b2275c64386828bff1a8423f85fe8d4312643928c3504062fcc52a86a097e7017c02e805b17db13b455e84c303e91a0e464868297c7094c300416b82d606c2002c2ff000928ae06f8a2a890b12342424b39891a34324cfc3ef133d270e2468b3891630f8445840fb87ce03ea149c3e3138508ce1198292858701ec1614007860a001a4abc29b006601a2308c0e5000a0a3c63486110012000c4ab403f807e32125e6c3d90a412e461f48b90971331cc69f4b61893a028a108c21101452bde5b08af701c22e225e2c3f719050bde03e808305ed2eee03f8083079d2e8e06c81f0866b352419a424d8892093422f43c987ce0f225cfcd4508c92dee1eb8ba296eb086c00c495982aa25625a7c325069d0f261e483cf12a604fc0514b25997a0f6c1ef8850957b13b423841338266324a55cc4ef19fd2a765e68b2503322fb20a8c43d086e054462d41b9835206e2458c40112d9219663d88c88fff2d3c55c8cc314fd17be0d488c90bde121a39fc0f303fd18f66a188d707be22c230ac0830c2918b652389928aef141c6a4857681f703ec5f1457786622dd2295c60119c230220afc04118a5052e23c88788017002c0a583ed02aa057a0a5c00b0296132c1f8851102be053c283821b1a6600620dac0370c59057e2658511097618f429584628297002c265814b036a1444295814f0766141c25984bd04360064638815f06160dea295c1170236359c30341b5836a052c08183f307a6087410d85771a72327c65b852a8aef19bc1d9857682c3130c0b08d048aef2e7c5f981fb17f514ae0b88865113206a461e40bd827602f406e4261827a324a0dac14b0bc6271c1f383f30296002c08985e31926028409d813f045a127c30084eb009a098411483848297002c265814b0a220ecc03885770a56153469c81b51956157a31eca57022e046c03f8d67017633f402580190c2b08ac016414b82960f4c60486151936327c69c886509221aac65b8cb48c2b087403883b3180e2f140cf8af68297002c60483f307ce1184232844918e6098424f80a1009634ea07ec18b11a1011e0238a9d01d62dea023c0df01c22af2005c0fd0016132c1f885110976118c02389ab011d002e26580fd07e2144462781ab042e132c1f885110c7a157c03c85070a3e00640e082c1177616742b482dd04b2015c17f87ff02961584005810b050604c407a855a81fb03f430a83f308ca011c6a24615989e132c28884bb0356118c39f809681fb313c265861507da251407e8d5e8c2b0114627861501fa0fcc64b40fd8e7e132c07e85108c2b132c3008d610222144425e84b30766271c01480b90c2a0e026b0cc4f02960fcc6b0414b8c7a011426585110356157c0be8d67022a149c10c814a9acf00ac0138507192632cc0508d6599d600626b1c23305a53586022808e9abf12ec22f4c6787ce0ce407d8c67199e0f3a633c3e707920f2c16a80fb18cd357607c83ca9ab7204440a838b103935662768d49098d355e01880689a2b0cac1e44b999a2a2e626aac7411aa7187c64388c8866b13bc19a4d51909225a26a4c1c51a91353e3e687fb07121faa6a6c37506d6131a1fdc0b307f5352e19883c89a7334e464f4d49838e00b26a3cd470ede0e6442f4d4787260e2c3b84c3389a230ca680cbf9181a) (ReplayFast.packedGroup 6 0x154065899b08e204b424c89db0a0212640c182650e621d3c38784810d9622b439183f715f1060e041807f079a126409681e7031a287c283809b0132020c03f818307ca0264040821509c61cc437d86df0e8a1a4411f81a915c9079e041807f07c20f3c25b84c108e2276c45685010e621204365418d943e020c012801100fe348c133405588ce1d5402a81e704ca287c1da80831532089c181807d14d60094008807f066206344b085b504ce28f45888a9484cb079c24c8755013602640128011083a16fc27582cf05220e9413282950d950a463568290859f0ca41cf838083cf126404d8099004a13ac1bb836f03ce10742df870f059e1ab4148835d174226ca148c6fb0e621d54012801104ce1b7c15d823f0d960a4458742cf87d60fa43c6874483cf020c03e8025002201fc50f88b112c2099c27f82bb0df61c8c36f86cb07122cea02ac12d0932020c040807f00aa2a9c5748a8f15da0eec0f34055859e1264096809900aa085404181dd15e5015624c812d0eaa01540f3c099042a020c03f84ed03ba079c55e84c107a214043874055844e0c0c233809900fe06342dd8529042a074c0f38055154a0eec57042cf8eaa2a7c0418a99044e01fc5448307077601f45358467075a0b3c16582dd05ca0bcc4778a94875b0c1c64685c285e7137c0418a9900fa29ac012801105ba0b9454a8263035f0ebc133412d8932119c3aa808300fa01cc040807f1466138c50383ad05e625740968a6b151e2a7c54c81c1060e089c54d8057015206ba179c4e3140e0eb404d80251aca0264041807d0022020403f85bf143e29545378ae905e6060c1f281b304ce2a8c57542f38102020c574807d14de00940088b4304ca0bcc5724a558b7e287c041807d004a004403f81fb14da2abc52a8b4304ca2aac179c2f3052a2b0a52ac07f010616fc04d809907ce060a2dfc09b01322dac20e412d89c6281c1d6808100fe04b455981fb15d904b6041808100fe04b455781fb15d104b6233807d00fe04b452a81fb14d904b62df85b90bda31a4183812d010201fc55383bb01ae081c1ff4a5588ce16fc6688307025a015c039807f0382295466a80a915610eb6233808300fe2c0455483ad1526295458243ad81062c0403e8a7109be00940088aad16860eb4132829515fa0bcc561c2e50d692ab60418b0100fa29c404d80251aca0264008807f030610741f28a1f0366099c5818aa3852a0b8c35a4a55824e02dc1dd85bf19be16d2519c73100220204011807f030205e43c8cac7154607ec561478d8df61cc4041802500221b7c133823f058e2c2a3aac7910f1a12643aa874493b70264656475581062c4c39887550d5a22b436f88ef0d9608ec584478d89c6008c0c88ad900221e32477c02500221b7c13382c7143e1c3a456c02500221ab415e8a3305711d563988563013602640418025002201fc3aa8183083a0f9450f86df04ce1bec11f8b088eab01fc55680830eaa0f3438747918022008c0c98ad90f1b066c0c08ac8839300ac01481c88f170fc44b946ed8a121bae23f8b208c6f306445688ee877f132c0bf4343874a253215bc379056d0cf626a8ce2850b05e40ba87f682a30544375828507260e6407780ed017e0efc1a1833d099613340bc88ce877f0544375828507260e6407780ed017e132c266833d119e05e40bf8934850b03bc07680bf01820efc287828502350efe26684c9099623740bc8343043a24f21a1cd2113f90cf60aa8959050b06b449841518dd605442648387099a1e3c1a283bf18ea132c3d381790dda1eb42208cd308b105463758343050a0e1c5a984cd02f2143c19e82370c6e1e2c376876f072a054452a4637899a18dc246878c867b13340bc833d0f1610de2698ce2867b0e1c26686ed0ede0e543c38c590f2213444ed878c850b0e3c1a283430dd60a1463984d113b61dda142c343086e0cf41c382850dda2fea21bc387077f143c63e43438dd60e1c05f850f099613343c4833d06860e2c3cd8c590f521d0430f8599086e0fd42008793077e03cc0aa8114886f143c21b4c73870e13346a38c590ef531be4ec8b3e88af125422b4c598a1e2532142c4d3050916ae2e285aa92b702a430d82e312b53146096894e987f110450c4957815a255a5dbc48d176d236643b869b10c1054646c8150987b028462d4c3591a20e643c54c2982f61e9a5fdc38b07261e725a9c0bf0a1e31ba46cc4a9095e335a0a8c50f02a11bae1c386eb11b211d423f848116a62fec376c4a904f212bc1bd83130702050c3764bfb89922df606087ac96a71324060877891b30e1c37584cb099223641c8838f0f4d23661c386eb0996132446c80c10f4d23661c386eb09960e4c46c8773070e1bac1c98479099609e43d148d989961dcc1c38d368ddb016c05f850f18de028a375c4cb0952132426684af16fa1bb446e86eb08f2120c46c8b5296fb12a426484cd095e11d423f848111c21bdc37d886704f22d4e1c0837b0286316a46cc4cb099a218413c88d8968f13b40fa420183520802542c1791835115e0bd845694ab29541c78a848e8f00543a34b2182f2115a58cc3ef04b20d72542c35d0f0d0cd619a802c93db0c4c4f64a55871e0ca43c3461989ce106c28e4531840e135423c86190a621d02519c2670756098a1f1c4cd0a0e0f8c28849d787ee11aa354c3f10d51))))) (q (q (q (ReplayFast.packedGroup 6 0x1a4c32a833119e61aea560c20f03e90a5614a8bab158206645d74ab980b6016406f80eb15412ade17f826e956b0ed41694ab380be016415e4a9187422a42210c05f00ba016c21089a8955f0d6469f47ff80b601643ff865484c70fa413146f5832e062c57146198a121a5a0aec44b02ba1182109c2130c311ade4e182690909131e0d48908897b01fc35b43c5955e353a19cc3c50616358a19ac4ef0702301425e84c515720cd219bc507098e0ce419b802c812b1bd404a8b3105d62e5a4e5c035139505ce0b98aee9563020462d4a47948e13d2557c38f07161f1248bc04104cd23a6474838d122d2ab60a08135043d2aae4f6851c954f2a9c0894aa998d618e2553cc5514e12a9609f830b192a00a46754aa39a3e2004248891c8cd705e461184750cd51cc61d18730953f135453c4a9b8452313223ec47d176d2a66269847909ed2a5624c8862944315c466286388e2b288438a4a9396aa1a0c5bf42bb98ae0aea0e0c1c303822f42548c2891995029e08f80a6853f00cc14f4377815e0dda0f3c4cd03cd2a3e23f8a8494db009c5364a89860632ea35fc2ff0d7d121e20f84868e4f0294393444d89d61132071c0e30d2926d61d089b494e304ec6544a6f892a2f9a155c505055500fe02c803e87930cc41e445c989261722536c01318cd290e2488a42894f1254253426d870e09b2535c41f1a1d1fe61eb87f88c9b0714600404980923212053c0a7029912de1e38c5e81cf039c3264421896e108252ac0c7018a0a72528c473110d0ef61de82c1075d28ce12c824d08be1304225815b130e2bc2516c3f10a2910d626f8c61086a302250bc2710379281e23c818b034905be0c7816e93b70fb463e49d5817e344a4cdc27909d60ca41bd441187d610ea207c411081e028a4bbc4eb070125860f980dc92bb0fbc1ae4645870202e449944e1899202fc2708b6b0f8a1d440e685910bb213fc1d187c10c8a1f0c4a5c507194d251e5d68b8701ca2b4a2efc5df0a39250626a8c9c926f05e42c64547806e09042a380888c230bfc30848f182420532477c4c3038e071467648ed842218645b0475584a2119221bc473086d177e4f6821e8bbb0c2c3aa439d961a0b8c58540958dea2e3a049c39d0bba177c2e2857104de0254049814c853f0a7c212c42519ea1b02465c0ed0e3e32bc34648a7822e010c08a478d88fe22123a9c8a7092e1fca203c40707990a460bc875303a109fe3c6827f052222b42138aca915b2f040ce8acc84ff09fc0cf819b15c2109c56e478d8f1a2eac5e7842717951e363c688ad03322ebc2138bee915b2b042138b268f1b32445f547538ca61162243c75309a2134c47f89030f1a30240b884a10396163c30287f5092206a4243483998a612fa3c6c4d111f6123423f8a168ea712643a9475584560b6a3a9c4d311da134c20587050e1225fa20dc41b1a791d3e5fd8c3481d32bdc0748b4501de2a42074c0e901c629fa398c32916311cae0d487dc8e4711fc48647038492056a37dc8f11196235236dc4c3096a07b2022c0451892023a368c03d128110ce09084328d9f010462b43cb85b60b541f283ca8b3f04942cf46c799a217342bc46c1815603c403446bf850623da359c13f0225167e180859e8d17016405145eb80f2070466a45e9855e057a2e1cc9f0b7f351c65b839b072a1e1a2ddc7590b67125c3c04585892a124c3ef457d89261d4a2adc3930732233a1b8c37106d2131a294cc2b1089146e20b83cc886702ac67743d1884600c41808342879f1acc35f437f81b613bc1bf43cd87ce35721d7c3f305e10eb64ea8b6687570eac5b782e516590eae17582df16550e26015816908c2099a0a8c15114690dde17f842905160c821a1c0ad126d05460a88976863b15cc4a542f790720c7217ac2ff0382156a179c00904dd0b3e57d82cb859606740cd8ac485972ef40cf8ad2858b05840bf429584fe0a465d3819d156909fe0cf819b156d079e1948af480ab079c02a807d00fe251a131c3ab0879079e02a807d0042004403f80c9022506861f7825905ed015602a802107e6098c697405583ce068436d805504cb099436883d50d9d09961ec83dd0e05098e266808316ea14420d0c08300fa0bd40d04055804600440be8a4b00aa11fc23c868918121a2a0f3c1e700aa098c241805508fe1b02131c1e70022098c62b82791159098e528805483cf026c00880230a16079c0be8c09093d079e2658505165e10cc28841a18cee14942954055804201540d0870f143e0f9c69741a180aa170439183d503421a440dcc4910b6609c40ba81b8834301543a2418d84a6145202ac055004a00840088023031a06cc13f418d94721a020c1c3ed068505ce0708b5c80ab28b402a8745033e1a44096c49103720b142c240558a16138c02a873b0e8a008c0c9801101021a440d48c570259015602a8c0902e2142c2238abd030a06840b9857c825b2b9c2348ad080ab01540088c5680ab04b402a818309c61cea0c1c12d08ea138c398412d80aa1d5404c812d08d21cac39d81b309021b1a096c023032a04b45038a8c825b008c0ca8513025a2b8428d808115a201fc55281fb15a904b603f8aa5024e020c56d82270606009400883bb07fe17ac2f48cd1147a09bc1658281050e0b741318ad68133026c24f405581321264096805509da085202ac18304ca) (q (ReplayFast.packedGroup 6 0x3c342840512fd019639484a312d1017620a8b2e80b7016c430849910c601d43e0405b80b60174048809d00ca01b43e28cf30ea1027643687c707ae05d404e858c81230e9c1f98505099210f45c989b905a101d66118653085d013e1eb8325009d01b60bd849507ae163202dc05b10c2219c3e0817b086e2a5202dc06d00b621b4032c7c310d61254032405b80da0f5c02d83c518261a6c43b405b812201d41eb805b18061f3202dc3d71322016a048c3d711061f1c048809d89222202048cbb1093221fa036c05d012201d403688730f86121c438817b06821632036c3eb00da01d400783d7064a1ab43948237075e0b0462283f512fd0246436888307ae224c3b94075892a12343e5406d870e2532032c17b182a163202ec00f00ca137402e8857109e1ad4426885300da203c0fb820f0bbd01b6192806d09322152036c44309b6024202ec05d001e1ae424e88ec80bb019403a805d00da0174438823f07be11d45db405d847e124c02e4075893221b41ef887f11021114163848f16ed01960328075109902462f0860b167206a43df4075909e126442c832507ae214c42a84d310ae123438e406580ca21b442e88731a560f7c4388bb708e601b624c886e80cb0f64032849300da219c6378a9480db1264036807511160b1c1ec8b1480eb124c0318a5080db08fc24983d900da30fc443406d858e1ada032c3d910c2220c1928881091e126443f84d314b5018e2218325047e0f7c3948bb709e6310a02ecadf16f5016e60187c480b302f439c40478266046a00ec24912b9006e1ce8a72801f017400e83a700ea003c66d81b30039003e007801d00ba193c23381b300c5003e032800f003a006c2a580c900ba0e9c02d8059075233340aa804680cb00740d9865480c701d400e81f71941017600e854b0121013e0608b4d0695007e1118240803b0074364801f0bfe007402e804f0036003c0fc80c902aa1ffa00fc01f003a0174027805b00b2006c007841f076607e406480e8809f007c00e804f00bb133452b8c7e809f01d43498393009e017449d86cd09a2017e06086a280bb0e4c03a8203041e1b34268862907ea04c429786ba809f13bc02f805d00b60ecc4e88381198e1314560401f8caa0076031801f15660a2400e83d30bfe07e433886bd009e196c32f826d07e61964032867507ee13444b3868f05c231da032c325165e0fd4623866c80c72acc144801f03f2013c007801b0d7a032400e83d30bfe027c04e80630dee1b841cc806500da1bf420e83f703ae133a036cb2f07ea083c1cc8bf30dde11e42698ab914c501963518c6d09a61bf4377820f17e5018e1c680c116da1c54385404f87ce007200fcab3051200741e985ff013e017402d8059009e007c00d800f00da1af40648b0702060fcc1f382d302e6060435786f70dba1c2c0608a7f16b22d145af806500c606240c380cd019e0b0a0c0c09f003e0b4c02d8059001e006c35e80c901d20e1c583814900be0604615861f0c4e321c2e985f7119210b41fa838506460d2c33e418180b601640748387160e052434c869d018217d45af8b4b077610b2036cab30512007428783d30bfe027c00f86bd0cb619c41c583f307ce1964169865f064a01b410f820302e6194461583470c3a10fc2ca8c890a3232e20b9c09f013a317420e842080db197c2ff8a57013e02740a489b900da19440eb8c5d083901b61c58c2b0c3e189c2e985f7021a25e4218401d803a2acc548401d803a052455985ff03020b2c036865b0cea05cc1fa83f7040a194432f8331064d05ce268863e80db0b2c0c0801d156617fc02e805b073201b437e81730c52198c1018699043a07aa0b9c06d003a060437e820502e61a62036cab30bfe0b2c0c0801d0292017c02d806d0432134431f83f507ee08140ec869c83af017c02e805b03ad08662ff83db073205243588205085a03042fa420580be017402d83f503af108427789a90432293a098c05f00b62d8a036cab30bfe0f6c1658399030200740a484d5185618fc30f86250c3a189c2e9857f0b2a17dc218817303ae04c4102806c8263033c0988a0c840b017c02c810d046e0ae2036c64b06020fd402f805b009e1c441ff83310bda0e1403684eb00ca281c39e4173840e05ca0ecc33105120e120b9cab30bfe0b2c1cc83f7185618742ca83f5013a06040e9821509aa007402c81d906ae05cc07f831912da08121abc1d303f10b2e00e821d0302007402e805b05961abc10d81ea85971d2c04e805d00b2074c103821517a62bbc0ce8bfc8303007455985ff03021bdc33883db071a052427386a10e16086c28e83f5085a17cc2e98b6883030074559821d029217fc52b805f00b631740c0865b0d320e6461586270bee139c35086e107aa10b41fa8385095e14420c0c5ff07160f6c0a4805d00b20a2465182cb043613ec28e84d70c4d007655985ff013a006c007801d1a1603240fc8b070ce2196c328826d030219d43508c92840b017c02e853106ae1c120ebc189040a075a193c05f00b60e1427585310cd10606615861f0b32017c02d811501e61fe432f83310a62198c33483f5064d0076007801b0192074c52b805b00b2003c00e8971030232c4288896f138a24d41fd898c95670e94559492781ca037c49343a980ba33345ad409180ea017c02d85ff01220a241fa83a9070a) (ReplayFast.packedGroup 6 0x96c0f782db03ce0e641ee843085b711e43d1418980aa0a24016811d81ea015423f825b1326187c30e8c87185e07944eb82db023a0624170c30d01450b6e46487ee84f70f7c467425b88f2246a0f7c4791165079e23c890683cb0a140e540f9829e0f9c07c8a68823b0cc428d40f588f21d3a069c47f09060d1a016c02d08aa1034016845500aa1024051402d81a6126401680bf1956126c0a9820d1a3a03d462583f314b2359428884b101b62d1c23782db04b625dc1fa838706b6121c5cc8b6d0e4503d624d8153041a047416e83ef03ca0be4178810502160f8c32e8c710a3e15a42b085630abe154407a829900ae0bd20f2c3ef099a245428840d389321f6c069841509a2079c21084f90c42120c0f241e782620834050802d00aa133419483f105c2053c063808f022e04fc07c8d3d14a609ec00c82228263015409841e5964a1482098c49b0145034e01682790262079400980d318ae0ae20f2cd3f0e2e0ae20a9c055014500b60f380550936028c01683eb02a610ec09f8114805b015424d80a3041a00b424c84ed09e2079420a842107660d6c1fa80db09720df423781f483cb015424d80a3041a13b413c80db17da0c5409c821d03ca07ba18ac1e700aa126c05180db04f213b462583f3022a04fc1c2425b8662105c69e41e783ce015422a82558812103405141e783ce1f6c016849904aa175c12d802d09e20ecc0f3849904aa09e415c81ad062a340c09c86b2862b00b427883b303ce126412a827905720e1c02a849b0d16083406d814f028e03cc18a847f075e247c40184a114350c562eb843084b70ad420a84210d1d095602a825b04aa2c7c6a5425594ce015412d84f1005a0ecc13c81e70572352c62b801704a9079e016825f085a0c540f38499064e107409c813f1402044a193c31500aa084218ac02d04be13b413c8315113e0dec1998916862b00b412f827903ce126c16d8323070e12642eb82370fb610dc2688729090d0b6e02a8d3d01450a7613c8d3683cf01540f3825b8826105c05141e79a9608ac12a402d862a133402a802d05b617740f383ef019e0a720f3c2db005a079c3ed83f50932105412d89b307a60e0212dc35504b50b6e16d84ed00aa0ca41bd837f04fa028a16dc02d03ce126420a84d1099a0e1c1aa89930c3a30bc12d82490936145c16d8203053b0064288425b8e4a2804023402d83ce126420a8649070e00b41fa835a805b3454115829d1a2a08ac28384cd06561934276805504b604cc193802d08da266214ecd1504ab126c16a41e783ce0ca41b041e789120e8432481e702b2086c13141e7849e19243968055048a0954099801904f2079c14e8c0489130e844cd436187420d8215fc255057e00f41b044378bae10da243c47f11bd11ae1c3835a853b09e402a80d906de2c7414e44678026034c15d44378fb625a2218c7db0d1d10be23f880283cb13140f28384885b09e41d28d36812310b40488880885b02442478852884313c4241847f11b11056241878c881f0154202cb9303ae0f12201c04906c503a61f680e908790ffe122802c87f70c4c597433581b20cd21d7c8df00be1ea21c0c5b70c8211aa0c7c40308a906060c78abc826309e402a84cd07e20ca41d085151a4a25dc5b88255048a031417080db026604c40c08d0286970f741ed8894865f0d4c441881d00b6223c10384d9075e21ec197888b091a0e04439850703fe29741a5862e865f220c43383db065d0f262498936875f016c0fc83ae873f08dc1cf85d4878b0fac21e43af934608540a2845486a7016c1a983c5075e0e341e483fb07321dcc1f88c3108860e642c9875087f72a3c43b43c9902a0e643b0438d871a21f21d7c3c9075e264c30f8817102a0fec2838a5d0f6e203c1ee8bb887f720544c9861d185e275c40943c980b6221440f8b8d0f9d0f161a983c507920fec54788d887f70d4c1e283c9075f2a3c33183f5040e264c30e8c2f0c3e162c43b8bc5075e21b21e4c05b110a326c0bc8b78878b0d4c02d881f102e20446ad881513260f6c30f8bb90f6d0ebe1f3873f12d90ea61c389da873b0fb40aa898a86a70e741d4815507da0d4c33183f508a90ea626a805b110a05541f6835308fe05e4523439d80b6207c5478816871b0e643bd4353870e10f202fc39300bd07fe1038c2f19d2320c1fa835303fd0e061fb853286a703cc1a9435f888612542d085a30bf209c4302845b094e0b94244405b80b60d5e266850518fd0d2e1ee8858868f11e443f434183522ce2197cc130f990c661f8864906be0cbc02341eb84360c6200dc01b14620b7c1758a768233083c28581ea808f011c08c4137827a04da144c49d0511003e0078ab0866f003c25e4335801e0cd2193c00f066d012600780488633003c55542e1801e2952169c00f081d0b2e0078a328587003c47742ab801e2e2a14ec00f05390a2600788ec84db003c3524223801e356210cc00f130108460078c3c840b003c35441eb801e08420ecc00f16c1075e00789ec8313003c1e44187801e18520c0c00f0aed05ce0078d408267003c6a44131801e0aaa081c00f14c103ee00789f281d3003c4bd40cf801e24b2066c00f18b5028e00780a2805b003c016409f801e30b204ec23f0ed9016e02d83e70662139c20a8499165e03ec1e680dd0e710246249848d10ad01d6007897e80db))) (q (ReplayFast.packedGroup 6 0x13a40fa836f0a39121e3cb82c70f09121628285108573199c15c8c9c82ef05dc58b447f9a4e2a7223ccbab170a039456744199132125c248810d11490f3620c83cc88ef03945a0446f89a61e8a1d5c58507550fae44b83d707be228a15cc4d309aa0ae21d5c8b9092e200a04ac3ab0036038404a43ad875a0fac543409d8ede02743b943af92820eba226c46f092612543e844498892113446e446f8fca125c44a44678cee149433d444d847208f445b4449847608f444d443f83521a42218c4950b650e4e1c987a0885f23a43da441387ee213a207cd1710bd0eb654980eb01ca2d221d5c3ab075a2d92206c3f107e6097a1f5c68315410a3e5698bd7051e2f6a1dec1a912e90ee628383e712e10d862fd8609138633e42424331880225441988360875f2e5441643a5874a15ea1a7c4a5069d0e9621f84628713313c5694361963e26ba0c5c18b11e90d6e1ee8c9c8297052c60b83d711d5099650f8264869702b40344323990e308a062c0c7018a0862032c49707be08e4032431980b621a2189c0a913950a4e057829285db02ac30842db805229b2169c05b1109092e224824a85570cb4381403d80261434283803b007a011a14ec3d5077908ce014823285270bfc36a421181360842133c04b04cd096e11e823b0ef907fe01f8c9c83cf237c1ed890c82c71fdc1ed87e482630c5409881a9176904c60d481308297305c467413189ca234a08ec3a513b503d60ff838b07321d8a04fc25308c900fe16d809f04b6052c08e803f01ea04c4460863d013e00b40f38d50807f01541f8899d04a6058c260803f043103d604f80f504b7127c189845483df124445d40f5813e03d40f741ff8eca0e4c41541ef823a052c016809f09e207e40cb862d02e2119412b8c57059d04c608e86350295047604f825b023a052c02a813108ee075c13141318296047409883870b2e027c14e82ed017e00b40f781cd055607fc2c441ef8fb6318a098c11d013e052c16987db026211fc63281ee823b027c12d811d005a11544ed83f5070e13c40fc82931345047604f811c84f70d2c13d88aa85eb237c1c987a885db00b43b48399107e11cc41e42d39636267a15cc83f071620ba13bc55b05a5079e13b838b07d504c623f81e6813f00b40a5809f07e204c2155c637039a163c2c4860519d20ae439581a90402208c5ff8965077220d214ec99714020c620c4c7df07ba1ff2098c4eb04f20e8419486451a49027e24c829d029600b402a809f13be126c6048171026203a41c3818916f220a41ef88328313126c1ad83f50555027e0a58131005a05fc0c483a5013d0aee15d882507be20aa15dc3dd07b62082098c2bb053a175c07c813085770154625849b0146053c0a5802d09e213ac13c81f9155a087c0a28384853b126415d814b005a015414e89df09361804604823702e203a41c382f4853b0bb41c3829d02950bb615d82ed0312052a17ac62d081e104a176c7db06c10aee0a586d305da1f6c0a5802d06c20e1c15a889f122e00ac0c8844c813f09e427584671266130404f8471002a0e2415d42ed80aa052c24d80a3029e12644ef802d09e20bb426a81f90646087c27c82030c3e30cc1d78bb9085d0bb601682ed05ea103423588b5086111b6347846b88d61eec24687bc88d7124424a8842886f124448f440d85da06a42064431908a20f41c5868e885734643f2849111b510862758a3e881b00b423f87ba86c325a426a802d0f2a1632191c38705390bd6016847f10590bb6016847f10850b2e24b848f100908362e382ec82970d84278805506460b2c00582f51722120c206820d07ba052a17ac483005a0d8419183f100aa0b2c210840d0856206c40c844505e910ae29089d318f61304215442d92e6002a1b0c40d196a10b41c98360885b1034241842d196a1b140608360885b00b423c8818884310843df848f0f951086248849710ad105e55d86c4882b05740be441396f220ca207c8c100c9103619184f108071264005437f89aa017a1a9c6c510890cce1cd838f0f110c8e01684f109060d4a18aca6b0fc20f5c3f6418d87e20632161c21303b10ae629583dd07b21fb2016c02d093a084c0a94075881601d212ec3a5113d058e009825d02c60dfa106c47910a9058e12684cb00aa117c26084bb096a100a01fc0c502b500b60168315041a058c01f849e84ef11e44884163841a00b418a832302c6127a01fc2771a6e13bc2f18c9913fe348418682c30ace0dac01f41638142015413b80cd133100fe265805502c600fc08182b8864701542328bc702050b0e02a82c30646085c19943eb88f2238a106c02d062a18041238257093630245f180550586132c0a9820d029e3594022817d0bc6271c0ae8aa7168d0e063ea838b11310d56050849e864701541aa845f009a04cc19181f486ab130c1aa434789860d1a1bfc05508ca118412e821882c3130c0b0437b80de057c232436188f2120c3ba43558896064c0fa4347896a0cca125c24b08bd05860b0846086670c8c0f8432789e2002a191c15d03250c56278800b00590bd62698bb11886318c1c383231a510bc6249848d11750b4e3cd838b0f110916122817281a7004c047402d81a600b402a82f105a62cba178c25b08aa276c1fa846a84b711fc12d4189874a103a069c18901a60b6e02a828881a700b4069892508fe) (q (ReplayFast.packedGroup 6 0x278a0a5c49d079a028a098c02d08ad01be2eb816302ea052c0bf833f173201bc37d8c1b007e1bea037c14b02fe175c1e989bd0c6a19bc098806f0abd052e0b1817507a6052c37d89bd026232ac4f2414b82c605d42eb86ed02960cfc01f8c1b1731058e18a850702da07341e986ed12e2058a0b6c4c902d907ce0b882a083b323741ed890a839f277c00541cd8fd60f6c3fd416d92960c52099c13303e5053e0e786030b22116c08dc5d9069d021e04381fd100d021e4038087117a125c0a78a4a810f046c4038921010e211c248852102da31ec1038923067e2a0c48c411b921e0f541ed839d11f9021e08d81cd0b2217640ec88e10f5a021c48783db16d223f4631894b09960efa0ecc11b03b2021c4878c6307aa0f8c47e40878236248440381cd1902021a0ecc9210922201a08dc0bf16fa23841f8873b065234941b1811b12462a6c20d81d8823702fc5be88e107e2349444489b3070e0ca41b18393121e0eac47e83d50f5a0fdc12c869f0c56052406f83170236045445e8c4f14e2152452e4259875e22f412c83bf9232123449043af891e24821d5cb7d073b0f8c4704393817e2df429188e083fb248404380f590ca1682043c1a9040207f4079815507da045469380bf022e02144538807011e05d404381d11232163c24a8a16810f03d42938643010d0e06060861916a10d861e386c280b30f9402c89f486bf05e40ba880082cb10dc4014029802e00ac62981650322159c00b802900560b040c3859d0ac20a1c25f4165802e314c0d5801718a600ac1af81910a9e141c25d84b3042e06c42b381650a3e157c638859d03f611c4234852d03521f221afc01710710d6e1bd84be867f132c02f42f386da10d2155c4910bdd0a8601f833c844705d4096416f823210ba00ec451070231e4194898705420fc45228329130e1144003816f003a0e1c2668223055602fc5df42a198ae12fa0b7ccab02fe05ba14ec03f0d550946128800a84ef05c42c640f5899630e202ec387053a0bcc07a805d02322a3c13b802d0b7e306c0b882a0860f00fc27b42f3870e0a740e98007077209da150c75501f10a7620083e10871093e17e82df0c45091665f85c5060e0bcc373421f98521d7a10acbd7060e2f7a102c43f0e89031612980c508bd05ce277817283d7219c1ef885883ab094c2cd41c7846e0a720dfcc53059d06ee47283db122505ce0e38ba2829f243c1ee88bc828b06a40dd8200827b16ac00f4137848a081208cc393191d001e01f8006803b00740b94007800e0d7c08c8a5d1896261c09b824f18a608740d5413787e60a8408582f88233001c1af84f1124a031c52e8c53067d031e06381d480bf0fcc2424007800e0d7c1f9805f0cfe04dc0f5405f800e017c24e811880bf13c46054049873a0122003c00706b6017c09e84f114860f3a09ec14f0a16028c24d835f00be0fcc42484f506c2187a02fc84b08ae1d7402f87e8800f0d7c1f984f105ba312c003413789662102003c1f9043e32ac6738215026e051409e814114b234741e58d0b0356009c2888191139a285451b89b1132a24f45178a03037e02ac003435b82aa0d7c1e2838706b613ea1cec02b12710d7e228834782fe03e20bbc49502ed096e3c0878904721dca04ec25b01390cb6228839c85771ab4202416f889e05ba00ec32d00390986057859e837705ec1af4045877e01120c4c11b0176098207cc103031200fc1a383fb093206ec65580f914a60aec1c0c7db0dd50aee08187db057630443338c9d073211ba07cc0f907ce2824051434783120c9e285828885eb0ebc33342bb850a1fdc45588eb1212131c51341bb831201d62e080748313062415d86ea8313040c19383ab100605d40c488c70b1906260818189064e22e417a815507e2200c0ba83ab123e23240d4858f0e6a09c4079892903750bd601688df07be237c3d482f507010c9e0c4802d02061d0430f8c8711921f6c3eb802d064e33243fb4327805a1d0431087db0d121f5c5e687ef01f2063e0c780a2831300fc0818347064e10641d5817908ae06242c6441982060d1c542832686b70c8c30f4327874a1d0430f8c87064e23243eb43278e82187c64384d1064e125c1ad81e4864f1fdc1ee8326874b211425e8802868f0fb4081834709e20e940bc81f913ce27a428843a5908a200c1d484c4873b08fc11d8318868f0e740818d550e82187c6438c230fca1f5c1ef83278fb61aaa15dc1030fb507260e48bf082b716ec218857c82073024193818d0205031626080c502b5040e19382bb074a085c10d894908ca2f1c1a38a01020602e455343a5857613bc2308465178e0e940c984c3140208740fa8aa701b234fa1d2c461178e064c36d4395872a0e6c3d0432789e2136415d832709d2083c6048bc703260e942328461043a28045c484c3154e07d21d2c20f03261b6c23043818182133a0b7c1c502dd0d1e1a38460867f07e40d542bb89e2136419f8c0909ae0aec01f8cc105710cfe19f84f109b10cfe60483b909ae175c26a803f09ee0ae453c861f11320e042e98419046e0cfc1d244db891e0ae226cc3f1013e10b226bc4cb0b062512267ca230dd213d2262c4d51652232225ec17506790e4e1c583928833106444c810d0fa6123c3f844b98a621ee2257c8ad033e066c570416982d2064a253cd270579128e01f84fa893f) (ReplayFast.packedGroup 6 0x502001c00317be04e4187815317c100060588bdd17b604d414080430002041429a8d2706962b4a065c0e717aa02c45ee8bdb026a0a040218bad01960abc2fe8bd7170e0bfc09081050b960dda082c5c5197e09bc0048cf081972b4c5ed8bad00062f7c0738bd501622f7409a82810086029c59b8105173a047c38f8571198a032c09b40a7815e010c01787270a6e14ec2a085730112273c05382dd0545032e569800317be02c45ee8bdb008604145ce811f0e3e15cc1bc800517ad000e00f8003170e02e40738d3f17a9000e5ed80b117ba04d41408043025e032c5698133197e04f46788bad00061092065c0b101960fd40738bd5021604d2099c281026504f60218172826702b4180842319c9042e157837c81cf02c45ee8bdb026a0a040858bdf02662eb40738b870bfa0a7c56940e7815e0c04211813d173a02dc073413d820a0d3c59b41338282042c5ef80b117ba2f6c0998b870602108c021812b0c7205ac2b28bd70b4e0ff41da83bb18e22f62099c5fd027a2b4a085cd27026a02c411b810b175a05b45c38bdb00862b4c099895682e732fc0b9410b846e02c409a810b170e05b62fe82b6821704845ed80b117ba010c38f856f0a8206d459b810514422e72022cad30086281429c8727166e011416740b197b602c4085803282d72aa435f410b8086042c5ea89570a7615cc5d680af0bb62cdc0828b9d023e053421382a117bd042e5d6810b02c62e1a085c135055a2f5c15982ed15a502c65ed8135050205ac5ea82b3055a2f6c56980ad17ae010c08580ff166e2e7401787270a6a14dc03585410112273c16e8bd9155e058c0588b87024e091407b873717bd05ae019813d8086042c09e4135937e04d209ec5db166d04d609a801f076504d65ee801f0a06170a099c0ff0a6a1ecc5ce40ef8e3e2f6a00fc04317b6007c5ee8133027a1dc45ed816b15a6007c5ee8133026a2e1c09e804308522eb407f8b9d0c7231a429d80ee82d704cc66e413d852e0a945ea8ad30096314a09ac01f17ba2f6c0f3801f17ba2f6c09a8bd70266010c1bc8bdf08461dc209ac133003e2f745ed833b00860a2c0c3813d08522eb466e810b05ae2b4c59b8657026a00bc5ea816b02d9061e5ed8133170e061c66e8ad2830f010c00282ed18d22eb40b9c639028303fc5ce413d803e2f745ed828b0266010c3b841378c722e1a09ac6bf006e0bac09e4133803e140c4928a2d04a62f845ee8bdb008604d415e889f02662c7c5ec82e3166e042c5d684290f361e74239879e826b1b3c51641338f021e142398782803f0e8400f40339a4e2b4a00fcbdb02662f6c1ac8bd5026a0cec021877119ba2b4c01989570a6a14dc65f85ad003e09041218bd70012114402d836d0ef60dcc5ef83f919e22e1a09ac28305362f5c3688ad282670d645ea80bf05ce0ba463140ef8e4e042c59b404397b603bc0218bad021e280c502851081df010c5d6813501de2e1c56980e116b2280c099413582821b3c5ea41338436281438340ef81de010c5d68135017a2e7406e802704362f4c0fd81b081df010c5d6821b17c2015459b814117aa04dc5ac803502e6010c5d6813512c207140c3822906e604cc5ee804101de2b4a0c3cbe117ae0a344ad8bd9030e09b402082ce83772b4c017822b04522f645eb828f12b504de0a08bd5009605cc59b8043175a2f8402a802d02da00ac115822917b22f5c0b18d3f05c60a342818137049221620b6c04b043604ca0b5c23304522f644ad8bd682c702e4557414981520bdc044414182820a0414d807115a5050659b8043175a052410d81408293010c5d6806105d602a417b81b482832f4c03f808106c62e72030c30103ae2f7a021c04315a601845c380df1a4e2d62076c2eb0a8d01865f0804315a603b40308bda81db010c5698bdd01da17f45ac406186e620c41b78bd717aa2f7c14386c70d7d01260d68b368087052403080f1128e2f741b98061029203c45ee894704b2010c0a08bd3173a280c502836b06ea05ac1b1404380c205240788bdd02da06ec0758b59128e02e45018a0502c613bc1b58d4d03c62cdc03e8043043234241d08049037d078e10a81e284b301840a480f117ba05b410a80eb16b2251c0828b3703c72f5c05c8aaf073a2f5447b83150b6906ee030814901e22f740b680eb16b2251c05c81bb03c60e741b98bd7042a2f7c09280ab04b10e7605c8aaf00c20dcc52f41bb80c205240788bdd02da2f7c09280eb16b2251c05c80ab0c760dcc5eb82150376096612c8bd300a223dc66885eb19562f421c9ca03140a0444288436383f62f420d8c1b117a10d3e17589bb03690d3607f8bac867f20c45ee43178d8214ec2b9834c85430db41508bd6862b15040da8bda85530de45c342a3973a1d5c5ec42a186de0bb45c3427b963e2f6212ccaaf17a907f61b98bdc83cf0a8c5f041d997b62f5c1468be0839b0aa45f041bb955e297a0b6c36f128d058e5d68ad3128e03ac1648b5882bb05740c8414b930a260c28840f581ea1caa037c14b02da01bc283816307a625c413d81318262001a0d4c4cb1891052e0d4806f02da0f4c6258bbb007e06ec0a586ed03cd06ee0b687410c3e321c4648162835301bc28383d312e105b61e9806f0a0e25c40b681d904f601bc2838cd882db058c0bd83d300de141c4de894b02c606ec0d48cab02fe)))) (q (q (ReplayFast.packedGroup 6 0x4940028bd90086089c01d8bd500662f7455b85b90ae61c7a01dc00517b2089c0048bdb084e02bc18282df063617346688ab680670a040048bdb084e02bc092804305660114526402f80620c5a004c00517b2002417e8bda801300245ee8033039a2b4c001802f166d00ce01d8bd3024600245ee8bdf000a2f6403d800116b200cc569803101561b04025853b038215cc00780a508522f6a019c00116b22f7c01d8bd30082014c03081c1001e04fc5ce80b502862e1c091800917ba010c5ed80030852232c59b803317aa01245eb405397be015c5eb80530551018601d8bd300122f74091800517b201ec2d4856d008603ba025c051194a1b02024c2af189d01060578bda80772f7c0018b3700fa033a017c281189d00265ef836d005e0024001828f189e2cda004cbdf06da2f5c0028bd9000200245ac402f86da2f5c0028bd900022d64140800986de186c5c38c6b145500165ed804b17aa010c002853512ae007c569400580962f5400485c5197e1afc0028bd6803f000c02440098002000c59b8041007600bc0048bd505de0abc00f4009808200245ce806117be00045ac80b500062cdc5ee80430d1a154c65f80e309562e1a017c06117be2f745eb800116b200245ce80b500062cdc02180b1005e2f52020c06100822f7a030c00116b22f740018b3700c20bbc5ea834500722f6c14b82dd00122e7405a80430d1a15642d8824308a205fc0008003166e01841778bd516b200245ce80b505ba2f6c0218bdd0d1a00e414b83450ab216c41218bbd08a62f82030c04b17aa0ce4185800116b200245ce80b500062cdc5ee804314062814346855300d601845d6810f14a60b6c11a83b501ee049c0948b8717a607a4104406180022d645ee8009173a02d408f88cb17b5012e001802f166d00260018b3700122f7c0808bad078e0c2c6208bd517b62f7402582dd096e0a5c0008b59068a00e4110823104822f5c2d785cd0525012e0018b3717ba2f6c0048bdf02022eb421483c7061631045ea829700022d641a280430d862f0c110809317ad00265ed8003166e2f74021842302022eb409280af029a15d42e7804b17aa00242bc404b815e108c0218125029a15d42e782970af101065698bdd17b600045ac804307a1007e11586ff07050026145806117ad00161b680a717bd000e5ed80a900022d6401a8043000a2f740018bd5052e0d140da80ed0a8600242ab4003800a2f745ed800116b200d40018bd905c60bf40f3814880070224114800517ba2f6c0008b59006a010c030800317be108c180814906860b74569838300820abc37f4003811201840028bdd17b6000c5d684290096007a001c08900c208a400f808300022d6401a80430e4e000c16e838306c20ed405b8b9c811300145ee8bdb00022d6401a8bd705160bfc0a482dd05c62f641158ccf17b62f5c17f8bdd00862f7c21183430d9e2b4a002cbdb00022d6401a800501122f5c05c883117a902e617f80b8811302a40008b59006a010c158836d06e62f7c5c380a7016615742a08555036a02240618bd505ba0cec020876a81730bac1418148800b2f6c0008b59006a010c56985db17aa02e400182e3000a2f6205ccbdb00862b4c2ed8bd501520a3c030836d17b22f7c4e78543198a029e0008b5900860dcc053402f85de2802002c22b0106010c0028281055a0acc5eb8ad317b602b439382ff008a14d42e685c504de002405d830d170e0dbc5ef80e705f62eb2002c00116b2010c002806106da0dcc5ef8b87025e253c634853b0e4e20c4569400597b600bc05480b917ae0bfc0008b59006a08ac021800500d215ac29a85370a7a17142a085cf04de002405d8b8706de2f7c0658b9d025630ec04483b505ba3072073c4270095032e1158bd7017202a4021800116b200d4034853d0b9e0bfc29a85c504de002405d8b870276020c17040bb8086001463482ff0c721b9c5ce8bdf13420d8205ccbd705160cfc14740618502018405c802e80c30a045ef806102be02ea030cb1f05020c2416e82ef166e032c5c3815f00c1032e0008b59008604bc4a7855d066e15043238bac81772b4c05c822b061227ea05cc36d039a2f7205bc00116b202d429a806b01ee04ac0948bdf17a60c2c07d40b18d0e33dc34640a78d2a2e1a052c043028604e45c388f1175900de4ab898f049d00be0af8ad2800300041c98b36803f17a456940018002107c00f8bd51a4e2b4c0178bad006e2e7405d8bdb00960a945578bdc809702940218727014e14ec18e8bde806f00bc042800107da03cc08b402f9a4e2b4c017801f17aa012c000804301fe2e7401b8b8711622f6c0dd806100060b7417182d917b101865ed8ad3054a07f41474037816e049c021863117b62b4c01780a5008614fc29a89cf01121c9c5ec82dd054a08ac38c8bdc8067048447881050ad9007e00f80a50065007e000841f003e2f7401b86d119ba2f6c5eb828105fe0d3a01bc04300c22b4a00fc01f170e00dc02180618bb62f6a01bc5fd15a5007e01b80610b72151400f808917ae0b74172827a80c3000420f804318d215cc31c88f1069a2e7200fc67917b5000e39380a5041500060588001094e04d2000cbdb000202c45ee842900062eb2000c0e717aa2f6c00f80cb01722e1c00082fd17b2020c03040b9809602e406440018196000c5eb8001024e) (q (ReplayFast.packedGroup 6 0xdc3cf83ef0f62110c1f18c4b0f2e0f54537875e808300e42828a5c80731d7c0ba87b10ebe124401b806f0b1900de0018053073e1e9c02087850f6200dc079807a806f22c43d887a7088605541f680410f0a34d401c8037022e021410f85c8806f014c3d381550f6203cc01b85e50bf2087c1664037808200e469a879707820fd401b405380fa02fc3d3815507da01043c287b10f1e08fc0398085022e03cc019879700a6174461b407380fa010452c82670f4e1e143c7823f017e01cc04182db1a1205e459a40838f0a0f7c3d8848f0f2e00e4106805280fb0fb40aa811501e61ec43d380410f0a01ee0a2875e80831ec43af807b00821e9a03dc7b100e61d7c24884cb0352252c25d87971356118c3c7823707522dea039c00302fd01360018008809301344d68073007e012403e8a290d4d0126026803f015626b4003807b0092020c3a440ab80e6013405580070d4e13544d68306815705e403e40838932020a03ec04d135a012401680730e6612640554073815a000c4d6804d09e201cc54c836517c601f40b784a280e701cc14440ad935a01342788a9908060d92055c4f709a60d92041cb3f06c901f602689ad007e1d0203dcc1f04d225aa03cc0c1002101de1d8843d03ae2eca026c04d16d61d0c03b872f12d6169430740778006013603d8077009a01f403c870d010602ac37c4083809a01f403c8083009a01f403c870d00ee01ec2f3861681070d5c3a64079810602b41ea807b00ee179c1e184a50c2601ec03c83a312c6168c302848b0de502b603d80770157179c36b40838c2619841d186e30182269a03ec04d0e421c043098387074600444e48664809b2afc28383e70e86258c2d1860512d625c43974035936e1162011c85b08262142004c0090585003602a83b30069002624c84e3041e00240d08055004600340c98a1d08c2130c24f80358b8601f2004c4670932138c50780830012013402a810302e232742698034801b003416140a994961d62053ca7d033629ea052c17902ea1f5a049c1790f01022e1ef8179092608fc0a74089817a0b2406e80d3022500f62a7803d18a502061e9835d00dd00a60148d6480ff08f41c0407d980e01fc040807d17360774680407d81022fe403f8ba5180e01f45b9808903b607ec60640898046181c23f407d83a601fc5d280d70aba15040418c2500fa2cf41898c2680d711040bb4069805a13da032c17903a20a4408d859080c31ddc030804508860aac3a8406180c201940dc875080cb000c3b8806f07ba1cc43b640618ef20184032805b008a1dec246829c80cb1de401f800b09321dd42698c9d09221d42030c3d3085a1de43768044800b004c0024057889e0602029c3d7169d0136132806e80970e3c0324049805a1d02022c049008a138c40b4045808a1f1a024c2d311060cbc0168c1b02ea1f1a022c88101ea0b4a021c0c5001501060bd812c807708ec249848102f21172019c1550065000e0aa8003166500e624387b0806f0fa44be400384aa2dac205800b0006097404c40358e121b641ec858c80670f84200843a8063132c57f402f82f205d4401402186be279a007c179001d007e3008c09086a01343b540118fc60044467849500de292a008c0110366007c00884e310be11ec46885870c0230241798021009a32642f18507093635946758c5319661834461401f802200bc26f8021003e0d6a017c01109c620ac464858f0afe05d407e81b30346217c03387868043138c2658587088e302421a82c506e1004601088d700de2354017802d00221aaa017c8d5105600bc0f98c08805f23544688d5315310086469849911a21114155401f89fe3024300844704ae0ab420a847080231244469400f82ea1d62006c011004605f40018461181200340b482ce801b0034604809908c2119412b82191812118426084bb0996059c261800f096a036410b81f4801f11842258c09000606cc0ca81f9059d003623282470eaa040c0d9849d05aa0c9c10980a30013020402a87450dbe283c38782c7040a2fda001cd210005001601080270669000e367846480032f6c5f0800116b2007c5698031000600145ec804305fa02b415380690a7a173c0048b8706f20dcc1908bdf08462f72004c043003e2b4c5f082a700022d6401880ad00d214d465f800300122eb44a78639025e2e745ef830f066d000e0ec8003166e2f6c006802f015a003a017c00517b22f5c30d85bd0a7a000c59b800d00022d640218d57001f12ac569400d805e00045ac8b87016600145ec8bd7044e0c0c02b8009175a01ec019855d147a15045448275001e2f7c1dd8b9d02022cdc01a808b001a055c0d381b0801f2f5c0028bd9005e00cc2ae8a3d15120ed40048bad0272003c5e88037173a07ec5e9815502b100de0048bad00fe075a019cb8700022d6405980430dce18e46288bdf173a2f4c03f80ce805f2f6c16e800517b20b8c16f8b3714022f52004c003166e00bc5ea800905ba2802004c00917b6109c057800517b20c140928043063e1bc40a6402f805e000c59b800917b6109c0028bd9008600dc1c4402f80122f6c21380af000a2f64182800116b2010c140803317ae00bc5ea8039044a0b7c01b831b15a6173415885af0b022f72017c03317ae0a040048bdb084e04940008b59055a0abc5ee802f15a500ce140800917b6) (ReplayFast.packedGroup 6 0x21a013c7f3004305ec0e5858f0c0a0d0448040138002017c020400d804a2402000c01309620084254802703da087401680db0002143c25684c9099a1b94238827d06e60de421c800d0145009e0168021000212b42548217007224f401384708073004c10d8217005a03640108001095a12a401c837308e100e64e6850f0992133451a815101e2342401b805d00b100b60108013000212a425881f1042e2d1a010c013030a074c2648021042e08740ef802d149227744d28123007200dc06a8005198a18942b8857f0866069201cc50f01ca037c4aa8d27029500b6009802103be087426584c9005a00dc0bf835f138a263407280df126a349c4b74021802628ec01684cb099205fc0104013899605fc2648013147600e44f34013899207e2000c001008a00c404c400180020124009868b04220c4454b4013800217f4024850f18ae06b4009868b061a254c023404985120d52013c5fd06e60542000c4c9099605fc013850f095212c4266800100aa021c01b835f126a27844f38051043a085c4e281f513d603ac07880d9038625bc4fb81631a120dbc1b989ef05f227e44f88449009211a45324055804e0004265817f005a27f40138001005a2554016802703322842000c4c9099605fc0fc893d13ce066400040458996132402a8a1303c227f2013c04513fe132c26681970326005401380c900ae24d449e800f03be087449589271261015e02d802d00ad016e26584c906be00dc4f3896f01d6038410e81df1311015e2658a3b13fa077c10e83ad001d01160688192804701b45b5806d004607dc048402380da026c0368613074601bc022817908a201841c384df00b613244a5807100ae0fd403e80a1137a01fc20683f3012228e4032821d1956126c0518023012a02f41b5879117ea0a5413f80eb081e1a5c0084095828e041c08480948143011424d802880fb085c048405780da184c264804508a205e403e80911472018426f807f042e087465580a1015602b41b3805717ea0a543c880e5033a2e02056cacd175203945c140ab86de0dac5fa84ae81432f3c1b78478812301b4340804480ff11440bf407d80e201f2022c07f008a218c03688790992252c4378cf300c10116036861307460112035c65d00e21532022c06d002e01b4048804502fe05e423a806b0f8213845ab80c100c1016e036801700b5024603680910137005c02240918a1219aa03fcd1100db01fc0368045011300c4005407f80da04c4228807e81070c941fb81c7021901fe022805b00da2a3c3e7406d8f9a01b4439807f065e000c43d83d5001612640438025111501fe03f804d001501fe0368873008a12540bd858d07ae0f541ec886710f621642668155018e30e4629807d82fe1532036c7cd00da01140bd84950b1a01f41f1806e80fb1f34036804502f612542c686cb00fa0cac203818e80fb05540f58401082101b63e68003001612643c58087111601bc0124069800e01bc17a40438eb212443d24031808600c2032c1c905b100c6018832680b3062408b403186ae2cbc10783fb005a14141a383f30cfe32ac0518511027e289452481fb1381007e199852314e9005e27180170086184c17983b906aa005c0018d02802f06cc00b8217137d005e4df84e302c2005c30984fd003e00c421a805900ca0284699801919b1019600f80171aca3362018cc4d04fa0da46b28030803f005c271861300ca31341d1801e80cb138c10e861309fa010c21a83a3045a0e141aa808880c701bc49f4017802e3264126824b173d015e09f80cc804b1114032401d93b20012004c925068d0016002802d09f60e1c15d802500d20024016874100ae001400184fb070e0cc4020801d115201b442d8091111a018c18c406d871e2274473832d08f90076016801c80d300240028003005a13ec3a0804507361ea2012c057000a00b427d838700d22ecc2048d3104ba0aec0018917004a03a2034c25d1a4e148a02bc009000a000c03484d3005a1d0448d806909a600b43a08457101100260028003005a13ec1c3806909a6128403684990306102c5c8805b17260ccc1cd83eb013a0bc450c4005805a13ec03484d3000a0fec24c80090426015c1cc806909a600b43d587a314861d6a02bc71b0145001601684fb0e8200141ca838c800b01f401684fb070e01a42698741000a24441cc87ae800b0ca4266848904f209cc02b800501b601fc04d8a1f083901fe19482bf07fe0ad203ec02d09f61d0408c40498092098203dc481179101de1c8835080e705e403f406589220ef2021c00300120c9a020c043120a01040d98874808701cc47d84f10e26000c021806f00ca2332039c1310fe9010603b8041120a120c27d861f0bf601cc47d817900f901ce020828100150106140804100f6184c300823707460e9c466806f00e5010647d807b0082303c466407b80f623ec0bc807b11f623fc23d81cb0b1e17c403ecc1f120501ee3cc806711fe11ec140837b00f6074c37a407b89c620ea03bc79907360e5c4828b6b11e501ce3cc895f06a101060bc833b0e2601cc020850907a601bc03b879912be34b443a4073920a1bb4032c8930f3101060d98875047a120403280c10f3100e601f835e806f00dc3cf80390f4e01043c283dd18261d7a01cc0390ce6014e1ab8042808300e4339804100a6010c3d340538072))) (q (ReplayFast.packedGroup 5 0x22c520802111c90026002880b000600ec0bd81cb18f600dc5518913004e24bc02088e48007000c00289130e8a014c4728029001a33cc01b4007800a01345514005800a001c004818d003d00260038009000a007c0ae84208013002400280070c6a007a004c031000a0024037803f0026006400e802f09220ae2017c06f109200fc64e88c1092e14c4413401d807e007440685310f79007603784db09721f7a00cc0190fce20143ec8809141600f200cc06f007e0ae416581ee802721243ea81fe800b001c01880050c3e321c278800b0c6a2a0408140098006001e1a3800902aa00740098031007e00e420883f505a202340038b23040600646558c57154a157c0fd8526800f001430f8c87000e2324401401d80660022009c009023a004a004c00900de00c41a38029001a010c002801d0c3e10ac64385d30b32072c0f2802f0716020a021c007006200fc034846b074a0cf410389430509002602180090025010e0038031000a187c30e8c87185e07941f1800d1192275c401404187c6003201ec0290019001e191861f000a001a01dc80104462472000c001039100e60008c38805b000411740258002144200fc01309e20222009c023003e001c0188013108a1ea41bf88de8027001c19984d1004a1e243ac804b0f020fcc021896900de055401f80130f4900962688007066600a4006852f105a1b1405f8025005a0042012c007105a00c4012861f0b160fb40aa811501e6341a014c0011295007e003802300520e6c00f8767017e00fc54f40298052001c018803915760d4a01cc029082e0fa400387bb02aa00fc00988428053001c01883e314ea00a44228bff08d900a600383e3001a29d401880250c3e1884014892f02ca00b61fb86628053321c0e5858b121a1fdc3ee8d070cc606dc1db85b6804b264c294400d80520094011802d001a184c1d1806f0072005c01d88c5047201da01dc025001a184c1d1802905ba005c12f8023047605fc0bc807a8073003400b8029004a008c01d8792805b2dac006402980720104012800d005a336403881ab097e00f424d8217005100f60068017005a00940118197090200f40c58836808322440068017114200943098387004601cc3bf40399a220032016c4e30019009e19d80c100c500960d9800c8043098c011400d801a00840188a8f00810086010800d0062010401f8c1b02e203e43aa800a8043003401880410fde05d401f8c1a80271d0430f858b17ca2754100400d8fe6003401088f8801b004c00188af0ea600340438277181100363f98013000622bc00640138e1e004c289802711f2000c00580c5039e24043f9806f004a) (q (ReplayFast.packedGroup 4 0x5c04980030efa1e042c785f10366001c3098387000600a40178034803300f40038017014a184c1c3804f000e005c001806f089a292c3e84013836600c2008c0070c260e1c00180790e2a0042006c9bf000d002e00381b300e1002600381b300e2002400384b30a020034038800a801b09ac0af859d0582025a005c4bf0ac200ac2b44009804612fa003c003000e00cc0378009001600cc037800718c5002e060801e800f004c00c80070c650026004858c800b003401240039a22000c01b80031a22002a001cd11065224941d0800303aa094c4da809f010202fc0b88013127d000e688801d1a2200141d08329145a322c11b80bf17d2000a01bc01d02fe01aa000c30d000100a6014825a801305d4004403388aa170412a40238ac6008c2b4400180022ad2011c28d004500c60338022805f1204011402b8532008a006c3e70019008600b8020800f001c128402988a20272005c00b000f0c9c026832709c601d41ab806f064e001c00e858c804f0a541d6802701d6037c545819b1519009e053819f08ed00860158015035e1d1a002c0050075007e0028036803b00141af4019800a2a8a009c0051841002600287ea800700144058003007605ec55181cb0b1e17c4138817f001205540de808512b202fc0098d27117e153401c4013800a) (ReplayFast.packedGroup 3 0xe2dac003800919b20024002800f0022001c0058613001a0024012821d002e003c0bf81f70002044404780150322009c1b7827e8003003400480050002002c10e800f0032000c0094001800e184c006800903ee13f40004003800e003400b817f0c2600240fb84fd00060084016826703222a9c0134013800e004c00d400f800e005c00c800300de003c1e48788801f001c00b8019003a163c2c885f10bb2001c001806f0c260e1c007815b0152022c11f8348803b001c00b800f03950066001806f0032007c2c885d90039007e00380170032024c0e5401d800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22546 : (runProg 6 (evenMask 217) (s22546,get4 s22546 0) p22546).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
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
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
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
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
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
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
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
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h20 h26 h28 h29 h30 h64 h76 h78 h84 h90 h93 h96 h104 h107 h116 h117 h118 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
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
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u94 := (R u126 (R u96 (R u78 Z1542 78) 96) 126)
  have u119 := (R (R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120) u128 128)
  have u88 := (R (R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120) u128 128)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have u87 := (R u119 (R u88 (R u71 Z1165 71) 88) 119)
  have u24 := (R u88 Z1182 88)
  have u86 := (R u120 (R u96 (R u88 Z1223 88) 96) 120)
  have u72 := (R u120 (R u96 (R u88 Z1228 88) 96) 120)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s22546 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5301 u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),Z6404,(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨(R u107 Z2428 107),(R (R Z7749 u28 28) u104 104),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3782⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5694 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1818,Z6741,Z1818,Z1818⟩,(R u20 Z2682 20),(R Z4224 u86 86)⟩,⟨⟨(R u78 Z680 78),(R Z5833 u117 117),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u7 Z1986 7),Z6850,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z3119 u116 116) u128 128),Z4623⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z6152 u104 104),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u107 Z2239 107),Z7202,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3519,(R Z4853 u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5454,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1659,(R Z6476 u104 104),Z1659,Z1659⟩,⟨Z2458,(R Z7828 u116 116),Z2458,Z2458⟩,Z3860⟩,⟨⟨(R u71 Z331 71),Z5726,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1834,(R Z6762 u116 116),Z1834,Z1834⟩,(R u57 Z2939 57),Z4342⟩,⟨⟨(R u7 Z710 7),(R Z5864 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z2055 u56 56),(R (R Z6876 u104 104) u116 116),(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3319,Z4667⟩,⟨⟨(R (R (R u20 Z991 20) u24 24) u28 28),Z6220,(R (R (R u20 Z991 20) u24 24) u28 28),(R (R (R u20 Z991 20) u24 24) u28 28)⟩,⟨(R u107 Z2270 107),Z7367,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3593,(R Z4888 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5490 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1734,Z6580,Z1734,Z1734⟩,(R u57 Z2509 57),Z3882⟩,⟨⟨(R u26 Z456 26),(R Z5749 u117 117),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1871,(R Z6791 u116 116),Z1871,Z1871⟩,(R u121 Z2961 121),Z4492⟩,⟨⟨(R u71 Z748 71),Z5996,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z2147,Z7039,Z2147,Z2147⟩,Z3373,(R Z4714 u117 117)⟩,⟨⟨(R u7 Z1143 7),(R Z6286 u116 116),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2319 u61 61),Z7498,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3663,(R Z5248 u86 86)⟩⟩,⟨⟨⟨Z141,Z5666,Z141,Z141⟩,⟨Z1760,(R Z6668 u116 116),Z1760,Z1760⟩,(R (R Z2608 u116 116) u118 118),(R Z4019 u76 76)⟩,⟨⟨Z548,Z5781,Z548,Z548⟩,⟨Z1927,Z6815,Z1927,Z1927⟩,(R u121 (R u107 Z3047 107) 121),Z4558⟩,⟨⟨(R u65 Z845 65),Z6056,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2186,(R Z7133 u28 28),Z2186,Z2186⟩,Z3427,(R Z4801 u76 76)⟩,⟨⟨Z1376,Z6350,Z1376,Z1376⟩,⟨(R u126 Z2377 126),(R (R Z7595 u28 28) u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3733,(R Z5269 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5306 u86 86),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u29 Z1568 29),Z6424,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u107 Z2432 107),Z7769,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3803⟩,⟨⟨(R Z269 u14 14),Z5700,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1822,Z6748,Z1822,Z1822⟩,(R Z2744 u61 61),(R Z4232 u86 86)⟩,⟨⟨(R u78 Z687 78),(R Z5839 u117 117),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u71 Z2016 71),Z6856,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u62 Z3191 62),Z4632⟩,⟨⟨(R u20 Z922 20),Z6174,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2253,(R Z7253 u28 28),Z2253,Z2253⟩,Z3563,(R Z4862 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5463,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z1689 65),(R Z6536 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2472,Z3864⟩,⟨⟨(R u7 Z338 7),Z5731,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1838,Z6770,Z1838,Z1838⟩,(R u121 Z2949 121),Z4350⟩,⟨⟨(R u7 Z719 7),Z5960,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6893,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3326,Z4675⟩,⟨⟨(R u29 Z1032 29),Z6236,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R u107 Z2276 107),Z7408,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3620,(R Z4893 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5502,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1743,(R Z6594 u116 116),Z1743,Z1743⟩,(R u121 Z2541 121),Z3955⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5764 u117 117),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1888,Z6799,Z1888,Z1888⟩,(R u126 (R u121 Z2992 121) 126),Z4506⟩,⟨⟨Z758,Z6008,Z758,Z758⟩,⟨(R Z2157 u58 58),(R Z7051 u116 116),(R Z2157 u58 58),(R Z2157 u58 58)⟩,Z3382,(R Z4719 u117 117)⟩,⟨⟨(R (R Z1282 u90 90) u93 93),Z6300,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2342,(R Z7544 u116 116),Z2342,Z2342⟩,Z3677,(R Z5253 u86 86)⟩⟩,⟨⟨⟨Z163,Z5671,Z163,Z163⟩,⟨Z1764,(R Z6704 u116 116),Z1764,Z1764⟩,Z2623,(R Z4030 u76 76)⟩,⟨⟨Z555,Z5788,Z555,Z555⟩,⟨Z1936,Z6823,Z1936,Z1936⟩,(R u121 Z3057 121),Z4564⟩,⟨⟨(R u65 Z853 65),Z6104,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u107 Z2217 107),(R Z7153 u104 104),(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3443,(R Z4808 u76 76)⟩,⟨⟨Z1386,(R Z6364 u28 28),Z1386,Z1386⟩,⟨(R u126 Z2386 126),(R Z7616 u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3752,(R (R Z5273 u86 86) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5444,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 Z1589 96),(R Z6442 u116 116),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2437,Z7799,Z2437,Z2437⟩,Z3823⟩,⟨⟨(R u7 Z305 7),Z5709,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1826,(R Z6754 u28 28),Z1826,Z1826⟩,(R u62 Z2781 62),(R Z4248 u86 86)⟩,⟨⟨(R u78 Z696 78),Z5846,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u119 (R u71 Z2022 71) 119),(R Z6861 u116 116),(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),Z4646⟩,⟨⟨(R (R Z964 u84 84) u87 87),Z6184,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z2257,(R Z7267 u104 104),Z2257,Z2257⟩,Z3569,(R Z4867 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5469 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z1698 65),(R Z6548 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2480 u64 64),Z3874⟩,⟨⟨Z387,Z5737,Z387,Z387⟩,⟨Z1853,(R Z6774 u104 104),Z1853,Z1853⟩,(R u121 Z2953 121),Z4366⟩,⟨⟨(R u7 Z725 7),Z5970,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6911,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3339,Z4688⟩,⟨⟨(R (R (R Z1074 u86 86) u93 93) u117 117),(R Z6254 u28 28),(R (R (R Z1074 u86 86) u93 93) u117 117),(R (R (R Z1074 u86 86) u93 93) u117 117)⟩,⟨Z2285,Z7461,Z2285,Z2285⟩,Z3641,(R (R Z4899 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5656,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1750,Z6632,Z1750,Z1750⟩,Z2560,(R Z3990 u76 76)⟩,⟨⟨Z514,Z5769,Z514,Z514⟩,⟨Z1898,Z6806,Z1898,Z1898⟩,(R u57 Z3019 57),Z4528⟩,⟨⟨(R u78 Z788 78),Z6016,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R Z2162 u58 58),Z7073,(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3390,(R (R Z4772 u76 76) u86 86)⟩,⟨⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z6316,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2347,(R Z7568 u28 28),Z2347,Z2347⟩,Z3707,(R Z5258 u86 86)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z5683 u117 117),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1788,Z6722,Z1788,Z1788⟩,(R Z2663 u116 116),(R Z4042 u76 76)⟩,⟨⟨Z564,Z5821,Z564,Z564⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6841 u28 28),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,Z3071,Z4571⟩,⟨⟨Z864,Z6116,Z864,Z864⟩,⟨(R u107 Z2223 107),(R (R Z7165 u104 104) u116 116),(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3471,(R Z4842 u76 76)⟩,⟨⟨Z1391,Z6374,Z1391,Z1391⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z7646 u28 28),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3757,(R (R Z5288 u86 86) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5449,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u96 Z1638 96),Z6460,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2443,(R (R Z7810 u104 104) u116 116),Z2443,Z2443⟩,Z3837⟩,⟨⟨(R u71 Z324 71),(R Z5713 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1830,Z6758,Z1830,Z1830⟩,(R u120 (R u119 Z2856 119) 120),Z4330⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z5855,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z2048,Z6866,Z2048,Z2048⟩,(R (R Z3234 u61 61) u64 64),Z4655⟩,⟨⟨(R u20 Z973 20),Z6200,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2261,(R (R Z7285 u104 104) u116 116),Z2261,Z2261⟩,Z3575,(R Z4882 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5484 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1723,(R Z6560 u28 28),Z1723,Z1723⟩,(R Z2503 u128 128),Z3878⟩,⟨⟨(R u65 Z415 65),Z5742,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z6783 u28 28),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R u121 Z2957 121),Z4476⟩,⟨⟨(R u71 Z740 71),Z5980,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u121 Z2128 121),(R Z6995 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3353,Z4703⟩,⟨⟨(R (R Z1098 u24 24) u30 30),Z6268,(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2304,(R Z7472 u116 116),Z2304,Z2304⟩,Z3647,(R Z5211 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5661,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1755,(R Z6648 u116 116),Z1755,Z1755⟩,(R Z2584 u58 58),(R Z4006 u76 76)⟩,⟨⟨(R u107 Z535 107),Z5774,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1922 u117 117),Z6811,(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u57 Z3031 57),Z4536⟩,⟨⟨(R u1 Z823 1),Z6032,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2177,(R Z7097 u28 28),Z2177,Z2177⟩,Z3420,(R (R Z4778 u76 76) u86 86)⟩,⟨⟨(R (R Z1364 u25 25) u28 28),Z6336,(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨(R u62 Z2356 62),(R Z7591 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3713,(R Z5263 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5688,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u107 Z1799 107),(R Z6726 u104 104),(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u20 Z2675 20),(R Z4206 u86 86)⟩,⟨⟨(R u78 Z629 78),Z5826,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z6845 u28 28),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),Z4583⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R Z6132 u28 28),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R u107 Z2233 107),(R Z7192 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3503,(R Z4847 u76 76)⟩,⟨⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6390,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2411,(R Z7683 u116 116),Z2411,Z2411⟩,Z3763,(R (R Z5294 u86 86) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5302 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1553,(R Z6410 u28 28),Z1553,Z1553⟩,⟨Z2429,(R (R Z7752 u28 28) u116 116),Z2429,Z2429⟩,Z3783⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5696,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1819,(R Z6743 u104 104),Z1819,Z1819⟩,(R u20 Z2686 20),(R Z4226 u86 86)⟩,⟨⟨(R u78 Z682 78),(R Z5834 u117 117),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u7 Z1990 7),(R Z6851 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z3123 u116 116) u128 128),Z4624⟩,⟨⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R Z6162 u116 116),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨(R u107 Z2240 107),Z7212,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3522,(R Z4854 u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5456,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z1663 1),Z6484,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2459,(R Z7830 u116 116),Z2459,Z2459⟩,Z3861⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u87 87),Z5727,(R (R (R u71 Z333 71) u72 72) u87 87),(R (R (R u71 Z333 71) u72 72) u87 87)⟩,⟨Z1835,Z6765,Z1835,Z1835⟩,(R u57 Z2940 57),Z4344⟩,⟨⟨(R u7 Z713 7),Z5868,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z2083,Z6878,Z2083,Z2083⟩,Z3320,Z4668⟩,⟨⟨(R (R u20 Z994 20) u28 28),Z6224,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u107 Z2271 107),Z7370,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3594,(R Z4889 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5495 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1738,(R Z6584 u104 104),Z1738,Z1738⟩,(R u57 Z2512 57),Z3886⟩,⟨⟨(R Z462 u14 14),Z5761,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1873,Z6794,Z1873,Z1873⟩,(R u121 Z2962 121),Z4494⟩,⟨⟨(R u71 Z749 71),Z6000,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z2149,Z7040,Z2149,Z2149⟩,Z3375,(R Z4715 u117 117)⟩,⟨⟨(R u7 Z1146 7),(R Z6288 u116 116),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2320 u61 61),Z7506,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3665,(R Z5250 u86 86)⟩⟩,⟨⟨⟨(R u20 Z155 20),Z5667,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1761,(R Z6680 u104 104),Z1761,Z1761⟩,(R Z2611 u118 118),(R Z4022 u76 76)⟩,⟨⟨Z550,Z5782,Z550,Z550⟩,⟨Z1928,(R Z6816 u116 116),Z1928,Z1928⟩,(R u121 Z3048 121),Z4559⟩,⟨⟨(R u65 Z847 65),(R Z6064 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2187,Z7145,Z2187,Z2187⟩,Z3428,(R Z4803 u76 76)⟩,⟨⟨Z1379,Z6354,Z1379,Z1379⟩,⟨(R u126 Z2380 126),Z7605,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3735,(R Z5270 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5308 u86 86) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u29 Z1569 29),Z6428,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u107 Z2433 107),(R Z7780 u116 116),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3805⟩,⟨⟨(R Z272 u14 14),(R Z5703 u117 117),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1823,Z6750,Z1823,Z1823⟩,(R (R Z2745 u55 55) u61 61),(R Z4236 u86 86)⟩,⟨⟨(R u78 Z689 78),Z5841,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u71 Z2018 71),Z6857,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z4642⟩,⟨⟨(R u20 Z926 20),Z6176,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2254,Z7262,Z2254,Z2254⟩,Z3564,(R Z4863 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5466,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z1692 65),(R Z6542 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2475 u64 64),Z3866⟩,⟨⟨(R u7 Z339 7),Z5732,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1844,Z6771,Z1844,Z1844⟩,(R u121 Z2950 121),(R Z4354 u117 117)⟩,⟨⟨(R u7 Z720 7),Z5962,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u121 Z2115 121),Z6895,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3328,Z4676⟩,⟨⟨(R u29 Z1038 29),Z6240,(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨Z2279,(R Z7409 u116 116),Z2279,Z2279⟩,Z3632,(R (R Z4894 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5505 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1744,(R Z6596 u116 116),Z1744,Z1744⟩,(R u121 Z2542 121),Z3971⟩,⟨⟨Z493,Z5766,Z493,Z493⟩,⟨Z1893,(R Z6801 u104 104),Z1893,Z1893⟩,(R u126 (R u121 Z2996 121) 126),Z4508⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R Z6010 u104 104),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R Z2159 u58 58),(R Z7058 u28 28),(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3384,Z4730⟩,⟨⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z6304,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2344,(R (R Z7559 u104 104) u116 116),Z2344,Z2344⟩,Z3689,(R (R Z5254 u86 86) u117 117)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z5680,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1765,Z6714,Z1765,Z1765⟩,Z2637,(R Z4031 u76 76)⟩,⟨⟨Z557,Z5817,Z557,Z557⟩,⟨Z1937,(R Z6824 u104 104),Z1937,Z1937⟩,(R u121 (R u107 Z3058 107) 121),Z4566⟩,⟨⟨(R u65 Z854 65),Z6108,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 Z2219 107),Z7154,(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3446,(R (R Z4809 u76 76) u117 117)⟩,⟨⟨Z1388,Z6366,Z1388,Z1388⟩,⟨(R u126 Z2388 126),(R (R Z7625 u104 104) u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3753,(R Z5275 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5446,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1598,(R Z6444 u116 116),Z1598,Z1598⟩,⟨(R u107 Z2438 107),(R Z7801 u116 116),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3830⟩,⟨⟨(R u7 Z306 7),Z5710,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1827,Z6755,Z1827,Z1827⟩,(R u62 Z2789 62),Z4322⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z5848 u117 117),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u119 (R u71 Z2023 71) 119),Z6863,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,Z3211,Z4648⟩,⟨⟨(R (R Z966 u84 84) u87 87),Z6188,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2258,Z7274,Z2258,Z2258⟩,Z3570,(R Z4877 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5472,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z1703 65),(R (R Z6552 u28 28) u104 104),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2484,Z3875⟩,⟨⟨(R u1 Z389 1),Z5738,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1859,Z6776,Z1859,Z1859⟩,(R u121 Z2954 121),Z4470⟩,⟨⟨(R u71 Z733 71),Z5972,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6912 u104 104),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3341,Z4691⟩,⟨⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z6256 u28 28),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R Z2294 u76 76),(R Z7463 u104 104),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3642,(R (R Z4900 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5657,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1752,(R Z6636 u104 104),Z1752,Z1752⟩,Z2576,(R Z3992 u76 76)⟩,⟨⟨(R Z515 u43 43),(R Z5770 u117 117),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1919,(R Z6808 u28 28),Z1919,Z1919⟩,(R u57 Z3020 57),Z4530⟩,⟨⟨(R u96 Z794 96),Z6020,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z2164,Z7079,Z2164,Z2164⟩,Z3412,(R (R Z4773 u76 76) u86 86)⟩,⟨⟨Z1341,Z6324,Z1341,Z1341⟩,⟨Z2348,(R Z7588 u28 28),Z2348,Z2348⟩,Z3708,(R Z5260 u86 86)⟩⟩,⟨⟨⟨Z194,Z5685,Z194,Z194⟩,⟨(R Z1790 u43 43),Z6723,(R Z1790 u43 43),(R Z1790 u43 43)⟩,Z2668,(R Z4044 u76 76)⟩,⟨⟨Z599,Z5822,Z599,Z599⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z6842 u28 28),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,Z3079,(R Z4575 u117 117)⟩,⟨⟨(R u26 (R u20 Z866 20) 26),Z6120,(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨(R u107 Z2224 107),(R Z7168 u116 116),(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3472,(R Z4843 u76 76)⟩,⟨⟨Z1392,Z6380,Z1392,Z1392⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z7648 u28 28),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3759,(R Z5290 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5450 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u96 (R u88 Z1640 88) 96),Z6464,(R u96 (R u88 Z1640 88) 96),(R u96 (R u88 Z1640 88) 96)⟩,⟨(R u107 Z2446 107),(R Z7823 u104 104),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3854⟩,⟨⟨(R u71 Z326 71),Z5715,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1831,(R Z6759 u104 104),Z1831,Z1831⟩,(R u120 (R u119 Z2857 119) 120),Z4332⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z5856,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z2052,(R Z6867 u116 116),Z2052,Z2052⟩,(R u119 Z3257 119),Z4656⟩,⟨⟨(R u20 Z974 20),Z6208,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2262,(R Z7288 u116 116),Z2262,Z2262⟩,Z3579,(R Z4883 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5487,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1724,(R (R Z6562 u28 28) u116 116),Z1724,Z1724⟩,(R (R Z2504 u104 104) u128 128),Z3879⟩,⟨⟨(R u65 Z418 65),(R Z5743 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1868 u116 116),Z6786,(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R u121 Z2958 121),Z4482⟩,⟨⟨(R u71 Z742 71),Z5984,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z2136,Z7012,Z2136,Z2136⟩,Z3355,Z4704⟩,⟨⟨(R Z1101 u30 30),Z6272,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2310,(R (R Z7481 u104 104) u116 116),Z2310,Z2310⟩,Z3649,(R Z5216 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5662,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1756,(R Z6656 u104 104),Z1756,Z1756⟩,(R Z2585 u58 58),(R Z4010 u76 76)⟩,⟨⟨(R u107 Z538 107),(R Z5775 u117 117),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1923 u117 117),Z6812,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u57 Z3033 57),(R Z4540 u117 117)⟩,⟨⟨(R u1 Z827 1),Z6036,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z2180,Z7103,Z2180,Z2180⟩,Z3422,(R (R Z4779 u76 76) u86 86)⟩,⟨⟨Z1372,Z6340,Z1372,Z1372⟩,⟨(R u62 Z2360 62),(R (R Z7592 u28 28) u104 104),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3715,(R (R Z5264 u86 86) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5691,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u107 Z1805 107),Z6734,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u20 Z2676 20),(R Z4212 u86 86)⟩,⟨⟨(R u78 Z632 78),Z5827,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1977,(R (R Z6846 u28 28) u116 116),Z1977,Z1977⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),Z4584⟩,⟨⟨(R u26 Z882 26),Z6136,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u107 Z2236 107),Z7198,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3505,(R Z4848 u76 76)⟩,⟨⟨(R u29 Z1461 29),Z6392,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2415,(R Z7737 u28 28),Z2415,Z2415⟩,Z3776,(R Z5296 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5303 u86 86) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u29 Z1564 29),(R Z6412 u28 28),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2430,(R (R (R Z7761 u28 28) u104 104) u116 116),Z2430,Z2430⟩,Z3789⟩,⟨⟨Z247,Z5697,Z247,Z247⟩,⟨Z1820,Z6745,Z1820,Z1820⟩,(R (R Z2740 u55 55) u61 61),(R Z4228 u86 86)⟩,⟨⟨(R u78 Z683 78),Z5837,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u7 Z1992 7),Z6853,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 (R u121 Z3151 121) 126),Z4630⟩,⟨⟨Z917,(R Z6164 u116 116),Z917,Z917⟩,⟨(R u107 Z2241 107),(R Z7213 u116 116),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3530,(R Z4857 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5457,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z1666 1),(R Z6486 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2461,(R Z7838 u116 116),Z2461,Z2461⟩,Z3862⟩,⟨⟨(R u7 Z335 7),(R Z5728 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1836,Z6766,Z1836,Z1836⟩,(R u57 Z2945 57),Z4346⟩,⟨⟨(R u7 Z714 7),Z5956,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u57 Z2089 57),(R Z6879 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3322,Z4670⟩,⟨⟨(R (R (R u20 Z995 20) u24 24) u28 28),(R Z6226 u116 116),(R (R (R u20 Z995 20) u24 24) u28 28),(R (R (R u20 Z995 20) u24 24) u28 28)⟩,⟨(R u107 Z2273 107),(R Z7393 u116 116),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3596,(R (R Z4890 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5498,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1740,Z6588,Z1740,Z1740⟩,(R u57 Z2518 57),(R Z3895 u76 76)⟩,⟨⟨(R u78 Z473 78),Z5762,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1876,(R Z6796 u28 28),Z1876,Z1876⟩,(R u121 Z2963 121),Z4495⟩,⟨⟨(R u71 Z751 71),Z6002,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z2151,(R Z7043 u28 28),Z2151,Z2151⟩,Z3376,(R Z4716 u117 117)⟩,⟨⟨(R u121 Z1276 121),Z6294,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2332,(R Z7527 u28 28),Z2332,Z2332⟩,Z3666,(R Z5251 u86 86)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z5668 u117 117),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1762,(R (R Z6682 u104 104) u116 116),Z1762,Z1762⟩,(R (R Z2612 u116 116) u118 118),(R Z4023 u76 76)⟩,⟨⟨Z551,(R Z5784 u117 117),Z551,Z551⟩,⟨Z1931,Z6821,Z1931,Z1931⟩,(R u121 Z3055 121),Z4560⟩,⟨⟨(R u65 Z849 65),Z6068,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2188,Z7146,Z2188,Z2188⟩,Z3430,(R Z4806 u76 76)⟩,⟨⟨Z1381,Z6356,Z1381,Z1381⟩,⟨(R u126 Z2382 126),(R Z7613 u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3737,(R Z5271 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5309 u86 86) u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u96 Z1585 96),(R Z6432 u104 104),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u107 Z2434 107),(R Z7792 u116 116),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3806⟩,⟨⟨(R u78 Z291 78),(R Z5704 u117 117),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1824,Z6751,Z1824,Z1824⟩,(R u62 Z2777 62),(R (R Z4239 u86 86) u117 117)⟩,⟨⟨(R u78 Z691 78),Z5842,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u119 (R u71 Z2019 71) 119),(R Z6858 u104 104),(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,(R u126 Z3198 126),Z4643⟩,⟨⟨Z943,Z6178,Z943,Z943⟩,⟨Z2255,Z7265,Z2255,Z2255⟩,Z3566,(R (R Z4864 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5467,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z1694 65),(R Z6544 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2477 u64 64),Z3868⟩,⟨⟨(R u7 Z341 7),(R Z5734 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1846,Z6772,Z1846,Z1846⟩,(R u121 Z2951 121),(R Z4356 u117 117)⟩,⟨⟨(R u7 Z722 7),Z5964,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u121 Z2117 121),(R Z6896 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3331,Z4686⟩,⟨⟨Z1046,Z6244,Z1046,Z1046⟩,⟨Z2280,(R Z7413 u28 28),Z2280,Z2280⟩,Z3633,(R Z4896 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5653,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1746,Z6602,Z1746,Z1746⟩,(R u121 Z2547 121),(R (R Z3982 u76 76) u86 86)⟩,⟨⟨Z496,Z5767,Z496,Z496⟩,⟨Z1894,Z6803,Z1894,Z1894⟩,(R u126 (R u121 Z2997 121) 126),Z4510⟩,⟨⟨(R Z780 u14 14),(R Z6012 u104 104),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R Z2160 u58 58),Z7069,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3385,Z4731⟩,⟨⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R Z6310 u28 28),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2345,(R Z7562 u116 116),Z2345,Z2345⟩,Z3691,(R Z5256 u86 86)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z5681,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1768,Z6715,Z1768,Z1768⟩,(R u119 Z2651 119),(R (R Z4034 u76 76) u117 117)⟩,⟨⟨Z559,Z5818,Z559,Z559⟩,⟨Z1949,Z6826,Z1949,Z1949⟩,(R u121 Z3059 121),Z4568⟩,⟨⟨(R u65 Z856 65),Z6112,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u107 Z2220 107),(R Z7156 u116 116),(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3469,(R Z4838 u76 76)⟩,⟨⟨Z1389,Z6368,Z1389,Z1389⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z7628 u116 116),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3754,(R Z5285 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5447,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1605 u87 87) u93 93),(R Z6454 u28 28),(R (R Z1605 u87 87) u93 93),(R (R Z1605 u87 87) u93 93)⟩,⟨(R u107 Z2439 107),Z7804,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3833⟩,⟨⟨(R u7 Z315 7),Z5711,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1828,Z6756,Z1828,Z1828⟩,(R u62 Z2790 62),Z4326⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z5849 u117 117),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z2035,(R Z6864 u104 104),Z2035,Z2035⟩,(R (R (R Z3232 u55 55) u61 61) u64 64),Z4650⟩,⟨⟨(R Z967 u84 84),(R Z6194 u28 28),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2259,(R Z7276 u116 116),Z2259,Z2259⟩,Z3572,(R (R Z4879 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5481,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z1704 65),(R Z6554 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2487,Z3876⟩,⟨⟨(R u1 Z392 1),(R Z5739 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1865 u104 104) u116 116),Z6779,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,(R u121 Z2955 121),Z4472⟩,⟨⟨(R u71 Z736 71),Z5974,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6951,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3351,(R Z4695 u117 117)⟩,⟨⟨Z1082,Z6260,Z1082,Z1082⟩,⟨Z2295,(R Z7469 u104 104),Z2295,Z2295⟩,Z3644,(R Z4903 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5658,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1753,Z6644,Z1753,Z1753⟩,(R Z2581 u58 58),(R Z4002 u76 76)⟩,⟨⟨(R Z518 u43 43),Z5772,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1920 u117 117),Z6809,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u57 Z3022 57),Z4534⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R Z6022 u116 116),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨Z2173,(R Z7080 u116 116),Z2173,Z2173⟩,Z3413,(R (R Z4774 u76 76) u86 86)⟩,⟨⟨Z1358,Z6328,Z1358,Z1358⟩,⟨(R u62 Z2351 62),(R Z7589 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3710,(R Z5261 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5686,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1791 u43 43),Z6724,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u20 Z2670 20),(R Z4046 u76 76)⟩,⟨⟨(R u29 Z618 29),Z5823,(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z6843 u28 28) u104 104),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,(R (R Z3092 u58 58) u64 64),(R Z4576 u117 117)⟩,⟨⟨(R u26 (R u20 Z875 20) 26),Z6124,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R u107 Z2225 107),Z7179,(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3475,(R Z4844 u76 76)⟩,⟨⟨Z1393,(R Z6384 u104 104),Z1393,Z1393⟩,⟨Z2401,(R (R Z7650 u28 28) u116 116),Z2401,Z2401⟩,Z3760,(R Z5291 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5452,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u96 (R u88 Z1649 88) 96),Z6468,(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨Z2451,(R (R Z7825 u104 104) u116 116),Z2451,Z2451⟩,Z3858⟩,⟨⟨(R u71 Z327 71),Z5716,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1832,Z6760,Z1832,Z1832⟩,(R u120 (R u119 Z2859 119) 120),Z4338⟩,⟨⟨Z705,(R Z5858 u117 117),Z705,Z705⟩,⟨(R Z2053 u56 56),(R Z6869 u104 104),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R Z3260 u128 128),(R Z4660 u117 117)⟩,⟨⟨(R u20 Z980 20),Z6212,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z2264 u43 43),(R Z7322 u28 28),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3589,(R Z4884 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5488,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1726,(R (R Z6564 u28 28) u116 116),Z1726,Z1726⟩,(R (R Z2506 u104 104) u128 128),Z3880⟩,⟨⟨(R u65 Z424 65),Z5745,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1869 u104 104) u116 116),Z6789,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,(R u121 Z2959 121),Z4486⟩,⟨⟨(R u71 Z745 71),(R Z5990 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z2140,(R Z7032 u116 116),Z2140,Z2140⟩,Z3359,Z4706⟩,⟨⟨(R (R Z1102 u24 24) u30 30),(R Z6276 u104 104),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R Z2316 u61 61),(R Z7491 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3651,(R (R Z5218 u86 86) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5664,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1758,Z6660,Z1758,Z1758⟩,(R Z2586 u58 58),(R Z4012 u76 76)⟩,⟨⟨(R Z540 u76 76),Z5777,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1924,(R Z6813 u104 104),Z1924,Z1924⟩,(R u121 Z3045 121),Z4546⟩,⟨⟨(R u65 Z840 65),Z6040,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2183,(R Z7128 u28 28),Z2183,Z2183⟩,Z3424,(R (R (R Z4780 u76 76) u86 86) u117 117)⟩,⟨⟨Z1373,(R Z6342 u116 116),Z1373,Z1373⟩,⟨(R u62 Z2362 62),(R Z7593 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3725,(R Z5266 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5692,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u107 Z1808 107),Z6735,(R u107 Z1808 107),(R u107 Z1808 107)⟩,Z2680,(R Z4214 u86 86)⟩,⟨⟨(R Z651 u93 93),Z5830,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u7 Z1981 7),Z6848,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3107,Z4586⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),Z6144,(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R u107 Z2237 107),Z7199,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3509,(R Z4849 u76 76)⟩,⟨⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R Z6394 u116 116),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨(R Z2423 u43 43),(R (R Z7739 u28 28) u116 116),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3778,(R Z5297 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5305 u86 86),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u29 Z1566 29),Z6416,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2431,(R (R Z7764 u28 28) u116 116),Z2431,Z2431⟩,Z3801⟩,⟨⟨(R Z268 u14 14),(R Z5698 u117 117),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1821,(R Z6746 u116 116),Z1821,Z1821⟩,(R (R Z2741 u55 55) u61 61),(R Z4230 u86 86)⟩,⟨⟨(R u78 Z685 78),Z5838,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u7 Z1995 7),(R Z6854 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 (R u121 Z3156 121) 126),Z4631⟩,⟨⟨(R u20 Z919 20),Z6172,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z2242,(R Z7217 u28 28),Z2242,Z2242⟩,Z3531,(R Z4861 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5460 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z1672 1),(R Z6488 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2463,(R (R Z7844 u104 104) u116 116),Z2463,Z2463⟩,Z3863⟩,⟨⟨(R u7 Z336 7),Z5730,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1837,Z6767,Z1837,Z1837⟩,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),Z4347⟩,⟨⟨(R u7 Z716 7),Z5958,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u57 Z2093 57),(R Z6881 u116 116),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3324,Z4674⟩,⟨⟨Z1030,(R Z6228 u116 116),Z1030,Z1030⟩,⟨(R u107 Z2274 107),Z7398,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3613,(R Z4892 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5501,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1741,Z6592,Z1741,Z1741⟩,(R u121 Z2535 121),Z3915⟩,⟨⟨(R u78 Z484 78),Z5763,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1879,Z6797,Z1879,Z1879⟩,(R u121 Z2964 121),Z4496⟩,⟨⟨Z754,Z6004,Z754,Z754⟩,⟨Z2154,Z7050,Z2154,Z2154⟩,Z3380,(R Z4718 u117 117)⟩,⟨⟨(R u121 Z1277 121),Z6296,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2336,(R (R Z7529 u28 28) u116 116),Z2336,Z2336⟩,Z3675,(R Z5252 u86 86)⟩⟩,⟨⟨⟨(R u20 Z161 20),Z5670,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1763,(R (R Z6684 u104 104) u116 116),Z1763,Z1763⟩,Z2613,(R Z4026 u76 76)⟩,⟨⟨Z553,(R Z5785 u117 117),Z553,Z553⟩,⟨Z1935,Z6822,Z1935,Z1935⟩,(R u121 (R u107 Z3056 107) 121),Z4562⟩,⟨⟨(R u65 Z851 65),(R Z6084 u104 104),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u107 Z2216 107),(R Z7147 u104 104),(R u107 Z2216 107),(R u107 Z2216 107)⟩,Z3441,(R Z4807 u76 76)⟩,⟨⟨Z1384,(R Z6362 u28 28),Z1384,Z1384⟩,⟨(R u126 (R u78 Z2384 78) 126),Z7614,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3741,(R Z5272 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5443,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u96 Z1586 96),Z6440,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2435,(R Z7798 u104 104),Z2435,Z2435⟩,Z3809⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z5707,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1825,Z6752,Z1825,Z1825⟩,(R u62 Z2780 62),(R (R Z4240 u86 86) u117 117)⟩,⟨⟨(R u78 Z693 78),Z5845,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u71 Z2021 71),Z6859,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3205 126),Z4644⟩,⟨⟨Z958,Z6180,Z958,Z958⟩,⟨Z2256,Z7266,Z2256,Z2256⟩,Z3568,(R Z4866 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5468,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z1695 65),(R Z6546 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2479 u64 64),Z3873⟩,⟨⟨(R u7 Z343 7),Z5736,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1848,Z6773,Z1848,Z1848⟩,(R u121 Z2952 121),Z4362⟩,⟨⟨(R u7 Z723 7),Z5968,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u121 Z2119 121),Z6909,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3337,Z4687⟩,⟨⟨(R (R (R (R Z1073 u86 86) u87 87) u93 93) u117 117),Z6248,(R (R (R (R Z1073 u86 86) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u86 86) u87 87) u93 93) u117 117)⟩,⟨Z2282,(R Z7421 u116 116),Z2282,Z2282⟩,Z3635,(R Z4897 u76 76)⟩⟩,⟨⟨⟨Z88,Z5655,Z88,Z88⟩,⟨Z1749,Z6614,Z1749,Z1749⟩,(R u121 Z2548 121),(R (R Z3984 u76 76) u86 86)⟩,⟨⟨Z499,Z5768,Z499,Z499⟩,⟨Z1897,(R Z6804 u116 116),Z1897,Z1897⟩,Z3018,Z4524⟩,⟨⟨(R u96 (R u78 Z787 78) 96),Z6014,(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨(R Z2161 u58 58),(R Z7072 u28 28),(R Z2161 u58 58),(R Z2161 u58 58)⟩,Z3386,Z4732⟩,⟨⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R Z6312 u28 28),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨Z2346,(R Z7564 u116 116),Z2346,Z2346⟩,Z3696,(R Z5257 u86 86)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z5682,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R Z1787 u43 43),Z6719,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u119 Z2658 119),(R (R Z4035 u76 76) u117 117)⟩,⟨⟨Z561,(R Z5819 u117 117),Z561,Z561⟩,⟨Z1957,(R Z6839 u28 28),Z1957,Z1957⟩,(R u121 (R u107 Z3060 107) 121),Z4570⟩,⟨⟨Z859,Z6114,Z859,Z859⟩,⟨(R u107 Z2222 107),(R Z7158 u104 104),(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3470,(R Z4839 u76 76)⟩,⟨⟨Z1390,Z6370,Z1390,Z1390⟩,⟨(R u126 Z2391 126),(R Z7630 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3756,(R Z5286 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5448,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 (R u88 Z1637 88) 96),(R Z6456 u28 28),(R u96 (R u88 Z1637 88) 96),(R u96 (R u88 Z1637 88) 96)⟩,⟨(R u107 Z2440 107),(R Z7808 u104 104),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3835⟩,⟨⟨(R u7 Z317 7),Z5712,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1829,Z6757,Z1829,Z1829⟩,(R u62 Z2792 62),Z4328⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z5852,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z2041,Z6865,Z2041,Z2041⟩,(R (R (R Z3233 u55 55) u61 61) u64 64),Z4654⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R Z6196 u28 28),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z2260,(R Z7278 u104 104),Z2260,Z2260⟩,Z3574,(R Z4881 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5482,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1712,(R Z6558 u28 28),Z1712,Z1712⟩,(R (R Z2501 u104 104) u128 128),Z3877⟩,⟨⟨(R u1 Z398 1),Z5741,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1866 u104 104),Z6780,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u121 Z2956 121),Z4474⟩,⟨⟨(R u71 Z739 71),Z5976,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u121 Z2126 121),(R Z6961 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3352,Z4702⟩,⟨⟨Z1083,Z6264,Z1083,Z1083⟩,⟨Z2299,Z7470,Z2299,Z2299⟩,Z3645,(R Z5210 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5659 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1754,(R Z6646 u116 116),Z1754,Z1754⟩,(R Z2582 u58 58),(R Z4004 u76 76)⟩,⟨⟨(R Z519 u43 43),Z5773,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1921 u117 117),Z6810,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u57 Z3029 57),Z4535⟩,⟨⟨Z811,(R Z6024 u116 116),Z811,Z811⟩,⟨Z2175,(R Z7093 u116 116),Z2175,Z2175⟩,Z3415,(R (R Z4777 u76 76) u86 86)⟩,⟨⟨(R (R Z1363 u25 25) u28 28),(R Z6332 u104 104),(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨(R u62 Z2354 62),(R Z7590 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3712,(R Z5262 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5687,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u107 Z1796 107),Z6725,(R u107 Z1796 107),(R u107 Z1796 107)⟩,Z2674,(R Z4196 u86 86)⟩,⟨⟨(R Z621 u14 14),(R Z5824 u117 117),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1975 u118 118),(R Z6844 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),Z4582⟩,⟨⟨(R u20 Z877 20),(R Z6130 u28 28),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u107 Z2228 107),Z7185,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3501,(R (R Z4845 u76 76) u117 117)⟩,⟨⟨(R u96 Z1427 96),Z6386,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2404,(R Z7676 u116 116),Z2404,Z2404⟩,Z3762,(R Z5292 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5453,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z6472,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2454,Z7827,Z2454,Z2454⟩,Z3859⟩,⟨⟨(R u71 Z329 71),Z5725,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1833,Z6761,Z1833,Z1833⟩,(R u119 (R (R Z2877 u87 87) u117 117) 119),Z4340⟩,⟨⟨(R u7 Z707 7),(R Z5859 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z2054 u56 56),(R Z6874 u104 104),(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3318,Z4666⟩,⟨⟨(R u20 Z986 20),(R Z6216 u104 104),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u107 Z2269 107),(R Z7358 u28 28),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3591,(R Z4887 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5489,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1729,Z6576,Z1729,Z1729⟩,Z2507,Z3881⟩,⟨⟨Z440,(R Z5748 u117 117),Z440,Z440⟩,⟨(R (R Z1870 u104 104) u116 116),Z6790,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,(R u121 Z2960 121),Z4490⟩,⟨⟨(R u71 Z746 71),(R Z5992 u28 28),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z2145,Z7038,Z2145,Z2145⟩,Z3372,Z4707⟩,⟨⟨(R u7 Z1141 7),Z6284,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2318 u61 61),(R Z7496 u104 104),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3656,(R Z5247 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5665,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1759,Z6664,Z1759,Z1759⟩,(R (R Z2607 u116 116) u118 118),(R Z4018 u76 76)⟩,⟨⟨Z547,Z5778,Z547,Z547⟩,⟨Z1925,Z6814,Z1925,Z1925⟩,(R u121 Z3046 121),Z4548⟩,⟨⟨(R u65 Z843 65),Z6052,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2185,(R Z7131 u28 28),Z2185,Z2185⟩,Z3425,(R (R Z4782 u76 76) u86 86)⟩,⟨⟨Z1375,(R Z6344 u116 116),Z1375,Z1375⟩,⟨(R u62 Z2365 62),(R Z7594 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3727,(R Z5267 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5693,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1814,(R Z6738 u28 28),Z1814,Z1814⟩,(R u20 Z2681 20),(R Z4216 u86 86)⟩,⟨⟨(R u78 Z679 78),Z5831,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u7 Z1984 7),Z6849,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z3118 u116 116) u128 128),Z4622⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u90 90),Z6148,(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨(R u107 Z2238 107),(R Z7200 u116 116),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3512,(R Z4851 u76 76)⟩,⟨⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R Z6396 u116 116),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨(R Z2427 u43 43),(R Z7741 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3780,(R (R Z5299 u86 86) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22546 ok22546)
