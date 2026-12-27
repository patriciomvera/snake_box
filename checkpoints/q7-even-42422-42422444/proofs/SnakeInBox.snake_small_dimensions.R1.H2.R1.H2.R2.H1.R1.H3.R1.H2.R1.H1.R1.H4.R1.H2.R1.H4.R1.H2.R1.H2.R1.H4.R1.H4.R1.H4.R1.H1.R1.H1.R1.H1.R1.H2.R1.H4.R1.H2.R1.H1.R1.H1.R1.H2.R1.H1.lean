import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s36818 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1138728) (lf 972886377069330440) (lf 90117)) (node (lf 10994736874783047434250) (lf 981890277923356712) (lf 891817192172601406) (lf 10994736874783047434250)) (node (lf 1728595) (lf 15704342612) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 16442327062) (lf 16712130743) (lf 16712130743))) (node (node (lf 221195) (lf 15033524320) (lf 7969885229540465754124) (lf 221195)) (node (lf 11437512784544503578646) (lf 128654404042796) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 104576584816600607743361050) (lf 1053952271081701448) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3260685) (lf 1103500666968145956) (lf 3260685) (lf 3260685))) (node (node (lf 46732801122309) (lf 774702702281457688) (lf 12348686358) (lf 46732801122309)) (node (lf 13624713411) (lf 15435874356) (lf 13624713411) (lf 13624713411)) (node (lf 123709958095064) (lf 8634112174264247173210) (lf 123709958095064) (lf 123709958095064)) (node (lf 3408193) (lf 1130525565012131902) (lf 3408193) (lf 3408193))) (node (node (lf 14966841503) (lf 1116976278525345816) (lf 972888576092618784) (lf 14966841503)) (node (lf 58829979607107) (lf 900819986669961270) (lf 58829979607107) (lf 58829979607107)) (node (lf 109412288176132714901618730) (lf 1130484879725854732) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3506539) (lf 91262015422472) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1597573) (lf 11543085063) (lf 7010429357724455305228) (lf 1597573)) (node (lf 1351139264859242508) (lf 119852807913512) (lf 999910180299456586) (lf 1351139264859242508)) (node (lf 51132995510293) (lf 136354743648356) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056315) (lf 138001058578458) (lf 2056315) (lf 2056315))) (node (node (lf 13758734477) (lf 105562176651328) (lf 891794094777696276) (lf 13758734477)) (node (lf 136352328261814) (lf 9371846803936382615596) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510321749) (lf 9150639012831959007304) (lf 6510321749) (lf 6510321749)) (node (lf 3277079) (lf 134701315129382) (lf 3277079) (lf 3277079))) (node (node (lf 48930482233367) (lf 1026904284635496472) (lf 909811792090497050) (lf 48930482233367)) (node (lf 55531042054213) (lf 1035937872303685684) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007331) (lf 9371999957110039068772) (lf 15504007331) (lf 15504007331)) (node (lf 3260747) (lf 1103500669249847366) (lf 3260747) (lf 3260747))) (node (node (lf 11476983971) (lf 11543085096) (lf 999900283352629284) (lf 11476983971)) (node (lf 8634058124478226456714) (lf 1035927976699134006) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 69826438291503) (lf 1130512367516958732) (lf 69826438291503) (lf 69826438291503)) (node (lf 3473785) (lf 107756703186952) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1409392645) (lf 9060384820) (lf 828747003226963980) (lf 1409392645)) (node (lf 1433771) (lf 1144040757645852712) (lf 909834882237677636) (lf 1433771)) (node (lf 135254427451590) (lf 8412634137495366893632) (lf 135254427451590) (lf 135254427451590)) (node (lf 2089087) (lf 138000118136864) (lf 2089087) (lf 2089087))) (node (node (lf 1433739) (lf 1117004867103031372) (lf 882806691967041556) (lf 1433739)) (node (lf 96114251527134608588390430) (lf 8412697176895033917484) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15101321435) (lf 8412724216084984234060) (lf 15101321435) (lf 15101321435)) (node (lf 3195173) (lf 134701583564842) (lf 3195173) (lf 3195173))) (node (node (lf 10404368998033136959498) (lf 10201235480) (lf 7969849208440028119066) (lf 10404368998033136959498)) (node (lf 1630279) (lf 1008926169741606964) (lf 1630279) (lf 1630279)) (node (lf 61029808365607) (lf 134700509380616) (lf 61029808365607) (lf 61029808365607)) (node (lf 3539285) (lf 16845226064) (lf 3539285) (lf 3539285))) (node (node (lf 125905692565667) (lf 112155286732840) (lf 8191327236412815376420) (lf 125905692565667)) (node (lf 112713566560397) (lf 9371981917422762115126) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023669) (lf 1103475377126588436) (lf 2023669) (lf 2023669)) (node (lf 3539327) (lf 855775192826560520) (lf 3539327) (lf 3539327)))) (node (node (node (lf 581639) (lf 1008906381149601846) (lf 747674509326467084) (lf 581639)) (node (lf 3557187603) (lf 100067101294636) (lf 3557187603) (lf 3557187603)) (node (lf 15101272217) (lf 8486511185782886891584) (lf 15101272217) (lf 15101272217)) (node (lf 3285391) (lf 16845226016) (lf 3285391) (lf 3285391))) (node (node (lf 1187981) (lf 1144037459715145824) (lf 101165404733462) (lf 1187981)) (node (lf 21475369022) (lf 900819985864507444) (lf 21475369022) (lf 21475369022)) (node (lf 9371954918371161129118) (lf 1144034160575987796) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3440941) (lf 16845832272) (lf 3440941) (lf 3440941))) (node (node (lf 120958896783500) (lf 900803493995544600) (lf 104465953177632) (lf 120958896783500)) (node (lf 48933166964745) (lf 105565330604086) (lf 48933166964745) (lf 48933166964745)) (node (lf 2040039) (lf 134703328296968) (lf 2040039) (lf 2040039)) (node (lf 3539297) (lf 693635708220506120) (lf 3539297) (lf 3539297))) (node (node (lf 88858040197222780681601030) (lf 1116992771199516712) (lf 7969885243834116915238) (lf 88858040197222780681601030)) (node (lf 6375989319) (lf 126457259802696) (lf 6375989319) (lf 6375989319)) (node (lf 2007157) (lf 16844587030) (lf 2007157) (lf 2007157)) (node (lf 83571944095768) (lf 118759604551688) (lf 83571944095768) (lf 83571944095768))))) (node (node (node (node (lf 548871) (lf 9060384808) (lf 972888576092618760) (lf 548871)) (node (lf 783720904639398026) (lf 1053947873035026472) (lf 104465953570878) (lf 783720904639398026)) (node (lf 1794259) (lf 125358956118106) (lf 1794259) (lf 1794259)) (node (lf 2023655) (lf 138003608223766) (lf 2023655) (lf 2023655))) (node (node (lf 1269899) (lf 15436144742) (lf 8191327223218675843084) (lf 1269899)) (node (lf 105015777091751) (lf 864785692092792876) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245066907) (lf 9150566955237920948296) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211535) (lf 137999716040740) (lf 3211535) (lf 3211535))) (node (node (lf 10268876933) (lf 7527046284777389129752) (lf 972881979022753814) (lf 10268876933)) (node (lf 14161600707) (lf 900825483422728244) (lf 14161600707) (lf 14161600707)) (node (lf 1859683) (lf 9372063002007264231514) (lf 1859683) (lf 1859683)) (node (lf 3178821) (lf 1130512371275055172) (lf 3178821) (lf 3178821))) (node (node (lf 10625612834976808763408) (lf 8634058094784834912280) (lf 6272640672762163413028) (lf 10625612834976808763408)) (node (lf 99740291233317385788735498) (lf 9371846809433940754486) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 137454725709994) (lf 134699569905676) (lf 137454725709994) (lf 137454725709994)) (node (lf 3309935) (lf 5368889352) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1204363) (lf 981879285827190828) (lf 666609716033650700) (lf 1204363)) (node (lf 95119232770189) (lf 136347495596072) (lf 999917876880851032) (lf 95119232770189)) (node (lf 102762974726246480931749908) (lf 139653412798566) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2089211) (lf 1130512368456482842) (lf 2089211) (lf 2089211))) (node (node (lf 385035) (lf 918844284206678088) (lf 828752501322055700) (lf 385035)) (node (lf 136352328261784) (lf 8412634126500250615852) (lf 136352328261784) (lf 136352328261784)) (node (lf 14832853197) (lf 1008918473160163404) (lf 14832853197) (lf 14832853197)) (node (lf 3162395) (lf 1103503965637296166) (lf 3162395) (lf 3162395))) (node (node (lf 48929945329673) (lf 7379517368183718068248) (lf 7969732114849716273178) (lf 48929945329673)) (node (lf 97926681079912863791333380) (lf 981896874993221684) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 59930162520133) (lf 137999045009434) (lf 59930162520133) (lf 59930162520133)) (node (lf 3178833) (lf 138001997742150) (lf 3178833) (lf 3178833))) (node (node (lf 15235113123) (lf 94563637493800) (lf 855774094523088932) (lf 15235113123)) (node (lf 44535388921925) (lf 8412697182392592056374) (lf 44535388921925) (lf 44535388921925)) (node (lf 958547) (lf 137998105182220) (lf 958547) (lf 958547)) (node (lf 3219847) (lf 118753161641992) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 125353386082356) (lf 7453178237092054122508) (lf 4630683653)) (node (lf 12819226795) (lf 11543150636) (lf 8191327255104513048646) (lf 12819226795)) (node (lf 53332287332425) (lf 9371864829330008408128) (lf 53332287332425) (lf 53332287332425)) (node (lf 14093884496544902398014) (lf 138001460477984) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1695879) (lf 125351037141003) (lf 7305766418486741418004) (lf 1695879)) (node (lf 140200686117047) (lf 8634085127377715462188) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101321423) (lf 8486529206778466173004) (lf 15101321423) (lf 15101321423)) (node (lf 3260711) (lf 1130525563669954602) (lf 3260711) (lf 3260711))) (node (node (lf 14698143899) (lf 126454038577176) (lf 855774093314916384) (lf 14698143899)) (node (lf 12027736546106405347334) (lf 1117012562409111604) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 13208400242012121219142) (lf 134701180551176) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3473755) (lf 134705073471582) (lf 3473755) (lf 3473755))) (node (node (lf 1026915284114751620) (lf 125351036878888) (lf 882806693175001126) (lf 1026915284114751620)) (node (lf 112713499443340) (lf 119859653066816) (lf 112713499443340) (lf 112713499443340)) (node (lf 2007219) (lf 1130507970007253012) (lf 2007219) (lf 2007219)) (node (lf 9060384779) (lf 91264834125832) (lf 9060384779) (lf 9060384779)))) (node (node (node (lf 40133852209157) (lf 12885426187) (lf 765688909849247756) (lf 40133852209157)) (node (lf 29140480991253) (lf 8412535047308448284716) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709622395033) (lf 8634112159970596012096) (lf 123709622395033) (lf 123709622395033)) (node (lf 3449251) (lf 134702523777060) (lf 3449251) (lf 3449251))) (node (node (lf 5570207763) (lf 1117018060974129252) (lf 108856349032470) (lf 5570207763)) (node (lf 12953575613) (lf 1008906378532012084) (lf 12953575613) (lf 12953575613)) (node (lf 53332690018385) (lf 1144037459110920276) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391797) (lf 134705074077790) (lf 3391797) (lf 3391797))) (node (node (lf 2214846491) (lf 9371846792941266337816) (lf 118759604551712) (lf 2214846491)) (node (lf 48933703852041) (lf 119858981978166) (lf 48933703852041) (lf 48933703852041)) (node (lf 1876169) (lf 134703730999304) (lf 1876169) (lf 1876169)) (node (lf 3457381) (lf 101165002031112) (lf 3457381) (lf 3457381))) (node (node (lf 127005875298467) (lf 13690830888) (lf 8191327237512327004198) (lf 127005875298467)) (node (lf 14966972619) (lf 13690896460) (lf 14966972619) (lf 14966972619)) (node (lf 958517) (lf 137999849668630) (lf 958517) (lf 958517)) (node (lf 1026904284635267083) (lf 891817184522125320) (lf 1026904284635267083) (lf 1026904284635267083))))) (node (node (node (node (lf 286739) (lf 126452897726504) (lf 118754638495752) (lf 286739)) (node (lf 1417261) (lf 1026930672914726952) (lf 999906881764573252) (lf 1417261)) (node (lf 14698569875) (lf 139652607492186) (lf 14698569875) (lf 14698569875)) (node (lf 1693419988264583256) (lf 137999044313114) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 9887652990688889487364) (lf 15704342539) (lf 747678904554274836) (lf 9887652990688889487364)) (node (lf 1107986675685277862) (lf 8486367059599694495788) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9224371956933029675162) (lf 9150593976835685220424) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326223) (lf 138001058676774) (lf 3326223) (lf 3326223))) (node (node (lf 10256632912558071889926) (lf 8412490000317058220056) (lf 107757508788246) (lf 10256632912558071889926)) (node (lf 8338874188302428700867) (lf 1008911876090232884) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6913024067) (lf 9150621011627589025888) (lf 6913024067) (lf 6913024067)) (node (lf 3227975) (lf 138001863278660) (lf 3227975) (lf 3227975))) (node (node (lf 1335331) (lf 8634085116382599184408) (lf 7969741127546529169444) (lf 1335331)) (node (lf 120410282221763) (lf 8412634131997808754742) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315742765) (lf 1103473177566429196) (lf 7315742765) (lf 7315742765)) (node (lf 3391859) (lf 84664543035400) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1597587) (lf 1026915279751708683) (lf 693631310174011404) (lf 1597587)) (node (lf 846771849111306380) (lf 1117012562409111592) (lf 7969876249829001691198) (lf 846771849111306380)) (node (lf 14967054535) (lf 7527172407557188288576) (lf 14967054535) (lf 14967054535)) (node (lf 893021) (lf 1130522264061280282) (lf 893021) (lf 893021))) (node (node (lf 647215) (lf 1026930675263766600) (lf 7969732111551181389844) (lf 647215)) (node (lf 1564735) (lf 981879282807242796) (lf 1564735) (lf 1564735)) (node (lf 1810637) (lf 1117004865827668044) (lf 1810637) (lf 1810637)) (node (lf 3293467) (lf 134702523826218) (lf 3293467) (lf 3293467))) (node (node (lf 119309428007061) (lf 8264961083723387158552) (lf 765696604417376282) (lf 119309428007061)) (node (lf 112713432342661) (lf 1117004865827602484) (lf 112713432342661) (lf 112713432342661)) (node (lf 13134604253569890156580) (lf 134699569741832) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3293521) (lf 1130525565817438282) (lf 3293521) (lf 3293521))) (node (node (lf 55528894275619) (lf 1035922479140667432) (lf 7969876235535350530084) (lf 55528894275619)) (node (lf 51132458688525) (lf 8412724203990356328502) (lf 51132458688525) (lf 51132458688525)) (node (lf 974899) (lf 134700106694676) (lf 974899) (lf 974899)) (node (lf 3441021) (lf 765702099425329160) (lf 3441021) (lf 3441021)))) (node (node (node (lf 13221601413) (lf 136348502523956) (lf 765688905285763084) (lf 13221601413)) (node (lf 12953428113) (lf 94563637559340) (lf 12953428113) (lf 12953428113)) (node (lf 48933972287513) (lf 1035933474257272896) (lf 48933972287513) (lf 48933972287513)) (node (lf 140204511576254) (lf 138002265882656) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 7600842271574581133446) (lf 139647037456468) (lf 882786896194338836) (lf 7600842271574581133446)) (node (lf 140200551833759) (lf 8634103141776224976940) (lf 140200551833759) (lf 140200551833759)) (node (lf 140202833862815) (lf 9371981929517390020684) (lf 140202833862815) (lf 140202833862815)) (node (lf 3522857) (lf 138001461477438) (lf 3522857) (lf 3522857))) (node (node (lf 12684845205) (lf 7379562404179991855128) (lf 972867685371379744) (lf 12684845205)) (node (lf 15503843527) (lf 1053965465221333044) (lf 15503843527) (lf 15503843527)) (node (lf 15504007335) (lf 134701583253512) (lf 15504007335) (lf 15504007335)) (node (lf 3277151) (lf 76967961526280) (lf 3277151) (lf 3277151))) (node (node (lf 1368103) (lf 12214255656) (lf 972878685722574886) (lf 1368103)) (node (lf 1695823) (lf 128655746220096) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 1103492969312894996) (lf 2023603) (lf 2023603)) (node (lf 83571943735320) (lf 882798990016725000) (lf 83571943735320) (lf 83571943735320)))) (node (node (node (lf 40134926016521) (lf 13691347020) (lf 101164465651724) (lf 40134926016521)) (node (lf 1387172460461588500) (lf 105564659515436) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1794139) (lf 8412634141893413404744) (lf 1794139) (lf 1794139)) (node (lf 3211529) (lf 1130507971080994852) (lf 3211529) (lf 3211529))) (node (node (lf 12013707411) (lf 1144042956669141003) (lf 891802890870751254) (lf 12013707411)) (node (lf 1597507) (lf 1144014369366392884) (lf 1597507) (lf 1597507)) (node (lf 53332555735073) (lf 1144040757645852756) (lf 53332555735073) (lf 53332555735073)) (node (lf 3522869) (lf 1130511271360757822) (lf 3522869) (lf 3522869))) (node (node (lf 2080595991) (lf 8412634115505134338072) (lf 972881979022753824) (lf 2080595991)) (node (lf 119310502125765) (lf 128655075131446) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925227) (lf 134704670638088) (lf 1925227) (lf 1925227)) (node (lf 3408231) (lf 909808493555515400) (lf 3408231) (lf 3408231))) (node (node (lf 1035927981531652230) (lf 15301640232) (lf 972878685991010346) (lf 1035927981531652230)) (node (lf 53331750412361) (lf 126457528238156) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523817079) (lf 16845832214) (lf 8523817079) (lf 8523817079)) (node (lf 1143997877296545816) (lf 891820483057057800) (lf 1143997877296545816) (lf 1143997877296545816))))) (node (node (node (node (lf 1106053) (lf 136348770959400) (lf 6051198665889813790732) (lf 1106053)) (node (lf 1351104630041640972) (lf 1008918473160097832) (lf 999907981276201030) (lf 1351104630041640972)) (node (lf 46734814781461) (lf 136354475212896) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130777) (lf 1130494776270176282) (lf 16712130777) (lf 16712130777))) (node (node (lf 13758505101) (lf 16644137080) (lf 972858889278242836) (lf 13758505101)) (node (lf 136902151184567) (lf 900814489111822380) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810525) (lf 9371972920119112007752) (lf 1810525) (lf 1810525)) (node (lf 3277077) (lf 1103490771497566246) (lf 3277077) (lf 3277077))) (node (node (lf 18143619768341) (lf 10200973336) (lf 111056043720726) (lf 18143619768341)) (node (lf 55530505150531) (lf 918844280247222324) (lf 55530505150531) (lf 55530505150531)) (node (lf 15369789635) (lf 9372063005305799114848) (lf 15369789635) (lf 15369789635)) (node (lf 3424585) (lf 138001863524420) (lf 3424585) (lf 3424585))) (node (node (lf 11208532131) (lf 9371981900930087698456) (lf 882806693040783396) (lf 11208532131)) (node (lf 129207314768067) (lf 9371864823832450269238) (lf 129207314768067) (lf 129207314768067)) (node (lf 69826438324327) (lf 134702523580428) (lf 69826438324327) (lf 69826438324327)) (node (lf 3375481) (lf 891797393312530440) (lf 3375481) (lf 3375481)))) (node (node (node (lf 872488965) (lf 425995) (lf 76971182833676) (lf 872488965)) (node (lf 7449468971) (lf 1117015860944044072) (lf 8191327250706466537534) (lf 7449468971)) (node (lf 16577716423) (lf 9150485886046581620800) (lf 16577716423) (lf 16577716423)) (node (lf 2007261) (lf 137999715434528) (lf 2007261) (lf 2007261))) (node (node (lf 1302673) (lf 1117002667811340360) (lf 7969741118750436147220) (lf 1302673)) (node (lf 69823350956063) (lf 1053936877918912556) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825498701903) (lf 8486484170782192386124) (lf 69825498701903) (lf 69825498701903)) (node (lf 3277089) (lf 1130511270018580522) (lf 3277089) (lf 3277089))) (node (node (lf 14497022105) (lf 9371765728147973521432) (lf 101165405175834) (lf 14497022105)) (node (lf 8412634141899923931268) (lf 125351037141044) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369789605) (lf 81372115009544) (lf 15369789605) (lf 15369789605)) (node (lf 3391829) (lf 118755510911056) (lf 3391829) (lf 3391829))) (node (node (lf 55528894341157) (lf 100059182432296) (lf 8191246171619522560036) (lf 55528894341157)) (node (lf 100344827939109294114947140) (lf 8486529194683838267446) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 811091) (lf 137998641659924) (lf 811091) (lf 811091)) (node (lf 3359103) (lf 891802890870751240) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1105927) (lf 12214951990) (lf 738667310071709708) (lf 1105927)) (node (lf 105564794618000) (lf 1035922479140732972) (lf 105564794618000) (lf 105564794618000)) (node (lf 66526963769369) (lf 8265123235300205346880) (lf 66526963769369) (lf 66526963769369)) (node (lf 3219847) (lf 138003205521440) (lf 3219847) (lf 3219847))) (node (node (lf 5435957261) (lf 1026943867054456843) (lf 909808493958610964) (lf 5435957261)) (node (lf 1144019871287591070) (lf 9150638997438796218412) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 140202699612367) (lf 1008926169741606996) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260715) (lf 134703731900490) (lf 3260715) (lf 3260715))) (node (node (lf 14832279693) (lf 8412580072309605793816) (lf 891803990382395424) (lf 14832279693)) (node (lf 48933166964805) (lf 1144039658134208564) (lf 48933166964805) (lf 48933166964805)) (node (lf 1108012517094375590) (lf 12349038600) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3408225) (lf 909804095508938760) (lf 3408225) (lf 3408225))) (node (node (lf 56628540153895) (lf 1008906378532012072) (lf 7305793449980110340134) (lf 56628540153895)) (node (lf 7449747535) (lf 13422461000) (lf 7449747535) (lf 7449747535)) (node (lf 1859795) (lf 134700107415572) (lf 1859795) (lf 1859795)) (node (lf 10200743947) (lf 107764488110088) (lf 10200743947) (lf 10200743947)))) (node (node (node (lf 79791760605864921497911300) (lf 14630838362) (lf 7305793435686459179020) (lf 79791760605864921497911300)) (node (lf 34638307581975) (lf 119858310889516) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909905947) (lf 9371864833728054919240) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326217) (lf 1103492970386636836) (lf 3326217) (lf 3326217))) (node (node (lf 945853788618653843) (lf 10200875032) (lf 972868784883023894) (lf 945853788618653843)) (node (lf 5033746499) (lf 688180) (lf 5033746499) (lf 5033746499)) (node (lf 12986944728738332016672) (lf 9150593986731289870426) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3244351) (lf 134702925742142) (lf 3244351) (lf 3244351))) (node (node (lf 6375596055) (lf 981868287690965016) (lf 108857020432416) (lf 6375596055)) (node (lf 118760746303684) (lf 8412580088802280210486) (lf 118760746303684) (lf 118760746303684)) (node (lf 61030076801067) (lf 138003608223752) (lf 61030076801067) (lf 61030076801067)) (node (lf 3359083) (lf 81371242594312) (lf 3359083) (lf 3359083))) (node (node (lf 1400875) (lf 17046683688) (lf 7969885246033140170794) (lf 1400875)) (node (lf 12396576851988690042896) (lf 14630469716) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523800631) (lf 138001863180310) (lf 8523800631) (lf 8523800631)) (node (lf 100064618266664) (lf 999906875724562440) (lf 100064618266664) (lf 100064618266664)))))) (node (node (node (node (node (lf 155653) (lf 105562176487464) (lf 999907975236206600) (lf 155653)) (node (lf 129204361732267) (lf 1008911876090232872) (lf 909831590682116158) (lf 129204361732267)) (node (lf 6107603027) (lf 16643981396) (lf 6107603027) (lf 6107603027)) (node (lf 17114783975) (lf 16844980246) (lf 17114783975) (lf 17114783975))) (node (node (lf 352267) (lf 15301640199) (lf 8191264172823892541452) (lf 352267)) (node (lf 11437512780695877238806) (lf 136350985551916) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610379350219) (lf 1117002666804412488) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293453) (lf 1103503965503078436) (lf 3293453) (lf 3293453))) (node (node (lf 10182981044251920580612) (lf 6715389545532692463640) (lf 118759604551702) (lf 10182981044251920580612)) (node (lf 14161584323) (lf 15704342580) (lf 14161584323) (lf 14161584323)) (node (lf 15101313244) (lf 9371981937213971415130) (lf 15101313244) (lf 15101313244)) (node (lf 3440961) (lf 134702925987902) (lf 3440961) (lf 3440961))) (node (node (lf 122058542669978) (lf 1143997876692221976) (lf 118753162035232) (lf 122058542669978)) (node (lf 99739700883462732043010058) (lf 8265042165009354391606) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 129207851638955) (lf 134699569823756) (lf 129207851638955) (lf 129207851638955)) (node (lf 3162479) (lf 12348211208) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1204359) (lf 11543085067) (lf 7231790286609372577804) (lf 1204359)) (node (lf 11611234469) (lf 123151745450024) (lf 118759604551760) (lf 11611234469)) (node (lf 102762974726248130400632900) (lf 139653278580836) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1040507) (lf 1103486372645683226) (lf 1040507) (lf 1040507))) (node (node (lf 7527046280383705464964) (lf 1026926274868150283) (lf 81369229426708) (lf 7527046280383705464964)) (node (lf 1116998273120780440) (lf 918828887621337132) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 6510321741) (lf 9371999941716876279880) (lf 6510321741) (lf 6510321741)) (node (lf 3293463) (lf 137999850012710) (lf 3293463) (lf 3293463))) (node (node (lf 48929945346057) (lf 1035911484024455192) (lf 6272631660065350516762) (lf 48929945346057)) (node (lf 55531042086981) (lf 1117002666804314164) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772442819) (lf 9371999958209550696550) (lf 15772442819) (lf 15772442819)) (node (lf 3293515) (lf 972886379418288198) (lf 3293515) (lf 3293515))) (node (node (lf 12013854883) (lf 864785690750451752) (lf 101166076510244) (lf 12013854883)) (node (lf 8634058123378647646346) (lf 1053942375477051446) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13503516619794991923246) (lf 1103492968776024076) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3506553) (lf 108856349032456) (lf 3506553) (lf 3506553)))) (node (node (node (lf 2483134469) (lf 119855827861556) (lf 7010456379322219577356) (lf 2483134469)) (node (lf 1433767) (lf 1117021358502264872) (lf 972885277557784644) (lf 1433767)) (node (lf 135254830153926) (lf 8486421113790339317824) (lf 135254830153926) (lf 135254830153926)) (node (lf 69826438225983) (lf 16443179040) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1695883) (lf 1144026463994478603) (lf 891813891221798932) (lf 1695883)) (node (lf 11732696719070564040734) (lf 8634058105779951190060) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 123710025195727) (lf 8634085144969901506636) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162407) (lf 138000118448170) (lf 3162407) (lf 3162407))) (node (node (lf 1270064574955216906) (lf 119856968712216) (lf 8191210137324945391642) (lf 1270064574955216906)) (node (lf 56629748359235) (lf 1026940568519524404) (lf 56629748359235) (lf 56629748359235)) (node (lf 56631493189671) (lf 137999044263944) (lf 56631493189671) (lf 56631493189671)) (node (lf 3359067) (lf 1103503968992739416) (lf 3359067) (lf 3359067))) (node (node (lf 125905692565637) (lf 5637570600) (lf 972867686848200740) (lf 125905692565637)) (node (lf 121509793849485) (lf 109964048269376) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056437) (lf 1130496974890811412) (lf 2056437) (lf 2056437)) (node (lf 9060024331) (lf 882796790993436680) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 1368199) (lf 1026920779659116598) (lf 828755799320117260) (lf 1368199)) (node (lf 12282388643) (lf 7527091331768779194412) (lf 12282388643) (lf 12282388643)) (node (lf 16711885001) (lf 9150593972437638709312) (lf 16711885001) (lf 16711885001)) (node (lf 3293443) (lf 1103473179177041956) (lf 3293443) (lf 3293443))) (node (node (lf 1204243) (lf 1144037459110920203) (lf 855768595756695574) (lf 1204243)) (node (lf 175926223028256) (lf 918834384642424884) (lf 175926223028256) (lf 175926223028256)) (node (lf 1843297) (lf 1026943867054456916) (lf 1843297) (lf 1843297)) (node (lf 3457325) (lf 134704671424600) (lf 3457325) (lf 3457325))) (node (node (lf 990895282450497676) (lf 8412616101106624823320) (lf 107764488110112) (lf 990895282450497676)) (node (lf 48933703852101) (lf 109963377180726) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892553) (lf 138001863180296) (lf 1892553) (lf 1892553)) (node (lf 3375461) (lf 81366008102920) (lf 3375461) (lf 3375461))) (node (node (lf 88859811084653856798556166) (lf 1144014369366392872) (lf 8191246172719034187814) (lf 88859811084653856798556166)) (node (lf 7449731143) (lf 128656283091016) (lf 7449731143) (lf 7449731143)) (node (lf 991349) (lf 134701180551190) (lf 991349) (lf 991349)) (node (lf 981868290710913048) (lf 122058139484168) (lf 981868290710913048) (lf 981868290710913048))))) (node (node (node (node (lf 155659) (lf 5637472267) (lf 118753162035208) (lf 155659)) (node (lf 1053937981860438154) (lf 1116998268757737512) (lf 891820490707484740) (lf 1053937981860438154)) (node (lf 1728707) (lf 126458467762266) (lf 1728707) (lf 1728707)) (node (lf 16577781943) (lf 16442572822) (lf 16577781943) (lf 16577781943))) (node (node (lf 1400971) (lf 15435874315) (lf 972854492708667404) (lf 1400971)) (node (lf 855785096552530086) (lf 8043645201829859950636) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 122610245001371) (lf 9371927884122838220872) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244303) (lf 1103475378334548006) (lf 3244303) (lf 3244303))) (node (node (lf 83572884127876) (lf 774702704428941336) (lf 999903577189629974) (lf 83572884127876)) (node (lf 15235342531) (lf 918839882200645684) (lf 15235342531) (lf 15235342531)) (node (lf 6913040483) (lf 8486529217773582450784) (lf 6913040483) (lf 6913040483)) (node (lf 3342661) (lf 1103492972534120516) (lf 3342661) (lf 3342661))) (node (node (lf 10625756950164884619280) (lf 9371927857734559154200) (lf 828753601907441700) (lf 10625756950164884619280)) (node (lf 113813212455107) (lf 918834385179476022) (lf 113813212455107) (lf 113813212455107)) (node (lf 1126029114627145898) (lf 137998104789004) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 3342703) (lf 118753161560072) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1335435) (lf 981879286095626284) (lf 7969660049559096819724) (lf 1335435)) (node (lf 12684992677) (lf 139646433132584) (lf 118759604731992) (lf 12684992677)) (node (lf 102762974726248130400518164) (lf 136355146301546) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056427) (lf 1130514567479771162) (lf 2056427) (lf 2056427))) (node (node (lf 647179) (lf 109960223162440) (lf 7010501419716539875348) (lf 647179)) (node (lf 12953559213) (lf 8633995055385167888428) (lf 12953559213) (lf 12953559213)) (node (lf 1810651) (lf 1026932871938080844) (lf 1810651) (lf 1810651)) (node (lf 3195163) (lf 1130525563401519142) (lf 3195163) (lf 3195163))) (node (node (lf 48930482233353) (lf 7527091320773662916632) (lf 738675008666370074) (lf 48930482233353)) (node (lf 112713432342723) (lf 1008918473160097844) (lf 112713432342723) (lf 112713432342723)) (node (lf 59930162274341) (lf 137999716098084) (lf 59930162274341) (lf 59930162274341)) (node (lf 3211601) (lf 134703731048522) (lf 3211601) (lf 3211601))) (node (node (lf 8338730055520019054755) (lf 981879282806915112) (lf 7969849213937586257956) (lf 8338730055520019054755)) (node (lf 59928820162635) (lf 8634058111277509328950) (lf 59928820162635) (lf 59928820162635)) (node (lf 1007735) (lf 1103503963892465676) (lf 1007735) (lf 1007735)) (node (lf 3375485) (lf 122052099178504) (lf 3375485) (lf 3375485)))) (node (node (node (lf 4630814725) (lf 125351036878859) (lf 693631313797922828) (lf 4630814725)) (node (lf 12819226791) (lf 864785690750517292) (lf 999910174259544138) (lf 12819226791)) (node (lf 66526963769429) (lf 981890277923520576) (lf 66526963769429) (lf 66526963769429)) (node (lf 140204511772894) (lf 134703328296992) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 1433759) (lf 126452897726548) (lf 7969849205141493235732) (lf 1433759)) (node (lf 140200686117039) (lf 9150593961442522431532) (lf 140200686117039) (lf 140200686117039)) (node (lf 17114603743) (lf 8634103159368411021388) (lf 17114603743) (lf 17114603743)) (node (lf 3309863) (lf 134701583810602) (lf 3309863) (lf 3309863))) (node (node (lf 14698111123) (lf 128653061865496) (lf 882795691481792544) (lf 14698111123)) (node (lf 12027736546106338197510) (lf 1144034160575987764) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13208400242012121219110) (lf 137999715434504) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3490139) (lf 138003608354910) (lf 3490139) (lf 3490139))) (node (node (lf 125355399856260) (lf 126450682724392) (lf 891813892429758502) (lf 125355399856260)) (node (lf 120960038027404) (lf 123158187999296) (lf 120960038027404) (lf 120960038027404)) (node (lf 2056439) (lf 1103489670777962516) (lf 2056439) (lf 2056439)) (node (lf 119855827861515) (lf 972868784883023880) (lf 119855827861515) (lf 119855827861515)))) (node (node (node (lf 40134925950981) (lf 13422878792) (lf 855785093665898508) (lf 40134925950981)) (node (lf 1387172460461703204) (lf 8486322023603420708908) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 136904298930329) (lf 9150620994035402981440) (lf 136904298930329) (lf 136904298930329)) (node (lf 3514795) (lf 101166076616740) (lf 3514795) (lf 3514795))) (node (node (lf 1812127763) (lf 1144039658134208523) (lf 118753161642006) (lf 1812127763)) (node (lf 12953575609) (lf 1026920777309929524) (lf 12953575609) (lf 12953575609)) (node (lf 53332690018337) (lf 1035953265466703956) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424565) (lf 138003608961118) (lf 3424565) (lf 3424565))) (node (node (lf 2214846487) (lf 918817892505059352) (lf 122058139484192) (lf 2214846487)) (node (lf 12101460473106039095364) (lf 123157516910646) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16711983305) (lf 138002265882632) (lf 16711983305) (lf 16711983305)) (node (lf 3506533) (lf 855765297221763080) (lf 3506533) (lf 3506533))) (node (node (lf 819750800901554310) (lf 688168) (lf 972868786359828518) (lf 819750800901554310)) (node (lf 14966972615) (lf 119860458373196) (lf 14966972615) (lf 14966972615)) (node (lf 2040053) (lf 134701583253526) (lf 2040053) (lf 2040053)) (node (lf 1035911486239457304) (lf 104458973855752) (lf 1035911486239457304) (lf 1035911486239457304))))) (node (node (node (node (lf 548883) (lf 126453166161960) (lf 666609712141336588) (lf 548883)) (node (lf 24741897609229) (lf 1117002666804314152) (lf 107764488454212) (lf 24741897609229)) (node (lf 48933972369429) (lf 125359358771296) (lf 48933972369429) (lf 48933972369429)) (node (lf 206716307161204) (lf 1103472078994309146) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 9887797105876965343236) (lf 15704612970) (lf 101165002047508) (lf 9887797105876965343236)) (node (lf 1107989974287311014) (lf 8633941012189639344172) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 9224371956933029609626) (lf 9371954905720602493000) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178773) (lf 1130507971215212582) (lf 3178773) (lf 3178773))) (node (node (lf 10256632915856673923078) (lf 8486276976612030644248) (lf 108857020432406) (lf 10256632915856673923078)) (node (lf 1613893) (lf 1026926274868150324) (lf 1613893) (lf 1613893)) (node (lf 6913024035) (lf 9371981940512506298464) (lf 6913024035) (lf 6913024035)) (node (lf 3260743) (lf 1103500669115629636) (lf 3260743) (lf 3260743))) (node (node (lf 2617548835) (lf 9150593950447406153752) (lf 7010528450110397169700) (lf 2617548835)) (node (lf 129206375243971) (lf 8486421108292781178934) (lf 129206375243971) (lf 129206375243971)) (node (lf 7315693645) (lf 1130494775330652172) (lf 7315693645) (lf 7315693645)) (node (lf 3424627) (lf 747682203089190920) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1597603) (lf 1144008871808172043) (lf 765688905285681164) (lf 1597603)) (node (lf 1433647) (lf 1144034160575987752) (lf 891817185193279550) (lf 1433647)) (node (lf 16577716441) (lf 900825484228100160) (lf 16577716441) (lf 16577716441)) (node (lf 1711434936395595868) (lf 1130525562596212762) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 81605370723245044590002182) (lf 1035937874518523976) (lf 828753600833699860) (lf 81605370723245044590002182)) (node (lf 35738356211759) (lf 1008900880974118956) (lf 35738356211759) (lf 35738356211759)) (node (lf 1826911) (lf 1144026463994544204) (lf 1826911) (lf 1826911)) (node (lf 3178785) (lf 138001058709546) (lf 3178785) (lf 3178785))) (node (node (lf 12349284500) (lf 8412535036313332006936) (lf 7969759136447480545306) (lf 12349284500)) (node (lf 125907840311429) (lf 1144026463994478644) (lf 125907840311429) (lf 125907840311429)) (node (lf 107598678076771388835266596) (lf 137998104625160) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3342673) (lf 134703731294282) (lf 3342673) (lf 3342673))) (node (node (lf 29140078370853) (lf 1053936877918584872) (lf 7453376408669798318116) (lf 29140078370853)) (node (lf 59928820162629) (lf 8486511180285328752694) (lf 59928820162629) (lf 59928820162629)) (node (lf 1007715) (lf 137998641578004) (lf 1007715) (lf 1007715)) (node (lf 3473789) (lf 101166075904008) (lf 3473789) (lf 3473789)))) (node (node (node (lf 11074183301) (lf 139646432870411) (lf 891789696731185164) (lf 11074183301)) (node (lf 1581229) (lf 981879282806980652) (lf 1581229) (lf 1581229)) (node (lf 66526426865689) (lf 1053947873035190336) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162371) (lf 16442327072) (lf 3162371) (lf 3162371))) (node (node (lf 1187857) (lf 139646433132555) (lf 7453376399873705295892) (lf 1187857)) (node (lf 864796144030826654) (lf 9150611975841031946284) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14967070927) (lf 9150639015030982262860) (lf 14967070927) (lf 14967070927)) (node (lf 3162411) (lf 134703329247300) (lf 3162411) (lf 3162411))) (node (node (lf 12684845197) (lf 864774696976515096) (lf 999889283538255904) (lf 12684845197)) (node (lf 8486430125394151096454) (lf 1117015860944044084) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781959) (lf 138000118136840) (lf 16577781959) (lf 16577781959)) (node (lf 3318163) (lf 747674506507681800) (lf 3318163) (lf 3318163))) (node (node (lf 30239321546787) (lf 918834384642424872) (lf 999900283486847014) (lf 30239321546787)) (node (lf 5436465227) (lf 136352327729216) (lf 5436465227) (lf 5436465227)) (node (lf 2056419) (lf 1130514567077117972) (lf 2056419) (lf 2056419)) (node (lf 83571943833624) (lf 93463857414152) (lf 83571943833624) (lf 83571943833624)))) (node (node (node (lf 40134926082057) (lf 1106004) (lf 972878683977744396) (lf 40134926082057)) (node (lf 1499191) (lf 109962706092076) (lf 1499191) (lf 1499191)) (node (lf 52233044189259) (lf 8486421118188385828936) (lf 52233044189259) (lf 52233044189259)) (node (lf 3227913) (lf 1103489671851704356) (lf 3227913) (lf 3227913))) (node (node (lf 14161191059) (lf 1144050653854679160) (lf 972867685371379734) (lf 14161191059)) (node (lf 4765294659) (lf 12885426228) (lf 4765294659) (lf 4765294659)) (node (lf 53332287299617) (lf 1144042956669141076) (lf 53332287299617) (lf 53332287299617)) (node (lf 3359031) (lf 1130512370872401982) (lf 3359031) (lf 3359031))) (node (node (lf 4228112411) (lf 8486421091800106762264) (lf 891820483057057824) (lf 4228112411)) (node (lf 13490512069) (lf 136351656640566) (lf 13490512069) (lf 13490512069)) (node (lf 61030211084331) (lf 118755510910984) (lf 61030211084331) (lf 61030211084331)) (node (lf 3424615) (lf 81369229328392) (lf 3424615) (lf 3424615))) (node (node (lf 22542605918217) (lf 15435874344) (lf 999900283755282474) (lf 22542605918217)) (node (lf 53331750395977) (lf 128656551526476) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147495) (lf 134702925594646) (lf 8121147495) (lf 8121147495)) (node (lf 1143997876691730443) (lf 909834881834975240) (lf 1143997876691730443) (lf 1143997876691730443))))) (node (node (node (node (lf 1138821) (lf 94567060111404) (lf 6124985642184786214924) (lf 1138821)) (node (lf 1351139264859291684) (lf 1026932871938015272) (lf 108864000081990) (lf 1351139264859291684)) (node (lf 51133264076869) (lf 139653010145376) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712130745) (lf 1103475377529241626) (lf 16712130745) (lf 16712130745))) (node (node (lf 112711552868493) (lf 17046757502) (lf 999880487445118996) (lf 112711552868493)) (node (lf 136901614297241) (lf 8265042159511796252716) (lf 136901614297241) (lf 136901614297241)) (node (lf 6510321755) (lf 8634112164368642523208) (lf 6510321755) (lf 6510321755)) (node (lf 3162391) (lf 1130512369261789222) (lf 3162391) (lf 3162391))) (node (node (lf 13745439023113) (lf 900803493190074392) (lf 118753162035222) (lf 13745439023113)) (node (lf 55531042021443) (lf 109956800512052) (lf 55531042021443) (lf 55531042021443)) (node (lf 15369789603) (lf 9150621013826612281444) (lf 15369789603) (lf 15369789603)) (node (lf 3457353) (lf 1130514570432561222) (lf 3457353) (lf 3457353))) (node (node (lf 11476967587) (lf 9371999915328597213208) (lf 891813892295540772) (lf 11476967587)) (node (lf 8634058124478226456770) (lf 981884780365381686) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 61030076833871) (lf 1130507969470382092) (lf 61030076833871) (lf 61030076833871)) (node (lf 3408249) (lf 90162369658888) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1409359877) (lf 109960223064116) (lf 693631310576697356) (lf 1409359877)) (node (lf 4228243495) (lf 1144037459110920232) (lf 891820483728162884) (lf 4228243495)) (node (lf 1108007568621060294) (lf 918839882737614912) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 2007229) (lf 134701314785312) (lf 2007229) (lf 2007229))) (node (node (lf 1433745) (lf 1144024265575612488) (lf 7305676346494193844244) (lf 1433745)) (node (lf 69823216672799) (lf 1116987273641623596) (lf 69823216672799) (lf 69823216672799)) (node (lf 69825364451407) (lf 8634058123372137234508) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293473) (lf 1103490771766001706) (lf 3293473) (lf 3293473))) (node (node (lf 118759605084308) (lf 105563317338136) (lf 972878684917268506) (lf 118759605084308)) (node (lf 1026930679425286276) (lf 126450682986548) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15369543845) (lf 137998641561608) (lf 15369543845) (lf 15369543845)) (node (lf 3424597) (lf 134705073340496) (lf 3424597) (lf 3424597))) (node (node (lf 55528894275589) (lf 426024) (lf 7969903257133114802212) (lf 55528894275589)) (node (lf 100344827939107644646129676) (lf 8634103147273783115830) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 811059) (lf 1103472078591655956) (lf 811059) (lf 811059)) (node (lf 3383707) (lf 90165322481672) (lf 3383707) (lf 3383707)))) (node (node (node (lf 73735) (lf 900819990092513334) (lf 828753600296828940) (lf 73735)) (node (lf 1466419) (lf 1053936877918650412) (lf 1466419) (lf 1466419)) (node (lf 66526426767385) (lf 8412697187890150195264) (lf 66526426767385) (lf 66526426767385)) (node (lf 3227907) (lf 134705073340448) (lf 3227907) (lf 3227907))) (node (node (lf 2214731785) (lf 1035951068658057312) (lf 972858889278717972) (lf 2214731785)) (node (lf 9371810785588483047582) (lf 9371999926323713490988) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 140202699612319) (lf 1026940568519524436) (lf 140202699612319) (lf 140202699612319)) (node (lf 3309867) (lf 138002266783818) (lf 3309867) (lf 3309867))) (node (node (lf 103364428988556) (lf 8633941001194523066392) (lf 91264834125856) (lf 103364428988556)) (node (lf 40136939708425) (lf 1117021358502264884) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892581) (lf 16845832200) (lf 1892581) (lf 1892581)) (node (lf 3440993) (lf 76971182751752) (lf 3440993) (lf 3440993))) (node (node (lf 56628003266595) (lf 1026920777309929512) (lf 882796791798988838) (lf 56628003266595)) (node (lf 5302214727) (lf 119860189937736) (lf 5302214727) (lf 5302214727)) (node (lf 1859763) (lf 137998642298900) (lf 1859763) (lf 1859763)) (node (lf 864774700399067160) (lf 108863999754248) (lf 864774700399067160) (lf 864774700399067160)))) (node (node (node (lf 79791760605869320014209030) (lf 14630469643) (lf 882782498147827724) (lf 79791760605869320014209030)) (node (lf 65425170161703) (lf 123156845821996) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232909840411) (lf 981894675970031688) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178765) (lf 1130514568150859812) (lf 3178765) (lf 3178765))) (node (node (lf 1220629) (lf 864774695634141208) (lf 104465953177622) (lf 1220629)) (node (lf 5570617411) (lf 14630469684) (lf 5570617411) (lf 5570617411)) (node (lf 12986944727638820388896) (lf 9371954915616207143002) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3277119) (lf 138001460625470) (lf 3277119) (lf 3277119))) (node (node (lf 6375858207) (lf 1008889885857841176) (lf 972886377069330464) (lf 6375858207)) (node (lf 1663051) (lf 9150449851752004452406) (lf 1663051) (lf 1663051)) (node (lf 61030076604459) (lf 16442572808) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391851) (lf 84664140349448) (lf 3391851) (lf 3391851))) (node (node (lf 58827026571307) (lf 900825483422728232) (lf 8191327239711350259754) (lf 58827026571307)) (node (lf 12396644407632502292496) (lf 15033172052) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7986798647) (lf 134703462531094) (lf 7986798647) (lf 7986798647)) (node (lf 100064886702120) (lf 107759522054152) (lf 100064886702120) (lf 100064886702120)))))) (node (node (node (node (node (lf 286725) (lf 109960223064104) (lf 108859033698312) (lf 286725)) (node (lf 129204227498147) (lf 1026926274868150312) (lf 104465953325118) (lf 129204227498147)) (node (lf 5704933395) (lf 17046683732) (lf 5704933395) (lf 5704933395)) (node (lf 2089207) (lf 134704670638102) (lf 2089207) (lf 2089207))) (node (node (lf 614411) (lf 15301640203) (lf 909804097925365772) (lf 614411)) (node (lf 105015777091763) (lf 139649520484396) (lf 105015777091763) (lf 105015777091763)) (node (lf 121510733439179) (lf 1144024264971288648) (lf 121510733439179) (lf 121510733439179)) (node (lf 3326221) (lf 1130525563267301412) (lf 3326221) (lf 3326221))) (node (node (lf 83418980840614172431630340) (lf 94568200896536) (lf 122058139484182) (lf 83418980840614172431630340)) (node (lf 15235326147) (lf 16643981364) (lf 15235326147) (lf 15235326147)) (node (lf 15101313240) (lf 9150639022727563657306) (lf 15101313240) (lf 15101313240)) (node (lf 3522881) (lf 138001460871230) (lf 3522881) (lf 3522881))) (node (node (lf 53330676293657) (lf 8412697165899917639704) (lf 999917870841004064) (lf 53330676293657)) (node (lf 99740291179273090748661770) (lf 8412616117599299239990) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 137454725906634) (lf 137998104707084) (lf 137454725906634) (lf 137454725906634)) (node (lf 3244399) (lf 107756703105032) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1335431) (lf 11543863340) (lf 7305577262904345001996) (lf 1335431)) (node (lf 12684992683) (lf 125351037141032) (lf 122058139484240) (lf 12684992683)) (node (lf 102762974726248130400632852) (lf 128658296356966) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1007723) (lf 1130507970409906202) (lf 1007723) (lf 1007723))) (node (node (lf 253969) (lf 1144019866924613643) (lf 972858889278324756) (lf 253969)) (node (lf 136351858475160) (lf 8043699245025388494892) (lf 136351858475160) (lf 136351858475160)) (node (lf 6241820749) (lf 9372062992111659581512) (lf 6241820749) (lf 6241820749)) (node (lf 3326231) (lf 1103500667102363686) (lf 3326231) (lf 3326231))) (node (node (lf 18143619751945) (lf 1143997876691959832) (lf 828752501724708890) (lf 18143619751945)) (node (lf 55531042021381) (lf 1144024264971190324) (lf 55531042021381) (lf 55531042021381)) (node (lf 15772442787) (lf 9372063010803357253738) (lf 15772442787) (lf 15772442787)) (node (lf 3391821) (lf 1130525565549002822) (lf 3391821) (lf 3391821))) (node (node (lf 15235080355) (lf 900814488306286632) (lf 7305766427282834440228) (lf 15235080355)) (node (lf 8634058124478159274122) (lf 1116992771199762486) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13503584176538449985582) (lf 1130514566540247052) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3539321) (lf 111055640723464) (lf 3539321) (lf 3539321)))) (node (node (node (lf 4630618117) (lf 119856096297012) (lf 7231817308207136849932) (lf 4630618117)) (node (lf 1564847) (lf 1144050653250650152) (lf 999906875724660804) (lf 1564847)) (node (lf 135254830104774) (lf 8633995066380284166208) (lf 135254830104774) (lf 135254830104774)) (node (lf 14093884496544902529118) (lf 16845832224) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1302663) (lf 119855827861588) (lf 101165002522644) (lf 1302663)) (node (lf 106115691372719) (lf 9150566939844758159404) (lf 106115691372719) (lf 106115691372719)) (node (lf 140202833862875) (lf 9150593979034708475980) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211559) (lf 1103500667370799146) (lf 3211559) (lf 3211559))) (node (node (lf 10404368998033136959498) (lf 123155503644696) (lf 891797393983979546) (lf 10404368998033136959498)) (node (lf 12027628456416746422278) (lf 1035947767908483124) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 61029808136231) (lf 16441933832) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391835) (lf 134704670818392) (lf 3391835) (lf 3391835))) (node (node (lf 94569074278532) (lf 119852807651368) (lf 7969759143044550311974) (lf 94569074278532)) (node (lf 121509793800333) (lf 112163071557696) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007267) (lf 134702523645972) (lf 2007267) (lf 2007267)) (node (lf 100064618266635) (lf 891803990382395400) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 1630343) (lf 1035927978913873974) (lf 7010528436916257636364) (lf 1630343)) (node (lf 12282388627) (lf 819749695819005996) (lf 12282388627) (lf 12282388627)) (node (lf 14564270233) (lf 9371954901322555981888) (lf 14564270233) (lf 14564270233)) (node (lf 3318163) (lf 1103475378200330276) (lf 3318163) (lf 3318163))) (node (node (lf 1543675923) (lf 1035953267681312868) (lf 999883785980035094) (lf 1543675923)) (node (lf 21475368992) (lf 100061195714612) (lf 21475368992) (lf 21475368992)) (node (lf 53332690051161) (lf 1053965465221333076) (lf 53332690051161) (lf 53332690051161)) (node (lf 3522861) (lf 118759604838488) (lf 3522861) (lf 3522861))) (node (node (lf 120958896734348) (lf 8633977029991542095896) (lf 108863999754272) (lf 120958896734348)) (node (lf 44535120437257) (lf 112162400469046) (lf 44535120437257) (lf 44535120437257)) (node (lf 16711999689) (lf 134703462531080) (lf 16711999689) (lf 16711999689)) (node (lf 3391845) (lf 738671705165299720) (lf 3391845) (lf 3391845))) (node (node (lf 88859811120682653817520134) (lf 12885426216) (lf 972868784883367974) (lf 88859811120682653817520134)) (node (lf 7449862223) (lf 136352864600136) (lf 7449862223) (lf 7449862223)) (node (lf 958565) (lf 137999715434518) (lf 958565) (lf 958565)) (node (lf 1008889888475185176) (lf 12348932104) (lf 1008889888475185176) (lf 1008889888475185176))))) (node (node (node (node (lf 286731) (lf 123154362794024) (lf 7382630408) (lf 286731)) (node (lf 1053936882281627786) (lf 918844280247222312) (lf 909834889216999492) (lf 1053936882281627786)) (node (lf 1728659) (lf 128657491050586) (lf 1728659) (lf 1728659)) (node (lf 2023607) (lf 16845226006) (lf 2023607) (lf 2023607))) (node (node (lf 1663115) (lf 15436177510) (lf 81366008119316) (lf 1663115)) (node (lf 9076653869361651925158) (lf 8265006130714777223212) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410684874907) (lf 8486511190180933402696) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260687) (lf 1130496976098770982) (lf 3260687) (lf 3260687))) (node (node (lf 84022336846697872777953286) (lf 8043555118842196099096) (lf 891820483057057814) (lf 84022336846697872777953286)) (node (lf 14161633475) (lf 105558753935412) (lf 14161633475) (lf 14161633475)) (node (lf 7181475939) (lf 8634103170363527299168) (lf 7181475939) (lf 7181475939)) (node (lf 3162439) (lf 1130514570298343492) (lf 3162439) (lf 3162439))) (node (node (lf 10625756967207516225552) (lf 8412724187497681911832) (lf 7010510435711887654948) (lf 10625756967207516225552)) (node (lf 120410416455883) (lf 8043699250522946633782) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315742821) (lf 1103472078054785036) (lf 7315742821) (lf 7315742821)) (node (lf 3482023) (lf 122052099096584) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597579) (lf 1008900883859898412) (lf 8191020978444014092300) (lf 1597579)) (node (lf 11611185293) (lf 1008926169741606952) (lf 122058139615326) (lf 11611185293)) (node (lf 14967054547) (lf 139653681234026) (lf 14967054547) (lf 14967054547)) (node (lf 2056411) (lf 137999044706330) (lf 2056411) (lf 2056411))) (node (node (lf 385055) (lf 981894678989979720) (lf 7305649324896429572116) (lf 385055)) (node (lf 1581245) (lf 9150503889449974857772) (lf 1581245) (lf 1581245)) (node (lf 15101305037) (lf 1035940071327039564) (lf 15101305037) (lf 15101305037)) (node (lf 3244315) (lf 134701315375142) (lf 3244315) (lf 3244315))) (node (node (lf 10330573015638421454868) (lf 819738700702728216) (lf 828753601236353050) (lf 10330573015638421454868)) (node (lf 125907840311491) (lf 1035940071326974004) (lf 125907840311491) (lf 125907840311491)) (node (lf 13134604257418382426180) (lf 16443179131) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3244369) (lf 138002265931850) (lf 3244369) (lf 3244369))) (node (node (lf 1351717) (lf 1008900880973791272) (lf 7305793448880598712356) (lf 1351717)) (node (lf 44535388921869) (lf 9150566945342316298294) (lf 44535388921869) (lf 44535388921869)) (node (lf 974947) (lf 1130525561656688652) (lf 974947) (lf 974947)) (node (lf 3391869) (lf 7382237192) (lf 3391869) (lf 3391869)))) (node (node (node (lf 10000375941) (lf 126452897726516) (lf 8191048000041778364428) (lf 10000375941)) (node (lf 1433773) (lf 900814488306352172) (lf 999917870841004112) (lf 1433773)) (node (lf 53332287332377) (lf 1008911876090396736) (lf 53332287332377) (lf 53332287332377)) (node (lf 140204511772862) (lf 134703462531104) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 1695903) (lf 126453166162004) (lf 7305793440084505690132) (lf 1695903)) (node (lf 140200686117023) (lf 9371954890327439704108) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101321375) (lf 9150611993433217990732) (lf 15101321375) (lf 15101321375)) (node (lf 3408169) (lf 138000118693930) (lf 3408169) (lf 3408169))) (node (node (lf 981871590588432522) (lf 136349643374616) (lf 891802890870751264) (lf 981871590588432522)) (node (lf 13490512067) (lf 1026943867054456884) (lf 13490512067) (lf 13490512067)) (node (lf 13208400238163494748198) (lf 134701314785288) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3162463) (lf 666609712007053320) (lf 3162463) (lf 3162463))) (node (node (lf 1026915284114751620) (lf 136347495333928) (lf 909828290939273254) (lf 1026915284114751620)) (node (lf 990904631520952460) (lf 125357211287616) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023651) (lf 1103490770289606676) (lf 2023651) (lf 2023651)) (node (lf 123154362793995) (lf 999890383049900040) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 22541666230281) (lf 13690830855) (lf 882806691430170636) (lf 22541666230281)) (node (lf 1387172460461703188) (lf 8633895976193365557292) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 136903761928345) (lf 918844280784126024) (lf 136903761928345) (lf 136903761928345)) (node (lf 3383707) (lf 138001058660388) (lf 3383707) (lf 3383707))) (node (node (lf 3422773267) (lf 1117019160485757030) (lf 765702099425329174) (lf 3422773267)) (node (lf 12953559225) (lf 1035927976698888244) (lf 12953559225) (lf 12953559225)) (node (lf 53332689952801) (lf 1053967664244621396) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473717) (lf 16443179118) (lf 3473717) (lf 3473717))) (node (node (lf 4228128799) (lf 8043699234030272217112) (lf 12348932128) (lf 4228128799)) (node (lf 12101460469257547055112) (lf 125356540198966) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 2040009) (lf 16442327048) (lf 2040009) (lf 2040009)) (node (lf 3539301) (lf 882786895388639240) (lf 3539301) (lf 3539301))) (node (node (lf 1035923583015338118) (lf 14630469672) (lf 909828291207708714) (lf 1035923583015338118)) (node (lf 122059683872966) (lf 123158993305676) (lf 122059683872966) (lf 122059683872966)) (node (lf 2007269) (lf 138000118136854) (lf 2007269) (lf 2007269)) (node (lf 1053925884748972056) (lf 972881979022753800) (lf 1053925884748972056) (lf 1053925884748972056))))) (node (node (node (node (lf 548899) (lf 128652189450280) (lf 5682263784414951669772) (lf 548899)) (node (lf 59926403964941) (lf 112155823800360) (lf 108863999836230) (lf 59926403964941)) (node (lf 51132995625029) (lf 126458870415456) (lf 51132995625029) (lf 51132995625029)) (node (lf 1693419988264583256) (lf 1130493676758532122) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 81000834017446539126980612) (lf 16644104312) (lf 891794094777614356) (lf 81000834017446539126980612)) (node (lf 1107989974220161190) (lf 9150449846254446313516) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9224362949183415074970) (lf 8634103157169387765832) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195157) (lf 1103489671985922086) (lf 3195157) (lf 3195157))) (node (node (lf 10256632915856606773254) (lf 9150359763266782461976) (lf 972886377069330454) (lf 10256632915856606773254)) (node (lf 42336097181763) (lf 1035933474257109044) (lf 42336097181763) (lf 42336097181763)) (node (lf 15504023779) (lf 9150639026026098540640) (lf 15504023779) (lf 15504023779)) (node (lf 3293511) (lf 1103503967650562116) (lf 3293511) (lf 3293511))) (node (node (lf 2885984291) (lf 9371954879332323426328) (lf 7969759141945038684196) (lf 2885984291)) (node (lf 129207314784459) (lf 8633995060882726027318) (lf 129207314784459) (lf 129207314784459)) (node (lf 7315693613) (lf 1103475376589717516) (lf 7315693613) (lf 7315693613)) (node (lf 3506547) (lf 101165404733448) (lf 3506547) (lf 3506547)))) (node (node (node (lf 7158066364012550996100) (lf 100064618266676) (lf 882782497342144524) (lf 7158066364012550996100)) (node (lf 3154468903) (lf 1026943867054456872) (lf 7969885257028256448574) (lf 3154468903)) (node (lf 16577667271) (lf 8265042170506912530496) (lf 16577667271) (lf 16577667271)) (node (lf 2056413) (lf 137999044952090) (lf 2056413) (lf 2056413))) (node (node (lf 1187979) (lf 1053952273028038728) (lf 7305658332095684329492) (lf 1187979)) (node (lf 69823350956087) (lf 1026915279752036396) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690034767) (lf 8265123241897275113548) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211553) (lf 1130507971483648042) (lf 3211553) (lf 3211553))) (node (node (lf 14496768148) (lf 8633895965198249279512) (lf 8191120065332397817882) (lf 14496768148)) (node (lf 1026932878649893058) (lf 119852807913524) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 13134604257418382180388) (lf 81371712356360) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3277139) (lf 138002266177610) (lf 3277139) (lf 3277139))) (node (node (lf 55528357437477) (lf 1116987273641295912) (lf 891802891542118436) (lf 55528357437477)) (node (lf 44535388872717) (lf 9150593966940080570422) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007699) (lf 1130488178797658132) (lf 1007699) (lf 1007699)) (node (lf 3506557) (lf 855774093314916360) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13221666949) (lf 12214919222) (lf 76971182915596) (lf 13221666949)) (node (lf 1417361) (lf 1008900880973856812) (lf 1417361) (lf 1417361)) (node (lf 66526963769417) (lf 1116998268757901376) (lf 66526963769417) (lf 66526963769417)) (node (lf 3187075) (lf 16844980256) (lf 3187075) (lf 3187075))) (node (node (lf 1140957193) (lf 1035947770123173978) (lf 891794095449096212) (lf 1140957193)) (node (lf 1144019871287656622) (lf 9371972904725949218860) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 17114587355) (lf 9371999943915899535436) (lf 17114587355) (lf 17114587355)) (node (lf 3195179) (lf 134703463465030) (lf 3195179) (lf 3195179))) (node (node (lf 14832328845) (lf 8043645190834743672856) (lf 90167335747616) (lf 14832328845)) (node (lf 1646665) (lf 1144037459110920244) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 12348989448) (lf 16577781927) (lf 16577781927)) (node (lf 3342687) (lf 101164465094664) (lf 3342687) (lf 3342687))) (node (node (lf 30239724216359) (lf 100061195714600) (lf 101166210727974) (lf 30239724216359)) (node (lf 5436465223) (lf 139650862661696) (lf 5436465223) (lf 5436465223)) (node (lf 2056403) (lf 134700107169812) (lf 2056403) (lf 2056403)) (node (lf 819738704125280280) (lf 972870983906312200) (lf 819738704125280280) (lf 819738704125280280)))) (node (node (node (lf 79790579942186610048679940) (lf 688139) (lf 101164465897484) (lf 79790579942186610048679940)) (node (lf 34638307680295) (lf 112161729380396) (lf 34638307680295) (lf 34638307680295)) (node (lf 52233044189211) (lf 8633995070778330677320) (lf 52233044189211) (lf 52233044189211)) (node (lf 3260681) (lf 1103490771363348516) (lf 3260681) (lf 3260681))) (node (node (lf 12013756563) (lf 774702701744554008) (lf 101166210138134) (lf 12013756563)) (node (lf 5033730115) (lf 13422362676) (lf 5033730115) (lf 5033730115)) (node (lf 12986944728738600517712) (lf 1144050653250650196) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408183) (lf 909831586185822270) (lf 3408183) (lf 3408183))) (node (node (lf 6375596059) (lf 9150503878454858579992) (lf 107757508788256) (lf 6375596059)) (node (lf 14564270279) (lf 139650191573046) (lf 14564270279) (lf 14564270279)) (node (lf 59930565173323) (lf 138003205521416) (lf 59930565173323) (lf 59930565173323)) (node (lf 3457383) (lf 972858889278226440) (lf 3457383) (lf 3457383))) (node (node (lf 162730472685604) (lf 15704342568) (lf 101166479163434) (lf 162730472685604)) (node (lf 53331750363153) (lf 136353133035596) (lf 53331750363153) (lf 53331750363153)) (node (lf 8121147447) (lf 138001460477974) (lf 8121147447) (lf 8121147447)) (node (lf 9060122664) (lf 107757508788232) (lf 9060122664) (lf 9060122664))))) (node (node (node (node (lf 1204357) (lf 94567328546860) (lf 6272559594774731063308) (lf 1204357)) (node (lf 1351139264859291660) (lf 1117004865827602472) (lf 111063023091786) (lf 1351139264859291660)) (node (lf 51133264076821) (lf 126459138850916) (lf 51133264076821) (lf 51133264076821)) (node (lf 16711884985) (lf 1130496975293464602) (lf 16711884985) (lf 16711884985))) (node (node (lf 11610988677) (lf 17046683659) (lf 693635711844433940) (lf 11610988677)) (node (lf 136902151184537) (lf 8633977040986658373676) (lf 136902151184537) (lf 136902151184537)) (node (lf 6241869909) (lf 9150620998433449492552) (lf 6241869909) (lf 6241869909)) (node (lf 3211543) (lf 1103492970520854566) (lf 3211543) (lf 3211543))) (node (node (lf 48929945346069) (lf 83568521281560) (lf 122052099571734) (lf 48929945346069)) (node (lf 46734412161093) (lf 981894675969933364) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772475619) (lf 9371981942711529554020) (lf 15772475619) (lf 15772475619)) (node (lf 3490121) (lf 134703462613062) (lf 3490121) (lf 3490121))) (node (node (lf 12013838499) (lf 94561490010152) (lf 101166076264484) (lf 12013838499)) (node (lf 8043708269824413548682) (lf 1008906378532257846) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826438324303) (lf 1103489670241091596) (lf 69826438324303) (lf 69826438324303)) (node (lf 3424633) (lf 91262015504392) (lf 3424633) (lf 3424633)))) (node (node (node (lf 2483101701) (lf 109955995041803) (lf 6125012663782550487052) (lf 2483101701)) (node (lf 7449468967) (lf 1117018059967332392) (lf 7969885260326791331908) (lf 7449468967)) (node (lf 122060287918278) (lf 8043699256020504772672) (lf 122060287918278) (lf 122060287918278)) (node (lf 1810621) (lf 137999849668640) (lf 1810621) (lf 1810621))) (node (node (lf 1695889) (lf 1144024264971190283) (lf 7969759133148945661972) (lf 1695889)) (node (lf 11732417495893667069982) (lf 1144008871808499756) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 12913153249393756454942) (lf 9150566957436944203852) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326241) (lf 1130512369530224682) (lf 3326241) (lf 3326241))) (node (node (lf 1269787) (lf 109961363914776) (lf 999900282681540634) (lf 1269787)) (node (lf 1026932878448541828) (lf 136347495596084) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1099004218327990436) (lf 16441851912) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3473749) (lf 138003608223824) (lf 3473749) (lf 3473749))) (node (node (lf 88253503491431971867082756) (lf 105557411659816) (lf 972867685371740196) (lf 88253503491431971867082756)) (node (lf 100344827939109294114897932) (lf 9371972910223507357750) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 679987) (lf 1103473178103300116) (lf 679987) (lf 679987)) (node (lf 3408255) (lf 972867685371379720) (lf 3408255) (lf 3408255)))) (node (node (node (lf 188423) (lf 100064618512438) (lf 7305658327697637818380) (lf 188423)) (node (lf 3691421747) (lf 1116987273641361452) (lf 3691421747) (lf 3691421747)) (node (lf 15101272265) (lf 9150566950839874437184) (lf 15101272265) (lf 15101272265)) (node (lf 3252619) (lf 138003608223776) (lf 3252619) (lf 3252619))) (node (node (lf 5435957257) (lf 1117015861950873696) (lf 999880487445594132) (lf 5435957257)) (node (lf 1144019320927797406) (lf 9372062976718496792620) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 17114587343) (lf 1035947767908483156) (lf 17114587343) (lf 17114587343)) (node (lf 3326251) (lf 16443179088) (lf 3326251) (lf 3326251))) (node (node (lf 120956615032972) (lf 9150449835259330035736) (lf 972868784883023904) (lf 120956615032972)) (node (lf 48933703852103) (lf 1144042956669141044) (lf 48933703852103) (lf 48933703852103)) (node (lf 16711999717) (lf 134702925594632) (lf 16711999717) (lf 16711999717)) (node (lf 3490145) (lf 972854491231649800) (lf 3490145) (lf 3490145))) (node (node (lf 56628540137507) (lf 1035927976698888232) (lf 7969876236634862157862) (lf 56628540137507)) (node (lf 6375989323) (lf 123158724870216) (lf 6375989323) (lf 6375989323)) (node (lf 1728691) (lf 137999044263958) (lf 1728691) (lf 1728691)) (node (lf 900803497418096664) (lf 111063023042568) (lf 900803497418096664) (lf 900803497418096664)))) (node (node (node (lf 1138699) (lf 14630871130) (lf 7453376395475658784780) (lf 1138699)) (node (lf 65424633159703) (lf 125355869110316) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608357357961290) (lf 1026930672914825288) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195149) (lf 134701180911652) (lf 3195149) (lf 3195149))) (node (node (lf 46732801122323) (lf 1026904284635398168) (lf 107764488110102) (lf 46732801122323)) (node (lf 6644359235) (lf 15033172020) (lf 6644359235) (lf 6644359235)) (node (lf 123710025212121) (lf 8634103167064992415834) (lf 123710025212121) (lf 123710025212121)) (node (lf 3309887) (lf 1103500668712976446) (lf 3309887) (lf 3309887))) (node (node (lf 12819095707) (lf 1026904284635758616) (lf 999907975236206624) (lf 12819095707)) (node (lf 58829979623499) (lf 9371810780636921724982) (lf 58829979623499) (lf 58829979623499)) (node (lf 109412288176133265261609034) (lf 16845225992) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3441003) (lf 2147663880) (lf 3441003) (lf 3441003))) (node (node (lf 10994466657705893576714) (lf 918839882200645672) (lf 972870985383084074) (lf 10994466657705893576714)) (node (lf 12396644407632502259728) (lf 15301640276) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17114800375) (lf 138001997414422) (lf 17114800375) (lf 17114800375)) (node (lf 1105960) (lf 909835981346619400) (lf 1105960) (lf 1105960)))))) (node (node (node (node (node (lf 548869) (lf 112159246352424) (lf 111056043720712) (lf 548869)) (node (lf 129204361715875) (lf 1035933474257109032) (lf 972881985465417790) (lf 129204361715875)) (node (lf 12470404363979179180050) (lf 123159932829786) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 17114783927) (lf 138003205521430) (lf 17114783927) (lf 17114783927))) (node (node (lf 1155211) (lf 15301959780) (lf 972854491232206860) (lf 1155211)) (node (lf 101717107957927) (lf 7527136367765052981292) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245066955) (lf 8634058121173113978952) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162383) (lf 134701181157412) (lf 3162383) (lf 3162383))) (node (node (lf 10268876947) (lf 7379472332187444281368) (lf 891817184522125334) (lf 10268876947)) (node (lf 13624729795) (lf 17046683700) (lf 13624729795) (lf 13624729795)) (node (lf 15101296856) (lf 9371999951612480929882) (lf 15101296856) (lf 15101296856)) (node (lf 3547567) (lf 1103490773510832196) (lf 3547567) (lf 3547567))) (node (node (lf 53330676293649) (lf 8486484142194890063896) (lf 118754638495776) (lf 53330676293649)) (node (lf 99740291233317385855918090) (lf 9150485880549023481910) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 137454725906602) (lf 1130488178260787212) (lf 137454725906602) (lf 137454725906602)) (node (lf 3285391) (lf 108856348950536) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597575) (lf 94567328809004) (lf 7453151215494289850380) (lf 1597575)) (node (lf 11611234445) (lf 128649974677544) (lf 12348932176) (lf 11611234445)) (node (lf 102762974708232082422267924) (lf 136354877866086) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1007707) (lf 1130511268944838682) (lf 1007707) (lf 1007707))) (node (node (lf 385041) (lf 918844280247222279) (lf 6272631656766815633428) (lf 385041)) (node (lf 1116998273120780440) (lf 8265060173910305767468) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15101305051) (lf 981896874993287244) (lf 15101305051) (lf 15101305051)) (node (lf 3408153) (lf 1130522264866586662) (lf 3408153) (lf 3408153))) (node (node (lf 48930482233365) (lf 100065759117336) (lf 7010501423015074758682) (lf 48930482233365)) (node (lf 97926090784102505085681668) (lf 112155823800372) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 16845283350) (lf 1876069) (lf 1876069)) (node (lf 3457357) (lf 134703462858822) (lf 3457357) (lf 3457357))) (node (node (lf 12013887651) (lf 918828887084204072) (lf 7453340379872779288612) (lf 12013887651)) (node (lf 1679437) (lf 1144014369366638646) (lf 1679437) (lf 1679437)) (node (lf 13503584176538181550126) (lf 134699570298892) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3187075) (lf 5368971272) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483200005) (lf 123154362794036) (lf 7305604284502109274124) (lf 2483200005)) (node (lf 11745452199) (lf 819749693805723692) (lf 972886377069412422) (lf 11745452199)) (node (lf 1777753) (lf 9150503900445091135552) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902529086) (lf 134702925594656) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1433735) (lf 123154362794068) (lf 972878684514615316) (lf 1433735)) (node (lf 106115691372703) (lf 8412724198492798189612) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025195679) (lf 9371954907919625748556) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227943) (lf 1130522265135022122) (lf 3227943) (lf 3227943))) (node (node (lf 10671579283) (lf 125354526933016) (lf 765702099425329184) (lf 10671579283)) (node (lf 98531217785703672605851654) (lf 1053962166686400564) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 65427854647335) (lf 16844587016) (lf 65427854647335) (lf 65427854647335)) (node (lf 3440987) (lf 138003205701720) (lf 3440987) (lf 3440987))) (node (node (lf 125355869642914) (lf 123151745187880) (lf 855785095410728998) (lf 125355869642914)) (node (lf 120960038027460) (lf 12885590080) (lf 120960038027460) (lf 120960038027460)) (node (lf 2007251) (lf 1103486372243030036) (lf 2007251) (lf 2007251)) (node (lf 112159246352395) (lf 909818389160312840) (lf 112159246352395) (lf 112159246352395)))) (node (node (node (lf 22541666164741) (lf 12886007872) (lf 7453250294686092181516) (lf 22541666164741)) (node (lf 100067571941522) (lf 8264961094718503436332) (lf 100067571941522) (lf 100067571941522)) (node (lf 16711884953) (lf 8634103152771341254720) (lf 16711884953) (lf 16711884953)) (node (lf 3350935) (lf 1130496975964553252) (lf 3350935) (lf 3350935))) (node (node (lf 1812111379) (lf 1053967664244621323) (lf 12348293142) (lf 1812111379)) (node (lf 106115691421881) (lf 981884780365135924) (lf 106115691421881) (lf 106115691421881)) (node (lf 53332690051105) (lf 1117015860944044116) (lf 53332690051105) (lf 53332690051105)) (node (lf 3375413) (lf 138003206307928) (lf 3375413) (lf 3375413))) (node (node (lf 1302559) (lf 9150485864056349065240) (lf 12348686368) (lf 1302559)) (node (lf 48933166948361) (lf 12214501430) (lf 48933166948361) (lf 48933166948361)) (node (lf 2040037) (lf 138001997414408) (lf 2040037) (lf 2040037)) (node (lf 3424613) (lf 747678904554258440) (lf 3424613) (lf 3424613))) (node (node (lf 88859811120685952352403462) (lf 13422362664) (lf 999890383050244134) (lf 88859811120685952352403462)) (node (lf 13893198023) (lf 139651399532616) (lf 13893198023) (lf 13893198023)) (node (lf 958549) (lf 134701314785302) (lf 958549) (lf 958549)) (node (lf 1026904286984699928) (lf 882809985133166600) (lf 1026904286984699928) (lf 1026904286984699928))))) (node (node (node (node (lf 548875) (lf 125353386082344) (lf 999917870841004040) (lf 548875)) (node (lf 1053937981793255562) (lf 109956800512040) (lf 107764488208452) (lf 1053937981793255562)) (node (lf 14698569923) (lf 136354072559706) (lf 14698569923) (lf 14698569923)) (node (lf 2039929) (lf 134700509429786) (lf 2039929) (lf 2039929))) (node (node (lf 1155085) (lf 15704342535) (lf 738671705165316116) (lf 1155085)) (node (lf 1107989974287311026) (lf 8412580083304722071596) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 9224371956933029675210) (lf 8634085142770878251080) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293455) (lf 134702523793446) (lf 3293455) (lf 3293455))) (node (node (lf 10256524826167014998022) (lf 8264916047727113371672) (lf 909834881834975254) (lf 10256524826167014998022)) (node (lf 15235375299) (lf 981890277923356724) (lf 15235375299) (lf 15235375299)) (node (lf 7181492323) (lf 9371972933313251541088) (lf 7181492323) (lf 7181492323)) (node (lf 3211591) (lf 134703328395332) (lf 3211591) (lf 3211591))) (node (node (lf 87046201075363972919787536) (lf 8486511163792654336024) (lf 7231871364596804927524) (lf 87046201075363972919787536)) (node (lf 129206509478091) (lf 8265060179407863906358) (lf 129206509478091) (lf 129206509478091)) (node (lf 7315742797) (lf 1130493675819008012) (lf 7315742797) (lf 7315742797)) (node (lf 3359091) (lf 7382155272) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1335443) (lf 1026915282100977708) (lf 666609718046916620) (lf 1335443)) (node (lf 12684992653) (lf 1026940568519524392) (lf 7305793463174249873470) (lf 12684992653)) (node (lf 14564352199) (lf 139654620758136) (lf 14564352199) (lf 14564352199)) (node (lf 1007725) (lf 1103500666297057306) (lf 1007725) (lf 1007725))) (node (node (lf 647199) (lf 1008916276754251848) (lf 738671708118220820) (lf 647199)) (node (lf 1548461) (lf 9371864818334892130348) (lf 1548461) (lf 1548461)) (node (lf 1843421) (lf 1053954470104957004) (lf 1843421) (lf 1843421)) (node (lf 3277083) (lf 137999850258470) (lf 3277083) (lf 3277083))) (node (node (lf 10330573015638421438472) (lf 8043600154838469885976) (lf 7453250302382673575962) (lf 10330573015638421438472)) (node (lf 125907840344261) (lf 1053954470104891444) (lf 125907840344261) (lf 125907840344261)) (node (lf 13134604257418382426148) (lf 138002266234954) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3260753) (lf 1130522267282505802) (lf 3260753) (lf 3260753))) (node (node (lf 29139809902627) (lf 1026915279751708712) (lf 882795692287361060) (lf 29139809902627)) (node (lf 42336231399437) (lf 9371927874227233570870) (lf 42336231399437) (lf 42336231399437)) (node (lf 974931) (lf 134699570544652) (lf 974931) (lf 974931)) (node (lf 3416479) (lf 747687700647411720) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11074117765) (lf 128652189450292) (lf 693631315811188748) (lf 11074117765)) (node (lf 1581231) (lf 918828887084269612) (lf 118754638495824) (lf 1581231)) (node (lf 66526426865737) (lf 1026926274868314176) (lf 66526426865737) (lf 66526426865737)) (node (lf 1148555360443547838) (lf 138001997414432) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1695919) (lf 136348502523988) (lf 7453367392674450538516) (lf 1695919)) (node (lf 140200551833775) (lf 8486529189186280128556) (lf 140200551833775) (lf 140200551833775)) (node (lf 140202833862863) (lf 9371972922318135263308) (lf 140202833862863) (lf 140202833862863)) (node (lf 3457321) (lf 134702926594110) (lf 3457321) (lf 3457321))) (node (node (lf 10403094669) (lf 139648178307096) (lf 90165322481696) (lf 10403094669)) (node (lf 15503794375) (lf 1035951066443415604) (lf 15503794375) (lf 15503794375)) (node (lf 15504007367) (lf 137999849668616) (lf 15504007367) (lf 15504007367)) (node (lf 3244383) (lf 693631310173929480) (lf 3244383) (lf 3244383))) (node (node (lf 125355869642884) (lf 139646432870440) (lf 101166210482214) (lf 125355869642884)) (node (lf 120960037978252) (lf 126456722931776) (lf 120960037978252) (lf 120960037978252)) (node (lf 2023635) (lf 1130512368053829652) (lf 2023635) (lf 2023635)) (node (lf 126452897726475) (lf 101166478606344) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 40133852274697) (lf 13690830859) (lf 909828289194442764) (lf 40133852274697)) (node (lf 11363716796102272647188) (lf 9150404810258172526636) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1117015867454455960) (lf 8265060189303468556360) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3178761) (lf 1103486373316771876) (lf 3178761) (lf 3178761))) (node (node (lf 10403094675) (lf 1144040757645852683) (lf 855774093314916374) (lf 10403094675)) (node (lf 106115624304824) (lf 1116992771199516724) (lf 106115624304824) (lf 106115624304824)) (node (lf 53332555800609) (lf 1144039658134208596) (lf 53332555800609) (lf 53332555800609)) (node (lf 3506485) (lf 16845832302) (lf 3506485) (lf 3506485))) (node (node (lf 6375612447) (lf 8265060162915189489688) (lf 909831583300042784) (lf 6375612447)) (node (lf 12101460473106039078920) (lf 126456051843126) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 136354878750920) (lf 16844980232) (lf 136354878750920) (lf 136354878750920)) (node (lf 3359079) (lf 891794094777597960) (lf 3359079) (lf 3359079))) (node (node (lf 1035927981061849222) (lf 15033172008) (lf 101166478917674) (lf 1035927981061849222)) (node (lf 44535523156041) (lf 125358016593996) (lf 44535523156041) (lf 44535523156041)) (node (lf 2023543) (lf 16443179030) (lf 2023543) (lf 2023543)) (node (lf 1116976279532273688) (lf 999903577189629960) (lf 1116976279532273688) (lf 1116976279532273688))))) (node (node (node (node (lf 77978150488493595035746308) (lf 136348502523944) (lf 666609712812425228) (lf 77978150488493595035746308)) (node (lf 59926403915789) (lf 981896874993221672) (lf 972886383511928902) (lf 59926403915789)) (node (lf 51132995624981) (lf 128657893703776) (lf 51132995624981) (lf 51132995624981)) (node (lf 206716307144792) (lf 1103473178505953306) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 11611021453) (lf 16643981323) (lf 81369229344788) (lf 11611021453)) (node (lf 106115288719513) (lf 7527172396562072010796) (lf 106115288719513) (lf 106115288719513)) (node (lf 9224371956382669815962) (lf 9150611991234194735176) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227925) (lf 1130511269750145062) (lf 3227925) (lf 3227925))) (node (node (lf 1253401) (lf 9371720692151699734552) (lf 999907975236206614) (lf 1253401)) (node (lf 46734143692867) (lf 1116998268757737524) (lf 46734143692867) (lf 46734143692867)) (node (lf 15772459235) (lf 9371999954911015813216) (lf 15772459235) (lf 15772459235)) (node (lf 3342663) (lf 134703328641092) (lf 3342663) (lf 3342663))) (node (node (lf 2886000675) (lf 9371972893730832941080) (lf 855785095276511268) (lf 2886000675)) (node (lf 129207314800843) (lf 9150503894947532996662) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315497005) (lf 1130496974353940492) (lf 7315497005) (lf 7315497005)) (node (lf 3252619) (lf 882790193923571720) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1089541) (lf 1105972) (lf 909804095509020684) (lf 1089541)) (node (lf 4228243499) (lf 1035951066443415592) (lf 972881979022901310) (lf 4228243499)) (node (lf 14967005383) (lf 8486403099391829803072) (lf 14967005383) (lf 14967005383)) (node (lf 2056381) (lf 134701180551200) (lf 2056381) (lf 2056381))) (node (node (lf 1187975) (lf 1053952273296474184) (lf 747678907372978196) (lf 1187975)) (node (lf 69823350956079) (lf 1035922479140995116) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825498701915) (lf 8412697194487219961932) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244321) (lf 1103489672254357546) (lf 3244321) (lf 3244321))) (node (node (lf 118759605084308) (lf 9150404799263056248856) (lf 909828290133966874) (lf 118759605084308)) (node (lf 918844288368394372) (lf 123151745450036) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15369789637) (lf 134700106678280) (lf 15369789637) (lf 15369789637)) (node (lf 3375445) (lf 134704670638160) (lf 3375445) (lf 3375445))) (node (node (lf 55528894308389) (lf 1144008871808172072) (lf 7969885242734605287460) (lf 55528894308389)) (node (lf 51132458639373) (lf 9371954895824997842998) (lf 51132458639373) (lf 51132458639373)) (node (lf 1007667) (lf 134700106776596) (lf 1007667) (lf 1007667)) (node (lf 3539325) (lf 882795691481792520) (lf 3539325) (lf 3539325)))) (node (node (node (lf 13221798021) (lf 12214255627) (lf 7305649320498383061004) (lf 13221798021)) (node (lf 1581201) (lf 1026915279751774252) (lf 1581201) (lf 1581201)) (node (lf 53332287234073) (lf 1144019866924777536) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195139) (lf 134704670638112) (lf 3195139) (lf 3195139))) (node (node (lf 2214731789) (lf 1026943869403299936) (lf 891794097462362132) (lf 2214731789)) (node (lf 1144019871287656606) (lf 9371981911925203976236) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 14967070879) (lf 9372062994310682837068) (lf 14967070879) (lf 14967070879)) (node (lf 3244331) (lf 138001998348358) (lf 3244331) (lf 3244331))) (node (node (lf 12684796045) (lf 8265006119719660945432) (lf 101166210138144) (lf 12684796045)) (node (lf 44535120453701) (lf 1117018059967332404) (lf 44535120453701) (lf 44535120453701)) (node (lf 15503777959) (lf 16443179016) (lf 15503777959) (lf 15503777959)) (node (lf 3375457) (lf 882782497342062600) (lf 3375457) (lf 3375457))) (node (node (lf 56628003282983) (lf 981884780365135912) (lf 7969849215037097885734) (lf 56628003282983)) (node (lf 6376005711) (lf 112163608428616) (lf 6376005711) (lf 6376005711)) (node (lf 2056371) (lf 1130525562193559572) (lf 2056371) (lf 2056371)) (node (lf 10201653272) (lf 104465953177608) (lf 10201653272) (lf 10201653272)))) (node (node (node (lf 79791760533807327459983364) (lf 1138772) (lf 7453340366678639755276) (lf 79791760533807327459983364)) (node (lf 30239992635415) (lf 11543412780) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398278219) (lf 9150503904843137646664) (lf 51133398278219) (lf 51133398278219)) (node (lf 3293449) (lf 1130512369127571492) (lf 3293449) (lf 3293449))) (node (node (lf 14161240211) (lf 83566373699608) (lf 891803990382395414) (lf 14161240211)) (node (lf 5570601027) (lf 13690830900) (lf 5570601027) (lf 5570601027)) (node (lf 12986944728738600517664) (lf 8412724223781565628506) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3424567) (lf 1130514569895690302) (lf 3424567) (lf 3424567))) (node (node (lf 4228112407) (lf 9371864807339775852568) (lf 972885277557686304) (lf 4228112407)) (node (lf 14564270277) (lf 864791189650931766) (lf 14564270277) (lf 14564270277)) (node (lf 59930564976683) (lf 134705073340424) (lf 59930564976683) (lf 59930564976683)) (node (lf 3539303) (lf 999880487445102600) (lf 3539303) (lf 3539303))) (node (node (lf 162730472669192) (lf 16643981352) (lf 891806190077001770) (lf 162730472669192)) (node (lf 101553310987325458780586000) (lf 139651667968076) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523800679) (lf 134703328296982) (lf 8523800679) (lf 8523800679)) (node (lf 3489988619) (lf 972885277557686280) (lf 3489988619) (lf 3489988619))))) (node (node (node (node (lf 1335429) (lf 819749699509993516) (lf 828743704692031500) (lf 1335429)) (node (lf 11068532857727317475340) (lf 1144026463994478632) (lf 972888582535184458) (lf 11068532857727317475340)) (node (lf 48933972254741) (lf 128658162139236) (lf 48933972254741) (lf 48933972254741)) (node (lf 1121531563521802424) (lf 134702523695130) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 13758472325) (lf 900825487650652224) (lf 101165002129428) (lf 13758472325)) (node (lf 105565532897432) (lf 9150485875051465343020) (lf 105565532897432) (lf 105565532897432)) (node (lf 6241869901) (lf 9371981927318366765128) (lf 6241869901) (lf 6241869901)) (node (lf 3227927) (lf 1130514568285077542) (lf 3227927) (lf 3227927))) (node (node (lf 18143619768329) (lf 1008889885857579032) (lf 765696601867157530) (lf 18143619768329)) (node (lf 55530505183301) (lf 1008916274136809524) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007363) (lf 9150639028225121796196) (lf 15504007363) (lf 15504007363)) (node (lf 3195211) (lf 138001997496390) (lf 3195211) (lf 3195211))) (node (node (lf 15235063971) (lf 819749693805658152) (lf 972878685588357156) (lf 15235063971)) (node (lf 8634004080183119200394) (lf 1026920777310175286) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826438291535) (lf 1103490769752735756) (lf 69826438291535) (lf 69826438291535)) (node (lf 3449251) (lf 12348293128) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630585349) (lf 112155286732811) (lf 6272586616372495335436) (lf 4630585349)) (node (lf 7449600047) (lf 1144039658134208552) (lf 891820485741428804) (lf 7449600047)) (node (lf 135254830153938) (lf 8265060184905422045248) (lf 135254830153938) (lf 135254830153938)) (node (lf 137455329837244) (lf 134701583253536) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 1302667) (lf 1117004866834595916) (lf 855785094202769428) (lf 1302667)) (node (lf 11732696719620923834398) (lf 8265123224305089069100) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 12913288357932668928030) (lf 9371927886321861476428) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3178789) (lf 1130514568553513002) (lf 3178789) (lf 3178789))) (node (node (lf 1270031589404983306) (lf 112160387203096) (lf 7453340374375221149722) (lf 1270031589404983306)) (node (lf 1026932878649892996) (lf 139646433132596) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1892455) (lf 16844505096) (lf 1892455) (lf 1892455)) (node (lf 3490133) (lf 16442572880) (lf 3490133) (lf 3490133))) (node (node (lf 88255274378863047984037892) (lf 109955995041832) (lf 999889283538616356) (lf 88255274378863047984037892)) (node (lf 121509793849541) (lf 8634112154473037873206) (lf 121509793849541) (lf 121509793849541)) (node (lf 111830139851395718072385586) (lf 1130494775867523092) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3441023) (lf 101166210138120) (lf 3441023) (lf 3441023)))) (node (node (node (lf 319495) (lf 981884783385329718) (lf 7453232280287582666764) (lf 319495)) (node (lf 3557187619) (lf 1144008871808237612) (lf 3557187619) (lf 3557187619)) (node (lf 16711950553) (lf 8412724209487914467392) (lf 16711950553) (lf 16711950553)) (node (lf 3260675) (lf 16442572832) (lf 3260675) (lf 3260675))) (node (node (lf 5436088337) (lf 1117015862219309152) (lf 81371243085844) (lf 5436088337)) (node (lf 1581121) (lf 12214255668) (lf 1581121) (lf 1581121)) (node (lf 17114587295) (lf 1117012562409111636) (lf 17114587295) (lf 17114587295)) (node (lf 3391789) (lf 12349038672) (lf 3391789) (lf 3391789))) (node (node (lf 120958896783508) (lf 7527172385566955733016) (lf 972870983906312224) (lf 120958896783508)) (node (lf 44535120453641) (lf 1144050653250650164) (lf 44535120453641) (lf 44535120453641)) (node (lf 15504023753) (lf 138001460477960) (lf 15504023753) (lf 15504023753)) (node (lf 3514795) (lf 81365337014280) (lf 3514795) (lf 3514795))) (node (node (lf 56628540203047) (lf 1053942375476805672) (lf 891803991053746214) (lf 56628540203047)) (node (lf 7449731147) (lf 125357748158536) (lf 7449731147) (lf 7449731147)) (node (lf 9224480056518695862450) (lf 16441933846) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 918817895927611416) (lf 12348686344) (lf 918817895927611416) (lf 918817895927611416)))) (node (node (node (lf 106507) (lf 15033491552) (lf 891789697402585100) (lf 106507)) (node (lf 11437512784544503578662) (lf 126455380754476) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 104576584825608357357961242) (lf 1035937872303784008) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3244301) (lf 137999715794980) (lf 3244301) (lf 3244301))) (node (node (lf 46732801155093) (lf 1143997876691861528) (lf 108863999754262) (lf 46732801155093)) (node (lf 13356277955) (lf 15301640244) (lf 13356277955) (lf 13356277955)) (node (lf 123709958095064) (lf 9371972930014716657754) (lf 123709958095064) (lf 123709958095064)) (node (lf 3350935) (lf 1130522266477199422) (lf 3350935) (lf 3350935))) (node (node (lf 14966579355) (lf 1053925882802634776) (lf 111056043720736) (lf 14966579355)) (node (lf 58829979639883) (lf 7527172402059630149686) (lf 58829979639883) (lf 58829979639883)) (node (lf 109412288167125515646877738) (lf 1103463281961631756) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3457387) (lf 90162369576968) (lf 3457387) (lf 3457387))) (node (node (lf 90068884478223274941366282) (lf 105558753935400) (lf 882809992917844030) (lf 90068884478223274941366282)) (node (lf 12396644407632368042000) (lf 15435874388) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2040055) (lf 138002265882646) (lf 2040055) (lf 2040055)) (node (lf 327691) (lf 108857020432392) (lf 327691) (lf 327691)))))))
set_option maxRecDepth 524288 in
private def p36818 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4eee3d78744931312cc31685cb0c5218ac2ea899b131212dc9dd8990a77b046472453bb88be10fa9dcc79f0f394ede34780b2a76b18ac4fa53b38bc617c430a8403093a1e6c21287398f5e1ce29d8c20f1d694ea631593a924f54ebe3158bd0a75b386471285d70b9618ac6ee829504f22dc29d5c2eb1c414ea615a8b70a74b022431593a4a74f05f416e53a5841a082c01780cb25ad4e8e01c803b1b36053c6e453a1823e046c6dc539f8f761ee495b539d9c3a15ec715537787c20f749bb539b81de4c129ccc17d02bd4e5e31482dd052e0b629cace5102d637fa9b5d36b1bba05a46f053939c8205ac6f6533fa67e4e4602f868d0d9202cc2cf81e6a71f07fc32cc0b30cb21b52369c7a70da54e36316862b1d7e4a5475e538b832e15140f353898f2e1b1a9c3c0eb0cb94e166f68dc31aa64e0e08d810ca7031adc9bfc7970ce54df602e810ea6f7047c0c453798c5a18ac1ef83e326ef3a7c94a8e9a8cbb017432e537381c603ac9b9537586020f3a9b9d3051c314dc606682dca6df18b4315936da52a3c7a964c5e904d64b24309536b82d605c470853698dd209aa9b3ce9f0a8a3c6a9b2c7a90cf94d8e316862b1c3238ac2a292951c51499e2df863324ce1e3a336c5e30cda4ada9b0c52f25ef16fc97b8762a6bf1ea436a535d80be4d4a99ec6870f4e19ea32ac0390cca01e40f1866f002a195438683468d870f7c1f18f1a8ccf1c5c05986670d21199636186cb0caa1994337871526794d6e34580b2a67b4cf403c535981660d1c34593578f2e1c429aac191041d4d4e0cb81e2a6a3151417c834aa69f00bc107534da52a3c929a5c69f02194d2603a800302194d1e9a180b2a6834d0405953458f2e1a7a9a1c69f0f2e1a2a9a0c68d267f4a3c086465d81661a2c32e869f02294cf60038346a67715ec6ff53398102020c70e53318f4e1a6a986c05d26194c8e02e803d01b6047c988c07501664b9e973866ea5eb1e1c3574eef8c56068410741cf839e49e477752e185be062293cc62905d60a2416a41cfa6623a2475781cf03e635f20e7c1cf26623a24757819300be4c8c0439279262218a412282271d9a020c11a933925ea0b7416c827305d60784363879725c21a2c06883d101654bd69889323044e3b3411a808300be18a40c08f4b25ca02cc345865d0d8e4ba413992f4a673398406d8d7ca5eb4bd416a5337848a18a42eb85cb266b0b7416c933385d60a42998d323045a4c42997c2df04e60b5297dd2fb0d854cb60b8810ca657092c14853298caa1a6c08753278f4e1b0a991c6370c6a4c8c992c17d02c14c8e122862925ea0b62990c7a90d5549e69888629017202ec12882d88e430e9c316862b0c524a541e08f291e323d0403083d505e60d5c3908f4b07d213842719278a63f1e9c386472187aa01840ba80b30d16198632e8711068919663d486888013050435586af0cb219843448721016600241c15311a6223bba98ec65526371acc0c5530981d6017498453198c520b6406882df07a206240599317a5ce1aca98ac6292627091416e52e18bae172c031829125c14c46314824505d60b64987c0b904b14c36075930b81664c2634593078cba1a7c087530582fa4b5a981c6a10f0e1b22980c6370c6a057a97fc10d00ea4bf634d92fb8f4e19ba97cc6b50d2b1ea434a52f78f761e3a97ac2eb1ddd4bce31592eb81164baa942c08d25094bc633286caa5df4a54222477b8f5e1dea976c6cb0166199434752eb8492082a0e7d2eb1cc1071e0e3801f039d4bae0b58e0ca5d3065c0f052e78f4e1a1a972c62d0c560f841ee92e39e524a5479a52e18c52031406382dca5bf06640f552dd8be24b0c32352db804200cc0e252d98bee191c336c7b90cda1eae3d58632a5af18b496ac08902994b4e1a08440a4b317c492c52d18baa172c1a983eb087d0b5e1f584fe85ab0b5c06582d4a59f033416c41a5834606942ef52a5855a12c495252cd884a1cfc30a866b8cd61e8a961c7b90cda4b0a965c099079d4ade2f892b6a5931e6c963c7af0dd119a63ce8669258b1c0c17052c38f321842960c6010bd60a6430f52bf833e00d2324c5f90c914af60c282e2a5771eec37952b989ea1ce43d78758a56f188c32446eb8dd60b8c3348702a56b1ee43dd86e6a56709b4943c633250e1baa958c4a90c7d4abe12e81d904fd1cee3cf873aa55b18a42fe864ca5571cdc3a1c7bb0e851e4e2df87470f3e1e4a954c79f0dd54a9e12b824f01a14a9604c8160a4d7174c2e2926aa5470ab431f52a18492082294fc4a9072a0f1a94ec4f525371e743cf875aa53317e415a827ea52f00740188336a4eb0c1c93a5295811a0f9c18383a4a52718a4155863ea5231c4c947c7870d414a3606180c900694a2e2f28535251318cc3b392878f3e1ec20cfc19d033e177a942c3e907494a0e25683caa50317342ec843e8e9b1e9c3a6527f895a0f3a93ec5eb0bfa187a93dc6290c5630b293cc34507ee1c3493bc7a70e5149d604683e70739110e2e5843e887b110c2e7843ca4e718cc17087ad0f5e1c02938c4b124df0abc31f526d8baa171c935c2ad24d312c431f52678f761eaa932c1a10411498e2f186130a5e49863cd87658f5e1d9292fc5d50b8e4976256863ea4b7126c23f52598c26191c92bc79924ab1eec3dc52538bc617d430a525183b207d2308c5e30c21) (ReplayFast.packedGroup 6 0x4dbc77b52e182ce37946f092e12781166e11a819701061a3436480b303ce166ca03540982d618b4044814d01c608d40cb8083021a1a6c35087a70f0e1acc34686c9031602cc0f384e30c5a18a41e8859b09c2501e9728f4aa74f18a412293a6a80b03ac0b8808304f2500e09f927b28034d1435653ff823e391236dc7530db54f760cd93dc8d6305cc04086b08e2f1bfc38b53fd82d238f237ec0870c56089c10546b1857a04fc37e87530d614fee99e80b28453013c11493f9833607129fbc689016549de05983fd24ee1a1a9fac0db1c794fce04588f0a7e34f6c17253eb81c209629eec62b0116088c10653d982364f729ebd38103111bce70386f2a78b03ac9dac11f27d14eae02d80d527554ebe1168160a757024403b92dfa6fe19fa93dc0eb021934ae23281348f3b18a430a46cf80c64b7a30ac17d048a0b622e1c08303f901b6339806d0e8a110c3ce81cb0bae172c2e180c5019605f414a855b03d9170e33993c300d912ee2f193c480db12ec6958673275649ec0448443276a18dc2eb85cb00da170c25a85f1275e0a540e888f10462053c09a84470c2a1b3c3d053ab8ce6110c03684b5052e4eac9d7c17d048a4e5a9d5c5d70b960a54777c6370c6a090c12c80b901c21ee696b80ef02c91e762eb85cb005e066498282948e8b18dc31a8053009e059225dc5c30c5612ec58146e98c6e18ac11886bb8482083a2e1c44300da19cc25a829b0c5630aa25dd3b5036e06cc0d781ad088601b433984b5052e17a493d805b011218dc2eb85cb0c5617c49e284bb0f321e7413487bb0f3e2f445408c1f0f721c0c17282e101b60ac40b682b7052a23c43a28231029e370a25dd3b50bd2110c339806d096a49ec9e2879d0f3e1c0c3cc87bb0f721e843c6871b0f361ebc37485f1036e06cc0d781ad052e016c04482730b8618b42eb85d30b961884315826d01f604d422386bb01b64ebc17082b102da0adc14a8c0d1122307c29e831306ee2f8c3a284bb01661a2c3cb869f11e237b4072938491e318ac9eb44bb897619141ec83e306d51d1631588910c5a303431081ff0daa1ea4344855b0166309425d859f0c891aee31582e517a112d62eb85cb02664e6c147406d80b619cc044844304e64ed431685d70b9618a431593ab05be4fac065816702fa05fc14a8eef27b201b43a28d0711e24fc408f8df51c1237b411b82c10dfa1d4c34786bb016612d40c653f180b6392472e8e41046e0b0437e87530d1e02cc1eb83dd07c24dbc728474582fa05fc3a28e4927df39749f6c6431cc11d160be817f023e1d146fa53eb8ce618ac9d0894aa7d3016c06d816b031204349f3d3450d6d4f963c386d8a7434b5c07793a11b664f760928de0a75719cc22185d70b9618a49d5828f052205f412582d8a7574f6470389890de519ce6a1867327564f729efc711068d4f7633984430bae172c3158ddd051e0a5c708811f12954eb602981991c63094c0e249898c3a0aa2339c673131238c46ee811f1c214c0639986ff0d0926264c4805b088609cc31482451c220b649f280db02ce377408f80771b6b19bc3d3869b0225262633993011b6a4ed431480731c62091416c81811c6638840988989055138c69808db50886175c2e593d902620a3a339ce31275a4f7433953ad8b9618a42ea824505b2060421f46739c6219cc9d653158db61d4c341467380b6090c9f293df0ce601dc0918ddc8ce719cc3cb872d1c5a38d41ec931507f94f9601c803d1b0e4f8e70a93e181c208b412c53df81ba38b29eec3691c594f6e9dc8702a7b318ac4a5530181f64c029ebc1a1048e083a9eac7530cc54f4e12181eaa7a3184c9e7c6330f361ebc3d653cd83124f2698386b68d9f1e3436781f4a78f1bb49b4c78d0d9d4b9e2ab84449cb302cc97380769c0f381c6f0812b1a7d381e09181211a8d1bce7038e59023e35d2221c4430de6377298ac4f31c211bce221927b262a1bcc07792d702fe1d1670486431c191bce2218db30c562dc493d85f9262a4ea49d793b518021bcc13a8df1160603fc4a5829d18561d14693c44702691d1669386150f3634fc3d781f326d11bce3158c01088636cc58184431a4e18ac5b8927b0bf24c549d493af04ba03fc1418df112961bcc14e87bb18561e649e48614888718ac5b8927b0bf218b4606931527524ebc15886210baa110c9e6829d160630ac2f48c01080612749e486150f361ebc3a293c708fd4f3631b82eea793111c31586350896141c60b52cd8bc6100c229849d259919ae335873ea5bf090c96f44438c56252c98a93a9275e0ac49da84431c22047c6a144438c56252c3168c0d24f618dc2ea93c901de4b5c0bf82ef08860a94231845f17c6305c03984b71af14f269e4862b129636e408f8d3aa79318ac581894b01fe30029dec2a505dd4c5631593151bea389476893cd1b924f249de894aa7933b449e681351da24f346e4846727920a829e6c62d0c56303493d85d501de4b5c0bf8f01096e110c60b813108be0a929e4ced10c562c0c2f48e4902324f244a55315a7964c529e4c62d0c56303493d85d5053a4f2461553c18c6e18d406580b9278209629e5c62905d60b529e4d3c50f321eec3dc92b7278f12cc25b844308c2305a9e2c5f10c254c5698a817d1c414f0e044862d029a18dc31a802f003a03bc0e293c1845a05929dfc55703e1)) (q (ReplayFast.packedGroup 6 0x32c05f820b2672059c02d806d1c3a065c7168e3507b215ec05993630d164e240f353af8b36059c08f8dbf01b608ec33b81f30566084c31b8635278a4ebc70a459b9b7e166a977c0eb27d136fe1598dbf25dd4dee1088e389b7f084c08f80db02ce016c13c8e2501d64f32159c2df056636fc9775329a65219ba983c0cb017e18ac0c88197276136fe109862904e60b5413c8e2501d6047c06d816700b636fc9e4818a9b7f084c314827305aa09e471280eb0306047c0b3805b021e1a6c3d3866f1b7e4c1c77f84311de60d7c77d530789e63bea6dfc6370c6a084c0b0862904e60b5413c8e25030612cc08f80db00b601dc01e8dbea5df047c109816700b63864973c08101d63a5e09f8e67a60e1ab271cc039012136d608f80db0426059c0f98677047a38d2159c2df042618dc31a81610b3636d404086370c6a084c0b0805b023e059c1598db49baf03ac09f4dbf81961bf49f08e851cce0604a028e709b6b047c06d821302ce032c6da8677046a1bf470e4db58426032c0f993e28b37084c08f816700b6386404082b381d6500a109c0cd019602fc316862b02fe166c6da82b304264fd47558e3d1b7e3a5c74693a5041e084401983a51d3e02149f786fd0f0e364c34080909b7302446c9421382fe4fcc6eb87451cfe084a3a2c62d0b9618ac2ea8083010a4bbc75f4213a7e605f40b3805b04263ad472080db1b721d140594db9a7e64d223a2cdb527e6390408f92e6842736d40be816700b6503c9bd93d9023e39246dc8237007202cc34387a70cf6024410882130e8a38e29bdc17d02ce016ca0792e701664dde11b935584723c12973c2b31b6a059c02d92e70d1536e66c5814f1b711d160cc874503894b9e3cb869f0225375e9f982b31b6a05fc0be81670172032c02d8f011cba3b2406d811f010608dc97380b30d0e1a2c3d387970cf61acc34f937b021a0b7c00180e51bae09640a78211012236b2973c17f0c5a18ac33e8f31252a3c941ea8f3c8cfb0f7c7a542b3856605fc139859b1d564fcc764813d00da033406580c5017e18b431581eb00660e947a5857b1e610ace6da859b02fa059c06680cb017e016c316862b25ce4fd47498e3d023e4d546df8e971d1a4e94107821100660e9474f808505661ea433e80910dfa364a159c6890d6a02cc15981889d2f166c9aa817d1d264fd409e806d02ce016c041823701661a2c3cb87111d2e4dd674f857b1d5d36fe01c803b1b26053c6df4e978b364d5406680bf00b618b43159295074a3a6c1788301068a0d6c74b53558c5a18ac9bb5349847e3b32973c27302fe032c06285cb0baa4b9c0f84db582fe3824a03817d1bea166c6f493f31bda08dc6f080db02ce016c04180b30d1e1d4c3c4813d00da033406580c5017e18b43158e0d0af637fc1d280331b6a4bfe29f81eca5cb13b41fe4db58c86169a6d9c0a10461166e0bf817d0bae172c31481d1052a36cc2cd8df51c1238343218b7493c7032c05f862b25d207849aa8e408cef016c33b87530d960784008800525fd166e6d9817f02ce032c05f805b0c56166c6da823b25ca278c72e811f0cee1d4c36592e903c24d54764467780b619dc3519348a5cb166c6da823b1b66059c065805b01b603546c5814f0dfa36e4720811b01ca4ba4981810c93c7166c6da823b1b66059c02d89e30f0e1a3436481e1001a02cc73fc3e525c9278e2cd8db51b6605f42eb85cb03a20a5431493ef27da278a6dacdb302fa059c02d93a31c92036c08f8db500e9166e09e806d02fa07cc9e0859b281a39c22cdc0cb278207cca078db302fa175c2e581d1052a04f4036817f02ce016c73f8083032e166c3c394190af64dd4a0a93e11d0950669f78e60a82f18b45b4537580b607cca07813d00da03340b3817f1b6605f42eb85cb03a20a5473f859b0f0e065c04180bf0c6a18b4315857b282a4dd47985415847636cc0b3805b0c5a18ac1f280b30d161e5c36381e70a8a4fbca09ce51252a393a9f7c6a102ce3a2602d811f022539fe31a86292822505431a86291d0a3a24a098e7ea78307cca078db302fa175c2e581d1052a0b7c9e093ef2822505c73382532749505e0bf86350c5250569ee8ec91d9a3b0ca09c5030c8613b45db54119c824f7471c540f81b6037472a53ef847636cc09e806d02fe059c02d859b0f0e1ae437d82c127de4dee0b3937aa78336cc09e806d02fe05f40b3805b1c9239c406d811f27ba3ad498bc59b0f0e1ae40c44db3827a01b40bf817d02ce016c6d982792782392478081f303aa036c08f8e7127ba3ad4041940d05be3c1477d83e509da02cc98b818ea81b4f7475a80cd019602fc31a862d0c564f84782857b1dee4dd61d09375074936ce0bf8e09280e05f46fa823b1bc2036c0b380cd019602fc02d862d0c56503405986870f4e19ec6d98d850072024c1d383a11bfe0eb470152e1842209626d9c17f1c12501c0be8df50476378406d816700b6032ca0680b30d0e1e9c359866f029e36cc01d812500ea07cc970540d810601fc6f6940b8dfa3612a03c62d0c560f741f08dff252a37f29e0c17d0196016c13c93a31c92036c08f80750cde19c43d387a90d0e1a6c33e93c1015208d475a93a50dfa08440488d9aa78305f4724811f02ce016c9e08dc901ca043a9e0c17d1c92036c0bf8f0102ce016c0a78d9b00fe02cc1ee83d707c2) (q (ReplayFast.packedGroup 6 0x18b43158e7f1e4a19f46da4e3d8c5a18ac9714df98c5a18ac7798f01252a11ec77b42bda71a11ec76441fd84260acc9f9933902ce016c71e81fd1c6a387415e8239016507f60fe82b327e618b43158df9181a4bb40c08eb51e0a3bc42bd8ef69bf307f40b3805b1bf206047388de51be937e671e821305664fcc99c816700b6060c0e78df9016608e472280eb1bd94c1e9aa8eb49c8b0acc9f9821302ce033405f805b0c5a18ac0c181cf047239046f68ec908f64d2c75f86a1074a1e1c17883010e260d141ad8eb89bf31a2c3cb869f0d0e1e9c35982b30426059c02d8629030649e47228df924ef047c0c4932f24f537e671e82b3019a032c06280bf0c5a18ac704847b1bfe0e9493b83011bf13bc610982b327e64ce471e816700b607f47828eb5047202cc06680cb018a02fc316862b074a49dc1808ef083fb0acc10993f3267238f40b3805b25fe02cc0fe82bd9c7a0acc10980cd0196031405f862d0c564d241d292770602389a0fec2b327e64c1c10982b327e64ce471e816700b64bfc05986890f521b54355813f0026004407581fd04220af41af8e02a69b0acc9f99307a60e39029a5c05b023e043a15ec21305664fcc99c8e3d02ce016c97f80b30d1a1e1c37d868b0f2e1c4405c80cb018a0d1c29f81f104b209cc16f82bca6930acc9f98213265301b498bd39d1c690e262bd8388a60f084c15993f31c3a059c02d8de51bd94bfe11b9348a5db0d04973c5cb0baa111293bc68b0f2e1c44178803300b60d6c97f83469c9309cc0f54e3d8426059c02d83e31c6a39846f28e0c9c2313b493b4381846e004c00a8145070208026f2c11f25cd377633383489b6b4a547984d858402004409f4d2f8f2e4d2a4f1c11f24f51b0e3618f2907b63cd237cc68701651b662ad81c68d0713b45e545798af208f411f8e928af33abc11d8f048ae74d3479844798cde278a23ac62d0c4218a4315864318220b0c616847b08f211d42bc85731d3e34bc13d827524cd0afe2bd8c0c85670afc159821302ce032c05f805b0c5637746f48e0901021a0ca0386d91bda083c019819b1bca07cc706823d0df21bcc06a940a8df3033406285cb0baa14fc2a28dfd06a60dd421f46f3a5da078a36cc2b31c1a0acc6f48235057e3824a0382131bba02040b3805b0db237fc23d857b1bc2036c05986890f521aac38f83890283004c0a046d9842637740408167019a02fc02d862d0c564a541d28dfd05e20c042a28df906b60d1c38887970d1602cc06d8de0857f0acc2eb85cb0c5218ac0c082951bd20afc70686d903b22dd42cc8b708db30acc6f482bf042637740c08df503e637949ee8ded0d06020411d8de101b6059c02d86290df21b643798c288df3383431685d30b9618ac1008c250daa15643d492950d1237fc1ef80b28de70acc6f482bf1c1a084c6ee81811bea07cc6f293dd1bda020411d8de101b6059c06680bf00b618b4315857b0b3a37fc0599295074a1a2c7018dfd05e21e5c1af93de8db318b42e985cb0c5638342ac857b252a37fa15fc2b31bd206046fa8de10bae172c14a82bf2752166c706868304263774040823b01b6059c02d86d90d961d4c34780b306fe0f641f1936f1bfd1b6611d862903c20ad44fc42bf856637a434182131bba02040c08df50476378406d816700b618b431582bf03c638342a28dfd252a37fc1ef80b30d0e1a243d387a90cf61b5436c8ded0af60802341c0cb017e18ac0c88197041e37b215fc2b31bc2036c1098ddd010237a40c08df50476059c02d86cb0ea61a3c05986c70f2e1be436b86830db237b40cb82bf0402167470646d9842637740408de101b6032c05f862b04161bf41088e391b091966316862b07be0f8ca0942b3856636d432c86f30bae172c1588295047609e471e86d90426384271ec2131c2207cc13c823b02ce18a4040940f2822065c5ba82bd0df61e1c9c88e608de70acc72482b31ce239746da82131c2238f437992ef85d6391271ec2131c2203ac040816703e63914a0892ef2795196615982130cb239c471e8e109ce306047244e3d81d6020432c82df1b6a0acc0b386291cba38f40f98e7105aa5044977c273281e08d473083e50cb939c60b380b90196016c9838e7104b24f749f0940d04223ad46cd8f05046a03541f2938e9c7b0acc32c82df0de639224f1c35306aa01e23c8c7af0f2216fa379cdb5056618a416a82730db208f473046d980b603ac0b389e30d961d4c35181148cb30b7c6da82b30426175c2e582b104f20a5471e8e110db22744040823b02ce02e4065805b03e63a1412c93dd27c208447648dad1e963cf40cb80d507b219640fe46d9810209e411d81670172032c02d92ef0de649ec35087870d921b644f181f328220964984c197042207f2977c0eb010210c47278e5502ce03741ea865c9c7b0ac410984b3030536d61598e3c8b3718b43149417056a3042159c2b30b3636d4977827327963a42977c2b30b3636d49b993b49b6b36d41398181023e036c109816700b64f2c7108eeb01d64bbc73693291b7d4bbe1098e210102047c06d816700b64f747599309046a02cc1eb83dd07c24dbc76d4db58302047c06d821302ce016c9e2806d1b6a38549ee93171c3936fe02d81f3007a01d22cdc2b3023e084c6df859b25de38922cdcdbf0b360acc08f80db04764ebc97782130c56) (ReplayFast.packedGroup 6 0x90c06880e124fd39c6087808d0c5a18ac10983e9074a0c0494a82f106fe08dc040817300b602cc34587970e2211d46d6c2c31bf911d602d8475068a0d6c788410f82e6084c040805b021e36b47388f1b086237fc79780eb02463a5a738c10f07be0f4c7a04dad86821b0a087c37f046e05cc109808100b602cc344868b0f521e5c35586d50d3e36b47388d851e3637fc0758431021e048c7974e719b5a0dfc11b808102e6016c059868b0f2e1a7c1098e3980b63ca4706843101d6043c0918f46858705cc04082c29b730fac7944dad86fe08dc040817300b602cc34587970e221a243d486d50d5636b46c28de51b720d126f2c35f1e5936e635580811b71361611b8173010236126dcc013027d36b679a837f046e02040b9805b01661a2c3cb87110d121ea436a86ab07023d0423ac05b1b590dfe109862d0c560dfc04683e9074a00cc23a86bb06f64e341ea8ec288eb18b41f4808d0c560e9401986bb0c5a18a40fe83e909c2138c046862b074a0c0417883a1074e0dec9c68eb91b720d6c38687a70e520fdc761437f842607f41bf8d8f0d850dfe1bf823f02e6084c040805b01661a2c3cb87110d3e11d49f98ebf1bca3af46f680eb0862043c0918ec69bcb4fcc17c8db980b63b0c6d6c35f068911d61bf823f02e61bcc23a48f180b63a6c6f480eb0862043c0918ea68de7022c040805b0166084c0fe862b04824f7437e820b041e08440c886f311e2363e31a862d0c520fac27089e38862141a478c6870f4e19ec0408e771b4200f404846f38102016c05986870f4e19ec478803d1b72016c2a281f30de523c634387a70cf6020471c8d8e88eb08fc040817308e91a3e02d935086ff0ac42eb85cb1d9a3cd404588f11d5e1a3c1bf82951c1a4ea40758279276a3982347cecd011623c475782b10af205cc04082c31c1919f613c867688eb3a346f682c381d609e432e421388ea36b410982c30cfa3c02161ce71010205cc315862d252a3a147a58f2507c608e402d80b30d0e1e9c34587970e221a3c031868d0f0e1bec34487a90daa1ca41218f3d13c6379429f81ed03e2064413982010b320b0a4f1c08d0c5a18ac1788e7a8d1f3d2c79283e300b63aac2a28348842711d47a5862b0c5a36b494a8f2507c6020476489e30d1e3c040b9821293c711d4764824113c53a16315862d252a3a1479242138c5618b494a8f25011a09041098e8586be3cf26d6c4751b5a39c606e8f3c8dfb090437e4dad88ea3cc46d68f0108ea19f60fe8629048a19f416c468f810207f402d86290c56022c47882491d56083c16e823d0322066c1398e8503e6078436587530d1e39c40594dad88ea3d2c1ef808100b605cc11f80b30d121ea435586d51b5a4fcc7648d858af636126d6c4751e960f7c040817300b608fc05986890f521b547558dad1d9215ec0cb82009b5b11d47a583df010205cc02d823f0166022c34387a70cf611d4040862b04821bf4105937b1b594b9e05986870f4e1ca434587970e220234316862b06be0fe41d3834505e20e8a76bcef305b20bac76b4f059d263c1416c52e386024b2a23ac62b0c5a11d494a92e69e0b0bac7484eeb839e3c1273dc3a31bf30e9c1fc49e381aa037476186fd1b511b1e01c80948cb302cc34784798ea61e242d3447588f639fc0ba808100b63cb406e8479046602cc34687870df6090475f8475048a3bda23ac24308f611d479a447988f63cb406e8f351cfe05d404081fd00b618a436384791d7e08e4059868b0f2e1a7c6fc8ef705ba09cc32c89e31ca137e679a86431e5a18d431485031ca213b460d447980b618ac04588f1041e3a7c01280330322066c11e8e7b016607cc01e86870de61e9c29f847926cd1b1e23d8f2d01ba3cd473f8175010207f402d862901920fb41a086c71d7e08e4059868d0f0e1bec7758df924ef0b641758eda9dd711ec79a823902ea190c1618273277e11d60ba823908e91b1e061847b1e6a39fc0ba808103fa016c314862b11e2083c74f8191033608f473d80b303e61a2c3cb86c703c209cc16e865904f23bda738c1691cb9375e1e9805b05f2375a6f2c05b1baf0d7c1a3467d85d63baa109c05b0c5623c41078eab033608ec1098e84857b1e9c39483f88567016c1af8348842702cc0f9803d0d164dfc03c41fda81e084c316862b03fa0acc714929526910ace15e821305664fcc99c816700b618b4314862b0cfa06047788dd7252a050c35587a90d1202cc7278c11181a37942ce8e608cfb0acc9f9867d1de2073c11c8e67a4f23aca33ec2b303fa19f415e821327e64ce40b3805b01661a243d486ab2672059c0a146918d2202ca32cce0908f637fa15ec2b302ce18b431582bd03023bc47388dd7252a393c6f286589c9f38341ef8dfe9bcb016c6f24dd783fa084c15993f32672059c02d8e4f1bfa375c075811f1ccd3bc69bb93f325fe3ad2738c1fd04260acc9f9933902ce016c316862b01661a243d486ab0daa375c94a934d027e00440758201267638326ebcdd71bf9196632c8e609c8b4bfc98342bd83fa084c15993f32672059c02d8629057a19f40c181cf047202cc343868b0f4e1e5c359869f1c8a382493b8e5c9c8b0acc9f981fd057a084c0c181cf047219f499c81670c5a18ac23d8e71252a39447228dfe9ce307f410982b327e64ce40b38e4f1bfa391608f930c8cfb)))) (q (q (ReplayFast.packedGroup 6 0x4d3c0a642bf82ee05ec70442bd81660af4343414180b602143338dd6821f043c0a080db0711043e0fe810f0282035406e862d0ba6172c314862b1df63d0423a859b181a304479e857b0b323cb4605929507d216742ac41438c5a18ac2b9414183fa05049f98143070e1aac73f810f03fa0afc6c78f1e8d570e1c1e883db07c2167631686291e7a3cb473d84e08b3718b43148e76857f18b43158f251d923d2c94a82bf1e61050e0a0824327e607f4314814305ba49e47288273039e020402d8eb3047202cc34587970d3e37c49ff927a8287050c0b981711be9050e0a093f31c8a050a0a0c1fd0bae172c3148d9302810e260fe8629048a4bbc16c4213846a4ba20a0c1411df6050408781fd0c5a175c2e586290c5605cc75183d10426138427183891e3e4a5421882951c9e166c355937904f22ebc2ce8baa8d5738e47a3869b1c0e39843d38e7087130f8c7a042138c5a18ac73f8f4b07c60f7c6da8e96832304ac0c541438102016c05986890f521aac087814282830e1c0a08e93032202040fe805b0c5a18a41c484e109c615e4612835f0de6084a1c4c10f01020fac1f48ef31dd63bdc2a282f91bae0e2438786618f521c7a0a0c141070f0f541ec83d31c7905060c881fd0c6a18b4314814109c215e44f183868737022c12080d0870f02040b9805b01661a2c3cb8711042636b474d4381811a0e82109c05b06be0e6a0a0c1730322020402d83eb07d215e4059868b0f2e1c440a08e9b0cc23a7a0a0c08102e6016c05986890f521c7c36a86870f4e19ec1f483eb019e030c087862b02820d7c6dc8f1b1bba0e1c1c1857b000e36820a0c08102e6016c05986890f521c7c36a86ab0d0e1e9c33783eb07d2043c0a08f1b1bba0e041c14141810205cc02d80b30d161e5c38886890f521aac08781408323043c040805b0c5a18ac1098eab1d463c047798175252a3bdc2bc8eeb01661a243d486ab0e3e06441c44eab8c5a18ac1eb83d30ae53a8e2bc808102e6016c7514ea7848218ac045820b1b370954068438987120e0c75a83ad0dfa366a751c0b30d121ea43558173021e02040a14e978c5a18a47928f291cef190c6084da19d7a1bf41058da1042202526eec23b017a030c04083a707520eb47848da10dfa014475e930901450e060b9808100b6001c1c080791d7a07cc9ee8e7687370d041a2834905e20be473393671e69084e1af83d50102016c1098f011d2605d477585790a8a3772109c3d50102016c0b9857901661a2c3cb87110d121ea4355817306be0f54087808100b605060a083448323043c0408140821f503c087839b0c5a084c31481fd0322138431a89e31e3d39c6359818e9cab07f499b4d8ba63a1a6a087c10f0322084c316862903fa13841cd8e551dd60f649f980810c6a090c6c582dd04e6394428384311d7a37f411c93869b17043c72a8eeb07b23bc46c54e5583fa043c77583d9266e15e46c54d93848a4cd26c5c39b0426043c040805b184b3bcc2188df51dfe03ac0b8812326150e6e1a0862d042618a40fe819109c2043c040805b073639ec6128eeb0d86362c11c8e5101663cb42bd8d929ca304f49b54d9385f2090c031805b0d121a2c3d487970e3e1c441c2834506960e9c1aa835b0a7e07b400f8033066e3c426c5d3f31d8530961cd824303fa18b410986290322138473d93f3021e02041ea8eeb184a3bdc75f82dd047239441398169270e37fa1cdc191021e020402d8eeb07c60e6c6c98d8b0e221e5c34580b302d239526c5c3e30682016c6c582f105f2399c9b38de50691399e316862b1b5302341d24d93847a3a8a6c5c3e300b60d2c2a28ea28737043c0c88eeb07c618b4109862903fa1384271808100b60d7c612839b1b1615146c9823927fa02ca6c5c05b0322084c316862903fa1384271810f1dd60d7c6c54d93868218b431593670a8a02341d28e8d00661aea6c5c3e30de60d221cdc3e3068218b431586870d161e9c3cb87290e220fdc1a28349074e0bc41cd9366984b0d7c08781911dd60f8c31682130c5207f427084e300b60be41a286f38e1a1e9c347c72907f906460fe8629019e043c10983eb1dae07f431480cf021e064477d82d905d63b82330c35f00b630920c8c10f04260fa437981911dee49e476d41918de6043c775868f04720d7c1e880cf0192020402d82f90af6362c0f681910402198436b4d8b8c560d7c2b18be2984b0be41a246f3821e084c34783e9019e07f431486f324ee3bda379c2130b960fac2e98559021e3bac06781fd0c5218ac2bd8c250a8a3c12347c10f0d1e4fcc7338eb48d1f043c1098eeb07d20fac1e880cf018602040fe805b0ba6172c2ac8da91b261bcc37e8e8d047a1a3c9c986668de71bcc0b48d8a9b2718d404783ad0796364a6d4c6290c563afc77b820b04a60b626c9c6290c562fcc5fb8d858b322fc2379c10f1dd60f446cb8d93047a1bca478c2790af62dc2087d40f021d1c86031824301a111d66d486fd1d850dfe35586d51b09043e087847506fe18ac316929506f638f41ec8f1e86ff11d4087837f046e0f8c046862d0c56084c1f481fd0742020409e86370c6a1c840b044758c5a084c31481fd021e0fa4270808d0c560e9418082f106fe08dc0b9808100b602cc34587970e221a7c23a8e711cf623c2742c36507ed39ee046862d0c560e9418080270742) (ReplayFast.packedGroup 6 0x4f7437e8241041e08446a58d33005e035c021827525ae0df40bf8baf0c8635e20e7c1fd27e6073c194847503fa4fcc99c837e869f0d3c220437f82e64fcc722806d0c5635f46a983df0af6223c1bf85798f521a240a180b2896b02cc34687870ea212f223ac06d1ad50e9634680b28743039c09f438980da350a0fec32900da35ac31b863504f607f21c3c05f28090ca60368d5e84f71bf40b04275a7f602520fec1fb0bae172c14a806d0c56353c69f88f11af907ee0368d52839f4c5c339414380da351c06f8d6e80db18a40fe814303f609ec12582d905ba0b7c139806d26d609d41f4859c80db050c13d93f300da073a087c7870d3101b60fd810f00da4e4c2bd939484eb18b404481fd029a038c0fd8275276a05e472e42759bc205bc70441fb828607eca07827b03fa18a412582dd04e60b6416f93f3011a18b4194814d04ea038c3798239039d07eea07814304f607f4314824b05ba0a249f983870c5a11d404481fd029a038c0a1862905ba09cc16c82df021e01b49d084b50de607ec1298904870f09ec19482758c5a02240fe814d01c600bc0a1862904960b7413982d905be4fcc031805b0b3a4e8437980bd07a2020c98c80b304ea3782194c14304f607f4314824b05ba0a240878e20857f1e7499993a684f739540a1427580b61a2c3cb869f1c9204320a1c10f00da07f402d862d0c56050c7128df51dd602240a693a3006203bc6e4811b04ea020c11c857b1dee4a541d28ef307a20fa4a078efb1e020d7c0bc8e5884eb050c1c382411d69050e0fe86350c5a18ac1c4814327e6090c2ce8475011a0e841d292e30e41050e1c4810f03fa18b431582750286023494a83a51c5200c40a6414384ea15e41c4810f00da07f402d862d0bae172c13d8089029a167414a80230062038c077824102860ca4310857b1d3e3c6c6ff8dd3032e10c413c803b02363cbc088869b0d421e9c3c386930d92040c0f3841f0a7e0afc78646219d7e37b40bb86208653016c7068ddb1d9a3abc794817704f200ec08d819708621aac7a3869b0d421e9c3c386930d92040c0f3841f0a7e3c6415fc37306a5050e1208629057e0ca431081431d3e37fc321827916e91886316808903fa053407780e3021e01b402d808507be15ec7468dc31bda046c13c810d0d421e1c34680b301b63902194c2bf0c5a02240fe814d01de038c02d8ecd1e961aac0418e7f0d421e1c3468655016509ee08781fd1c5211d40328ea684eb15e41c4810f03fa016c316862b0d0e0dec04683a1074a0e9c019803105e20c0496b8e271c6a38649b1803f06b60f8c1a5870d0e1e1c543d387a90ea61c2432b86cb06520c9c35d810f00da16342868d2900b6188499c8e1d032e4d4c9c5801703e609ec13a840526c11a1e1c4862d0c5207f497684e1068215e4087806d0b961754343859d08820904230845d281e4e84361893d06be37942bd8ec28d8707f49d0810f00da016c7068ecd1d5e398413c94088d0f0d04361810f00b638d470c8e2b08ea151417c93dd0696385438a819303e61d4c36581e28cab036c730459d8c6e18d4316859c88eb043c994438988ea195415f838927e64bfc06493f30d0e18b406181fd029a00bc07183d127a609cca078e031d86020c32e46f39bda4ed47204687821e38b21c4c10f08ea195415f80cf018607f4316862b0af24bb4716814d005e038c077820f26da503c1c44655819e030c087806d03fa18b43158f4107d238b4796814d0af600bc1078ec288eb0f4406780c9018607f402d862d0c56037432a8475057e1bcc9f992ff0d0e053401780e301de07b4388837b252a4e346fe8dcf0106046c05993d30d1609cc69747118aae0fb2379c65508ea0afc2bc86f288eb033c061810f00da07f46dc8d8f07d211d42bd8f1a8de703741e880cf018607f402d862d0c561a1c0a6802f01c603bc107838906f64a549c68e9b1bfa373c041827902364d021c4c3d1021e01b402d8389010602cc34587970d3e1aac2bd8e9f1bfe1bcc6e946ab80b638346ed86f31d5d0e261e880cf0186016c1c48e8d1bda021413c80b326864e12343c0dd07a2033c061810f00da016c316862b1c5238d494a939d1c564f7437e820b010a38546c38211016600f41d6933d0129195606780c90186043c03681fd0c5a18ac32a814d005e03bc10792ff0d0e07b429f92ed07d21aac1af80dd07a2033c061805b02820e246ff8dd3010600ec08d8e588d0f033c31580c30c5a07f40a6802f041e03bc071810f00da175c2e5829525da0fa434386ab82ee38346ff857b1bd91a1e97f80dd07a2043c036805b0d561a1c04180b30d161e5c34f937500b615147068ddb0de709e49c146ab8682172c2e9855901ba0f4406780c300b618a40a08f351d3e0e246ff8dd3032e020c13c811b267e2f02343cecd0a8a3a3232ac0dd07a2043c036805b1c6a08fc32a93f326724e741f482bf25cd19560878e35047e0d7c06e83d100da38642a28655273a0fa43434655821e016c9ee86fd1c2a361c0f986548d0f043c71a8e190a8a0d042e585d30ab208fc06e83d100b618a415f8e330c8623bc333c0b30d161e5c38882b28b3b02240a6802301de166e06880e102c915ce98f866e870f043c0fe862d0c56389475a8089070d11d608781fd0c5a18ac71483871d790e2608781fd0c5a18ac7158ebf070f)) (q (ReplayFast.packedGroup 6 0x123a713c6050c9938960bb82790219388620484a70982123a04ac0d9008a0ed404a45798a4a15e270ac22f0c7d383625880a29c13181c3254e07899613fa184c30b0612177a701c4ad078d0dfe13c837f26060782182c305066d0afe0cb82be9bff0abc12c4dfd880611f26fac1931b7e4bec0f04df186e60d4a6f6c2ed0c7d37a601c8365076a01dc6f2d2df012537861b480771bbb19e438483fc9bb704d423382a09ba7126c3654dcf87b20af26e4c18105a5370e30e846e9b7314742c54db585e60d126d6c2af046136860c5809326ca1ad26c9c3050675363e28b858a9b0f1a5c33f47af807203543d74d7d876a024a6bcc033039535d61358d6fa58e1c041704d6b89e6062a6b3d37d1ac74a3c32f47b38f6619ba6afc2730541356e01983389aa719d435c818a9a9f4f9c9be4d4b883e040a6a3c6f92635350e9be9401028934fe37d85a4821f043c32f4d3b804a0712699d37f00f134be17f83529a53198c3734c258c0a192a5d7c17101d64df25d5c0410121278e17f8373067523c6947937c91df4a24299488f8a760cea3ddc74308f91ede271846e831303ac0b4867f0d024d1435c810d031209cc16f82d28f6b05a401d86728f674cc43b447b185fe0cea3d7c091262a07fa3d6c67f0f534d149be47a7a5fa01d2182c3050606177a3cfc07525fa1b0a3cec3d907f11e5e30284cb0c951e56379875109e91e3e201831d08451e36362878ba6ca0242364c6c9251e04523c4c11f0d850a4e306829485170a2c2e8829280130214004427580fe09d20a0c3db0281199603086648f0f05ac99142bf846e0afa3c1c0dd1d091dfe1eb92e48e8b12cc3a242c384760b0a3bcc061271519b6311866c8eeb01fc9d5477380ca4b423b7c62324b105360b5814c8ed305ac9a546c780fe1b1a3b3c05303891d7e31192dc8c93188c324407980b601e203ac05b00e901de02d807680f7016c03d45818c4a16022bfc6250afd15f6312857c88fb189c23e45318bca14c2299c5e50a6504fe040813e83c3017c0f0409580fe02520ffc08303fd05160408144868f01841a3409180fe02421c2c08507090d160308344869701841a5434980c20d220f2c05f03c9079e02f81e683c7017c0f1411580ba0452088c05d0221044e02e8112821b01740864383810a0e0a049c07f012509be2f4826e84db17a413642718bd209c2213c5e7084d10ae2f3842a8853179c21444258bce1092135c5e904d5080604182008c27178c30946458c461912240c627090111fe313847e8ebb189c92d46178bc6185a211c5e70845191e31186468a6b179429a452d8bca14b2297c5e50a5d194631486508eab1e7c3b947198f3e1c6237bc79f0ded1d4e3cf87668dc71ebc37147258f5e1c9236fc7af0dbd196e3cb865a8d2f1e5c34b46f98f4e1be2329c7a70ca51c1e3d387828e0b1c1c38246f18e0e1bc2372c7070dc91b4638386d08ea31d7c3ae474b8ebe1d2a39fc75f0e7d1c763af871c8e6b1e343bf47338f1a1dd2393c78d0e4d1c6e3c6871a8e3f1e343b446638f76198a388c7bb0ef11c363dd876e8dff1bfc3c5470b8dfe1d52384c6ff0e651bf637f870a8df71d4c3c444078f0e101a35cc7870d71195e3d486568d831ea436046338f6e18ca379c7b50c651b8e3d686328dab1ecc31946cb8f6218ca2dfc7950b7d198e3c785be880f1cd420340178cc6005a32fc65f002d196e32d80168caf195c00b46538ca6005a339c0db00b619ca109c05f04251b0e075805d26590e860b483a08d77018c9e946af81164a821cec08d0739028e04380a283d7018c0f5439f811a0e7a1d1c08d0745161e315858683df018c0f741ed80c607b20f8c06303e1083e045820e8413022c104420b8116082a355c08b24c90836045820c8c9b18a4326464b8c52192a327c6290c9d12463168490892718b424944958c5a1252247c62d091d0d4e03283528a7b17b429e45898c5616222c5c62b0b15161631585848c3f17ac30f44978c5a125a0a1c37b02851aa60368d788d4301b46ba469f80da35ba34dc06d1acd1a660368d628d2701b46a7468d80da352a345c06d1a8d1a260368d3e8d0f01b469d4673a7ae01d22ebc21103890e8604083a08af3148c01a415d8f1a1b8a0adc15d0c7a056a15fc08302e60afc09f437f82e6017c13c927a857f0afc10042c189c2102424a42bfa7ca1aba0a1c0b30bae172c15f814304f702cc9e586548287050c2e585d70521050e31b863504f6050c05982450c520bac16c818101724dac1bf808500da353c6bc8d5307ba08d40cb8259042207fc2bc86d4828718dc31a827b028507f63d386a8828701b40a141cf802e4f54365414d81ca046408640b38652073c09e80b3088607f49f9806d1ad6050e6a9857b1af902ce0fe81cf00da35ac6be806d27e6354c2bd83df046e34fc02e8d4702da02141218d6f028602cc34487a90daa1c7c0a68eef042207fc00a8195070a352c1d693e11a65053634687870df61a243d48657046e01b469f805d1a8e05b40428273011218b416f82c10c8635e40bf8d8f029a4f0c6b380e301de352c17c8d3b032a011c00b465580da356a0fec329039e175c2e5829503f918860db92628b3b15b4150437f80ba017c6f441fd827a110c044806d0c5a18a43158d4f1ad6351c69f805f047602140b682791afa0f7c2bd8d53274a) (q (ReplayFast.packedGroup 6 0x424a84fd09f0236439a364c6c903cd505e011801902153cd6406818510051d5e79a8756a82b0ad4324941385c21f0638287c09e7b0abc79e5411915e1f740c2889ea81f047c0929096a80f1874a03540d83b21faa424c4b1066d20be11182589037212440d81b3036e20baa05c4ab0c7d501e2319406a813019487f8fdb023e4592a03c06500c6009c00c80250ace0cec0e59215239e3f7c907919d06b607cc4025405900a500e42d81d9116550068808fdf023e459a9ffc019004a072a9fec56703954fee03182c905154d5631d9354800f19d4389835f068a001c03b46658cca078a9fac19327df08f40f14d339a661cb29f6d28d06a54fa62ab9318a7cf0f049f2c30107394f8e303864c8913122496a4723870a168c37d8722a76f01740bc93b6a7bf102c18785dea7bb08d40f353db89520e342694d4382e203ac08c8d42a7b307fc36e86ff0b454de69bc85a29c7b0abc0b08e3d27af03bc96a4849a7ae203c0d98848a7af06e40da87f4a7ab018c0f6802b01a14f4e3cd87650a594f36301864aa79718342ef53af8b264eba786c3211e1a109c2dc85bd0a664e2c1364f0d8e7a1d0438f86f11e194f262dd826ea78b0c849e1c50d0a594f06306882b27614dbe2d785b126dd4efe2578502a76310242478f1908894ebe18f852ca75716e420c8532a7530e541e643bd8daa1c9c1de53a78c1a10ea9d1c49b096e11f29cec595036a08826dcc08d011636e290dd2131fca0d6c90d53838eda1b440fa537b84a6200242cc6cb103f4aa41354801900222642f18859104a4dec99f88812706207c3cd86e3110f18949a78892903f128443b4801904a216440f801b00564e742b0888d0ace221c0e48801036a07648c552678bf6143c93353a18c0619329cfc1b50a6940e6231933aa06b4e7c81c83a920694e7e1d683af22214e76060802b03d54e5622f933aa72712b49bb53918b7e4e1639f8422a327021c014801b0112042c0b1482d89620f2a415c465087d207e8c98899270a094c40f482784da1bc43d28610903f207c2fa82ad267e20b441384a1089618443cd8739010e02240b0815b095603ec9b9882aa71f021c00d808b0056072c118538d8a5e4e2e38f86eca70f09741365385a326226442c933f11024e0c3cd938510ed4cfe156933ea70b1ce4156937b0bc6128422586e3010e022431385b510fa109425580fb02c54e0e2fa8612a6f7023404585910b2a224c6c78886a6f31bec9db5377811a021c1e553678a1a14ba8c9c29d26cd46268c990ed04f246229bac44d26e7100c212536f884a4db6136936b8de21d029b3c0870052006c044810b02b54d8e00d802b03894d8601c8074a5270aac043801b011600ac94993559c8a08c29a9c29d26754d4636a871f0a59213e118801b0056072a24bc08d0112102426a8496903b20742c8884ea69f02340458588a65f1bc4997525985f249629a6c49b0806109439f87a324a54d2e25b847ea693102424a5347807201dc96f86c6a6870ab4177533f810e02242578160a67b02240ad533b8bfe187a99ccf0108454cde2f186110f364cd63b286e30b6614ba999c5ff08ce187a997c7a50c254cb612381a103d94ca697e810ca647090c98c531d80a2028a507ca25142a0c7c50752d98c4616442cc92d8a637069c0d485dea63306640f6465380be064c3294df185fe37c274dc39f1b5212a474d5317810a0f7437c53158246044a985c0e1044e028a984c5f70c8d4c1e120822303360822981d39f0f314bfe9308612a5df143429952ed875a0ea481152e9863e0df49204e339c660d12973d02b0246404a972c29f0c3d4b8e032843ca5bb00e41d68092a5a3014c08552a1848a09626a5c0491a9549ee2bd85a4a4f3022c12480d0a4ef1a5c081526581ca03ac80a525b848a0b4a07ac0f525a9496632b86708f171e2c338514380ba4c2a885c0570a76072a78cc3e71e31426e84c909b08624252872c16b21c74d1c089507d82fa3d2e12482d29d4f128475384f49e8f03840514f41a5521c0a79ec4b10142059279ad2550c893cc60ec91c69e5f142c2974f2d8e1a1d8a794c50b26c13c962358f1f895e140278dc5eb0c7d3c6618383529e231d4c3be4f0d84de0cfe2dd8532866b0cd4010833e9e1301441e08301066d3c1612e86f104d53c0639f86f29dff12dc24d84f69df71e6c7594e858b1a3a1277bc7390eca14b42dc84228777129419183ba9de718ac31f4ef18c1a1112777c4b30c890a0612e82b505013bae36a87350afd3b6e26084909daf1d1c766d3b90c253b1e306828e9d87145c2c24ebd89520e542474eb98e7e1e8c3084eb58e8e1cec2124eb38be21842757c24905b13aae3cd86109d4f1d643ad8739277210942d786109d47146c28c80349d3f112c21280fb02c93a6e20484909b3709346cd4e77893a39da74bd3db05c53a4e098815e9d1b18cc2d586109d0b02140418e7a9cff4f3c3084e7b8a1a15fa73bc403090139c600e81c4801305a4075847b0011398631e83c69cbb12a424a4e59870236a4180927e9cab014c0e54e519caa05c47284e559caa438c0bc91429cab05dc0b9817b21c939460ba8173221515ce1a3857300f1393e020805d01ae02440a68e49a66219ea722c5ed0395390628e85849c7b12bc0b24e39807e0d6c1a38e338ae601da716d0850a8a41f2269c4d30812) (ReplayFast.packedGroup 6 0x3949be869d0d2a4c8494780c500c6016401180a90cbe04142a38d4325aa3e4a082c047101206bc08245478806108c39b8743074211fa0ebc0e526fa4a3c12d854303ae450a0efc8cb11da0d2c30b82f90f321d0c6fe88d483af08ec02c834303be075c0ed865f0ff2011c1428fb48a87021404087cf0f921f2c73b85430a8e179c31384030f250b9e3b0846f022e009c00c833b0bda0cdc354806500c6200c7f18fcd1f1a3eac258863f05ce3fbc3e2860d052a177422242e7818e031417382d890071d840138019067617b419b86a90192031c06284e1095218fc40182ad05b1200e23781171006018c02c8fbf1f061f1c7eb939f02ee09e4871480381920314270842d08de009c00c83370262200c2458f0902b5200e2548e5d02a60f2a32cc02700320d5419d855b0bda0cdc1af835d07e20fd435487610192031403192491f163f2c7f0865921b6138430684a90c7e200ca0dc0c7018a507232cc0631f963e2c320941b11961f3c47686590c2e05ac3d18751002919660318fcb00b24044a0d823d0cb1200ea0d88031fd9507617382da8f8b016413c823b0f8a4392354c0c9018a18a431684e10d51501e3cd93fda58e09aa7eec1b90b2a14d26c3c0931b0e040a3e3c07f010a1f1c7aa83c11fb94e7e11e8fe48feb1874011801908ce3db43f2457390c63f6a00ac4a109ed001600a80050ae51d863b0861d0fe9463e1d3833c8ec31d84011801927fa042a46bc595273d11b6236810a8ec31fd446b8467231e1fd43b0846300ca009c00c87dd06be0d942b3833b2415235e3fa8463231e235ca01c1330fb9235e8c7802700324ff43f085670676235c3f353fd88ce1fd28c7c7f50046006408b861d1edb042c84f4e3980ca38e41af8365219938e60328f6f06ae3db246bc3211fb12196a13880890c70d7c1b2920a900709e443247f59c72235c40187dd0ace1fd2401c8632582235c401856b0aca1fd4a0694308feb463c3fa8803003200940e5915d03e650da8c7ce3928753cd607f842a90c7235c3fa8e391006218ca158019004a45740f993fd286d218e01180190fa23cd4875811b231d1fd671c88d710064cec3fa8fa90ada50423fac0230032218c3e887f50216202407f8f7490c74b040318fcb1f160064012943503963ef41758fed04f220d40db88629c73235c401876100ca018c00c802528060d7c9a991e11c721f42a01c35500ca009c00c900106ae34a47fb524980ca403c1af9248a6a701941af9115023e45ea8c7c10b2149235e401876126760a6c46b88090ace203ca1d8065004e00641aa832106763fdc1af923c9aeb36fc33781df0df1235e03280630032009446b8d7506be478471cc56703e6072c8db4d7580c600640128fcb0ace072c7de85612865235e2b38063003200940e59403232215b441d81b71161200ea1c880326a64b04a11942e9007200c46b856d2851235e300829b0c3d200e2b68802918f09746ba480390061d8406380c500ca231c1ae83691fb6400c30d90db05a64ab2463c85b03b2211e2b088b290071d8403280631006211c46b88c70ada22bc27991589a53159c19d48c78ada0f5406e85e71006019442d88c70bfe110420484010ace20ec0318027003200940e588b1067634a40db918f11b70bcc71c48d78ec2200c0318019004a15b42b3883b039622c40db8fae908f15b43b088ab10070194031835d06d23f123b0c06500c6501ca0e941f0ec20a6c4019439284a211c7e491df06c215b4455486180ca1102423c5ff00ca11042ff90db287250942b3856111ae218442388da91af17fc86d94390ada1584a1285670892216c459884789aa100400c8025039615b42f38063004e006419d8d290892211c46b81b70642463a694c5fb107622c4456825d036e142c3138d2904d550e64069439287715b4402543988922022a12d40328721584a128449119550e629f81d9284a112442e54038ac215b4a0154358aba15aca015433a86606dc43181d911c950ce41a81d91099200ea038802a85b4e2c135480380c6479400c80250ace072c2b08803237a07cc805480390062042a0dc06520221514800480380ca491c2a2924e8ec3501c3b0942d1005436e06480c500ca506c2704803a0161f4400c8025100607cc9fe91bc9007159ca1847618ace436ca0e829f0bfe501c00c8025039650cca1a94372016018c0f9880d10061fd479a84f921d61d643b0811b258e1c1413682e304b60ac414a5437a1e63ef408f9150a86b15b446354338032008c8ae810b212145760318fcb21f343e408f915ca1b75074a0380630046006414e90db285e3f2c87c85672862046c08590b8a8631f4c3e88063003200940e587e7036e4642a17c0230032042c848942d8fca1f84224942b8ada1f72848c06328563e040949090a857018c091811d1ecd436ea0e8299053a436ca11d4230aca50a646387e50fc211243ee48c7918e114422688ae918f231c22b88aaa8475034a119425089a509e46581d910b9509643081d911b5508e406844d1011436ea0e940721b63e2c14c829d004600640858f750ac25034a10c1191f51436ea0e8299053a501c01180192236042c86d811b0ac25032a0fd40725c550363e8940d0fa95076a03933aa83710242205419a206047c8b450e7a82e427e849909f1ed204647c1509f9f3e424e84f811f024a))))) (q (q (q (ReplayFast.packedGroup 6 0x45c0854f6b87e221fa7b3c55b06753d860f9919c8a8f151c8de4d3984f248ca13ec27d00ca3dbc86a80dd1c72425403190b507e20d54850816b023e1f248568d359aa636fa17ece3906aa009c00c833684fb09f41f882fd06b60d7c8688d350a8642ba69ac063216e151e0f9880c85fb0d5413e835b06be437403184c1212e42dc86887c9215e151c851909d01b6503c07582fb8f6636fa161c54702b509f613e876108be0b0c7ba427d87e23ddc13e82c386ba3dca13ec0631ece3d7c69b8f690d0e3dd413e84cb098213f47b18f7302d6037c1ea81df0a8e18fc7b0808101d60b0c32e8f6b04e6506a13ecd3900c63d9c7af8d3500b21f3446e8f7307aa09f417d82771ef10bee06f8f6284fb3d7c0b58f6283bf018c0ef8f6684ef151411e935b26ae0d2c00982fd05f6197413e827710071844331879887e3138c08283f110063dca389c71326ae4a3c9ad800b26f9200e27188029f0314342c6852e9ea717642e6844090070fc4401488f8c2e0dbc38e87a2900704143b0888f1006402a447c1051fbe0d5444743f587ea18fa753c48b25a9223e3b082e687eb0ab415443f187ea223c1aa876105ce0fc2447c105111e0d847a98ea70c2e1e6c3d187a5258e1d4438284f91f0206b413888409f03018c6a1867c9ef7142c296467d81b6018c88d91e5237a047c0b5803d0ce60b8411d867c9ea7223c1b0835b07ea04143b08063004a490c7a9853b1ca93d4e40b8d43a37a07cc8f2488f8ec2200c0828065248d200e22a8449119d1fb6963827087eb041403290d5020a0d841aa835b21a2018c85b87610f9242bc0f983f487e30d543b083f1022e115c23794188fa343f408f916287e304143b083f102721fbc22a92228f874854354c35b241d0fc608283550d52018c0138023003200941f8835b1dba48948e7910122ce483c219842d01b605ac19d87c90a6e46743e185de8f93009c00c888e87eb205c753880887e3019490a410586aa1aa43b0806500c6009c0118019004a0fd408283f11daa3f6c8e590ff24320da4431921708de0cec08b8433085a459429b853b02d6177c8cd87c39b7e19bc99887d10225150e29d93fe83ab01fc01c80930cfe19ec9bf93450df201d40ea810c87e3150c1b483550ec20fc43e182e726a51f162f6863e8f870fc42a18369020a1e4c092811f21351e4e03290e9023642821f8c54306ca04141f883f307ea0d540328063004e006401287c90f261f0c19d8e39221a476407291730ed21a7494793650cea36fc8d687c503911f0e3f68355004e00643e183368fdb0d9403280630032009471c910d23b203948b987690d3a4a3c9b286751b7e46b40e287c5842208b436390788f870d542f686a90ec2031c05b806500c614dc09a87c321ee478c8ac90b5086610b407285df0ed21a749b287c5052e096410886c720ba0f1470a47c58046009413347c38a7614dc2f68065004600943e290e9222e43c4219842d03e636fc2ef866f0f86441c14282668f8701640b6823b0f861be23e2c5ed0a4e019402c87ed0f8a08444018dbf237245348568433085a03942ef87690d3a4d943638d4320ae469478487cb010a46ca6a1c28505d60a82401c06500b219bc33893310d824df4089800b0006004407286f9215a07540df47c5818e02dc03288030cde36fc8a68259052e0bac3e291a49007019402c802526624df4089800b01ca09e437c90c9046a1abc85d47ed80ca008c01280ad02d645348be81f3086610b46fa85df0fa309cc133479386ca0da408283f107ea0d543b080650fde185c3cd87a10f461d943998751100613dc3e887e708de1e4c91e47d18fa21fb43f548d58be219123e8c5f30a16153429881f30fa11fb603280630c121564284851d0a5a16343f6480389421f823fcc3950b091f262a1836506d204141f883f506aa1f243eb422f845e09623e5c279047643923e4c065004e0064098923d22f60cec3c9c065222a05ac03191e1004a149c29d91b703e600f46df81930cde19c499886c10ed2044c0df800b04f208443c39235046a1abc8fc4543820a01942a184f31f45150e082806520061f241f883f520021e4c08b81311ede3e8c0328f8702d603940318fc50a86450a3e4c065010a02047fe8f990916151a3c9c10500ca1d84800865986aa11ba2a1c23d20090e0e05083ce85cf04c4237410586ae0d7c1f883f307ea1d840828fd91ff20d5c1af8f8506ba3fdc1aa846f022e04c47d08e3902d603949be869d0cc20b9c2388d431f2e122c7f982f907050b9e7c2816b00c63f0c062802305ce4b547cb42e781024c3411e8ffa820b0d7c1f883f307ea0d543b080630cb211bc08b82e7020a3efc7f18f830f8e4e7c26a85471f2a075e0b8930c820b0d543b0865907ea0fcc1f8835f05ce18142378117004e006419d855b0a6e17b435480630262192c21684d50bbe096c2a381d7020a3d9c7af8f610a8605ac98681df847a3de20ebc0631f3a3df47c8854302e24c3411e8fac820b096c013801906aa0cec29d855b06ae0d7c1ae83f107ea018c27881051f023dfc2a180470326077c7bd80e703ae08f47c74547818a008c96a41df818a008c0b492d51ef5075e02c93f70d22195c38b834303bd04161aa806300b203940b5937d0d4a4d1438b81df0686075c7d7810526b601fc0428f531e123f1a082c04702d6) (ReplayFast.packedGroup 6 0x77c337933103120d7c8b39101100f05ac3fac0e526f91e4e0b7818a862b05e49be41899c72077c0328063031245948ac83150fea1e4c116914d03e60194726869b1c2a201c257880d07e645e23c9c0651c9a1a6c3c947f580ca393434d80b70032028c3c9c4b11c290c5603290e901ca018c8ac80fb0f2600ec1aa8059004e0064829807f01aa1fd433f8091012608441d38d3b229a36fc0c986710cae0c5419b91728feb019482980d500c6456407d879306aa4dfc6df914d0f9245cc1b2917883133e34032869b03123b547c787b3895e18fa0c4c189020a38e41b483651f1a077c09280db01f60d5406380b700ca0164013801920fe05ac3d982eb03161adc12c93451e7a05341398337053e0a8491e846b0fe9041627181048f670d540ef8e3903120d947c68d3920fe03943d982df02d6049406d80650d3603ec06380b700b2009c00c82591e7a0cdc7f7922f247e18fc11d827907b212bc9a081050f9934e6032869b06aa018c01380191d3234e48ec507f80ca1a6c01380191bf6443469cc8490c7d1ece092803b00ca05ac9da867304f207cc91787c9234906267c68e3903be0194031921523be444c072818905be0bac69c93b4831301940c4914500ca3c7434d80c5004618fc25592d483130194889812500761ecc032911300c6477c06d80c7018a02dc6df91b504b208b4983821120fe47dc0488387031248ca3d9c0e50f65425625483ca9f5b031c05b82589f1f38e40ef812501f6019490a8133020a1f927c6c0c7016e0abc156825883a74d14072814d03a6196a6afcd5f1c9d3e260728768845f031c05b822e9a77006469d4f85818e02dc6f682589c7301940ef8fa31c723ffc27180651f0e05ac072811926fa4d1435b80df031538e60328f8703be3e8c0b580e502324df49a286b71ffe037c0c5810589da04126c3c0411ab3035c049427d8c820b6a13bc04101ae361a0efc27703be019471c81df04ee356413e4f7780ca3e847d383571f453dce1ab8fc89ee33d6c1ab8f569c733f6c7ec83571fbd10167c283571f1109f671c8f7284ef09f41b282772136019490a8f8d21a909f613b81df213609f4032920b219a3dc48b98065241648ec1eb90cd0262443408f84049ee3019491d8131221a3e44276811f0fc93dbe3d08616880b05e422384e308be1fbc3f086170f361ce4213840508064df46bac4bd0e161a9213bc35f06b6077c84d80651eee43420efc355004e006419b82772136008c00c8f8f03bd1a1e0318fc901be3e7217ec70505c1077e0ef868704fa0bf41f0827706aa0fc47b9909702f235d481483c51c2b031c05b8ded1c2a09626bac68706aa0fc41d3803901aa12c46f68063216e031c05b805904b2084486f823d04e90fee15787c483bf0bf41af827d074e0f846ba81df1ebe05e406480591ec6037c1fd87290e9a4c5c37c84bd1ee201fc23893e71e9935d617e835f04fa13b47b142fd84fa01946ba90d505fa13b485042fd80ca0d5485082fd00ca42547b7811f1f5a05e406e8063216a01641d390af204a0f0486993170cde1f246df90aca15f019484a8f6f1f5a05e41eb80dd00b201fc348870907f53eb60318065216a08f486b4d7584ee35667c6909a8cd719ac30b4d5580ca17642e6844483ab047c06d81d48f8f3da4861835f218909de13e835500c601647d683e104ee3f7c88091cf02f21f248ce940122ce00f40f980db00ea19bc98f933102261da400580131aea0d2a13bc27d1f5a0d5400c90af2136008c1af8f691f3e037c2768277097f118408542778caa3e7c7c18179004e006419b83a70f8e35646aa80631f7e0f841f8844700b218fca0b8151022e119c7ca87cb11ba03ac13b937d0ebe1a9438584be9f5b09f4032921522ca13b40328fdb28123eb48b250af86aa009c00c8848a147177484ec5d10889075607581d4a13709f482ec4b325c53ff637c91430cde000c03a4fef9e3a3dae1b28f0684fb0d547b5827d1fde3ff482bc35f06b60d842838fab248540162ca81b904e2400e9c585349ffb3dac13e8fef06aa01947fe836706d23f1c91d4ffd80ca0d5492383651f8e48f27fcc23526b937d60f98df49fdf09f47b5835500ca3fbc8008fff06c63f1c7f84fef86aa3fbc80583571f8e3fda7f7c35506ba0d647e38ff49f9b4c0c25d4fc78a0e3eae0138019095a0cda7bcd32f270d0fc601380190bda0cea13ec3f104fa3de47c68fe29ef309f47b583f11ef2031c05b806309fa3eaca0b8117026219547df8f831aae3e7c31f81511f2a03ac7e3823504763f3c7eb822505d209627e3c3571fb20d540138019066e0e9c3e380df1f0605ac1ea914288eb032403180271cce050e0a184749f570fc413e8f8d1fbd3e6680383af1eb53de61f88f7904f93e5e24e93729ef301947c68fda87e309f41f88365062601947bbc02300323e3c3e143f180da3dac13e83f106aa0194031802700323ddc7bc84fd1f2e036c7cc81311f560cec2f6863f02a23eb48809139239e03ac3e482fb23393eb61aa80db00ca018c1af90ff239605ac3e48d3523353eae431920e9f33505c13e4f9780ca3e347c9d16706be45927c8d17306be45d27bccf79282e04c48b54f7980ca008c00c8f7924323e3e098810a9ef33ddc1aa835f1ef13e3609894169ef3036c0319245223a479c0b587c91a6a46fa7bbc0230032)) (q (ReplayFast.packedGroup 6 0x6e410f48bf833207aa3fbc1b50fed223e16493e29093119421e4811836a1654797480f848607c2406c7650d991f96017801d03951f3e14381ee8f9b06640f747cb8bba0a42332d2fd00ed001600286648f93065c9ee47ada1263f823d4c60d05211b1619183211419122601c86c481ef03dc244478b86d213cc1fe41e1832608ec0f041c9844614ec0cd81c884eb03641ec82748e17148401a41db8be2076a362c0d50f1601d2345c0f7091a4b5233ec171023e362c3c4465985b2382416945d787d2122c27044fd8a460e4c2c244f9895e49ba202c5cd0b8a174c2ec81a507eb090c0f643f18d821b121e2c5930a590bee2f9850b27a6184a161c59324c5078e28586130f361d943c8862f0a59077e3f2806508961fbc21e84b30ec106262a293ee820b02dc00c8e0c80b30b0c02c87a90312077c07d82fb07e20f841aa81e3078a04120f1c35506b6078c3448e1487e30d54013801907e10bee02c818906aa009c00c82fb07e30cdc08242fb83be0bec16180fb07c312c40b242fb80b234f4161868903120d5408283c50c7d0b0e02c87a90c7a18ec34482fa83c70fc46fb4105880a0d6c1af911080b30624032810503c60d6c7c883e109f21ea40c481e306b60d7c082861d06aa19f4036805902d60b0c92284fd07e90f8627c87a90c3a016432c42c389c6077c0f1811b03120d6c02c84f9088e03941f083150d4a117c3f0870b0fde12f4161861683c7077c08281e302323dda0f1c0590fad041602c84f9088e1ea40ef8313020a18740f181190fde223c27c87a90c3a01641aa846f09c6078c06d81df09f21ea430e8059023205ac072937d268a1adc0c782df0551078e1aa802700323d9c27c87a90c3a04141898059088e06240ef83550bae1fbc3f585f30c221e8438d836f08de3eac0f14687893a100c21145d782363e9a161c79b04fb1274201880c83b74b0c32241d380823682082c1df03a6046408280df02d608ba0e9c18906be0d541f887a903a61a2c3e441d380b213e40ef87a9011e0d540138019066e074c0ed83bf01f6140c26082c283b70d546e141d386aa009c00c83370962076a02cc355004e00640e988490bae074c02c808f06aa076e013801907960cda02cc1df0f52076c0e985d70f5a018c02c86871f3a04140318f9d02d6045c117405989f211840c481df0f5213e40ed81d30bae1eb41ea827d022e111c072805908ce1f3c0b580df020a4df43e688dd268a1f2c35b818f101319a430b47cf86aa0fc43e4c7c91ea11eb608b8355004e00643e78fa70f5a0e9c19b47ad808203943d647cf84fa0d541f88f5b0f930f1470a45d783a60d540138019066e074c01380c91cce0efc1aa81d307e21ea46f680c7016e37fc31f45438b8e170422243c3838a14f2176c4b1079909f606380c5272e02ca117c18b02d603946a741d383b613e43d4818903be3ddc30e81d308ea18ec31e82ed045e3e143e48f7083a706240ed81df0f521f3c1f185430a8a3ddc0b58475022e039400c81d31fea358406f81050c7e09f4041807f0f9a3f447ab84ad261509f611e80c7018a01649a0869104e609e437f8fe70b4e0bac13e41d38312076c3d484f90f9e150c30e8f7708ea0d5c6b6863f0bae156c1e181d3101e0c8440443c38032020c03f80851fa63d6c80383c32615074e0ef818903b6045c02c81d311d20c7c25888be8f9f40341ab8ffa8baf06240ed81df0f5213e42a1861d1eee05ac08b80e500b20f8c2a2823d0f9e204447681d31fea037c8a141d3847a15141f180e505e601240e987850b4e12ec3d0936903ee064c32f928f062a38947e6454380c63dcc7e142fb855e3e120edc18906be0d6c0ef806d09f21ea408b83550cfa076c0f18e1506b60d7c17d85d70a8641ea2ebc0db007600640128f890d3a4d942eb809085f7039469480db06be018c83082fb20b134a630e835506b60d7c33e806d0c7e0bb47c287c98422357a0f1c35506b60d7c33e803b01ca01940318f9122b61f2482a854303c6453a3e4c06d1c29078e0c981f300fe03546df866f26624c9c329937d068602b40f141db83be06241af835b0076045c072835500ca018c02c80270032076c7c8915b078a1f2419b9055229e0efc03f80d51b7e064c92c917e83b706241af81df01ca0d540ed83c50ed2009c00c8337074e036c01d80630d3a4a3c9b286751ab201d483081f30f9241620edc4b103b5203639c842283b706241ad835f00c6476c0b580db03be00ec07280c900b2009c255839d248202141ed82f90ed2450c34e86a50cae1c5c0ed834a8cfb0fc478744f986aa13e40c49057101913e682e84f9101a077c08d80fb0ec23a622a3d05d0ec113e6406818906be0d6c1b0835500ca490c21e84b30f92151c30b87a30f4a1d4438284f88a8f018c8f287c90a8d13e603191e5237a07cc33e84f8901b0624406835906ba3fd40ef811d06aa38e47c68027003234a27c6c0fb1d3304d43f74e39901a077c08e80fb089e04d43f0480d901a077c07d81351f5206241aa900b06ae04147fb8fc70fc92036a1081de8f87173c2ee82948f53077c07d909f0f863f7c0ef8f8301ca3e7c0b580df020a1ea47c1816b0d6e062a3d6c16b0f5a35623e1c7c301b601947c943c5804e00641e283368f8706241af806500c620343e191cf1b7e150c8ce4d39a45a48842bd91f2901b) (q (ReplayFast.packedGroup 6 0x11546194993973a113c5c14981893a31624b3c99312ce11244c0524196a22d545a9924103b551ee02c87dc9fa312847e85057893a415aa3cc5f10bea17cc5e043c38066008428c83c296bb2d7425b8b46a8ef0e04a3ac3e9247d51ce3138625168d51c606284e11aa951be2cb8b2ea47345c491b84ed24714ace2f492b29a0b189c3128d049d1b1e9474652f982064be40c54cd586020e7a56dcadb0b1e16445574adb95b6165c66a4cd399a6163c2c88aac99a72b642cb8cd2a8db2b0c2cb8cbaa8d706cc135546989763e143cc925528cf11cc9f95413a1aa0ad4a09507f827a1202370d07f0dc1519631186271a0d518e0d991f6a8c317d48b953ef8c4e4fbaa2fc4bb24c7498c3cd85bb27f951762d8942c8de7164c3795061a0c2185aa2dc2b128655166251849b196d515e0dc81b713595156a2a849f09363312a2accf9094632f2a29cbad18ba0ad46845451837206dc4da4b419656127c5a0544f8bc638d2a26c3f309e933de660849f19ed512e0dc89aaa893178c73f536fa4c2184274bcacd036628ea3e0c1b3146919262c6936e89df4e3413844e5856a3a5c27784e505c61f043244e97856a494c74b879909ce49543245447856a3f32568c5e915a1511615a9272a887337424f8caca883338424f8cb2a87f163c2c68caaa87b0e8c129830ea8732ac424d8ab2a6eb17a49ba54358bd21b8aa19c6690c25231e15a88c6a863163497f93c2a85f4fc4759542b8b2a1b8aa13c3211b8650969c2876aa84707648595421837206dc4d152cb89624b2aa0fc49d094a32daa0ed2892785506e24e84a5165150660dc928aa82f07ac2ac442581fe10929e7c6f1279d503e22483210845502624e84a5197d501e3a987029d9b3b348f153ff8be645ca9f9c5990bee19129f7c40324dd200e12e8802a7bb0c8c77b53d1836a498a9e7c5b104d54f1624e84a1168132d624e84a5094232d29e0c49d094233ea9d4c0ff1e854e7e0508e9ea72f112c5d85375837245629b7c591151d4d7625684fea6a750b479748598bd2216299cc1b314494c869b6842aa61b06dc4db530b8e1a1e62981c25d0bf6198a52bc58d0b22295a977c5f315d94b0e2258b4ea5570ac4170529b8c4617c48b9526f8bce4ce292cc1b9229b453492952498c1a10fa922c1b304e149065aa8599169d48fe2fe864aa4430c3c910522d8be6184a910d1e7073d48662f193d0a417112c8b951f9837247de12e826aa3e706e41384aa98b1a2aa2187c03300420c3a8f3c0cf23cb02f412c51e38a1e16642be4f058b22163c5274ccb8d961d4c1e24ad19e0a18ca555cad10b2a164c5554ad195a2165c6654aa98b22163c55451e181f63d0a8dfcfd30ab10c3e1878301078546e629e8569066d46ce02c885aa34b112c7a1517f8b1e16346204f43a6de3d0a77dcef71df545f60db8f2ea2eb164c17d4e999d3210a28b9c5e91cfd3c06780842aa2d70c1c1f3839ea2b72e6c15a8ce0a15b100c85648af80b222ba8acc6250a1a16348a7d2890a5d453612e9406a28b01fc040904f208e1574040807f11164cb42a2903ca23b18a488e5139a0c2184288ec6050bbd446e0188da8a22f178c2f28b56a22b016445d511380b222e244fc059113d3a5e15a8e96916b016445a51118bc617a4428510d805e00c410780cf1b5142ee06580cd2175441e0be82d8a1ef00c4010810aa1e317b493850e9805e4b52872c25d04dd438e1978382a1bf03fc13650dd81fe4b3273dc58d1cf53a7e2258e9f0c2d435e1548e68a1ab17e415a86469d3f12c43cd87391d3d434e304843aa19b18242ac50ad8c4a143c2f987912159432639f876aa177083c0198da89f1f3e3c3df50b78896113c6474f438c221e6c96387391e8542d6189853ca15f501c30b4f858c463e12856c79b0c253b362f88ecd0ef942863cd8616a1374f7c6d450978c3a3e7a849c5ff08c610ea83fd2a904e141ee373826aa0c31fb43cd505d88064e8a76bc403274617c476b5059881a177a82bc4031cee4aac211505585623f32829c40d1de1403677b879aa00f103407c4ffb896e3f327f7c02103953f4e2e0863e9fa3112c2154fc7a536185a7d5d3030c21160628785990b013e7675c84229d2f3a5c9294f8fa77212ea7c6c5e30bce2cf27c4c333079d3e16371879b09753dde02e90e49dd718947754f7380b220ea7b8c449089632827b3c42b26d609c27adc059115538f62f28e3c9ea30684123820e9cb730542cc8c1a9c5738ac27484f31cb538f6312858d1c793d0e2128e998b7a09b271ec50d1dd538e631185f11cfd38d69e7861695e317c42fa8af09c57395c2768f429c530a847714e1d8892112c5914e198c4618945ae472387be1c8a70ac4af1c791e2e06e878a8cfb036c33e4e0d81ae074a003c0dd000d37fe20493c08323036c0c8437f84760dfa0a0c0dd028137a624e93749b8716349e24d8b89524ea26bec0d91af9357e06c8de88f6b04943da4d59846e170a3bfc0df0efd1de611c87788eeb00e43ba476f8bc61dba3e7c1a30f9d072602b81c88baf05fc2eb438389620e0a6a7c58d25dd34a615a8648829b01740a646c781aa1b1a476c0810c5618b40428e2b252a38a40418e1d27e6386471a85d30b9623b22a8c545111503de0bf80f6880b15442024a0d853a4cca355c2470d5500162a2800491db15142ac888a91bb) (ReplayFast.packedGroup 6 0x345c25983ed197e034268bc3131a2d54fea9e8c352a22318aa9ecd27282a2eb268bc135088e3164a968cfb8976076c3d187511b0a396c251953d09e9331e68b8cc706fa33eaa88c1db17a216645e74d2789763f343cc82b524aa2dc49f98b6e877b349c1de95111cb7396c60b43bd877a1d6e25084a317d10ef61de875b09ea54eca9ec6230be251246c283f30b1e2f8a6c2cd8517e51d6e3ad93b9097654ee6158599184d0ef63118f8f180630ac5f283bd17e9489e9138643240929162598a44877b163c2f383f307792916a9a8a4518354b3625084a31965291661786170f461d445fb84a309ea0fcc5f347278b1e1c9a520c517044e161a1b7c3f306dd23fe0a4815e91e729145158a411466273c47f80ff0be64b32470c8d111e6112c47055398c1a103413285dea9035204322553788922f92a89c44f08962f72631cca92a26318aa87c135055153365a98b49096e543aa40d0d516d612dc5b4544d98062fd418e8be499d32be457b831d15e91d766018c19181e12dc3ae4cbf83063bc416a4c5998b2185c6528d0919ea335ca518d1898b31e6c3d187390ea231643438c85196651346744c5999f632fca6684f498ab02844164c39a9022e9261acc35187231542248c62986b3164227844b186954d6a9a8ca519ea112468c5535980a113c2258c92aa535104a9a87bd18061ce4a945535a1aa2dcaa20d4411d6554ce39c8c110d0e3012a89cc5d2a25508e5e38c6b9d661e6c39c868717912dee06f8d3492bb0a846358b7b162e282c62a895d01fe508aa98c055021554be15a8b72aa5b300c6078bf51832528c5f24c5d98ba12dc6314bad975a2e5c5d28b8729462ed2a95c6f70f7d5106a20879b0e722d9c3438b68aa531a1c607552781e203cc2ef552580b221aaa91d2d502b55486255848e8623102c188551f85360a32a8ec25d16d5546e5e18bc9178a528c5e35519a3ee2dd2a8bd49d1e3612ac1ce551583b24a62a89cc4718ba3154a518c38aa233e3c60c550faa1e54447c78b23167a2cc4a518b48aa232c945a58b3329462cfaa87cb5303b62d52a86c61d241d54161f99504947328e40ec8d10aa17184c3cd92c723ee2dac5b48b751dae2d9aa84c0c505b20a2aa83c4110921541618e844924853e3e7c788d4aa071b4c3595441856a1d7aa04d4092881540600c802700ca0cf41bc54ff8be21794a18841b1f0913be0dc84ee87174a0c72c838b250953f648e845b1635241ea7e844f08a6241aa7eca9908b6242a4b2d4fd089e114c4b254fd9902116c4bf54f586425072a52c403093a5292a39cb09168f14349d74b2fa8e62d1ca7a8b2ea9f72ccc24f8b4aa9f307e41bd857ea37746548dd857b238553de286857c971b12742528b8ca9eb127c73f54f3848a0b6aa78c2b505c153be2348506a9db132c9e654eb88c2381aa74c45d0a0d539e2578f1aa94b52943d554c7a98e0882a72d4e5093a127c65854e599be129465e54e38642235aa70c31f11ad537e2c88f84a56f12dc95b46b181ce1ac2a2ec3d904720e92959c0fb25651c2ea2e852e8a3f147c38553d18e121af29b3c5e526cd4ef6286858d27a14ade3cc9255256e0ac49de4fab8be23eaa7b7cf6f0a5d53762508a20a8bf17c42ca81b928bd49862c69260a9b71b7c38054d98b2a163456c54d78806200a9b3c1b91d193dbe38f8f6e900717d44014ab98b2a163455c52618c2249849b347bb8f761d8a9e0d3c119d1535604f83e0a1bf097486f530d83724c32a25c1b72895534e250849b19c153463a9875aa61b4c3452f54cf8a161e42a66c3f319151d5e3ab84f6a9971284a1c52b59a524ad48fb54c98b322a42370c1b90dc2087aa0ec6252839531e372876c98f7128424d8c7a903f16f440f54c58942126c59a48f7836a23daa16d42d26cd530e0ec854a8ebb4db43ae4aab86422c62554caa9155545662f29158a98310fc22083eb09c152fe0af8161297b0134085497792ee1c9c4b454bb81fe3d9aa5cc50f272137a612e8de8a96f03fc99054b588ae320aa59c451163d52c6259923ea95f061448654ad88164472a55c5e31c7152a61f48380a94f102c2ef5469a8d23b32a52c74308fd528e18e83f308924ae695c8686a6db1d1c39d86869bd303fc9b68de8a94312ac78d549f863a49baa4ec4b11e35526e25184a1164d526631186251a49525e1f4839ea92b06cc8575493827a057aa48c0ff1bd11b5e0ca865b0dae170aa47d46d1c71523622993a8a9174eec9a55489852e3b1aa37c4b30c9d4a766618f84996b06141724ca9996a32a2393c40306fa112418e83f308460ee4393873c9d7317d475c4b95972a165c2c78a6c972b2e542c88a629d733ae43434f05a53a1842551caa30b2e163c55c4aa3995e16445514a5b9e0a51bc52d475d88061d7266cc01f00660cda654cca90946126c6534ca99952127c66c427d84fa51b2a43c5af24dd519631294649d1b3a34378826b0b6e16c473f546da8da163c2c88aa4a697100c9a54cc39986163c2c88aa69987330c2cb8ac8a90b16dc1355403a13e0164a014c919922259a7cec5bd0b623e72a41c5f50be62e827c4c4b1013e3e22648c44d08a23242a40cbb508922e1aa3fc25d0bea09fa67cc4a1093a33e262ccc59189951f667c840319cd387670e8b2316a6112459e4e1da8fa387422a8b1aa8fb2c7c2278b3698b3)))) (q (q (ReplayFast.packedGroup 6 0x25c2ad8e5b2a4a2cc41e180870bda14f428d8f93013e42fc78c9007006942fe25583c69f2717342ec84ab276212ac31694971f2541661f58352a00f052c7a985db0bb211bc08380f89f2712540a9863e9cb72cc445480970a2e14f4761804f072a3d1a688d1fd0c8647ea5c1c14702bd2cc65c18b31078622a404b8d109a2b53244b342818bf20a02688c09909620f1c6d480cf04b12e0e5c1804f11523d1a5bdd53516f51c6e654871a9707025c2ad88a907862e0c29e4ca18302138406782d8970717342ec80e11a0e09625bdd34928ca2b6ca278c2e9663025c28b8b310a792d7653d8a791dae29da598c2290b0d0f0e454809707850e461c883c695df349c4b34965a9be259245ac5f10976495ca4042bf81ce0afa457cf931f3d22a604b85ed055e22a43d985d315dd22a665085170a3617342ec8b31013a028404388a9088e22bc5c18b5d21b600d2457c5170a36176c2ec809d0142021c1d18d15055e156c2f68b7b244522a665085170a362cc404e80a1010e34445c18035222a22d47ad8f7300b2444c45488af0b1e128494d4bd185422f4268ad28d28e200d2688c0a11662328428b83a30a360274157855b0bda488c0ac81550bb617640438d151cb6444c6884e5b8bb6176467d84b31aaa344268ac087222a344607c80349a0f032c06784e106a611125c1c4ab1705328604b8aee98ef111c043911312ce00d4aa08107200d2f469038ba5a452190c9154b838822052c5ae949709292dee0ac815501f12d76255952109220e7c0a5928c9663025c28c8aef845a14f2522c5cb1d264c1496b829501964c6250ec3e9087905260a4849092bb461ca5a84ed249d24de78c838107d23bc2479cb3116461c9c5a447239462284c3938a1c86d70daca9d90af19f6396c2d4cb5d096e16645a2436b86d651341dec5a907791c6e5e38bc317962f245e8872717890daea32836b077a3454a668d1119ce51f42f485f729710ef68578afc86d716a4a66826b077a1bb438d836b07e62fd22d4c1db215e12dc57d443397022e0c2258b86812f156c04b43bd9906328463b954b19110b9e2bd872282e732146518c9f19262c9425086250b224ffc6524097812e08440288313010e17b429b853b01c2028c12c84b107820cb406380cb019e090412182451d86050c31f815302ae05cc28185070966416422382a108c2388421684330bbe096c173942312ba5054a978aef174a24dc07f90be85cf30bca3c86110f364b1c39c951104d606cc479417386a60b042498ec300a20c4c1de8b7b05ce05cc4b38a452aa10b9e17385a9054238648cb4b7b9d8653240b982e708de16a41509423022e48148cb8fd722c2471c0b784ed16f505cea8781728b530c4c17392d8877b54d49a483bd0b5216bc6838cf508063422683d4650c2e39fc3cd85910e7233cc3438d06aa232cfc3438b4aa88355144e852d9a5b254bc5e952d9a992508c25986432a9e4b62a11cd272a214b66a2094229ee306cc0fa4c9d88923dc496c8c9ca9a7300ca9b8c18a993544c5fd845517b1525693793c18b2230aa966cbfb0d0e301a1ded46526924b3469283bd19e94b362f18617259a1e6a9a4d4d327814b3639c84230dc616446795241830210f284ec0bb01720b62522c0870c1a291415495092a8e0a32522c2932a8217749a49556877b164493742e780a2021c22382930516096c17383bd065a551c7b99113292a550a1dec2630bba11bc10880510626023c98e9549017612cc1048d8f077a291274bd2552a7652d270ccb0518d706cc4fb44f584222b6c2f186170f361e8c3a88ad91d2e06cc96684f507e6287a56cce1924824b343714a6f885a10cc0cf4097812e014407080a30782096412181430482363c06780cb018e0cb42588313010e17b429b853b0c7e054c0ab8ad90a06141c82c8447096638845428c6b152a50545375059aa8e06ac01a90538c1a416256cc353078212c4160849300a20c4c0439053006a06ac13182a1150a556c09d844718d62b645658ac51a7312dc69c4c6baabe12ec63587a52992190c17e5053a0a60a84542909d2ab711bc483955aa15b178c85655619536112c54c555faaaa076aaaed4791cfd551e1319546aa13018c0639508aab755549155559953e2b2c2248abaaaaf1834a608441019a0d4aaaaca7f0b322a0284ec107081a427407c54c9a9922a4aaa9c0e527695546150813a98d751046358a88aa9f1024a904907920e259aaa6cacb096e2b12aa5c58f27dd552619b82ff1de1551e1328034aa8b0ad44f2554380b22012aa0c14f026952d632285f7184d50ce2d78422812f3c2404b53a78552195262cc6550c7d29060c284a307e613ea04bc0971482014405082af0bda0cdc0198c59244709340f681430c7d316602880a1066e00cc24c84ab095e055412681ed18b1485e8e8919f1a2f07cc7f04c5988de0c0c17f831318b2345c25993a708760b5415385ef02e6489c61a896709d250cc15a89929a2f11bc18182ff2a7e3246306844092cf32444b394b519cd32fe7c789651f0a16642c78bf082e7488c90f91d1240e485c7f0922b227608f42a2817302813166237953518b212cc9d382a72446487c8b484ed198d0fb60a58494812f0abc1268a4100a202842f68337006607b40a187b30c7e05540ac84ab09320144050833706060bfc0138097010e) (q (ReplayFast.packedGroup 6 0x37c41818ef096b7156c25884af095646e42ec85cd1a0d2b1600e81092a451c6e3b98b7b148a54fc38d864311691ac628b853d1d86161c180824123ca0e722e9c0970d6212bc12985d294870c3c6d44767808a35f22e9c5ed055a18fc2e98cdf0ece14f2358c2ad012e17b456286b10c7e094c3b3c2ad02c205945a987669477327494e46b184a61ac468a86b12a6a111c56281391c3a111c14b8a3b1872097431184b10932262c09a8cd3256528ee25584b10932262c5988ca493174c1c54f48f382fa4b52358c4b10956126456282ad012e2cc464986b125a204249fc8a9f0ab623cc17782b1172923ce59884b10956126414b897711e607ea4bbcb310962126463b46b1958a324c25884ab09320ab404b815b25aa05f40bf82ef260e2a7ca1e8a4308de0a944838273129a1ac456d8a3b1336260c4bb898a8d6311bc98382df153e2cc43588b50948712ac2588ac5055a025c0ad8c9325aa05f49838a9f05de2cc424c82970ab6290c25584b1158a4c1c54f813d09322eb45ad8c18992700bc7384bad89622b149838a9f1662126404b8bad19252b1615680970bda2b1431f85d30a7a337e23a816102ca02245a980ef273601540598cd7860200d250eca1d07393296688929c993b076c25b946d1f091ece180853c8ee72cc465295350ee63424aac87b3193a337a652cb31172b33d45a8cb31172a2cc466b8b50958b3294a9a8253095612c45628b3109323b0c3b98d1196622d44684c44b15463e12652cca504a612ac2588ac5166212647618cf5a8ca2b6c71a81fb99ea07ec68c4cd79f9a12dca4746b18d623442663c01f198700cc8dc4ca5812e094c25584b1158a2cc424c8ec318ef2e545d6c499095612c45a88b3116b638e409e8aa314b647840ad4b95992630625adcb3116a212ec71c879b1546522ca364b518f66303a562d43d061e145c54f91b9073a007c4b3c0cf0411241e34490a51eea047c84c47b58f6a05ec0b691848f6b1ed43219089201e47048c291e9120e49323dad1c32022461c8f587b5211525960f98672920f036469a47b581ae34d2393c30f07391c8e4a286eb88962502344c2bf1f16049487542bf8232046c7d441fb9a4a329466b87271a11025e04b81fb0d1212ac25784b102b2055415f825301c24c7215fc4990ab62cc416f853d0a32146c28b8253057e10143da813b0dd61c8a3dac13308dd1c8e863913b23a23f848b487b5233d16a6124820e857f0e8c24c820d05d6142459882df080a16a41528273057e1baea9a890712ca259a15fc46f057e2eb463b946516621bac56d8e35185d1bae59886b116a2386437546b1a8ca324c66384bb0f364eec2f882371cfe2a8ca368f430d624d2a2d4cb3105be045c14b8135088e16a43918a43985e23ce56d94652ab91c8e5988b9516a21c8c37581b316b623cc59e46eb955a2b1455d954d0dd51c8e514872314852e56a328e39154651b45ca8a5a8b53330c0418d390b523ed48d4918d224e45248d390ef2156036c1e9823502d2039c8a14d39985e1e3ca3c8eaa9987429c891914721da46247d880e7276916a6a328b311986334c58292870b51330e6498cc3198f296c71c4cc389761e6c963823719862bbc138914d0d6244aa661d55514f212dc7c74c93998638e263bd1411fda475c8b887b521952eb68998fd5238a457c85e87b583e61ed25cad4d717292d4670c8aca8f6712dca96477399863e1460c42bfa32a46448dd90b122520afc8d54689855a17b431f85d30caa14f478482eb016507ee04b82ad0bda013c0fd84af0f6619545d6868925a200bc71846898262141a1c3c57b03fd07ee1148097055a17b42ad8b5102b2053c31f85d50b9619540fd838708de4b4401883898ee611021c3c62d0b9617541c48117052e04c43e686890d260e1ca60843f03020ca25a8c097175a12c45a8478f8e7230146088be70f1e2fda5d6c04f055a17b431f8e31055a057c5a9c033005e18b496a9305019a399c0594b5184a6401a51dca3b1926331c4ca807320112d06186839c963f2d245a98d3916b516a6135825d16e50ef62f183bd0b522d045a88b2b0b1e38e254fc5170b0d264e9138993243622d458449938c8616a47eb8863163d10ce4c98455086529166318ca928a60ad45da84b717591baea518a9e84df1bac135419f9ade09ba04bc19f012e22a622387ad895e141a04bcb31033e12bc45480970ab617b43d6853d0ba6176c28c85170f66054c522946518ee361472d8cd329ca398474bce970f55398625993be9cb7140c28384b308c2508c7e682a905623b1a6c2ce61250a140a63bc503250a0f1c6178adb2812519471a8b318bd23e32577c5e31b0a165c71c84a5093e2fe2537d44d24dd29162ec84af1db51eb60cf84af1152156c2f6804f038a00bc0ce87ad0c6e140c53785068f5b12bc3d986550d420aa452282a08787092c0f6419f96621eb420484471cb612ac1e180970ab6067c29e85cd0a362bbc63b84952a82345263bcf19292e10ea577c5db013e532463b419f8ab622a472d8b310f5a1024a9a8c35095618b42f6804f038a067c30682a10c7e102422384ab02a6055c248813b09662bba3d6cb31095618b445485ed1f26013c0e282290332401c04c82590c7e09140a981570812067c248860d14de0a84881920723e244ec8e887ad070d401e0278f469f27) (ReplayFast.packedGroup 6 0x14020edd41b166a127c59341d5893a127c61d41d382e6534ca6481738ab605cc35885d3012e07540e9928323ce3964260850283a705cc0ea81d314622b6c2e99221185e38842f181db29f638d20edcbf71852304424f93fe83a707540b985d303a6488471041d383a6174c0b981d509c608045988a6f057217c430887a50e0a1e849b4879b0dbe2bbc67487b912ce076c3af81b305ca38e40bd913903ee088409283b71c190ae63938b5d1c71074e0ea81d3040353945ad41d383aa05cc2e992211c42138c2f885e303a6296c71c8b2f2836510ca348b3483a717c430887a50e0a1e849b4879b0ef61b7c2f182b916921d7431884f515de06cc17282e1044207dc1009139215e05b406b81250b76074c1d8857c857317c4308879b0e7229dc3438a7883ab07540b9809716f649fc9418313072a2e9461741d58a2e05cc04b84bf0a7a49fc0b981ad1662138c35885d30336207ca26857114de075467484bb0f4a1c143d093690be244e485782010092098412f8e390b2e2fa44f4886f17ae21b407f82e105ca0c5c32d81f705721adc038818a83ab2d740ea8e3894df29dc53a831d14e5207e5988a6f1662207a537c57109c62c5c5a4875d185a080631884bb0f4a1c143d093690f364b1c36f85f1227209ac27a825f05ca0b8411081f7043605b415b8200897f05cc35885d3012e2dec19992830a2e2e542c38ca50a0e08240ad802f097d207e5418b050c46300c5fa89f70b2e12940d986cb103e29ba616caf9094a2bda100c0d704020494a81818a8ebb38e42cb8af70b2e3acc3cd92c717d21d747ce826a96932d245aecbc7094a2f125a4ceb30f364b1c71c859718762c2c4fe8f9d28d52c5e759879b0e7229dc53a84a50856292407f890508c228ee2608500946318946164a0b8c4e30424b3c5970b222fca4aec49b09462faa3dcc5e313ea27cc4f6859128d11c9e2cb85911889066e7618a9f0e4e066c4b347b5836627ba3aecaf7036627a238dc5ed1de507562cb8bc482e705cc617871b02e60754a4c86b1012e156c3ae83cd06f62a0c5988c031832128461585910f561c448f18c268ebb05cc0ea949906262a0c70c8b311806306425094950b7a1d741358b048ebb1bc49e086328e3705cc617817303aa156c38d8a3b0eba334c59894992a9e12cc74b475d8eba339c2518cb08ebb12842528cc48e3707542e9922083ab05cc61786b1012e2dec76181d50a760f3a0eacb7b0a2e14f41998173074e156c2e9809706f63c641ca838f0eba0c4c4bb8b950ee613842c3815b265a082407d802f0216045c54181d516ba09cc38d8c030f6a33e4215873724aa1d0c4ae905d0c862d2451881b3238107560ad81310f72394465f8a0b2a5e54a487d916120d648047eb91c700ba0f8c0ea4a0b962e317450581b3234132fe8928f95225a07cc65f475d872a145c29e8313027a1d7265fca2920ae28c2652c3950a2e161c1208977193b43a41044c77a3fe4844321921297ab41ac6af8fd697a3023466b47b38f6646e25aec2d517a12b6615a8a608f7318342378ef10bba0a3c098815a8d07190c8e045d7a5aa03bc1f044f593d212944f5430f816a030412c42158bda18fc3168e6707020cb41e741738ab605cc35880970796174c8f3830f1cce2d746d4808d06f6549427a8173186e1ac404b85ed0c2e0f3c7c4879b0a6e14ec96382150bae327440745d79cce36a40468ad90bae056c3dc85ed01e2414c3414ad998ee1ee601a81ab04c61a0e5838a8513f206cca8c42158c2e1e9438282e12a4a53c464e9423054229845b78b710c8641d48fa82151d9913d627a862d0d0605ca27ac7b902e7174c5ae91e7175a156c2f18a3b0c2e1e6c5ea8a8515b605ccaa784b315b213d45fb8e8d094a30125eaccfb0966553a341c7b916ba174c35880970bda156c1e583cf1f120c3c29b8bd51e32023444f87730d063276aa38a4298ef052ca834c378482082a521c40927951a0ea1182a1101e489c34188af22ca45b48ab8545186d1ee62e991e716ba1ac404b8a430795124e31f87b902c10b061608492975b0c3c1cf4a3b995228ea5aec6b116f6025c1e7831307960e545ae8ba58c2e54cc3cd4b5d8d622dec04b85d30a2e2e541e583cf06260e541bd89771d661e6c96387390b0e08245ae802f25aa056c07d8ba50d0e3f446034ba593d6491457c4b958482161a5bdc51713163b0c18791b90b0e007c5a8c241041128ee2ad8b7b16622d445ad8cfb0c8628ea5adccd3180651349f78c0e92ef032c987471ba47245c47f691090cfa4502358c71b0d62324c258898b0ba612bc255809716f62d6c05c897696b712bc25584b116f6324c12c80cb12ef4b540ad92d112ee111c09c471b8ba61c6c3b9d09d25411c6e2e982a905421ac425580970ab64c8c3b9825901721c6a3b9c4ab01961c6e56281c5033a0a4a358cb310ba612bc25884ab0932156c3588b7b16b61dcc38d8ba5096654b465f8cfa8e3712bc2ad8499095612c42e986b1012e2d6c3b982b10e362e5405d80b9158a0a2c2028cc303d92e5612c824305152d6e2e98097095e156c25584b10d621264a92871b05522d6c05a80b9017a42745628b95096246e4aa385cd080a0a525d2c46f16f634545d24b5b8ba6096406780cb093212ac25784b10ab61ac404b871b05522b145ad8b95895e12ac27085190a7a))) (q (ReplayFast.packedGroup 6 0x1266fc16d01be1a424daca3d139a06e44da4b57836606d45ab4cd799ae2bac0d98a6899af06dc0da8a46916f15ec45b4cc7807a01da44fccc70256227a663cfbd02423dfa662c2ad02c1330e98d8208997f0fa424593e4994b0fa49f24ca1a6361aba63bc03900ed318e1bd848e98bb020c040903e8dfb010c04946858dfa1a1262cc2af29cd311606f8d6a848f068412381ea987b342c675844b1a350a0e02e805f05052dee1418b7b00ba358a61cc3951cb930b625384c509211c2e61685ad0e1530b69318612900717a44014bd587a60fe20e6c05703992eae2f293370b5a16ac8a74ba58be616643224b7b84fe0a0c0bb937c96bb18b4a504b5b8c0a192c26a8b4987d20e72597c5dd0ba210fa565cb2f121e112c485491595762b2c2268914965f11642298ab2963f18ac78d4b1789aa553a577c2f50096197a56dc1790fe90f6e1ed82f9068906a61058209035216120c8c4eb02de0642470c179022923466c38e490299228614b93fa913f047c879489b856251ba435c53d0fcd20de06d814d00761992236c023003211b23edc4a1234917be2ff887f0bde225422588371142181443f85ef112a112c223860d25c612cc470944710b917be2f785ff112917be41b80230032183c2f7886b0fb618341518f6c90d720dc2f7889b09660194424889e8bdf21fc02c889b096601942f781850fae212443545ef8bde4fc430848cb89461b8a44dc83710ce183430285ef0c221e6492a88551a52226a43cc37b0b0920de0648605018a20dc9718adb09c120de2ff8895106e21fc223860d00b221e442d885d08ca12849d487d490f317bc223887f0c221e6c02c85ff22221814304860d04ba232c1568adb10f2189c46884651156025c20194cf116123463cd8739256e2344a4887f095b70ab42e084752815232e22386110f364b1c02c88cb1166119486f87ea958b18140328aa3881213542224a6fa1aa54ac94c4a5b80c6176c2e68290948b3efc2a28fda9463118c97141e1852a177422041cf8326073c0f0400787aa001a403c119100d0bb605082ec93271634a7b498b8c521f1249bc58d278522d606b8baa90db188c505481f8c4628c23dcc5e9222d1ece312926683c717940f147af80ba4d02004c3dd00111c4e02e87128f1f0d9401f80768ed3047c003835f251e1da400980031c65075e04081d68ebf1794a15471b8bce3c02374c5e526691a0e24f86ca8cb70ea48c145d389a2140a165c2cd0596034229cc465026d13d685b8c8108aa339224ac05100aa056a249c5870d5615621e6c087011a0f32219c089011a12521dec44120b210fa1dbd54720a50ec62ee8ec6874702641e541d583aa30f42528c4a857312ac15c436b893a4fba13ec79b04fa2a8a15cd521092a134c0bf80d0842b10cc61c41fba3561a0c8e1419fa64a3aba0b9c3a30165025e2ad8173055e174c0cf82a9012e12c42f68c58812f067c0b982af012e07ec1de816502c203bc96841fb8ba6067c15481730422025c25584af05720dac1119323042a11bc68a81fa842b0e8c1c0803125a208521b5c4ab13160ae6157865b252e54c410a93e50f1d0856066952283f747c490f91d120e63f849158235032e15ec3d7419f812e05cc0cf84f50925067e0b982af012e0ec40cf82150cb5067e15c85d3076e06b40b98223153e4c8c0e081c30762093404b85ed0a72126425584af03f6318ca9684b30c6a045c374840b06d61c6c2be828b126e096c1588b1f026603ec0cf436b88160a842be8ef104b60d04924844706d51ba625784ab0932444c08b86e90e361ea41459547017e0b6238dc1fb18c60b54522886d24111ba625784ab0c6a0a8437485dd081a0a4c650875e8dd31834aab85df02624cf4aa343b7876205cc15780970cb50ec629d8173055e025c1db84ab02e6025c1578537198e12fc76187b306020ec2358d1c703e63f5a249c4b1055e17b432d8cdf0c7d0ae615c849309eb12c410ac173012e0852249c4b102e60abc2e980970bda08c4996824d0e3612fc0d38c5905421ee40b042b982e6025c15782b9077a08560e082af0bda088c54f9223042a033424943bd8cb60ede118808b0bda14dc66386e90c7d0ae61db85d3095e12ac24c811702e60ae40e181c109ea1ac440f93230a7622d43d4860d051617741328ca1088a49249f68447077922d62e98ec3012e0b5445a886daa7a12cc913864317aa31da40fc5d3093212ac25781ad09ea17c4358817306f63c644c583a307020c04205824d019a0fa416c8ef12a16264c69342b982e60abc04b82b90f1f3b0c25f875d8a36331a15cc173012e0abc32d84ab06020e7415c8336876f12bca6485d3093212ac257809702e60abc1db865b09ea1e3c15083bd8a3206b425784ab0c6a17b42be825b215e1d741de8cfa89eb54d427a478f8ba612bc04b8173055e0edc32d82a10a7253243c747b9a20e0a4a3c7c2af0cb607040e184af0c6a17b43ae8cfb096654e43afc4ab27da10f4098815b01124b5406280348ebb4c1c2c346b197962f2425b951a8cb708c429e824d0a36145c107457d8c1a529a27ac78f21410ede0b982af012e0edc01983011d8614ec25f43b7895605cc1578097076d12fe118824d041d0ede19b801f038608c4126820f1d860ec61ce82b9819a2b120e9d36d20b905ce0e98173088e1ac428342018966) (q (ReplayFast.packedGroup 6 0x366c1e880a51bde03bc70f8171010222d42f687e51cd2038c01786390c7609341298e43023e02b40b082271d620b4c1398eed04721eba0f2c8b51bde079418cc11f1c85079606680a51bde03bc70f81710bda1f9473488b500b6038c018801d005e18e42e3824d015a0604774849103c90be60b888f083cb387c04086390bda18ec0b0822701423ac419e839d032a3b4c76c8aef08f63f52056cdef0b8217241478ecf03d63a3c0f9819306fd029601180290c7218ec12a824d014a2e0c06840a58b92171c07c81e5116a094c2f580a5055217b43f28e6921963b8c76e80dd01c600c400e802f049a02b20f2c8b504a617ac05282a9031337140928e42814b029431d86391705029607185ed0fca22d401180291b3643a41e88117006200740528e7d1b76378c01d818906aa01dc337867926621c2418a83f91d060e9c1f4833d1cf20ea4739418987a217b42e085c7067639cc1b2878f0cf21c241fc83a91cf20fa41f38444814b17242e380f904a6038c2f688b5014a093401180291b3643a408b90cb0062007401782f9015b062419d83d10bda17ac2b78319015a19bc6638dbf0f1e0d7c74a85571e0d02b62f585ed0ade14fc1e893310e0e079440583510a7e17142e0941704e60434056817902ee169c7d58a1306be3daa509c5ed0bd6325c50981b71645202e29f8f171d5a236c2ab8f2683cb4c9c99881f31c4a07949fa8ff904e63c0c83e8eca863314fc7058df71db61e3c2ab866f1bce4c9c0f993f4831322d401e83d101c600c400e802f0bda0934108835506ea01dc33786710cf24cc4993870907f20e9c19e856303da06247058dfb1bce151476d418983123a5418a83a91d520fa474e41898d8200f402d81f3032606fc0c48f0706460c64405865683130c540c48f171e920ea41f48f3285f322d401e80e3014a093401180291b3643a408b8031003a00bc70090eb0cde4cc487683751e3a0c5479d83e90ac63cac0f6808505f2194c75050ed87a2016c2f685eb06763c3c2b78f3f0a7e236c78e83e707d6155c7958f3b1d4205e411e9316a1d722d4018801d0bda17ac6638dbf06aa3a8419d856f0aae3c3c1ad8f1ca1d3037406d8e52814b045c86588b50bda1f9407182531d0200f47148273026e3814052810d251e19d4874807701ba3cda874c8b5006200742f6835506763c4c1b28f36814b09cc05680a502ee37d477e82891d4938a62f58e28a197094c22381e3026a37162f582a91b89378606e8de09c63078c6e248b5916a35b26b4cd7103c634da45ac253003a42f46bb8d3d04e617b43f28d49022e038c01885eb1a8a22d41aa833b0ade05ac0868d610a7e35ec351835725e235942ab8d4d047a064c0f348b584a635a445a4d778bd60a846ab4d69820e42f245acd4501be17b43f28d4904a6095400e8031004600a41268d771af60f6445a872b07f20e9c19e8d61075235a41f48e30916b35ec69b80310b8a17242e3821126be4d9445a8d31044e161c6a88239032a07fc2bd8d69250a122c07c4d779a8a037c85e81171aee1dfc276872f0f271ae43c950c7a6020fe285fd32d264608c285ec5eb0552355a85bc03300424d52855ce49022538ce0288e32a14f18e42f6833500ae0f2c852c301067542661e78d9d1e0e45ac36383ad1e15422e11c927aa113004c1a25075901e091c6744eb588063ad423e5073856a2daa835c2b516c5414e4de9421140940fe2cb821e994b188c5f34483877e120c65241cd867600cc0e65011803e00cc19d500f895e53a26d6c4af29dd0b062508f42818712bc7c940bf810e022c6d640898c5a030c05f808d01120b02803c2370f5d3f6e2578efa9fab4bd40a24fb5818202fc40082d29f630234045858a84cf00cc01882669f3b4dbc49b4f958c62349a7c9c6290c7d3e363168c0c9b1f022c0468d8e9f1713546124f89a65a10142c34f878c7211842834f7f864624da7bad2df0d8d3c061af8e749df711747034ef7871e161276dce011bf637dc06e88da9d9b00ac045801b010e4d544004eb9a7fa16ec298470b8b261c2a0f2c19303e6079274bc5f5265e47da0f1c1e3088e03ec09a4b4d938e2d340da8a549af3015c6bc833a8f83515c3e08ac69cff16ec1354e1989e638da0f1ce1903c539c62f68ce3144606dc59b4e198252049c6a244ff8552390a0f1c1e30bd625320f1c9191282113c49e84ff1ce2104c20f81e30ac63862738c4470c72141a27fc44701f618e42f6863b12fa104c20e844b131a39c44cb84bb0f364eec27f84b309822614a49847e89ff18e427f4d6b8b2a35aa738c6391c0d078e28585f30c26078c3cd82690eca14c2730d2f70a5938ae2238e2b1ca613ac2798f3a9cb70f0419e4e598a164d4272ac0dd0f1d39462c6941c9c7313743254e338bda1ec2718c0d102fe339a70cc44b08a6263a430c5c10b8e21822cdc6390c76166a6c2c5fb298535f69e38f709adf06d47c04d6b83721c2a6b1d50d2485356e77b8eaa9a733eec1b091b49a6b007c6ad4d27836e1c2a1dbc3b70069193e30284df0c9d349618e84a50b263bea68dc3e91c8134662048b409a23016c02e80611f0d34260cc8e5491ab12dc46a4d0781ca05ac97c4cfb94fa33e652481b7134133d62258eb88f771274201850d06460f141be87ba99d7370c227936e99d314742c34ce78c7618e40af400587c6) (ReplayFast.packedGroup 6 0x20c02d8dd51bb20f649fb935b26be4dfc0ff878f0af6372c1738dd0814b05ac06d80370342065404185c90b82094c2f580ed05420aa414a806304e6045c0488087007a016c05285ed01ca053434e928f0cae19d4178807706aa15bc0f48557006a01440de8ef91e7e3c741f18144837b1e3c1af8f06834317242e082530bd603b415082a903120a540988273022e02441138037007a17b46f58dc11c7e053406d928f0cea01dc1aa856f0aae3b041af8eba8313094c2f580ed054209cc1548091044e04d40a781891c3637ac7628e3f0cfa13cc7604189812217ac12980ed055200dc1508135029e09cc08b8211032a06247238ddf0276383a0c4c0910bd6094c07682a9054204d40a78273031237cc7118efd0cfa13cc77c4189806e065404885eb04a603b41548135029e0a841398117042206247028e2f027704ec3614189806e065410881891ab21b7438481e4831305b401b819504a617ac07682a104e6084409d9314828b020c803413b8d3a4d7c6ac40ed812200dc07684e3028a045c72180db1dba37bc0b580a103164e0409d4145814a0244a5e82531c86371401b8ce701da138c31c850302fe37bc0b5814500b213240564145824a036c6a98cc681db024401b80a504a6390c07694bd1b8a3b740a29331100e37ba0a2c0db007a19bc0a28ee302560da466341458cde036c2f5846f06aa01dc09fc11f1bdd03b672180db006e02441138eb1032a016c08b80ed03e63a3c0318edd1dda0f6409f866f198e1e3c1aa835f03423b4a09fc2390106084436986f903fe059c0b7857b015a3ba41f48ed8827717b4663878f06aa0cd476940ed822e390c06d80370122089c7588195007a084403a866f0ce219e436981fd0d821c240df81bd07de04ec07d814f1c3e35640b4867305c21c04963826d01da04fa09dc03d022e390c06d80750cf21c2469685eb0bc204ec22381451da614ac0c483231ce228a476e84f11c6905162f6814487df0e9c0c48ed305ce3b6476e83d307f20d541af81a19c663b520c4cedd1dda0d943ce4091806e00f412981890342037404880770cde4cc42d38d990bd60a841398d8307de36222d3c18901221c1a1f7c16b022502460d080dd031218ec01b803d0bd6094c1088117055219ec048867f26ae4dfc03c81f31d1e42fc2ab8eed0a7e3b541ec8348834317ac12981a1022e0aa476e41a1831208443ba8da6831318ec01b81ad0462029431c85ed0bd608441aa856f0a7e06246d38f3f07de3a8403185570342091c78e827306b63c3c19a83a707962f4402a8dd51c02234472943ef81aa00f40f9878d27e906262f585ed06aa15bc31d8037035a08c40528253042203741b2836906be1cac1f786c7022e0aa42d3953103111b1e2f585ed0ade36fc3638557048e3c847838ed504e60cd41548131074e37ec6e688d11c991b1e2f58e8f1d4a0aa4150813104e636f46f38e4f1c750fbe1af836906ca0d542f682110cde19c43a693650d8e0e9c1f983ef075a0cd47858f131e0e0f9c93a8065086202b42388f1502ce12f2395c53f0cf636bc6cf81170aae36440f98dbf25f64fd22d3c5eb0b4d1c1e10887748cf717ac1548d988b4f0aa476944ff8bd6435a23dc2f504e90dfe04a83f885cf01442f6870684eb0ea4405857b012b1cac3308384806f0934129803701b6035471b93e11b1100de2f685eb012a0b9c1aa856f006e08b47398e7d1c663c0201bc35500b617b4108837f1ce639f4743833506d20d7c1d38e811cea10c42ab89e31d06398c11e8d8d006e09d40b78e3686ff0d5431c85c50422088c85385871e1e0f3c75b8f1706be08e478390990aae45ac33d8e951e161b4c0cb838685cf025405285ed049a094c10882e71cfa3c3c72993e10446015c27f8da7216e463c9a342e7812a0294129821108f60b9c1bf8e4b0b4e36721bfc223216e17b42f582530422015c19e83a70ef236241bf93468ef317b402b81cb0332009411180a504a613fc2f690b7067a0e9c31c863b0bd6094c10881610eea36546c8878b0e5a4e246cc89e3054236bc6cf82730ef11e2e3bf83f91b560f440bf80ac85cf3634173877488f702542f6822d1ce6014423d87078602396a23dc095045a39cc1138e650106094c71b82e700b617b473c83d308f601dc01d8dbb029e0284709833502d21c1c34882391d0d1c1e1e987090f160ddc740447b87a617b433c87090f160fe474083a7028b0ddc19a4095849a094c1088313007e11ec04a822d1cfa0d94173807726fe19e43968145101639e20a2c253045a0b9c73e82270e121dfc74183e9028a0e0c2e2858707010516238848b028a384a173c5eb0e0d05160b480770cde07f40a280eb1bc502561088253049a11ec01f8313014a18e41e780951b4e36341b2822309fe42dc03b86790e121dfc1738daa90170ea45ea42e78b8a36bc2c383d9292e0fe41d48da2812b02942f685eb04a6084404a835506ca0d6c2b78e7d1e7e3c7429f82231d8233a411c916b05ce3caa04ac03f0bd6169c73e80950cfe4dfc03b8707822e435a2d3c77509ff045c09292d11b8911ee01f85eb1c6e394c9f083651b12025433f937f00ee0dfe08b84fe85cf0bd41d782e6815b17b431d82551b360e6c043884e814b17ac12980a5015a041c15441e59c02382c1ec878a815b22d405680db1c8502b6011802903ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17c80e80830cde121437c42b387aa07ac37d88da83af07ac81380ed07a60fda065c471097902b606d812b00ed01ee36e835f03d60f8c030823901060e94348928f0e2e01ec05685452036203c139901321122382056c08304720f8c03081eb0ccd01ee03081eb0d221c5c159400f84720e1a006cf4d015a40a40f580cb204a003c80d80cd06d20d9481590231be210c429f902d205e404c03d86c9047a00340eb902102fa4052056d029077e0f5c81680cb204a1b1c007901b20520efc1eb902d03024084809901702fe4994065902507a6409c0f584f302423894352870907fe0e9c05643bf877e3d3211dc23b00190efe80b902903d6003c80d83bf01020004005901502fa404c810811f0cca38921dfd02f205207ac007901b00be059c364823d26b64dfc03b80032286404a0f5c0df202d032e065901283330d5c6da40cba052405c1ea80df0ed23d3203dc3e5205d003e0079013205e01ec0cc901680f7404c007816701963d34364901701b607ac8159315251e19d403d807506c200f481293e9203107ae8178f4d023e07ac1df803d0e2a40621dfc11f001e066406d8167077e01d40059328877f1b2402d800f02ce036c0cc879f2622405411f817d20410d2e08f9016801f003c126c6c91e99003e065800f03e2404c80f82890499003e809902f0aae40941f18f4d001e407c1a5856105410d2e80f82eb049b093480b400fa04a40bc29f816704e6044c352871706920d2c038800f00261ebc11f8239077e4082364c6fb202d07ae1f183e5204a10c4816419984e6091c80e82390106032c0f58199203207c47a6878707c61b22126cf4d01b640840b380cb00b6093413988bf048e07c480c901d0aae409481783e3046e4dfc663835f205109367a680db2042032c6c08d7f205e08fc38990250aae07b4996901d049a020c81683e51eed1c4e0b3823f07c61c4c7bb8083001e40741a5853f26591c567a680db019606649f49319204a14fc81783e311b6442c81146c98aae40921dfc3bf20390ace29f82b28cbb0c241a9400d82ee017413c800d26b619749c4801103cd0036005800d0d911c1e97e8e888df7047c80946dd82de405a369c3d71c211b1e218902a846f020c11b935a8b470bac80f407981ba01e2242d02102ee404a186c23927b1029e242902f205a0f9412082590446089405390192036064c2b886c7047a0c346c085a30f0a4e240f38273203e545c15046c7a03640bc2ec85cf019a0f9c1f486c6890b0904053901b0bb2173c24280cd07ce0fa481786c7a04a1564816864b0a8a0b6481086431851121618684091b51029e99690290aae029a1dfc247068f0a2480f40a784824cb481783d91ea215c429f8259044a0c346c08d7f204a18fc24286c7019a0e741d383bf20460bcc1ab83470e2a4d5c37d872d0b46029c1fc46c7a65a173c7a8902500c240bc1ec85710a7e018c363868b2042405411f80810b461bfc66f90168d8f0e6c7578d1b0c951b0e13986c1a03a41f480a400586be001233ec2e11e8251aa33dc67b1fee0d7c921467b86ae0d6c805414d8c4a05322d3c91109e3165c4b844d78b2a164c55744398b26242221ac45308b2338a0ffd22d261607fa217cbcd07fb0ad45b643ef979e0ad45b742e7886a10bc2ef428f94e22b64542424d886e10e40d24227a4a62ef20ffc50b0a9907f656e8acd08962af2094c123025204ac84641e989ae05220f2ca89151a112c54a41bd959624520d0d5471d8d05262558148829b189c606414589620f1a09dd2ed21a103b607690d9075e40a2076c3b50752409a048c0dd1a66202a01bc0371a8a00dc129809104e635da056c4d724e9024601b82530422024485e8d771a7a02b40998d370512393c0a68d5d1a621a74113822d26be35440768d48815b094c01b90bd022e34f46b6813b012218ec12680ad0aae42fc0f681a100660f442328352815b17042e48253006e35dc09d90bd02620a3c08b8d3d1ada024431d8d6507aa068485f81e9015a014c72240ad8122094c01b8d770c7642fc0318231028a06040568d1b1ea106860b580df044e053c6a88d41010603ac3d782391af505162e38ef0827704ec0a241899c623b8a0a2c03704a604e485e413b812200dc2f685c10c7617ac2e3825305520a8414481171a7a04d46ae8d091a9204ec85f8557088104ee10882271aa2053c0ca813b1a8103b60ca8d58812300dc0488d4c814b0f54279835d07f9024604880370bd6094c07682a9022e34f4698807f01ae35b46bd823d0149024604880ed806e17042e48253052235da048c091044e068401b85eb04a60aa408b8d3d1aa235b404180df014b0f647bb40919af600de2f58253006e024411380ed05520a8408b8273014a0a240a280db031237d40d0c235047a3b2a0c4c0db00b63a2c6f381891d423ab4041816b251e51720c4cde7029a1e246de814f1c2d051607682530bd60a84052828904e60aa408b8091044e00dc71f8e3b046a37d406e8e52814b03b42f58253055206240528ddf026236dc0728e4702ee06841508273022e394c8748e5f07b20512052c1a1010603b42f582530552045c0488037007a016c06d80a51be605b411b8e011c160f649ad937f00ee1e3c1aa835f1bee38cc6fd40a581b600dc0d0819504a617ac07682a9031204c408b8091042205ac0528dc7046e) (ReplayFast.packedGroup 6 0x322a0a0d38b0a6104362f885f30ab6340a058c32119c102be1e783cb060236a2053c17f25a902564b5896f089625d2048c67b06ca400203dc313070500461ca858a801f189c2f394a4801b4a8c12c400b924e253c15a893a800b376c14f4001800a12d480b800501623d34000902120520a240074001800a02c400040058cce002c002901b00030d1c809800101a602ec7a681f10aae40a480b8769204900168098f4d0696001400590130002034c7a6901702d619dc80f827305d6003404180810d8100368098001202e05ac0698f4d00b63ff2002c00b202600040698f4d00b607cc80c901f05d640a480b811f02d6001437c866f001a000c8a14005a026405c0b58f4d023e020c04086c30009003600080d31e9a1e3c03b902306be14ec02b89e32049002e809800101a602f47a6805b204205dc8149017023e003480d82791bea002c80c400d801a4084007cf4d0d9e406401e80012026405c08f902902ee034c02d86bb048e068c80e823726fe0ffa006c00d203640a41c38f4c801b09cc809902102ee000406980bd1e9a016c1268df5203240a4005c0050df24d6c3d7866f2712000c008878f00ee079c811835f0a7e37c48124005800240a480980d31e9a020c005901d021a072494790230cea1e3a000cf4d0002001480d85570e25001681486a5205e0254002901d046a40a40f58f4d00b60244041935b27121f2403d800100ca00340079027011a0344122902104f2404a007c095000a407411a902903d63d3402d800f012301ec002901d032e407c0008065012a00340578485048a0bac0688259011a40bc10890270af60c3203dc005203a08d47a6902903d6000404a805b07a20fac1f3902d204e40bc36e800f8af6020c9bc40059e9a001480f81f3203240a40f5800100ca016c006839b014e07241f583e705d6408c8169027205e405c8108365010a08f40b686d2800b40a40f5800100ca0254006800f073600141e883eb07ce40648169027205e02149fa823d25e20dca007d02903d600040328095001a407404182351ff24e24978807b001e03441e883eb06e640b2007d01d011a204c007902680f7407404181eb1e9a016c122902f204212141df400f8a9e162c817857b10290016814800100ca3d34006839b03920f9c8119027007e0d9404840018002409404a8f4d001a40a40f5835f07aa01ec8138dd726ae1cb4007901d01161c8480d83f9205e4bb411e8005039207cc80c400fa04a0254814800f0282406c0bd9012828307e403d90270002003420287210b1640bc2bd8892801f07e403d9027204a3d34814835f00020034007901b080a090c9ea87210b16158c45b902e801f02547a68dd70e1e4d7c0cb8235028240bc242800f048a4b820bdc3d51e9a07ac02d901f05d640842428279046e4e243e4407b800200340468721203640a48128f4d205e08f400281f3203201ec1298d3b254d01ee7a6902f205208f400281f3203236046bf80a7203a01ec816817b0c7e08ac0e392db153e14ec1e7949682f73d3411e800503e64064053901d00f640b404a848320460acc80b40a7848220ba000d025012a3d346c08d7f07a205ec31e800108f240bc81481d72036101485f82310aaa158c2ad847b204e0fa4816807b203a029c36385de88f73d341af81eb1bae4d5c396880b07f2408c1d3833483af08441e88f4d047a00140f990190446407403d819703ad00167a681eb000911e612980008463091c3678230870f0a2480b4001812a40bc7a6902906be07ac8f383d100b611e480d83872032407c1759017204200040b682470df64074663937f046d11e67a6835f07a208f480f82eb202e40840b68141204e0fa4816877f0c8611e439843878db24c8a0bdd0251b0235fc1c3817b23cd0e1e108809507a23d346c08d7f205e40a431f82250456407480c819500f6075e186902d0af619920bdcded203d0256814817b205e1c5480d8545204a14fc04a8f19204e0f7c0428065047a3d3402d800d03d6075c120839b04b20fac111902d203207cc01e86dd0d924c4203cc36909d2377403c41d783d605ec817871520361514812853f012a3c6481383df010a08f47a6901d032e075c81182ff1be241648f3902d0422003c36d8373a76e404a0ebc3df06ca11ea04ac3550e2a406c817823d06ea0dcc814902303ae0034032839b203a3d3401f902903d640ac38a901b07b2025404680d1048a4b9c1c38076812b0254814417b8e2a406c29f800d049e094c8179029047a1514812806502f60d541ba83732056408c0eb839b01a240740468095812a13cc80b41d787d60f9c8169027010a075a0bdc1eb001a12f47a6805b0e2e3c641f59027205a02142d190210c8605ec34886ff0b4a422c2b88c372039075e1b9902306ea40ac1aa8f4d0dba075a38bc06501a200b41a947158a7e1c4c7a641a5834a07b2389c80f202e40a4144d01f000309cc14482872026000481047078a2e14f2363c287203d1a961ec902e8ccf12f4817466587d2409a248cda9073e12a424844b5a03608f481741d780b613a41eb81eb0df21ca43c181d7074e49d423884b4812b0f6481380ed03ae15ec17a8094897b0f64814400182ee047c000870707ff07ac6c08d7f00ee0d7c1b4902520561014173400182ee01740f58001000604349a2902f077f0f6411f935a870f)) (q (ReplayFast.packedGroup 6 0x22e47b98059100a04dc30d861d10ce0164032802700320abc7a992e3088212cc3b084cb24be22ec95a81ad036e46e4458459d8c4e1a0a29cc5ef00ca119486d88488a53164c398446d8ad25402234c59d026d06860d0813685b7164c2858cca858301942328c90826f340c16087e108d20b6c160846d00ca018c232813701f621042f784410cf621742fa8f7885b70b0416d88ce88d311b4234813885830b04681846d0fa60ece23281388583340c23682db10ce0b0407d8d090a7217bc43f806500c61fbc0ef852909660ecc2fa85f30faa1fac52d90cc8767128478286110f361e6439c93bb24aa339c3f88ac50fc6189c201868728920c4c1d987290fbd14a625085e700ca22cc2228d550faa100420485f504ba453492987e3035a1e6c3138cf50dc61e44189852910d5342607d845d1a11339e0318fab1a520ac46734d0980c604dc3f792e3099612cc3f88fcd05620ad4673c28b0fa90b0616d846d1a060b0467381390fdd339e97184b300ca3d4c3ed887f099604e403280630046006408587f1218642cc67387eb0a8a3e3a160c44708ca11743f782c110fd340e08b90e691670194031867b1de111b6a0180fb05b6444c01180191ee63d6c0858139088e3d0c250846110fd0b6e16d950924fa118c23682db080a51ea236c05908da20ec031805908da20140328019004a15842b388b3039622c40db8d0299ff33fc8cd446d85b6542493e846d213d0b6e43380c7018a15b468482db1a32158468f82b52229347e02c806311663cc44024d198ada46ca684d27d0bfa342423587610966192a684c56d21ce51ea681d19b231633fe2a291a299cf019403190cc99bf18c47b34ccd85a2193a664c2cb1c4d331e2258a50969b3c444c947c18f822d3265dc3e71a310f961ec83e507be492a656c64b05b915f60778ea6890f01fc042904885e7121c1f48b4080c30bcc03043b78afa0eda030c06107c64d62207c411081e00d21a3d035068e40dc1da9118992f188c6174c8b8a4a08142c34c77882203e2639cc73195a0c846644c5d8a1606dc29848ff91fe4a0254dc44f08962a6a5eacb5713ed2e0e9868b4b939e2c8e0da81b714bd0e46204843e86570cac1c849e18076036c092807493b327644f0844b13a92bbe13893c703ed07262ca81b503912b760bf83e925ae00c47334aad955a33342cb8ad2955b16542c98aac95b3536456985911a3d2b369b58f96952b2b3454a94b3166d2b3648d891f08922472565c62715f52a5622b844d16352a362f28e50815f18f40574a4386f63902519c60505fe38e41a94a13a0d62f9a508c44b1f2d283e2f18e508e57164c39545098a1242d244dc7590e02061444d92bc8cd719ac40a489b913613da4bac2b11c4d25be31e8506922b04847af42d78c7a0b5a484c5930af523fe82c8f5291c3238435b41a18c1e0a82060c0c12a8e0682478c0570a76278a470d345175d23760ca819323890686306932b0341236e06a936091a30ad456f41ff8be607fa45fd25526111e360db878c916f2fa42258bec916b22d4637844d12bd22d6224845112dd213e2c185de885f10bc611476982d21da237dc5930df509063048240905f05ac74440a581be029240ac4a1281d204e24e8eb48dfb035c37e480b895e28ea0ccc3d503311f2e06a8c768f9318ac7c647af8c0a38e23cfc07f18b91e762c694fe8f1f179c9c842b988120ae23c6c58d28591e2e2f48e8c8f13165446e46e18b2a1b823c3c4a12945077e22381de857f047415f439189520e423c2c62d14851e0e25588fe8ef3138ca6547759aea1fd2029c053257d1da606b818a8eaf05f493c467b8b9e1f2a048c0910cf60d841ae83591fe90246048875706ce0d8c7ff4757a4760da47f84091812248f22b9c57324291d3612581f08e63128c191844b1ab51cae2f186cb28921d4c2d693ae8e5311f41bd81448e43403430b47178bfe13549d847158dee09fa26cc4d90c951c4ea2486110b664f4a387c2af1e351bfe408940705c911fe201937308fe03eca4946fb894a4f7236ec4a5293d1b662f18f848da7142c6c246cf8bca142c2c99289275d1b2628593ae8d8f12b428146c5889e3492048c091248d1b0e19a833b00a24a0a360c60908811a962c6859515251a4615c839703d20342342c5e50bce31f233bc5eb0bfe34642ef45218a3a1484107466d8ad2025a333c26706111996316940a8b63455c87a811f1f7d1696285810c8b4717d490c457b836e12122aac4d509d7102475e44c78eaa361225ec5e90c461b8c336929b0e0213ac1714327808a0c9c3428092890b17a436a86330e3e1bc424244b58b2a06e43b292c7090b39fc297447b8a12161a23cc4a12415101614d933287ff349c4f343f98af2162a1e8c3d50ed10efe2c694f4873717cc96443879fea0eb47f94347a06a443a159c2b3068e286a1b9c05521ee0cea1a7cb1906970c8c58d4347941e0acc18e8a10861b01546c942b38d8a283a0c8c191270202b2144c161009a057a13cc6cb0b6614b2126c5930b1e3482120c465069d08de25b87568463131c0a4422b806613f410641eb836e050413841e7872a16220ebc44b28910726a63852e834706049d041978eca4b1c9e4852e82f7164c2c68cba821b0c8c1e240b18f2e17cc2f885b10b5a340c0868cff169628cc0db826b0dda1c7c29880b10ac6) (q (ReplayFast.packedGroup 6 0x227c7cd41218cb6048c0908fa51f420ea47d3465b8cb6047c7fb900b0752402232dd1770cb646021d7c3af106a0eb41d4906c906b48341da906e8047008c7cc83a9076a3d621d7d071243a0ebc907482985923ed416547fd8ffa26fa40dc8f30c9e4b5240bd387100b03ec79e47fd837226923f8c2af1b651fbe12b87eb8f5e1faa207c1b510221db436892508033006420743b780320eda029c01900a5030600c80c08d230064348475780321d5a1fcc01907f1147e00c851e8fd7006466447e780323a8a2cdc0190b350b2e00c82ca8573006415c47e380322f423f0c0192a8d1f7e00c92788fbb00646cd463d80324a9a068c01901a100d600c80348b9f148ca5645cd8646257a0f3c39503ce1fe40d485cd0c790b4e16984ab0c0a13549e693b0898b164c2c68c74870f131461241a1898a06841c386510b9e181c2c3907d18591f5e93785af28911f563af8a72878b129419185290b5a16bca1283c48ea71bec755453988a614e2342c2ad293913460db850b04ba4c0c83d42d397b213442f582d30d0a18a4938806317be2f6c5398561093a16545f086cb0ea620444f347d3a71620423ddc46b0a0d1cc6a648be487ff2f7c5f28a730b2a0ffc57a44d189a231f46418731153235ac58d47618a5642ba398c2d30d8718a4344c03724e11a0e107863d849219320b1c2af01420bb40b1837b20fd15e6720856e8ad716542c68a9c8927147424944d185a62f7c5ed8be5093a134453985950ad653242bc456b97be0b4c2688a730b2a2f6c24e84ad0ad615e69b38af489a32f6c24e840309a22f74157939e8ad7111c70344d181424efc2688e1488eb0ab4236c4b1163d0b4e5eb8bd908ea0b4c236856b17bd11b62fe85eb0c9a48fc032825308d10b4e1698bd688d3092431481a908da3282169cbd908ea1a145ef82d308d2151c64344698646164c252856508d2158464d456b97b615945f142d38646164c25285fd0ad6193491f818100ca09241698bdb17c2100c7bd876b0e7e1a1c214844724fa0a6c57a80ff127901962c480650b0d11d623a8bd68ad700649e693a10302180c28e8e4119d2346c93a927904aa124a23acbdf17ca2f6c5ec83230b2611d41b54565a9621eea2a3c323094a394229cc6fb214111d63cb94c888db173c179864a88d3018c72c43b38d864a7a1c3c5cd0341072e00c85788343131432540c5864630ca05bc97505c101962918b4880c732943138f8b17b5016626a843e804f117c7034025855e29ca011c3871ead006606280592876031402c80b7108e02dc03181a10032009c0628a0d0046042c03293950532117c01285650ad6219442688e501fe06dc7b2908f024642c205bc063018a01949ca853f0ada02da031c1a10032009c0628a0d0046042c032845f00c6424434441a1818a009c5068468816f016401380c505325012032c0c50ec212cc51880650342031401280270046006402c8f732a8622c40db8a0d021622aca3d80ff2151019605b80c4804b03140328025016d04167e185451fe10196082846d0766072c0d680c500ca4e542ff887f0ec212cc2228401081201643ee88ab10b620ec63d80ff084a4dac8724105818a4e5406281050ec111b681c80c48767009c50680c483bf0d6c8ed41cb818a111c2a38025818a11d400c802518b20712062c0c50ff904de2c9859c820b12cc45940c989663c7a062d52508da031429c8ac508da03140648027052e21fc0828851108220d4421844b24a61e6c39c8137142104160828894826f03ec6954105818a009c23680c9052e21fc082885f118a17d422586110f364b1ca31813710510416062802708da032414b887f08ca04d407d887310aa112c9a640c5818a032423681cb093221fc15287ef07661f843f181df09621f7c08287f1096e17c476b94ab07563c12082c88f004d03160e580c50046006408b810b07664b54013815b04a604121d9c4ab0395032601180190192045c7b640c988da072c31e887f004e0ecc3e987e10fde112c25884ab0fbe1f8c17782b101921f54929879b0f321ce495d868728fe0c8ca06855f0fcd032601380c9018a4fec27088b28c373e7c7f184ed1fbd13de7e384f68397008c00c81cb0c36042c152909f0fad186e01382ad08ea1194430863e88ff128425b847e839711b401381cb114214e20e5c0190046042c1398027055a0b7c23a8019004a1f140e58137103618fc6dd8e371a92554c6f1446da9d212b422e846c8bdf047c08c8d3685830d6c8bc413784a6009a031c063212242e205bc027053a0a6402c806510fe1d842f784b3146211147ad885b1ee651ec2048de91159009e09b8027131202dc34185690a0e12b4a8040b78d060b0443f80b708b211342b688ce816f219c160887f030a186c05b4683858202dc01380590d065044398861b9f52241c8ae861b03e64542398c02728511a0e7d68027026e11d462c82a88c37009c01192d085830b0401384698ada51ea160c027055204da05bc0b7102e15b4aa140b7826e183c1548027804e1194a9240278ffa009c09b829b05820684474885108d202da160c0b7004e549443380630be6183416085dd28b60a5205bc0b7111111a60139525026e0a6c032846918ba0c4c1bc44698e3e1e849168894834315a4a9240c78b1e486205bc5632a49009e06380b704b20164234885b0342) (ReplayFast.packedGroup 6 0x1e6c963824b160627ee4fa94631501217e1258b0313f617d430887a30ea21e6c963824b0c1e205c86f8a27054e217c2b48ce5190229046574a278bea18443cd92c721be092c6768927144d27ee12585f50c221e6c9638b0321be314a493c1b723ed092e125892713f6092c5434a618b222982543cb6113a22b7c30b87a50e0a1e849b48a6105ca06cc0fb812520c127ee543824b0c1e0a9c42f8b4713f6163c5918ae3291a2e2a591c2af09622c8a4fdc60f04962a1c153885f13f62d1e157849915322c8e871898a950f092c5918adf150e2db2591c6170f361dec3b289db0b1a14347b78937035a0c4c17689d30df62752588c4ab0b852a1e286858d036e3dba203d46313fd092e3078407049623ee2b48797012d217e2f6865509f1092e20385690c1e025c12585f50c2221763d2865f8e0a02da125c5f50c221e6c963824b035a47dc579424b8bea18443cd92c7080e183c153855b0ad2025c237919f0cbe345c8e881f10496389a32fc9ff11f6437c4de45c38ad2262a23bc3830fc63152203c40715fe101c23b85f50c221e94382879b258e183c8fb865f10ba53c442f85c319dd217ea768fdb0add21763e0894710be2ff232fc625102e2e74a30858f287e437c4b844df90ba338a203c5f50c221e6c3b28f810b1a11dc3d28705002e137c2038dc3004a197c4dd94f11645137e00b85f50c221e6c3bd8c8715f21d4c57b40178bea18443cd87651f0224dc3bd858d0f324aec963862522e647e426f801693f71894a2744778c1e0a9c4fd8477189d0dbe039836e93f717d4308879b0eca4b1c543877b0b1a14347c08937035a0c4c1768b11168e11744fd4b479c523b9c27c4b118a1a16342fa8b470c422c44585852916192d1e4ff875313f927ee286858d13f61884a398b0a93f727f45a389fa950f2a1c5028a8f28c62c4a543cf811303508482981b5149525662c78a868db751240eb89808cbf17d43a984df0c4a2bdc0eb84b11df62bf22e1cb5921be265a26fc58d24a61e6431285f504ba198c8b944778bea18443cd92c712b2437c58944078c4a168c2fa86110f324aec3cd877b258e1d9449b8f8115f247e400bc04b1d0a143431285f504ba4e1c0d8880305060bdc07480170cbe1b6c2038477132639ec11c85c289bb137c26e4c878b1a321a64ac2d31909321e930850d1f3a31f60d6831305d931ee25185a28233037c08c48b992ce2a0228ac51511710f1622583c498ef18b495843d181b60f423ddc4af0f7531d61698c98890f0204243472989361ca2638c4a11d3d09e62f2827885f3016c988427587a609d20e7c05f039d08de24d823683af12840eb40eb81d60be203cc0dd00f11a46204869098cf4bcc6504c638bd24c0a54dca9b2ab12ace8a2879e804b183c01242ed8fe253e41764a9baac22a6c22a8ab28b5f33ac2d7942692a3318c229844f12a1318e4a9845b18653166a2c8cf6985b0534654944e92d70c8418f896a985310bc2ca828e9307113c22d89828cc7178c2869431082a198a612ccef0942343a603c89517f2126c5fd41638626058a5a7cb4f09422cea574cb2d094a2cea116c22d1e8d271e4e3844b138524c6498844b08b224b20c1cae908962b920a3c14703052f462ec85db01f12ede26f8c2487df0fbc6144bb3a83e32ac24f8cda973b2ff42528bee970b317c2508c4e970317d497749319262114c5ce4b2b99e2112c6894b1fa5862cea459cbb308962e8221ac43511652b162f692a2953b526c59b84a516552a6654c8b8f094a2e7254cc4a309422e2a54bc40b088129b65db844b174d29a605c80bd0c791a963528a690b1a29b2352c5910b2a2eea324c6a50c92319a52dc44b2955295e55c8ab50b2233b24c5c98b012d28c663485911521286650c8a970b1e2a7250cc5910b2e31d2509c85d18251f5e4df87d694232e6c24f8b8a937f16d421149a5a4a61e944c6c70529e1209e2fa825d01fe114c4134989970a113c5cf4975863a333a4afd2c728c5246e09882ee91d3189454047798ef250e424e8abe859f0b3c9f14861820e2182472c4af2545233e8f184b318c5232e07f84532271231699685869177183c04b48b98a3223fa459c98d089625f2458c5931195129e253863e87630ec40d241e9881207a2456c1a90b1122ae25084a514312286a2589c4913f4c344e7424d849a333a439c2cf01a1131643984c51929225624e84a1180d222601b897690ff295c5814873898a163c638486b88a6113c48d48678be2126c25b8f0490cb1294a4644c389864efa430c14b18ed217e250948c90bb128c2508caa90b73b948b948558c461894690484d8c4a307a163c2c701a1046608c8d06908f00945f2439189820e423eac4ad0a0d1cc69a1931303024efa012c02510aa2f7c1298a7328be2bd21ccc3990b09009616982d510822d8c42a8bdf17b200943988bdd24a612843cd87d515ea4a6c3ed859301f6211a3eac0630fa900962578af510b618c42c9858d0b2a52345eb8be314e6009449e80a11de621340b2485b895e216c223850690b717d40318fab289212cc25286c717ad21561698be690a30abc05084b102c1213628381311d9d21265ee84a317ad211e79e8bd690872e04229892882c712c40b1484194262f0a41dd31b041920d62f2935088d311a4326406584920192234c46900c9137626e80d08cb7)))) (q (q (ReplayFast.packedGroup 6 0x18942f186d92432513c36a85ad088e262438f8e07174e04345cc4215842a005c5b384a116d5139663e8936842b1a9428480170c4a183c2e184e514ce1644a279219042a17cc2af88b28b871a9400b86250c1e170c36d944f24320854225855f29051b6e00b8a608b870abc35285090c1e170a352c0170c4a183c35286d7030616342bd89d88d4b142400b86250bc6185c3cd86e30b1a1a945758b9f100a3d0a284c0171532142431280170e461b6c2c78017243217cc2ad88b28e47005c312944f0b1e2d92284c0171532142236dcb8b08962e3a36bd397173d142600b80c30c4a183c2f186cb2772184ca2785f3042a158c45940c38b1a163c5c84017802e030c58185f50c261e6c96389fa84f3184c3cd93b90eca09e202cc4090c0a016227ac7650e7214b40ebc5b90851030e00b85f50c261e6c96380c3102e2c0a061c01717e6075c00b82af0c1e030c3ce86d68187075c00b82af09ea17b40618c01094a207c2d144f583ae002c00b84af29d617d4309879b0eca300425285a30b66043442a41d7802e2fcc00b8c1709ea18bc28480170c1e2c0c74b81ad1802075c3b78c0c89eb005c3918ce5094a142436d856909e91c8e00b84a31802112c36dc5f50c261e6c39c80170016183c58194610fae0c7403184650542216a284c01717e6005c2fa86130f361d949dc85091a1a33942c98323094a09e2284c0170a121b5e2c98c1e8a13005c284844b1801142625180170bea3004294884d22e62c0a280c44f0ea5075e225850883ab3e5c34380fb02c5005e280800b03aa005c2fa86250c1e0a8c2b486d7012e3e2c2ad81d7112a48642c88a7a83af17d431281d70b22292412e8a7f215a29e236bc5010016075400b82a30bea2fec312860f0ad2025c7c586d72432164453b46d789362fe2280c1d5002e13963078b22802f1b5c00b858d03ff164453e40178016075415185f50c4a168c27281d7182617d40ff80170361139600581d5054614045fd84e5093630147c58bf88daf07542fa86130f364b1c40b8aff0b1a184c3cd877b0eca1926286943118fa3e02280c00b03aa1924280860f0ad20a8c04b8c350ab63e2c42f86250bea1b5c36d8591146242b454546d78c4a2a246268c4b0b22126c2d146498a0219240ea86250bea002c151861310be48643cc8b850cc62f1a280c60f0a022c8c0ea45c38962170a280c1d5001617d415185010c261e6c36b8c5f18b6313c20180948daf1d9403d89368a030abc9c7841d83d24f6c3ee42a388c21f520eac41d0546002c23086250bea183c257900f29d6140404b84b309822aa40ea86130f324954694895285471c8c36b841d001617d4309879924aa1e6c3b293b908c212bc8078e070a0212cc2608d2910860a8c6678dc318f1210e2f18ce1287e1674659479d8bda030c80780968daf1b5c391c2af083a183c257898b201e107236bc41d001645fc0eac625095e118428084c103aa168a26fd16b21a5031618f80c4883b107426f8bfb054622da26fc8b70c4a163c63d441d883a183c26f86d70e4630b43b7c5691f16025a391c59114e91b5e312858f0546168c2518bfa89bf2aa436b84de883b107415792530f3218942fa860f0ad2262c24c84ab2892163c57b855b0c4a2fa45f88beb0a1e100c631441d89be107436bc2a30c4a17d42d181d7153a005c66042a38c4a0a8a26fc625287e168c54e801709bd141605f87dc88e70abc58841ff8c4a16340ff9430883b163420dc58f17dd08e674289931cf608e436b44078b1e29d2151c58f094a168a125ca51094229520ffc41b243106c657c84a115f90476312850d1cc103260ec81fe812b0abc0508c708017092c0058095126a114c5d140958016092c22385f5012a256c309879924aa25fc2258991021e266c0648d28821f132c282409584961164229800b088e1eb4672400b8496002c04a810f126624b422789291262111c7ed8939023a1b6430785910b1e240c591892a823b1274405892e821f0254005824b125a113c49489311fb61e7449c40958496114c22d800b0c1e2ddc4988843012a043c2c8858f14ca2c8c5c5410f9fb62e9c36c810f0abe2e82087c4bb0f3249543cd877b0b32478c9f9876f06f611cc710915a812b002c12589311fb62e9c5cf858d0db22e7c5728f9513a9002e04a85f50496043c30987a50e0a1c8c4a0844f127a12bc77d800b05c1043e49d8095812a092c229845917f612bc2fa86130f324aec3cd92c708a6047204ac24b08a602542fa8a890c261e6c9638407161902562fa824b088e0a8c309879924aa254404a84af021e2474703886b124a43542cc85631245043e1258951012a17d4309879925761e6c96382af04ba47dc9c388170506043c0d885ed0186250449f894f083a163c36c41b18c4a25f44b8841d0b1e168a087c0470c261e6c3bd86250bc61434742943103621e4407482f7021e352a04ac09512f72474225891e812b17d4309879b258e18943079387102e02542c785a3083a128c4bd49518bea0a8c309879925761e6c963824b08a62544257811c92a750242d1495188b2114c5fd411d95f2114c2239387023a0a047038c048547183c151824b144e254c4a8844b12ae3f6c16a800b1d9e3b4427c4a278496114c5e3485f84ba2bca125c24b16e2092c42f894a8a13100c67a85091005217e42f85f50c22) (q (ReplayFast.packedGroup 6 0xc8c1e288d716aa1dac39f88a9094a0c8ca19875283c712ec3cd86230cbe02fc0f1945f06960fec393434ba8be13042c98a7483c713c40f184bb0f362a74311875e83c713c40f184bb0f361d942ca81b506962044311875f0ac62ba2278c4bb0f361d942f88a4f14a226742c9875309e214a42298dad1201197e05f8c23017e259c5ce86d88a5314a419187c10a6913d69c58fdc83c70fec31184bb0f361d9415684af0cbe1c9ca2f89c313821bec25283231efe13d458181e31de51c9e4d3899d13521294a1a465f9436289425288b88ca30c8c18f8c9486971d9425a853506962aac593434ba9c20d2a2d3c3230a6913c619186c50a6a06dc52644c19a4e1b6452884a5149d120e4db8a3f1ad6273a0cbc1970f82120c22589c7144e517c4d441978a6a3cbc58f8b2b09761e6ca2f8197083e2ada241c7c1036a06dc66344738c1e3874a2f8a9a88734f443bf43fb945626ba1f8c5a709e210e213ec2ad0cc9084e15784c083431294227831d130502fe2ad80be81f312ac32840bf8ad2120c0d088bb0c522564239860f04fa0fec3ae82130a7a17642ed8519017e0abc25f809d02aa056407c80348427197c68a875d0422181c139852707ea197c23782a91fc2485c8cf91d1007a1a0c46e91f1037e0fc4109465f8c521d741fd82af0c0e17b425f809d02b20c14099828527c509f6241895908e622ec4ca827d0a7a146447f84470c2e30b43d2865f0e4d09f64ca848312b222ec0d085ed062628cc13e92970c0e18a42238c911036177424a830484fb185c13e8c2c932b22ec24181a10c0e13645d68b168907068445d87070a2e181c31485ed059e2a7c2c2864b09060bcc1fd8cc292b306842658a868e4f1c9c4ac8a929307178c4c1879b0c2216aca4349838e7226fa328c4d51bfd140e06792ce88e715a423944d788aa116c4ca44738342223c45d44078a0610b4283420385920bba0d0c2030016094c0d042038c1e068420385170b0e080c38389830ca219b2203c60f08e606862ad8ac9034232a451d814d080e135a564c4ab1476002c3168ac494772a1c4c18a3b0e0d2a1e307866c8f3b2fe407f89428343183c3ce82ad055e002c383866d03422a1a55ecb030c4a135a4c1c2ad0bda15a4332825313052a9e0318d731e460d7c79c48db9eea236a328c65106023b0a328c6511d852a660d98e9694773e2c54349bf937e1b8a4c1c70719b228ea4b4c983190a114c4b44a879d86479c9f24a679fc2467c0f98f8923a1298622786868d4734fc3514a558b2616545314a2b8b2616544d3496797de165c53e48b98be2188c25d92190f3626bc3af8593134d101e45c8967080d26be4d7859714351ac635891968eeb05e43ba4a2799e233bc5138a2a94772a7c7618209019e4f92518d2751c81289e4088abc942326b425089a894072b242c68ac693ff0ac49f1412182420d1a4fdc21b29b60b824ecd4db043108b6027822c8dd7116437540658c0a019471348b3940a27f450183c513fd135e459944e80cb135c032864a916722cc90c499b88a625124c9c1b512510b6e19182da9273189c53c48ef8bca23ba26bc4d70c99217e3128c2a8cb34bac32645898492136e2c385890a460e720a4c4db0291135e6e4864a8733135c49c422b839608ac01a408b90be022c0e58399006919465a4839d0ca2033432c49918492161a4c4c377253d22ce2f985f5116525fe3028f8b08d311a432549758942304a4b0cbcb09422f1a4adc4a517f5254e2c9863292a3306c8398bca8d23164c2ca8aa6874712c41ca83a30d2124e6667859715a924d64ba8c749267179472c42c19f220d94160423184620342266c4cd1eb9249678c8715124924c685292828b9b25842e689628e2716ac389492d885e0c8449546d796ca0ad45e245a38b461b5a38dc6d50e3649bc38f93aa8727148c115c22b07251c5629185848bf317e432387150f7d24ae6028bc7056a2d9a278c59509e1129e31684a6925317948a7492586a63c6406788ac923b189c60745d182f244f2269c5d10bba060422243938726162a1cbc39709a518261ad91b48a3f182428f8558899b2474843423b81be08ea264c4cd099218f22a7d43703e643e209dc54f05cd03b6076813b219d248e25883348a37146c29e491d86d20d7c8404903848e2a7a431c8631f7d225602b833890c7472c1af91ce90bf161c2c4808d0395216e7de91bd06be46da421cd4303e60d948d8481780aa0cea3ebc53b01211aa68cd835f2339073629d81cc83bf077c354476f9f723eec1ab8fb68d531aa47e44723969a3e02354cfc306ae3f120efc1df06ca0d7c8ec41df83be477a34fc03b007200020c7c0db031d1a6e34f869906ae1a6a2b9c5730e461aa47ef472390c60d5c7ec46db819e4dc21dfc5e5077d1a961e182908bcf46747ef81f3239d170e36681f68a13179c36a871f064214b42dc926e89bf425c7d443918c1a11841c844cb89963822260c62d09561f121c5ca79093a29da10ac38b26b904361698b24802f30fc1918c4c8017005c0058b7081871304710840909bd002e10a800b0186183c086407987ae01e2086c461095e403c70380968187002c10a82a30016005c10a80c308c204345c68a10821b126451d40c38016005c10a82a3018618942f184af0a121b6490c86d50b5a1c7c7ed8ba7173204345de45098186) (ReplayFast.packedGroup 6 0xece19083b287632c0c0dc89b2851718042f583b105150b2e16588f5036e2402132c26505210cc6198809f1b1511ce312894a88b70c84593445988a23cd216dc5e5094a0b6a1f3c59507cd10e615788dc83cb079429643e7837224a21f0c52311fd0ece38d85b30b6a509429941e58b6a07943b542e3a35a46bc1af876e85a3149c63983230eb90b2e0dc88f6851f179479442518b2a5062123cb5509422cfa0fec5271301079639f881483070c8418f8c3a82cf0b4414541478012002c31586890c1e00240058147272612c40b381e50a3a33a45ca824704124efc00f802f0a0e10c428f4167a01e051e307800903060a9c00583b302ce1e6c293814703fa149c012828f00120b54307846f059630a490342318c1e0796293856e828f149c0e3860f0012060c153800b0766158c0a383e100120b540b3879b0462465c9038377059614ac8ff41838a4e060c012800900160ecc16a860f0542071c0fe81e508aa1f044a8919683fb0e542bc41e580120ecc29381c70c1e0a840c1802505aa059c3cd873904a20b2c4358c29127226840db9196830700241d982d50c1e149c15081c70ac60f9c0c18595185207f40f29197240a0b8c3e043e78c1e0024150800b07660b541f0823108ca481a1f0c527038e0b544c49207233e299ca20889e876725dc92d8e26851f116c22a84d7123e517c487423190da00242938c29051e08c4a27432b8676205ca6a40d781ae3682177c39507650b2e37482518ef208c66b58197a78a531459b4175a2364b52004c983001208c415684b1252609443d782cb032d05c60b885d121c105c60b88175220908c6004823104ae1ebc41442318012260c25882ad032f08d432641678976185c30985f514d900261298008811f0ddc1c14009930649ac15689830962023c0cb80cd0c1e0e9c93681670012057c0f484b1046a149c2b182310d7600cc6d4833b078d0a260db8b02846308c42ac42358b963f4a0cbc9830c1e0e9c258808f24da059c004852710024c4c156815f09620bbc31e8563004a4f6c11881970d7600bc01992d506763a4c0484197832e46fa118d29513c605120cbc5cb01660f9c2ac4009855a0a9417792eb0db64c4c9cc818102fa43dc24894bf0caa00bc31f86bb1c863ac47748e1f1bde355c76c8e8f046a036c0044167930608c404784b1055a183c29381c7032e0f84195827d02ce3b8c232856e82cf09f4156815f022e071c16f82eb101e0a240b38783123616b21f0c52703061654501844b15710a260e388010c7a30dc4078288865751e4308879b0eca10e41f0832a85130a242b744399f022c0c6b58a8087c3149c3e081b712c6531455e432ba7761ce440f8527090627b44f5849d08fe1d7c4d64289a4da0e3472e827d0656052c2e481ab0069065e15682df054a0bbc3a6931302ce195431f8e431cd23a3c6f78d5703e6047c01e86728307149ca3c92ff032d057e08494d4828f183c0de8d6b019325ec2298459166d023e4c182310c1e49ac0a384cf20ea3ec429381c709620ab477985c10b9249b416f82ef0ba60a940b3817f022e057c14481611d2603ec083808f0b5a11041158473068206ac2b181f901921b840fe84bb0f3633ec3f640c9938e060c0648b1e828f260c2938231038e12c41568ef3028e3ba47218e690f8213b476e4147828e260c935899105ba05f415684b11de61704936860f054a3a4c21f4147930649ac1f0860f046241d404f808f1f62149c0e384b1055a3bcc2e4926d05de0a9408b85d302ce051c11581ab03f21cc42398e2b06aa1f047418e371cfa10e462247319d7a12c439886170f361ce49dd84b514f229ec542847f14ed1cc630786170f360a9475e85c110561ce436f8527004a24e42ca821c8ba749ac7d88ef70c790f864c1926b09620f844c882dd02fa33121f0c98324da12c41568ef30b82260c156860f07c20bbc152891b087d16b67408ea51cae35c401e8964899f06044c882dc84634cfc4c184b10faa1b1c2238253099e16b430b879b0eca12d41188cf91f022a02267c5d3099e18f22d6c9830faa111c2d686110f361d94363933f09620ab4307823116061cc449b82a51d260c4c0bf88bf1c0508c63ea926d24d61b1c258860f172a4cfc1568a690e6208c41528e9302fe32742c3499580663fba375c6eb13362fea239c60f08e654d24c9c25312e1260e1298982917722ec66849838a4e25c24becd6b14ed25c60e381e292c7165452449598b2a264a171c4bb0f4a1c147e684ed05c508963158ce9006e089492e493994a222e4529486b8b2a35ac43548dd98ee17143fc46e98bca1b8c3748acb037224e243cc879274522fe1f4863c9177344c1e28cf091730c8453048a99e5e22fc3b145ad970253b457845ab8c46308a11cc37b047101967c5806484f3178c13c85ad0b564d42367c6270d9d1c4e22a871290d752ac5a58baa8e5733042cb8ac68e27164c395831f0e251d7618f8c7e8e4f21aca7e46fb92e225f418e89628b9b25ac2e6466b8b2a164c52746518a4e194232fc5e51cc1168e257815e84eb0bd413a44d18bd213422bec17f0af914a6225866a83c7078c447825303c620043f744f18b46513a261d34f0fdd130612e89d084634cfc261823086df12942c9943483c7094c0f1434b863a0dba0f1c1e30cbe0d2c6b58a848697273c59f8a5f1666))) (q (ReplayFast.packedGroup 6 0x47441988fbf239e455c00191d30056472401491d1001a0d542d8803920b6053c8968169188a1adc9a283268073037c2d880390f9619c433a93650d72024c96e8769074e0fb2001d0f5239e00a48e8800d06aa16c40bc8fbf007e4cc49be91570006064201fc35501ba0f5c274868e8057455c87a816b239e00a48e885b1188a1ad49b2876720b6053c470912c8053473c7df85b10052472472a86750d72455c06f8d5f20b6053c8968169031613b405d91d28053455c87a800d06e2472c1e88fbe801b00a47df9157001a47240e4803f01b616c403b86790e12473c05d877f23a500a699d91d102723452006d0f5001a472c8ab8fbf07a2473a006c05505fe1ec4006802b0052156c9f6400d801a01543d8853701e603c402a87b105fe0cdc7478e912a4e44742ff832e801b01543d882ff066e00d43f3805b096220d4478918b23a202b47478e91001a033c6f8855d15363874a648c6a80b701543d882ff066e20d40a8912d0b623a3c748843102e23efc87a915701d6016c0ce82e680b71a0406d805b096202041d380ad1d1e3a448c586fd20b64754784800d07ca08cc1d2415180aa1ec417f833701de0ed48e8810b09620544233898a876b111c02a80ef071b04e4085433189e6455a193cbaf21e90ae63e58fbe845f03648638092825f1a9c09740cb876a0c9a05dc4310662472a056c22f22ae3efc01c82b923a2032c05d91cf09e602b409586710cea4d9435c8769225a0fe48e483f7074e0eb41c643f99f7e0ae48e88039017602b433893650ece473a1fbc0d301250fb6896838d997e473215cd1cf0572472c7df915706630f4487a42b98862032e06591cf23a6092e2769156832f0ddc44a40cba3a6038482d91571f7e05bc8e783d70176034c05e81970e5a1d3c1fb83a7075a0ed48e691c901964f920cbc0bb26fe065a117c0e120b502ee8e780bb23a204ee1b48fbe8177218c8e780d3017a3a3c74891d507b206c48e981c9239237c417f813b0aa643d402e81791f7e038482d91570b6201fc276822f2166015405d91c7047e1ff205dc0b9017602d43f08cac8393473c1b28fbe836310c443141978b621f2a064c5fd247e37243264019980e3e2c60380c90cda227c00c8779036207242508c0480330324336849901121d6c0cb821107260e540a58e410ade0cc484a83f90032026410382b88393306c0d8c19707da17c49de838c819315842b3824b113e1d6c0cb83a7019225840d888a1071a142c408886d0391091ea038810829306cc318879b0f4a1b7c963886b0441032606484d9180e18b40cb8499158a284c6b58a9c819313643078c07055a065c1088149048e237433281c7049639a42b18297019211bc740424b832e084412587c109421a42123c4d90012301c31682ad071a08d62f692688293227c46e8c0709b20ab424c823524da10cc43c8149184a3e541234879a4da301c93588dd09b21fe425d879b0f321dec92a88f5160621e45a748f58c62349c1c648dd980e18b424c8ac4919f4e0c40844d989320ab4603862d1e360fb20a4c4d9029218f2450cbff0942305244fc9ef094227aa3bccc010942305a1c6c97517f9065e3ad877907da227c45080a1106a0abc24c938f071a18c40cb438d87960e3426bc1e90fb9065e0cb8d2709ad22fe69389ee9143228441a8c129143128445043ed9806128460c401980320fb401a48b1859e0342208c55f012d052e0a58411187122a6300951e914320d45fe475b8eb6256c5f647798bd6126445087790e1e18b460347798cca1de2450c2af113f29dc2508a7a90f3126431888cf174921b63b686f110d751ac13882610e0a1b4417082e503ee04940b682770942383242dc2cd0c9d20d62b38b22905742ec96b457d8afa05820ebc73f03ad205e31194448ffb036c6a343b18762370c28f47e381fe337c78647838a760cd234dc56705a51a4e2b38334807700ec6f0443589162d220dec1bd086a3e9c1ae8fa8886b0d7c1b09182837b45e47d1836922f5032606484351ad606f231bc9b50c6e2d5ca288a5c8c6f28f45ab8ad2828700cc31b86bb028618b43158021006200cc94a87e30d3518de0198637108e15840f7869316c6279c0ec8be08c6f18dc31a856713151d7e15685ed0c5249a23aec633279e48623a6c1d91afa518a398c4a101fe113444d8425a58e1ce4212472b8b321634454442584da16f4212472990b61c6e69c836906ba3ee2374c5670cd9183634f807680eb1a7c03a41e18c1a0782370c7c1030a07f60fe9053162606cc5474691956a4ce459c467384a6071a2e9c0090015147e28f87fc8ba31a44395432f865e025a2dcc2d501650afe3cd93bb10f104a648381290b720afc0938f7c8b7304a448a8f628b6b51044fc45ad85a631d43288c78873b4f7c1ce43c38e9a4ab2132c3c32559030613280c103d915e69dd847c84cb183413245338bd618a4938442d8bda18a454f864b085a330a296c3130e510cce2f489c8865b0cb419987e082bf0abc050815f126249fa295c5e51161074e1c18c5506260dec0e945238c462a1228fc1b7036a293226bc4d71446127451644d789365372267c2af16b9120e0db9158855749bc2dc883484070aac10143b1960606dc1d8424b8a4e1f04250824b036a120a125ca11036e092a248c8a1289606d452943b38bca0eca241c1b91385) (q (ReplayFast.packedGroup 6 0x251c119830286131ebc66688b0860735ac38589050d8624fa180c94d06024ee430986170be625242af8941089e24f2180c94d12320c044a1838701b20c0c49f80bf094606b410989050b2e1bac3c5430386120c0c48243098602250c2aa894b08e60e1c4a685e30b22006436543018e0618144a685e30c4e02b406c849b06020c0c48286cb0b22252c26180f912750c0e31490f0860325342ad89490be6184c3cd8739127e02b44a086eb0ad21a1c18e893c85cf142c49381b727190b5e0da88ce85971ebc5db87dc848f091c170428f85321952013c93d05ce12bc2f585270ac2244c0e382cb0bfe009c22f89170c4617dc3468f1b0e52244c2938f1905ae38846f88353121a380c18483f11216096c201828e85cf17ac29382af09f212bc17380a107060dcc0b242e78a4e24f44b583350d31075e0db827103d6075c37742c3855a3c6a15cc233123109fe69388f88497159c5ef4233836e23e2117c593094615ea112c765036e3ae2103c45708a22fea101cacd270d04762f2811c83ab046c41b41cd8c5a20aa0e5c3030675072628e83e08363115c520419d893a37f20ccc1d1108506463128662831717942a3418788ae0d2a08ec58d0239015e02b81cc82e712bc22f850682e318ac316814302e505be2f1875c82d302b45ef4151844a15ba0a7c58d0c91052e51c8bb482730a6410140298e724eec01440f9a5561932079c6a91f6503c600c86d881d7099c2e740d981b203ac2b68c1881d703ac2b180d881d72bf406c80eb14f635ac07940eb982a17cc57e80d901e215a40758c1281e3184c3cd92c70eca2bf406c826b0b7603c4079c569182503c629882c306260e0c5f640d993de03cc09c8c1501e203cc60c94c9027230542f986110f361ce40a58bfb01b2220457e8097199a1ebc16780d1029e4b3446580f91289053e5fd8bdd06260c749658bec82972bf40d6814b01b220d405f85671831052e3da8a7a8273156c06c40f181e22bf2079c56701b3036460c94c918262bf407980d9183204e407d8d6b1e7a29ea09cc0eb20c103665ee8c1315fa03cc06c89ef0272306c202894500e604ec2998a7a827706dc25a85c28273188c2f58bfb00320c841df8251182e29ec315927081e703cc60c8bdd18262fb418f859315fa04e44f781b70a6a1db4368813b080a251209dc07303ed04e65ee8c1317da2bf45b589ef02330c7c2c981b72006249a079cbed15fa304c2c988be81e303c460c8b6b03b20a840058e97000606dc4818c1281e330645b58253153229ea06cc9ef15fa051c60c856101b23052075c1b713dd03665b585fb03b254740db839b1832039c37a827f05624ab406c40e7a58e249a06ccb6b12a2094c57e8a7b0fa6249a06ac2a90d49032e86486c881771b4c7968f7a815b159c47d40a58b2e1b2a051c1f319fd016e2b0880e80ab335c4dc899f0372276a020cb83147e2b540d98b58800f0b2c003403f830e0b9201dd431160500e60ec800280571ebc3ee401182960e5484a8c550746027c0e5822b040e0042014c40303a9004e5228fe4801b15841e14007922224840d988fc8007455c00190b30b62001c0b791cf01be13b40c586b7268a00a2003c007239a00341ef91d4801b00348e88003216616c48e784f300763efa006d1d30862218c8e984312396001c8e6800321660f6c01590f4800f473c8ab80072392004c00190b3001a10c48e590f507aa0d5c6da802ba522201a006d157239e037c2d891d302de13b40c586b3000e4724009931f2662066400691ca8027001c8e49157000642cc8e88013225a039c2d88d4b0d2e00aa003c00700aa416a009d1cf23a2001c82d801323a60fa424593e72392000c859841f009243d48ab84f30231004e8e791d10b6213a48ab816f01be062c35e870900724724009877e8073037c27485b102de062c35e870906c61dfa009c35d007e472a006c43100b6474a003d1cf01b2000c85980410b62001c8e8800d23920d8c20f8767019619fc0099276801b001c8e891cf000642cc020800d239a0eb41e9813b045d0036006803f000e47448e7915709e600e47df400d800e47448e78003216601048e5835d07aa08bc1d691cd0602455c1ea8003216601041ae822f075a47341d380d90b6213cc052872f0d72062c3b4816f225a10d48e94007a39e000c85980410b623efc6af91c9014600341d680072399028e8e785b11f7e357c8e480d910c600fc21891cd23a64b7433f934500b7000c85985b100510156784805107820c042b4833c800f000c85985b1000e00fc21891d321ea05e43fa928f0cea0ae2003d1cf1f7e036443191cb07aa000c8598041060216c403b866f0cf24c7c3848345002643d42d88007251e0f545d78315225a474c6fc8434807f015401f8fbe80ab474c02a927508e2473c00190b30b620f5c87a824b0ee901561d383c120b643d400190b30b6205e43fa869d26ca361c8ab403f886247441b491ce8057000c85986ad074100a656d90f480073a4474780030052416c056804d005600a482d800302ae3a3c748925c805713e405140298006138c01491c91f7e455c015912d01de473c01c836923a21184a98403981aa16c43e580390cea1e4c8e9402ba2ae3efc00184e30b621da435b937f0f9612bc28381b1277d00a62d88fbf1abe473a006c7cb01aa3792001d1cf0052) (ReplayFast.packedGroup 6 0x17c407185930ac631442858009028e149c5868621116503b600c80e30b26002419182fb14b6158c63040e38012051c5e280d900ca051c2b180e317323344916879b258e2ccc4938a1e81c7051c5f4814716ca112c4d240658012174c0a38064818f006406385951ad61b6458340c79ad6031a06ac9ff05c1031e0638af301aa217430b40d581b2112c57c40c7911e0022051c2c5058d01a60d894d10d91019e034806713cd026e333835280eb1b5c5fb405385c61dbc1b2860880570084374402384aa0c22010c09b0f5e003c0118cd5162e003c66687af0a761414007809b0a7602fc04d800f0046159c31485ed0a6e54e45988cd31a0a515418980210ad2181c40d8c1917ca125418285dd1de212cc601844906d61e541f98cbc8027028c00940238f5e3e2c9f28ec2801f159c010860715461ebc04d80c7059e156c10b800f00ea0e0401181ad061233342b486290bda05340158c9300322cc431e80e12a464b44029867b0f8604c415887d7143206ac939816f161101d628b85870446066a011c5190621003e0638309059e156c10b856901360084383853d0ace08d42ec8ef101c21ebc3038ccd096602fc16485051832334c28c839f162e176c28d80d304e60a4428a80d50262045c0ad9523027a038c0118cbd001e32c2011c023068e03b434f81110d3a4a3c34a86750206183403a831d03be0fcc0f991ae846b14f42ed82cf0ab60a4c10bc1ed2632146a0e2cb1711e50086063855b0ad21ebc1a98033004228cc28c853d038a33343ee409b818e0c242ad87af0ad2085c51983531e3200cc0108519079214f404d81c4842f031c18480990ace031c1678ccd06121ebc2b486070c5217b43af86c3046a4b2c41683130a7614dc196837b003254e43c2911d015e4b542008e27085a0ac4325815b096603ec14e821705a210a459e8c83157606cc39442d18e6e1d0c23e8c0e842f006410b84290e821cfc38287a30c2e0b8461a421780322fec5ec872908aa2a9ca278809099a085c544429d93ce27dc4f5844f1012204c50040c79b1e224c24b887d018e0a742ad85670032221c2b482d12992223443b93ff0c2e16443cd802910490b4600c88871b1e18a470e944f21e2207214ec5671131031e4438d8f0ace156c00c888d1132224c43885f3018d07ee31986f104e227dc0d98a82835749cc5e941438a162562095c4f523f1048e9c58f7a809b04ac99d829d009a23e49608143024606ac07f85670ada1eb426089e7056622ac103932083571eb45fd41438ada01340a181230ace4cec14e88f913ce115c19a82b3142a05c61f98d628287013409581230286128499d829d11f203fc4f384572582274c12e856705664c820a1c3a70d2654144f3412b809a048c4e087ad01b2159c2b689e713860cd4a82412788a21f8a091c5610ada0e0a026c561009a4cec14e85670ada0e0c19a81730246024400c8b21127a2f7c63f8127036e0b44a5d412386c615b40b985670ac2050c12990590245049e1038c8d089a31fa091d33b053a158458081c704a2048c0db834a8247048c1038171024e04ac5774171866a45248aa914b22a6190c2d64123866a3ef40fd91b100e616b2090c4091976287202dc5fb0e1a318c2a6840125a501362b683570a7e0ab496083830bfe050c026812120b20d4c32580cf019a0b7402d41218bd60ab40268ef30bfe159c22085d50e1e0e24554806317be1eb400c857a80b705c478d404d809a12ac0a18567066a10f45a4933b053a0944048812917ae0564090404d8a7e12bc0a18567066a17fc99d829d258241641a98f1904a6249402d81c7186e23fc21f8b2f03561034946825102520dc4026820702462f5a0a1c5ff258217ac0a18667152d0e26562833501210e0e342926d2582050c2e5838886af4cec14e89190f5a15b42b3853f06ae4b0454a8253038e0dc62a7865b1f96076466b436385d64cea1abd2c1101d0d2e0d98ace86671794199434581a209143264123868e048c011433d9ec23f7a064d2ad0b12032219bc7af0cb90cc630e810e865f0c843f143158c6623bc180c6f11cfd09fe7c08b0284ef142c1f34251846615844a48567128e142c48c88f904a2036413f894f0c4608bc49f84b1003209fc4a78623046617ac241895912960c9c4824251846615b4128823308be202a128c25104ee252c49e8941077e0c0213bc943093a2502128c301123224f413f894f0c46009c0dc82510b2a09dc9454251804e24f4128827786422502013c02704650946293825104220e4c13b849d05de250a13bc9191fba1db437886e50e0a06e412883a7046611d449d900504d623e4130939d04ee0b92128c93f062a24fc49e80ad128e0c7c48c827f129e188c1198251004d0c56252894084ff09fc3cb80d884ff08cc2fe827f12960c544a4864d0ace0ac44a388f9065e11d4299893b048e2412197c233247e12cc2b6893d127e3e2c4a1878712810c9e1578ef284ff0c5413f8948862b1584119427f862a250c24d82330ace08cc4a3827f127e15944a043158a7e08cc255856d0e2d09fe1198533120a4dd448c4233862a09fc4a38233012d0c5613f8569128d0c06056894684ff2534119894f1232517c48284bb0f361ce4963830104fe18c44a0807b0607201474c427f929a09fc48c4301929a246449f859304fd08ce4a689190602))))) (q (q (q (ReplayFast.packedGroup 6 0x1c94053887480fb02a4000807d05be002c040808511223a143be878127721d2c25d86130c2e03ac06488d31cee114c05883910fe503ae0428083003238f2054c0a901d61ba447340a981d60004076877d277212ec30988eb0be602a2076c0eb01da222c44280010c1e1042076c0850106143c2c0857f11d616442c78833106a230a075c885000201f416f800b01cf02b401040c98002185c223810e80fb21a403e80010192002425d888f11390326442807d013e0002054c55b1115027e2ad922d111501f6434879b00fa02a404f40ab910a1b7c03f808310461e242ca87f7043d02a644288750ef63a14448872504fa171405387f910dd029e042807f0b260eea04fc79b00d34eec040808500d101f63cd807d0002183c447866c80fb4b1c03e88231072215ca3187fe80fb4eec0408085042601a643a8e7710f501962f289528003225c032817310d2027c300807d000201a4042808301b2208c05382b1015247b4355828d034e2d42054c07f01060a6c12888390ffe06140d989d905c9029e0408085015244dc14d80a7224102a630a808524060a6c8b780a7830a094204fc07d000201a4040808500fe16e416a886901b2227442b82b5227e41dc77a815302aa17ac04280830f8a52747798885155221bc448850d09463baa03ec07d0966027c00080ec813f01a4434882301b2027c3808cb5080a1f6204fc07f0dbe1ffc9ce816e80fb027c03e80a902aa029c07881531e3502a603e80a7015217fc29f800100fe020c055906505aa05f4345843f1de2118c78c40ab819202ac42b40c9856a21a2055c0d9036201fc041886904a2061482840a980022272053c07d00d217ac9d280a7022212342ff883a814f160c03e8069274a2e54104802f034e479c4bb92d509d619da03ec06900fa029c105820d019e00cc74d40a780fa01a4040807f0b06029c054904c814f01f42c18069010201fc053904b01532e549f540a780fa160c03480d9010201fc2768b9527d640ea03ec081010644d406c8081010601f4898409f8ac2222a03ec4ed223d000691f92ad000201a406480a70f3e51d42fe86290bd601f40c0809f09aa51dc84d9285013221cc133409f819201a400080a70f3e51d42f5807d09aa161c26d852509623bcc04f822b02ae2f42053d4750bfa17ac040807f0d5619642c192ad0302319c3ef82f3013240f48278437219a154482340018bfa01a42f58001247e4ab407b8c668003032407594750c8202ac054807f010648fc245817f014e05d481980ef0ae2000483490510d46201a064c62900d217ac06480e7255a01a42fe8081010a020c8978659049222b2075c6290bd6039e0a981550c7d0326956807f010a020c83384870d5e00bc0e24069819248fc03480e701d6121c03f80850106419c07a9077213a1d5a07ac08501d601fc0739085019206ac84140cd89da0362034c4cf01ce03ac064923f18aa01fc042808320ce033c24380cd25aa00bc107910720ee021403f9083210a3b0c72085850c8623ac445928108c6119c47188a5118622f403487f281d7032426780eb019e0334a3a82d901ea0734088862b071e0532075c0eb01eb01fc073808301921e7c6cb84cf055e52740a640eb8bfe0324267923f0bd603ac75781cd01ea1a2c088862b109d0736064923f01ce020403f904d209e410c0d5c643113903ae26790bb0c5603ac0cdc2af08d903ae06484cf0bd62d0493a93e5073a0534064923f01ce020403f8ab3208a020403f84d31de2424c821892d1081032626780e7010201fc064817f090e214481d903124ea411c7a783d12095032626785ff01ce17ac040807f039a03241f494a916921384315803127be03ac0539041050a4ab2064c5ff0bd6021403f80831b4a419c24392d501ea03dc01785df035613840cd86830a2e032446c88a31096232420287310fd106ae03f80850106419c06783eb0a4206ac44541cd8a6613841f4882c836301fc041829b20c506ae71681ed20bd039e07388ed035612ac38741ab814205bc0cdc01910ea21ec04080850c4e39dc3a585e50de621ba0b7c5671109053693a85eb0bfe428c222839d019a1a2a073c1550bd60c9c073870e822342ec88692d481cf021403f80830c5a23b40888d9701ce3692088c8ed16a618b405080f10b52083c05980cf070103c6476808501063afc3a28add1d9103b64348857282a2272073d10d03990196032889701c7117c026406580ca036444b8a0d10f621d40408085010639dc3a4873501c60ab4073883f096211d478d8b030c523a14429884b0b02157444540e7809a111c042808120ae0c74231883c81c702140408e770e8e1ceca4887d880cb019444b40c5941a2462032c2ad16b900960c28efe802f036401283c5004a112c30b80170f4a1c140a38b6529e201945fb402581c6051c0128c6d17161154929879b17162c9c0738a14804b031407185270049031600c8712802f006407181470ba600243078c35002e03b461d8b771866164c06285f507e60bec3088c510f361c9452183b881db051c00483c51789005e07180090c1e30d400c8147187e005c5fd85930e41038e03280e301e2158c07640f18b2645d419180f1180903b607680e300ca051c45d801901b204441e28ba08223164c15a84bd078a2cea076c0e300ca00240768c65078a315a076c00901da) (ReplayFast.packedGroup 6 0x149c2f18063098a21243714021804203ac42341c39f2a279a075c02101d606c41ff41c188320c0a0dec403096e14b434341b1896206ae01b832681d72f9401081ab01864ee43cd8bdf0bc6018c00c86cb0b2603ac58c41ab81861e6c01d8bdf01d62bd201dcbdf00760a8c49e418183a20602010c021012d069e0738096833306dca42857a83030ac414940b7802e006427840238046020c054c6050c9a192c0c0925a804702a405b934f004502de04180a90c0a192c16780c30f4a1c143cd93bb0eca02dc07c8bc6816f22b41bd8021096606747c580830c82020405b8a011516538c62d40a981ce02a20c5c84d0dc502a605485e30f2e0064061879b01ce062c371819914fa068e2c68a8083331e5c0638591183d062e47480c7109905fe01b84f882fb020c005417b895e0c9a05fc4d10c5e0b9a041c25301061d7c04180bf26c61fba041c85b04a625c47c5825302f6223c041416582c24f5c0b2417b855a4a9404c85d680572db457f8c0917fa251c2fa90dc801f1ba40bd8253005614ec056817d001e002a0bec17b106a159c2b48213185602b406c885f17ea2f946018c0f0b1e100c22486dc82f700ac1118a9e805720d40bd80ad005505ee2b382530542156c40780bf0ad2159c2ad80ad0006052c0bd88190596025a0bdc003184e07645c38b9707e60cf20bac6271ba505ce0dc80b882df0b3c068888f23cd00860b78a9f015a389c0108bb71e9505be6c787ee8243030c3cd85e30dc61b6450540c382e605bc061817502e605bc30b84470976158c720896902f605f43ea812082fb0e447208c910faa49d20bdc40b060e3242061c16f0c2e111c3ea817d02fe05cc25d817b02de02b430b8447018650240cc8c791946062c64a4199889e32cc6798651141d05fe0b9816f015a185c25d8bdf089e33ba0bec56302f705cc0b78175a01e184c2f986170976327c2278cf082e71e5c0b7c16f0c2e184c2f984bb0c1e54d42b18b2a82df036466687af0042185c30985f30976112c22a8c950ac623343ee860f187a031c55b415782aa2ff2093ca73024e2a0c0ab816e824f0c84524852719f610140938250813f112404f850882df113c412801901b214a41e285af080629d4540801114f1055e5248a73064220942658a850d8a17c425d8a7519d61e6c1518a810e720944008838b08b105564be8af882a718c417282e1044205b406b40018002373a0a8c0011acd05360008d4680c30004030411180020be2087c00116f503de00081ce81eb000432940f380020af2078c0010cad03be00086f881db00049ad40eb80c62f5c1b78bd8807700ec07685270c1e279c28f81b7163614e40a88b18807703b4075852705a603bc5928b03097617c43cd803b0626147c064877b0a1a163417640ef81da06dc4f340ed822e149c16980ed164a2c6c39385f10a72498458c8b0301de4ecc58e83950e2a0bba077c52705a62c9425d879b0eca1c9c58d806301f63cf452685950a6a1084a2740ed81da12ec3cd87ed01fe2f62076c1170a4e0b4c642896901fe4182075c231035a149c0758ce90446071a075c1170a4e0b4c075879b097625a430b40eb8eca3e045f140c9869e0c7c22d40b98b2a1212006ca8b295e2afa002c527001a071c2b0849113da19040408005016303cc30e8728800b003405891e70c820204002835514660d4c0198265017218748c881991f7902e693e8431247d00e60fb8073080a2462002c0b1001a190404083550bfa149c223927d0ac2071c18791e712ee4ab41a280e10e3628cc1a98f1901720c2c1e482850b0a00e4002876d01f61b443788271168a27149288ae6817317f431485eb066d02d60d193cc816302c416692ac8163003405a87af016102d605e80b50c7902c641492ac815722bc30e81bc813718742b9400d801a094c19880aa801b190404083550bfa149c2f587af055e4e3c2b0800d08ce10143ee87af0c52193c04d9240801b190429382af271e1ebc05880b9199a1fac00640b18a4e4e3c3ee40aba4fa1904293846708be0034054c2af271e008a01cc17b1e5e00e418f8cb88073353c7978d00801b30442fe80a90032111c0068b3517f625e45cd8c4b11364b1c4938a20801b020400c8c110bfa02a4223800d108a036404f85090b2a0b2c529400d810200341908019182217f405484471e6a0cbc3a081b70de2437c4eb400d982217f4054892f0ac218740068987007223e2054c04d25c9029e22894b6813f0c842d9862f03c9022e248832e810b114419740819822020404282d30ada303a042c5690d363222041c8010fd502060408bdb010615a4604408397d6158c605917506462fe2040c08115f630246b586c314f102062b48bda80ff03fc21240699a1628d40ec8bb080030204041800100d21e6c30985f311161e5c03f856305a5020e00080690f36184c2f9888b0c2e12ec469844f0ac622f2040c00100d21e6c04f407f800201a43cd861700fb11542278bfa80d3020403f886f00d210e403e407f8156021441181ad0dbe01fc0418218810b1ba400080bf00fa079c03440818dbe000403f8083074e02040458085017e20c42cb821c810b1b7c0d680851045022e1d380a7035a022a053c001017e2212045c839000221d4963886504d6096c442800100fa183c0e181c1046601a4430808a810b01fc041903e8103)) (q (ReplayFast.packedGroup 6 0x16429f85c70aae00f408b86c11a22018c175806900ee393472f8ddf1c8e046c11f81771b6e01f41aa83771c96394c06e806080fb17b400a8373058101de08b85eb01b6047c6fd8e0b1be60f8c11f816d01da03bc9ab86b3069206341aa87b680d3045c02c85c70d82150c021853f0c7218ec2f58d3d1a8a35ec6b28d5d02d608fc8c98069099211ba034c35506ee35846b680df00c1018e0318dee807b00f401b80430bd608cc14b8d56807b010c01b85eb007a08cc14b8133275a39a201ec03d006e010c2f680691c8500f601b80430bda00f46f78069852e014e1298006807b036c01e80590aae150c25985c70d8200dc021888f04e60b7c2f685c90bd605ac0899345251e1adc33a818f00ee138c1aa825308de18dc0209055291100de02180590a7e17b42e285eb006e093c12b81c71d9a1fac2b1801500d20bac1528f8700a643341a880d1011e18dc004807d008217b42f5863709761e6c0f492c70e724eec040408f9c6e39f46f18e6f1d0e398c1ec823a810318e42f6863b00aa1f04348847f0bda28bc5a194631581014e02180150bda071c02c85eb0d76155c00f80330676014c31b800914fa27c40d98afe80d301642b18015008617b401b81c70bd639a476e863700121a442278ee300d23b541af8d5680d3010c2f68037038e17ac734863703c610c47748e430d8e0332021c043006e22242f582a10bda071c734863703fa015401194f300820ad4767404391121724021824504860a4a021c27300b217b42e3803727d6071c12c80d300d2045c7c38241002a02046988d491a8a34f46b680430f8205ac1f990ab0125020601b80690b8e01641208081002a17b40e382730bd6023c71b8e530c6e07f41b48023285e0102047c5c700b2090400a85ed038e4fac0478e7d1b1a378c1b48365105e3a04739869d02620cd49b28dbb074e361a047c5c700b2090400a8f87061e479c2f685c10bd618dc03e859b021204c479b844106ca1ec47894081802a17b431d8edd1aae0d941af8ed31daa0cd417f832a80d317b40e385eb00d1018e18c8d5680b3018c02c85eb006e17b40e3806989fe42f41548007027e390a02cc03700b2018c034805900f317042e4807905d60a5203cc5c10b920a42034c5eb0bda071c1528d571cd2000c31b8055000e07cc0048a25104e2722031c5ed0bd615bc2f6803700f2071c0318ecd04ae1fac02c86390bd61194a7780690c6e398c73e8e811c32052a034c63929de17b401b81c7022e0024040809700d2023c3e040698bda398c71b84f300d1025e2f681c71d4239f4034808f88961a42040c5ed038e3cdc7718e811d4a35c47a280dd07b20bac02a81f3008200f411e811105763bf203cc06300b200dc2f685eb038e0a846bb856f00063b7473484650c6e015401e81f303fa38a40118079282a0102031c059006e18e42f685c90bd6171c3d48293038e0a5c12292a127d6479c069856f06aa11946488df1069a0f3c3b9802316b618dc0d48e791cfa39cc74382751cc9016601b80592646090c2f681ed003e00bc0318465021602046a480071a7a17bc6a2408188ba1194223808106ea150c25980190bd6036411984f7023e04946d84081806e17b42f58637046636ec092811b1bbd018e2f685eb0add01669918243006e18e42f685c10b8e07c40f6932d04e6007c0178033087e110482c83550a0e016408581291ad2001c71b8de303aa36ea02cc0190486020431c85ed0b8a18ec2f585e1052e04d44bb93eb00c603ec416858b02ca2aa402c881f0dc61e6c06181fb160902061c6818880c7090c9f586390c76171c924857d02690086050862d0c56023c10a4015804200545f0403b8c3a1952010c5610041005600a80210ace2f7c4f3803b15ea120c5f14015802a025c5f3401593ce008431580810bd649c400a808100c6094c58440638042159c5ef8015010200ec0318253121230c200ac021010217ac4f3817b02d2008431580810bd649c4010856717be00ec031857b0b2602044538c6f01d604342028c6d127a22d40c2807f01fe1a9c3808759025a4af401f801509f605dc15b84b901e505a6010856717be0204031816916320b6c58d416983360082086c62b004217ac0318ae10af6164c9388b7e81d706dc463408193ce02045ef80eb149a00ec031814281d700842b3803b00c62f7c13b8a728103159c010403b81d600ec04b810d01021274642410d89320084316870e812f1a6c010403b812e0b4c073803a812f00ec0758aa1164a09cc04b403b81d6008401d869b171103ae57a80eb0c6200842b38bdf14e6279c8be876324aa1c4401084990c6217ac38783270c5a2f8c5ed946723c503ae01d8af5012f00842b38bdf13ce20443b686f1036a084424c8271038e2d8c04b8bc3053239b4161409790221db4378946b04b60084123813b0dfe0b5c158812503a222a449e403b93ce0084125863105ce2bd2010cbe50042025c07581690bc6018c29385d301861e6c371803b098903ae5f2802101d62f7c2e980c30f361d943bd817d04fe043458185f1126e2c6c064814f076105f65f280eb03862f7a075c0ad012f03ac5ef81a717ca00845ef817d012d03ae0108be50bc6018c2e980c3277203ac00c86cb0ad6163464785d31606030c3cd8739258e02841578c810fb6070463840eb97ca00842e980c30f36) (q (ReplayFast.packedGroup 6 0x460a380c30f361dec3b28009160609fc2c6850d09c9002603c80110012030c3cd852701aa12d44b880a31605035603c8a810a4e00444b880a3855a12c4071407981aa00140088009018616349dc85e300f2004400480c30f361d947c081ad03c624dc18984b1079a0ab404180d50ae24efc70187ad25964a141f48add0146168c48d90f681ab01dc00840c7891e0012008c011018e068c01180c70022207c0be80c30f32061c3bd87650bc61b8c00c8a85150220845248a770be224dc7c0836f03220c4c18d832514ea098411c8e02818f061c25a80110eca2c0c6b789ba802303540088127018e061c29180d90a5629d206ac1190023049c063817d01861e943828011150a03545384011824e061c9dd873909624ddc06380d914ee112c0de80110009049e094817d09960e4c80781870a4e049c2ca84b5160e1b640aa82ef093a0012093c12714ed04a6807817d030e04a40bd84b5024e0552094c3870c0e04a20bec52702f9061e293879b018605f6015900f002d05ee4b18af702f62cfc19184a504f105ee36c84a502a905de0118471093a0482021c04310cd01d6139807482eb164c2d341698046001406193b90bc616740908bb303b612747ca8a1482cb0c7400a41618c6a18ac25f8b5302c1055e08882af155a079c56c414f855a038a0a5c2af022104fe11e81f4812302441bc8014806f00dc0bd4135806e199a098c037034904b601b8f92825300dc2344119806e25fa089c037094d044601b8664821b00dc472410b806e0eda079c03724b903b601b830c81c700dc77940dd806e319a062c0371985029e01b8d92812700dc3c2408f806e549a041c0370c7d020601b85de80f305d406c405989520012015c059002a00ec0158079006e005c0bd800a80f302040418147089e29540d080792141020e0118ae5174e517c53240818bea051c040850102ad02062fa86130f4a1e6c0118af7096a2634557407995c612d45314059802a00ec0158bc70642113c00b8059070e01e43078147066a1d4c6248081070e118416a86d7246102061c382a705aa1b5c8ff40798be217d45be4059802a00ec015800500462f1c22788b90e7e1e8c759925316f900ee0158015179a00ec2278bfc8077008c217866900b100ae01d8077001200aa03bc03704f901667598226807700dc4c984b1055a094c01d8009010600540e3863f0cca16ac34680050caa1a4402a80410806127422784bb100652ac350879b1d264eec09e84810aea110a01dc00915fd001601d8005179100ee01d8079002a020402c8019012601dc2b380c519b6023c5a1831d04ba029a062c07900b2013401d83a70ace0cd400a831f04a6071c248861d2331024e06e80c5012623e206ec05900ee283449740c580b2159c049803b00f2005448c81191309024e50680588103038c02c40698ae6005201dc06900b2013401d868480d3329c02c8567196e01e4594804d088e0054506896d00d2285a03bc0590ace020402c807900ee0a3c14c80150d0a024c5a18b29138a1b243b5871d166a4e54062818701b1024e6048bf900b201dc4f6804d088e01e400a8069141a0942040c0590ac2302a03bc059000a280403c801500ee25545878bc708a201a40494077880a0162006c0d900321124211400595f60204006805900ee00146088491118d020606e84990101037603b8059000a304400680850b26020425880eb142d021631185e92889020602c8077000a304400682b504e60b7c38782d50651003602c800d080a2da2006c07700b21584128800d0372016406e80ed010a0202076ccdd1022288206ec76d0de21e74138400d84a201640768077001a2fec2b68015145a081c034400d8216003402c82af01ba188c128856d002a27b422b822f0d4201a4079410b93da01642318015088e0944076800d00320abc06e8623090601a411787c901e75274653408b84ba0ad4137407d88ae0052006c07d1582094402c800d088e118c00a808b1561003607682df001a2afc03e825100b22b042b680150922071c22b915081db01f4076825100b22b042b680150922071c4d5807308be3ef42288ab081db01e400a825100b20abc257845f1e361a842288bf881bb0164608800500ed01f62b3805880f315b402c407780ee016660780590046304202cc0dd006e303c03c8059001618ac00b84f914f2303c03c8059002e12bc5b48bc915f649648fc844701a50166607810b01e6303c53c80ed00fa302406c883512ba0162076c0f3181e17c4061879b0ef61d9453c814f0c4603b2079c0f314f2303c085c0dd28be2bea06ec64101b903ce01b87c909f2003c0798c090032303c061879b0e724b1c2f8862315f603645fc830308f2112c04a85bd0ec103ce0078c0f01861e6c3118c0901db2bec5f5836f17f101e61298037181e03b4004852701063044156897100f212c4779407981861e6c3b2852709223e0403c827e81db303c04180dd8cda3022032c5930c4623bc180806481a71b9c92a82011a51033601b80cc81a30ecc00a40cd92de497204bc3210029024e2b38c5a811f159c5d440818ada005203ec0ad181101e6561945f19f901de2b38c0880d306dc1974063836a07da030c5e50b2649ca02cc6d90b1e2a940078cb680870f4c1d482f506fd00f64038e491b0d00de01e803700f2010a01ec04305be) (ReplayFast.packedGroup 6 0x39c00080930b2a01e2049c01d011a039c06a801101ba023400e80e700721e5c000850b003224a201cc0010b6e022401f80e326a500763cb8629001e1a240a58001018600e45fd8081003a025201cc14b018618a4344800f0002004406e82db00850036006809d111e0232006c039001a04e4046400d807218a4344856d002a024c0c182af022200145e384030e1e12640088797011a031458a8b0b01960032062c0c5102a11642028956818b1cf438f80b5979e16945e2409380722f1c2b685670c521c3c4918689002a1e5c62f809308920c740b840398ace02344478bcd011a223c4f2879701b200e42b6808d111e02d400a8a7110221dac3b6873f0de20314a3540398ace15b4046888f016a07f400a89bd149620443b686d1007103162de8815178d02d60088bce8127024c2b38c4081532cb4571840f149d02963b686f10331008601085671391028e18f8014803b08bc00e40a1a2ca18748bd409b826a0d4a046c0a926f61fba043c09b012100b612e803a803706dc04440118ac63e2c3d7801b0ab615843dc800100221e5c05293a1000a189c00a82b1016a1f7431e80b701aa4a2c18f8112803700540088797003600b4046934f092e00142b0855b0142005c051800106720fcc97440118c521a249d08245010e180c9e6862900220ba48f38f8b015e33a406284370925038606a8928810f021c9d093cd048a038426e411987e60052089d2730125042e0078593000104262b180dc8003000461041078002055a071c00117a9037e00081fa81bb000461340d5800218da061c001123903060008c96816f000455640a580025152051c0011181028600088de813b00045e94095800232c2049c001188d02260008b048103000459e407980022aea03bc001185d010e0008bf4807f0004541403b80022dca018c001180500be0008b5e805700044fb402380022972010c001139900760008a28802f00046154011896204b2004c00101ce2b62000c011002e00040d8801d000a008401580d90012316401185f1001216ac90c8bef17fa112c76b83ab10cd00ae0178016804300240118c22803b005c00084ab055e4e3c1cb84d6802f004400e8009183a00840158011002e0024916879b12be2bfa010c011004200245b6402b8022002453e40218046183c336800900020084258814f01861e9438287a126d21e6c963801715fe29f45e6946b05c23dc412d81808043008c00485ab01864ee42f18bef14fa2e74052401d803a156c00485630075007600e8263000200ac010802f806e0002010c55b01861e6c963801d004200bc12d8009100a09b457f402f80020074131802b96a233a2010c01d0bba030c3cd860b0ab6000400485e3004200ac67480dd27c616ac4b386e28057156c00e8001055e390430580e300560a1c255856324ea0054491857280570abc071851d0ab212ac51840218ab601e200ec001003a147431580930c160204200802101b212b420340218002147400280230186156c00482bf18450076000851d012618ac305808108020074010855b0046001406180010a3a05a42e882bf07310086000851d012618ac30580811b72322c085800119d2008498381e280430274000855b00122ecc002840101861e6c9dd8e410ac60dec65d8335090204f4010810902b5008600a860f055215ca00ec0010c5605fc000862b0a3a024c30580810ab600044b88e4123ce2d02005c02f003a00c4060400180461ba400485e30016030c9dc802b000a0004051859d17dd0006000802b002e002c0028077007e05fc307802102be4e9a01fc0c3277200242f180430b3a00fa03bc009005600140058253008605dc5fe402b8016030c00080170c5a05fc01582ad00ee0e9c01fc79b0012178c021803f031501de00480010c5a05fc00580c30f36178c5548b9d031500ae089800080170004004900f0075000606c80010056030c3cd8077001606b404480090056030c3cd92c715fe09ac2de809517f9022600485e30111002e000802b01861e6c00485e3011200040158077055e008c05087f10962094c25f8f51033e098c149400180ee002406c800101423cf42588253079e03ec005831301861e6c39c8fd117f9000600080090bc6078c00580c30f36022603c8c1f17de163c0c540798012284a000c0d9004601dc00b807901861e6c00485e30002001425580890032062c20e80090147106c60f400181861e8c3a8879924aa1e849b4879b035a0d5424d80090bc6062c000844b17f9000600480a311aa3bfc7fd8867027e05b406f8c1f1106163c00040a38012308a03cc253001501de00485e3003201dc00580c30f36010c0c5407780320024011807700f2010c09040798012008c42a80b7008707fc60f403f801229f457f800902922f3200bc00913e200460118a868013002400885d3006e005a008c0c30f361ce401f80150146001445c80112772178c09b8be8807f403c051802306aa004406193b90a4e178c0028169026e16345fb85e301864ee403c81370f4a1c143cd801117d22bdc4f480d9178a22dc76b8225007e010a051c14b001101e6129800880531fc479e8205020e042423b401180123cf40048011028e030c3cd80a1055e03ec3f681ad02c21a22008c0110c5600240bf80090022051c061879b01b22be40148439000900a624d844b0051)))) (q (q (ReplayFast.packedGroup 6 0x4862ff8000822700fc634410d807e2812084c03f178d041e01f89fc820700fc62140f7807e0b52071c03f1629037e01f8a0881bb00fc5bc40d7807e0a7a06ac03f140d034630e8000818f00fc4d140c3807e2a42060c03f13c902f601f8af2816f00fc5e640ad807e2f3a051c53b1af1027600080930ace027455a40a1813206aa04ec0990e1d023e01680a480fb00b403e40898b2a0aaa043c0010c46050c2b38aea810300fc4688af2809300043dd8018803b00042b6801c807b119c000401d80024ccc000933b00024e54000801d1dc2500447c80490d120cd43c18cd90aba00f202bc3f500050126000940100ae46742b38006807b0fd42f3401d8032459c00e90c52802246476f920f00923f7c093843122024894072816b100e1a7494786610d2a19d408189e102ca02f401e807900e241c412f81af1e32467442c921d04520f748f785770709007600080811dc2500403d920f00e23c642b381450039020e87b835281033b84034807baa620dcc00086190a6e023a03bc0e1236d013600084470c3a028426f80e722c500fe000804d0c3a00fa038c5610001017e04b81d680a74e54000404580be0ebc0228071018a458c90690fd242648441ef816b047a13b40a640459f3e3f647aa8f830c3601140b580d680870d4c034403f800200fc32a8684807f00b401f80530002159c19a8253038e46640218fb280a7000401f8567005a0cd4004804d04a6010403b807b00a612dc9df87c080f710c403440778caa04c2029c33524223f8c021c073056500fe0008567005a0cd401f801d0086014c8cc40438002159c339403f941a0002018c4b7012900be00085ff096612dc22280991e32031a016c56d000100ae07f807f025d008e011802b1fd2030c91a402b815e039c7f64023a4623f9c065922e80374cec000401780e607da007c593014624ca000c0310112006c07f82330112005c000800f052e00b400480c100322cc412980b70d964aa409c826a80370224004800f04a6030400b8019166202dc06f4017815a003c12981c701aa0ab42578120800300240078253000219b40e34001801e094c004802b0036006401f802f0046188c02180870002050c0848016807f00fc021c00f04a604e201fc00f1cda00fc15684b1010500fe735801b0032021c0078253016e010c0188077007d006e015800f015a006c736810c80ef000407181128077098407b4017810202dc70e80d0800b00141e5400f8112003c00b801900762cc400480b7018200c406c803f0c661bc403b80a5005606cc0838569000101de00480c124de16f4a35802a801f005c00c803b016e0024060802b001e000400d8106802f00c404480ad000200ec00480b700f61bb438f807701ba005c7ee803e80f7027405680010076002405b807701ba005c01f81b900f609ac3b6833e802f02b43118001035605fc00b80930a1a127409a88ee80f71b9438280ad0c46000427181b923e6041c07f8101094a054a01dc09d0062022401d807b00860c8c09b403b966202dc01d80110002025c80780d8807700fc00480c109421b8c366813915a2216401d825b005649cc158829303a23dc209cc01101a904d60db802a81e712740798018821707642fc40b7826a042c00880b6821704d40858042826f003c0004135810e00042ca803f010e00042c681b1002d04c61568099010504b60b28129814a1a1a093d20f1fbe039c90a41218d1a020a06ec0870962000406e85930085037625880990932002406080010bca1b5402181210e3e0dec1be80171c820374044917d005504862578009018200042f284990f561d0c03b80d920ba00c2089c323020d03ce04980f282231294058816508550036285800d04ed007600e86fa813f0fa404f41078bca0c5200dc01b000100561b6801481f30d0c00a40ed86ba0052073c35b002903861af801481970d8400a40c586ca0052035c06b002901be037801480e301c400a40c386ce0052039c073002902f618b80148163114400a40af86b20052055c369002902962248014813f11c41c04005872a001204cc4ab000902562048004812718b4002408d8bf64aba01cc0ad0071021e004866c80f301740a84039a01e057a00ec5270b99004600486e8801b18c4277400980f202340048567038e15b400a800d00221e5c00e892501621f0405581850071007603c80090ace0074554856d0022021c5198f190289021e00480790ace02340e3856d002a17f4006879701621f04043861f0536001c0c280aa810f00242b68015011a021c16785fd0ace004431480930262099400f81ca8127002430e856d002a01e404383130ace071c058801d10fe17f4314809304b609a407687c68127002430e844700f2159c00e8aa909624ddc314949d10fe0234318816714ae05bc99080bd013203ec0ad882d015e122c91f40798012159c157938f05950076046801d0012159c008879700f2006457c8bfd17fe29dc4f580a5102101e6004856d002a159c0088629055e1a243878b5d09322fa45fe8bff0d9e001201cc405000d0076004856d002a1e5c00685670032036404f8aff0bfa1cc42028250801300443cb80dd011a007407380010a160064004803901c100263cb807900320034046801d01ce0b3c3038009020e03e43258005115a1c04259840306f615e203cc08d003a) (q (ReplayFast.packedGroup 6 0x16342c98035022606c40814035800a000400d801f0b2616340758b03005306c4596401f8bca007c15a88170047190424c80f70652052200fc0010159006e0008005003a006c00f80e30186050c12e89270dda057438f859500021e34297811308f607e410d401f80020ad40758a590b2a53c40da89fb0e0207e43b28d6f160611ec297401b939603544d88595037247e4042808b256a1264273801b146d00560da8a58802701c45dc4005800201c45b74001805a00442cc801500962dc400a804b0002007c00e8117005e1904311800513aa1fec4ed809705b6274c27e80130046015401e40238052274a009c53f1af2071c3f280230422322c01a854511b6013c83c40058096007c017864100260cd4002814701ee0162011c7cd01ee008c05a91d90196477201ec157015601da002c4fd0096000400f802f0c8203dc009805906260cec6bc8081027e01440db8c5d000a055c3b5849d080602ac9c2401f8a7e00b42cc80150096007a000c02d0a7e166400a804b0002007e5b88f19005e07242c24001802219042cc80150096000400f80f70a7e277c02a814f19163fa40f78052803f0044000804b002a166401e80010096005429f8641003e037402a8c8b03de03dc1fe8056803f000402580150c8206dc02a853f191607bc07b814b00ad0006000802d0a7e166400a804b0f9a1904008801f1776028c08280971745007e00881c70a7e1f340178c8b221603dc01180b502090006025802d024200bc008853f0d1a3ef40268fb903de0004057801f014e3eda02eccfb036606d457f404b80ba00b429f804b0b0a3c644628587005e1904648815b02721f0a02ec04b005a00bc0e4400d82761bfc092800c80b700c412840579fd2014e2a28fc08097166402589f4809b3ebc2a28fb8809700b4018825100222c0c60f8c010a16025c07f81ea807b0a245dd4015807a005405e403d802a00f40088afe807b00544dd850b03b20ad42fb803d0a9a0bf43bb403d805e0d0421e84b3282900562fb86230bd2097400a850b005e048401e82b5282a0b8425987010f22100421f403d802a00f405f80c0807b042400a8599007900fe2d2825d008e142c2938c5d0a62012c2099386807b1004090802f0a1614fc311804d00b61d8c01e803f005a0ef462e84fd01bd01360ec80c080974c8407d81431e7a041a023c631082e1054091826c808b05048fb403f805a025c084403d8a7e00fa00ac641002a00f4008821104ba09cc0a1810d04d61b9c95d8147011900f600882b5002a097433e89f0802b097400a8043056a00f4a8a4043802202da00ac0150022043200ac25d0bee0ad400a803d0505005609082b504ba17a42cf85a10bee188c01e9299050215040ee8545282a12cc0bc82e10e021c0c96387910e3209b48fb840101d2011c0df843f0d7e111c097933101de03d43fa806f05ee005201ec6f7258900063e78000806304d4000402f81a2000200ec0d70001006e09880d280270004068809080030024029800080174014003c0ff04a1000e04b8934800301c400e801b007a04bc0088007001610c40178fb3000619540004003802609cc041835305e23f647c18fe31ed2012c02e817901ca045434e80f103260654001932d1f9d00be4ca865500020d4a005c007003604bc03440078026002c008801d003600f40979531066a35e47d98007005e054c7cf402f803600440978f3d0669001e79e8006803b006c097806d005e01cc035801d01c20314008803100d235e4808919b03e6015a018c01b007a24640978431000234bc041835321fa484486082f1132a05e40729199035e01e2017c031003604bc00e80c5008610c490889f9005e0362021c01b007a011447c4031803600f4097803100ce23e2018c01b025e010c0738031009a047c87e804580da006c01e812f00890136036801b007a04bc026804580f6427a018c0310035010e009827321fe459406d882f023e1e9a000c013019e0544000403381320522009c071002500c601e88f88027006c0978053002600240088033066627e43118043008a0fec03a801905661b8c8cc87bd0f8201540a18d29005f00c4017407580220cd2022c0110caa08440a4833505663f6402281590fa212248364045a1fa3f64860811b026623e2021c0330026004400d81c7132a1f94108819705663f6487e822d20da122408b811b25a24302019c013002200cc0018043132a1f9400d8011032e08b400d801d00d23c64218803d25a2427c02240438026004419a805300260044019801d0036049c004865500d2026c36d80750d6100ce0f881ef019e00cc69a804280eb01d40a640138962195400480110292071c07b801d101e04f40768013029e0512009c00901ee004a0a2d20101c23f5a009c0030d62004c0a2415ba4820782076cf191a5e0f1a03ac11900e901660ad8059015603b47f4415b9fd648cc06592368297020458340599fda038491a400580b2001203ac07502962e620abd1bd019646d20aac00913f102d609f8097028d00fe01f80b480eb00fc03a4153807e1b820a8c03f0a05053e01f85b480030a2c000414d807e25420a5c03f0dad05263878000828f00fc2174145807e0fba0a1c03f03f904fe01f892a827b00fc8f34139807e3aba09bcf25000104d614d8000826311ac000412f88c60002093c6190001) (ReplayFast.packedGroup 5 0x2da00ec001000e003c12e81d914de010a00ac25d056a042a006c00700222ff2003c00f000e042400a86230042008c0068007003a00cc2c98be88067001c00a800f00420074311857b17d2127c00f4021800e27aa00ec00713d6001c00a8001001e06dc00e84b10d1206ac600872b0e460ac41bd80b2803b001c0848015001e008c311800d82122d9c53b8031001a094200ac0070029006e0168072802b00246024007802a00c4007800700410056004801b16ea188c16d801500362d9200ac0010bee007400780150a1600bc090802d012e08943b887bd0a9219141a084b308760a8c04a84b701b100860078015005a142c04b81ea802b003c01088f901fe00a40198631005a025c7bd876b0e7e00542de84268067003c01088f9001227e400d802d01fe00042fb850b012e02c479a873d0e6e1c7c39992550a6215242a581bb01f24c8401d86468043003c00489f90c46006c018802d012e0b6c4e9804902e62a344cf81b113bd006e016800f012e008400086230bf6097428585e900361d949638791282600fa00dc0010066188c09585fb04ba142c3b887bd0a9243541a080c7006a047432f80df0b2618ac00d4035824200bc2008eef087500ce11287710da5008604b850b001227e40db8044802b025c21380472641003e038803500660054311802f005a003c4e180a50042036416d87d5138100d600789ca80670054311802f005a003c4e180710042272c04b82db13821f5400c8033001e270c00a862301122672019c00f138600b406c80a5003200244fc80111392025c00f81d3096e4ae408c89c0801f004400740238002076415a8022801f003c57f4029805a02c2011d0d50bf21efc2dd84c6802b0024583400f80122c1c0168071002a00c448c8073001e00a45288b3b00462042014c00f005a0054018891900e6025c52488d700472034031400f805a0054038800f1676008c57482af01e5008e01889191676025c0588623151a0aac58185930051003e01686230046003c57c8097151a2c0c315868915ed008e57c849d003d005600480150066052c0114033802a149c002801d017a188c016807100660ad486a87bd0f7e1d9439c87550da62cec04b8937160618ac01a80d9026203340308b2c806b2cec09480a080672b9404b8aed0c46003c5468ae303622c0a00ac527000a01c400a80190066504c05e4033948e021c57640158a4e001400e8131002a1f54318802d00e203240548ae9094a02ec5724015805a01c401980c90cd602a4311802d00e2003c00a928a80670a8c00e401f812600ca00dc689020d0016038800500023072002c00113e6006c0008005003e))) (q (ReplayFast.packedGroup 4 0x140069413000d00360188005001e000c04b800d036e03ac0248623001e000405c806522b229ac5c981b1177d0036018800128262772003c0010025000e03880ad0003001c02180110002006c018800d026e00dc00f817f0072027c13d4001803600c40078017001a001c00185f70002005400f8b9f176212dc32287bd0e724eec0ce837b04f61a245c8802d0259000e00380030012343a001c00717fa023c0038bfd0032006c0188117001e005c00685e90012007c5de820304ba03ec08080fd003a18ac344800303b217ec201862708461e3c39b85110a264aec0874003805a000a00ec5fb17fa100c31380191a42143c3d985bf0f1e09343a581628037003c00b800d000e00240088251003a00640108bfd1a1e0614226801b0055008610885f7000200845fd818500fa08dc04e40218052006403f875901b2009400f401d84a20044006800702fe00bc350802917f9005e003801c801b001c007800d02aa008401880090022265c5fe804101fe09c43769369005a005a010c00d02aa001c007801100122b543a68bbc801b001c006801d802227c2006c011003a001c5b6800f001a016c07f8021001e001c00680010bee008c38087bd0c8a12cc02e82710dde1cfc65a80d90d8e00b40888bee8047003c9638271036633ea010c011000e) (q (ReplayFast.packedGroup 2 0x25c00389990572002c01389130032263c00f8065014a074c4b9400b8016003a003c005012e003c07f8007003e0004007900514fd001e00780ff000a000424e805f13e500160008c1c8007003c0008031000634745e08155012e097449381b70f1a1bb40958d230e3e2b5c31581750d123342001c0310006) (ReplayFast.packedGroup 0 0xb40088071000600045ff40038012003c0008003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36818 : (runProg 6 (evenMask 217) (s36818,get4 s36818 0) p36818).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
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
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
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
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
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
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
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
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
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
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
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
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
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
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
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
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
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
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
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
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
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
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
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
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h64 h68 h75 h78 h80 h84 h88 h90 h93 h106 h107 h116 h118 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u24 := (R u88 Z1182 88)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u88 Z2911 88) 116) 120)
  have u128 := (R u120 (R u116 (R u88 Z2922 88) 116) 120)
  have u104 := (R u120 (R u116 (R u88 Z2923 88) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s36818 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4136 u29 29) u84 84) u93 93),(R Z6865 u68 68),(R u1 Z4 1)⟩,⟨(R Z1049 u29 29),(R Z5119 u84 84),(R Z7734 u28 28),(R Z1049 u29 29)⟩,⟨Z2083,(R (R (R Z5547 u29 29) u93 93) u106 106),Z2083,Z2083⟩,⟨(R u121 Z3048 121),(R (R Z6214 u75 75) u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4396 u29 29) u93 93),Z7018,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1364 u28 28),(R (R Z5231 u29 29) u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2320,(R Z5668 u106 106),Z2320,Z2320⟩,⟨Z3376,Z6386,Z3376,Z3376⟩⟩,⟨⟨Z460,(R Z4768 u90 90),(R (R (R Z7252 u28 28) u75 75) u104 104),Z460⟩,⟨(R u65 Z1692 65),(R (R (R Z5335 u29 29) u90 90) u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2503 u80 80) u128 128),Z5828,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3615,Z6592,Z3615,Z3615⟩⟩,⟨⟨(R u71 Z751 71),(R Z4866 u106 106),(R Z7475 u80 80),(R u71 Z751 71)⟩,⟨Z1888,(R Z5444 u106 106),Z1888,Z1888⟩,⟨Z2745,Z6032,Z2745,Z2745⟩,⟨Z3808,(R (R Z6751 u68 68) u75 75),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4197 u29 29) u93 93),Z6892,(R u65 Z23 65)⟩,⟨(R (R Z1102 u24 24) u30 30),(R (R Z5149 u84 84) u106 106),(R Z7756 u28 28),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2154,(R (R Z5575 u29 29) u93 93),Z2154,Z2154⟩,⟨Z3124,(R Z6256 u28 28),Z3124,Z3124⟩⟩,⟨⟨(R u78 Z293 78),(R Z4430 u106 106),(R Z7075 u80 80),(R u78 Z293 78)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5257,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 Z2360 62),Z5703,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3427,(R Z6430 u104 104),Z3427,Z3427⟩⟩,⟨⟨Z553,(R Z4793 u90 90),(R Z7301 u80 80),Z553⟩,⟨Z1726,(R Z5358 u90 90),Z1726,Z1726⟩,⟨(R u121 Z2548 121),Z5859,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3666,Z6638,Z3666,Z3666⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5059 u29 29) u84 84) u93 93),(R Z7528 u28 28),(R u65 Z849 65)⟩,⟨Z1921,(R Z5468 u106 106),Z1921,Z1921⟩,⟨Z2843,Z6076,Z2843,Z2843⟩,⟨Z3862,(R (R Z6785 u68 68) u80 80),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4274 u90 90) u106 106),(R Z6922 u28 28),(R u1 Z40 1)⟩,⟨(R u88 (R u71 Z1158 71) 88),(R Z5186 u84 84),(R Z7803 u104 104),(R u88 (R u71 Z1158 71) 88)⟩,⟨(R u107 (R Z2239 u75 75) 107),Z5602,(R u107 (R Z2239 u75 75) 107),(R u107 (R Z2239 u75 75) 107)⟩,⟨Z3211,(R Z6304 u80 80),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z325 71),Z4548,(R Z7129 u28 28),(R u71 Z325 71)⟩,⟨Z1578,Z5286,Z1578,Z1578⟩,⟨(R u107 Z2428 107),Z5732,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3489,(R Z6474 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R Z621 u14 14),(R (R (R Z4816 u29 29) u93 93) u106 106),Z7366,(R Z621 u14 14)⟩,⟨Z1765,(R Z5390 u90 90),Z1765,Z1765⟩,⟨Z2626,(R Z5966 u68 68),Z2626,Z2626⟩,⟨Z3715,(R (R Z6688 u104 104) u119 119),Z3715,Z3715⟩⟩,⟨⟨Z897,(R (R Z5077 u84 84) u90 90),Z7561,Z897⟩,⟨Z1957,Z5502,Z1957,Z1957⟩,⟨(R u121 Z2949 121),Z6122,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3886,(R Z6809 u68 68),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4342,(R Z6966 u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z1245 57),(R (R Z5208 u29 29) u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 Z2275 107),Z5633,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3324,(R (R Z6348 u80 80) u119 119),Z3324,Z3324⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),Z4670,(R (R Z7178 u28 28) u75 75),(R u88 (R u71 Z363 71) 88)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z5315 u90 90),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2451,(R Z5767 u106 106),Z2451,Z2451⟩,⟨Z3530,(R (R Z6552 u28 28) u104 104),Z3530,Z3530⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R Z4839 u106 106),(R (R Z7444 u28 28) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨Z1827,(R (R Z5418 u29 29) u93 93),Z1827,Z1827⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z5998 u68 68),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3764,(R Z6732 u68 68),Z3764,Z3764⟩⟩,⟨⟨Z938,(R Z5100 u84 84),Z7614,Z938⟩,⟨(R u7 Z1995 7),(R (R Z5527 u29 29) u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2965,(R (R Z6176 u75 75) u80 80),Z2965,Z2965⟩,⟨(R Z4010 u106 106),(R (R Z6844 u28 28) u68 68),(R Z4010 u106 106),(R Z4010 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4150 u84 84) u106 106),(R Z6870 u68 68),(R u1 Z11 1)⟩,⟨(R Z1070 u93 93),(R Z5123 u84 84),(R (R Z7740 u28 28) u119 119),(R Z1070 u93 93)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z5560 u29 29) u93 93),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6224 u75 75),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4402 u29 29) u93 93),Z7031,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1372,(R Z5237 u106 106),Z1372,Z1372⟩,⟨Z2334,Z5685,Z2334,Z2334⟩,⟨Z3384,(R Z6400 u119 119),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z477 78),Z4773,(R Z7261 u75 75),(R u78 Z477 78)⟩,⟨(R u65 Z1700 65),(R Z5340 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2507,Z5837,Z2507,Z2507⟩,⟨Z3632,Z6604,Z3632,Z3632⟩⟩,⟨⟨(R Z779 u14 14),Z4879,Z7489,(R Z779 u14 14)⟩,⟨Z1897,Z5453,Z1897,Z1897⟩,⟨(R (R Z2769 u118 118) u119 119),(R Z6042 u80 80),(R (R Z2769 u118 118) u119 119),(R (R Z2769 u118 118) u119 119)⟩,⟨Z3824,(R (R (R Z6759 u68 68) u75 75) u104 104),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4222,(R Z6896 u104 104),(R u65 Z28 65)⟩,⟨Z1108,(R (R Z5155 u84 84) u106 106),(R Z7763 u28 28),Z1108⟩,⟨Z2161,(R (R Z5580 u29 29) u93 93),Z2161,Z2161⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6268,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z309 7),Z4470,(R Z7085 u28 28),(R u7 Z309 7)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5262,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u126 Z2382 126),(R Z5710 u106 106),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3441,Z6438,Z3441,Z3441⟩⟩,⟨⟨Z561,Z4801,Z7316,Z561⟩,⟨Z1735,(R Z5365 u90 90),Z1735,Z1735⟩,⟨Z2566,Z5890,Z2566,Z2566⟩,⟨Z3689,(R Z6652 u119 119),Z3689,Z3689⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5063 u84 84) u106 106),(R Z7534 u104 104),(R u65 Z856 65)⟩,⟨Z1925,Z5482,Z1925,Z1925⟩,⟨(R u57 Z2936 57),(R Z6084 u104 104),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3868,(R (R Z6789 u68 68) u80 80),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4290 u90 90),Z6926,(R u1 Z44 1)⟩,⟨(R u71 Z1169 71),(R (R (R Z5194 u29 29) u90 90) u93 93),Z7827,(R u71 Z1169 71)⟩,⟨Z2253,Z5607,Z2253,Z2253⟩,⟨(R Z3234 u64 64),(R Z6316 u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4567 u106 106),Z7138,(R u71 Z329 71)⟩,⟨Z1586,Z5294,Z1586,Z1586⟩,⟨(R u107 Z2432 107),Z5738,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3503,Z6484,Z3503,Z3503⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z4821 u29 29) u93 93),(R Z7402 u80 80),(R u78 Z629 78)⟩,⟨(R Z1790 u43 43),(R Z5395 u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2634 u52 52),(R Z5974 u68 68),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3738,(R Z6706 u119 119),Z3738,Z3738⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5082 u84 84) u90 90),(R Z7589 u28 28),(R Z913 u84 84)⟩,⟨(R (R Z1973 u104 104) u118 118),(R (R Z5513 u29 29) u93 93),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u121 Z2953 121),Z6136,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z3935 u106 106),(R (R Z6813 u68 68) u104 104),(R Z3935 u106 106),(R Z3935 u106 106)⟩⟩⟩,⟨⟨⟨Z156,(R (R Z4371 u29 29) u93 93),(R Z6981 u119 119),Z156⟩,⟨Z1296,Z5216,Z1296,Z1296⟩,⟨Z2286,Z5643,Z2286,Z2286⟩,⟨Z3333,(R Z6362 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u1 Z396 1),Z4686,(R (R Z7195 u75 75) u80 80),(R u1 Z396 1)⟩,⟨(R u88 Z1634 88),(R Z5320 u90 90),(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨Z2459,(R Z5773 u106 106),Z2459,Z2459⟩,⟨Z3564,(R Z6558 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z707 7),Z4848,(R (R Z7449 u28 28) u80 80),(R u7 Z707 7)⟩,⟨Z1836,(R (R Z5423 u29 29) u93 93),Z1836,Z1836⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6006 u68 68),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3780,(R (R Z6738 u28 28) u68 68),Z3780,Z3780⟩⟩,⟨⟨Z958,(R (R (R Z5104 u29 29) u84 84) u93 93),Z7627,Z958⟩,⟨(R u71 Z2018 71),(R (R (R Z5532 u29 29) u93 93) u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6184 u75 75),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨Z4027,(R Z6849 u68 68),Z4027,Z4027⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4170 u84 84),(R (R Z6880 u68 68) u119 119),(R u1 Z15 1)⟩,⟨Z1076,(R Z5132 u84 84),(R Z7745 u28 28),Z1076⟩,⟨(R u121 Z2128 121),(R (R Z5565 u29 29) u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6236 u80 80),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4407 u29 29) u93 93),(R Z7040 u75 75),(R Z268 u14 14)⟩,⟨(R Z1391 u75 75),Z5242,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2344,Z5691,Z2344,Z2344⟩,⟨Z3390,(R Z6412 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R Z517 u43 43),Z4778,(R (R Z7267 u75 75) u104 104),(R Z517 u43 43)⟩,⟨Z1706,(R Z5345 u90 90),Z1706,Z1706⟩,⟨(R u57 Z2521 57),Z5845,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3645,(R Z6612 u104 104),Z3645,Z3645⟩⟩,⟨⟨Z811,Z4885,Z7497,Z811⟩,⟨Z1902,Z5458,Z1902,Z1902⟩,⟨(R u62 Z2781 62),Z6050,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3835,(R (R Z6764 u68 68) u80 80),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4231,(R Z6901 u75 75),(R u65 Z32 65)⟩,⟨(R Z1127 u118 118),(R Z5170 u84 84),Z7772,(R Z1127 u118 118)⟩,⟨(R u107 Z2220 107),Z5587,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u62 Z3191 62),Z6280,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z316 7),Z4490,Z7091,(R u7 Z316 7)⟩,⟨Z1553,(R Z5269 u106 106),Z1553,Z1553⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z5715 u106 106),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3447,(R Z6454 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z588,Z4806,(R Z7338 u104 104),Z588⟩,⟨Z1751,(R Z5371 u90 90),Z1751,Z1751⟩,⟨(R Z2584 u52 52),(R Z5954 u68 68),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3694,Z6664,Z3694,Z3694⟩⟩,⟨⟨Z873,(R Z5068 u84 84),Z7542,Z873⟩,⟨Z1933,Z5488,Z1933,Z1933⟩,⟨(R u57 Z2941 57),(R Z6102 u75 75),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3876,(R Z6794 u68 68),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4306 u90 90),(R Z6934 u80 80),(R u65 Z68 65)⟩,⟨(R u88 Z1222 88),(R (R Z5198 u90 90) u106 106),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2257,(R Z5612 u106 106),Z2257,Z2257⟩,⟨(R (R Z3261 u119 119) u128 128),(R Z6328 u80 80),(R (R Z3261 u119 119) u128 128),(R (R Z3261 u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4586 u106 106),(R Z7147 u104 104),(R u71 Z333 71)⟩,⟨Z1598,Z5299,Z1598,Z1598⟩,⟨Z2437,Z5746,Z2437,Z2437⟩,⟨Z3515,(R Z6536 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u78 Z684 78),Z4826,(R Z7407 u80 80),(R u78 Z684 78)⟩,⟨(R u107 Z1808 107),(R Z5399 u90 90),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u116 Z2643 116),(R Z5982 u68 68),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3754,(R (R Z6716 u68 68) u80 80),Z3754,Z3754⟩⟩,⟨⟨Z917,(R (R (R Z5088 u29 29) u84 84) u93 93),(R Z7593 u28 28),Z917⟩,⟨Z1977,(R (R Z5517 u29 29) u93 93),Z1977,Z1977⟩,⟨(R u121 Z2957 121),Z6146,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z3978 u84 84),(R Z6821 u68 68),(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4380 u29 29) u93 93),(R (R Z6996 u28 28) u104 104),Z160⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5222 u29 29) u93 93),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2295,Z5657,Z2295,Z2295⟩,⟨Z3352,Z6368,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z421 65),Z4719,(R Z7208 u75 75),(R u65 Z421 65)⟩,⟨Z1659,(R Z5326 u90 90),Z1659,Z1659⟩,⟨Z2469,(R Z5782 u106 106),Z2469,Z2469⟩,⟨Z3570,Z6572,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z716 7),Z4853,(R Z7457 u80 80),(R u7 Z716 7)⟩,⟨Z1846,(R (R Z5427 u29 29) u93 93),Z1846,Z1846⟩,⟨Z2719,(R Z6014 u68 68),Z2719,Z2719⟩,⟨Z3786,(R Z6742 u68 68),Z3786,Z3786⟩⟩,⟨⟨(R Z968 u84 84),(R (R (R Z5109 u29 29) u84 84) u93 93),(R Z7648 u28 28),(R Z968 u84 84)⟩,⟨Z2035,(R (R Z5537 u29 29) u93 93),Z2035,Z2035⟩,⟨(R u57 Z3019 57),(R (R Z6196 u28 28) u75 75),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨Z4046,(R Z6856 u68 68),Z4046,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4184 u84 84),Z6887,(R u65 Z19 65)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z5141 u84 84),(R Z7751 u28 28),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2145,(R (R Z5570 u29 29) u93 93),Z2145,Z2145⟩,⟨(R u116 Z3105 116),Z6244,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u78 Z288 78),(R (R Z4416 u29 29) u93 93),(R Z7049 u75 75),(R u78 Z288 78)⟩,⟨Z1427,(R Z5248 u106 106),Z1427,Z1427⟩,⟨Z2348,Z5697,Z2348,Z2348⟩,⟨Z3417,Z6422,Z3417,Z3417⟩⟩,⟨⟨Z547,(R (R (R Z4785 u29 29) u90 90) u93 93),(R (R Z7278 u75 75) u104 104),Z547⟩,⟨Z1718,(R Z5352 u90 90),Z1718,Z1718⟩,⟨(R u121 Z2541 121),Z5852,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3654,(R Z6628 u119 119),Z3654,Z3654⟩⟩,⟨⟨(R u65 Z840 65),Z4897,(R Z7523 u28 28),(R u65 Z840 65)⟩,⟨Z1914,Z5463,Z1914,Z1914⟩,⟨Z2836,(R Z6062 u28 28),Z2836,Z2836⟩,⟨Z3858,(R Z6772 u68 68),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4259 u29 29) u90 90) u93 93),(R (R Z6912 u75 75) u104 104),(R u1 Z36 1)⟩,⟨(R u7 Z1145 7),(R Z5176 u84 84),Z7791,(R u7 Z1145 7)⟩,⟨(R u107 Z2232 107),Z5596,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3205 126),(R Z6296 u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4506,Z7103,(R u71 Z320 71)⟩,⟨Z1563,(R Z5273 u106 106),Z1563,Z1563⟩,⟨Z2409,Z5727,Z2409,Z2409⟩,⟨Z3472,Z6464,Z3472,Z3472⟩⟩,⟨⟨(R (R (R Z597 u68 68) u75 75) u80 80),Z4812,(R (R Z7357 u28 28) u104 104),(R (R (R Z597 u68 68) u75 75) u80 80)⟩,⟨Z1761,(R (R Z5376 u90 90) u106 106),Z1761,Z1761⟩,⟨(R u116 Z2590 116),(R Z5959 u68 68),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3708,(R Z6675 u104 104),Z3708,Z3708⟩⟩,⟨⟨Z882,(R (R Z5073 u84 84) u90 90),Z7549,Z882⟩,⟨Z1945,Z5494,Z1945,Z1945⟩,⟨(R u57 Z2945 57),(R Z6112 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3880,(R Z6799 u68 68),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4316 u29 29) u93 93),(R Z6954 u104 104),Z88⟩,⟨(R u88 (R Z1229 u84 84) 88),(R Z5203 u90 90),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2261,Z5625,Z2261,Z2261⟩,⟨Z3320,(R Z6336 u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z338 7),Z4651,(R Z7158 u104 104),(R u7 Z338 7)⟩,⟨(R Z1603 u93 93),Z5308,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2441,(R Z5761 u106 106),Z2441,Z2441⟩,⟨Z3522,(R Z6546 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u78 Z696 78),Z4832,(R Z7416 u80 80),(R u78 Z696 78)⟩,⟨Z1820,(R Z5407 u90 90),Z1820,Z1820⟩,⟨(R Z2665 u119 119),(R (R Z5991 u28 28) u68 68),(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3759,(R Z6725 u68 68),Z3759,Z3759⟩⟩,⟨⟨Z926,(R Z5095 u84 84),Z7605,Z926⟩,⟨(R u7 Z1987 7),(R (R (R Z5522 u29 29) u93 93) u106 106),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2961 121),(R Z6166 u119 119),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z3995 u29 29) u93 93),(R (R Z6840 u28 28) u68 68),(R (R Z3995 u29 29) u93 93),(R (R Z3995 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4390 u29 29) u93 93),Z7009,Z164⟩,⟨Z1358,(R (R Z5227 u29 29) u93 93),Z1358,Z1358⟩,⟨Z2308,Z5662,Z2308,Z2308⟩,⟨Z3359,Z6378,Z3359,Z3359⟩⟩,⟨⟨(R Z436 u75 75),(R (R (R Z4754 u29 29) u84 84) u93 93),(R Z7223 u75 75),(R Z436 u75 75)⟩,⟨(R u1 Z1672 1),(R (R (R (R Z5330 u29 29) u90 90) u93 93) u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2479 u64 64),Z5821,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3609,(R Z6582 u104 104),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z723 7),(R Z4860 u106 106),(R (R Z7469 u80 80) u104 104),(R u7 Z723 7)⟩,⟨(R (R Z1866 u68 68) u104 104),Z5437,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2732,(R Z6020 u68 68),Z2732,Z2732⟩,⟨Z3801,(R (R Z6747 u68 68) u119 119),Z3801,Z3801⟩⟩,⟨⟨Z1023,(R (R (R Z5114 u29 29) u84 84) u93 93),Z7669,Z1023⟩,⟨(R Z2053 u56 56),(R (R (R Z5543 u29 29) u93 93) u106 106),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3031 57),(R Z6204 u75 75),(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R Z4130 u84 84),(R Z6860 u68 68),(R Z4130 u84 84),(R Z4130 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4138 u84 84),(R Z6866 u68 68),(R u1 Z5 1)⟩,⟨Z1053,(R Z5120 u84 84),(R Z7735 u28 28),Z1053⟩,⟨(R u57 Z2089 57),(R (R (R Z5549 u29 29) u93 93) u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3055 121),(R (R Z6216 u75 75) u104 104),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4397 u29 29) u93 93),Z7024,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1365 u28 28),(R (R Z5233 u29 29) u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2323,(R Z5670 u106 106),Z2323,Z2323⟩,⟨Z3378,Z6390,Z3378,Z3378⟩⟩,⟨⟨(R Z462 u14 14),Z4769,(R (R Z7253 u28 28) u75 75),(R Z462 u14 14)⟩,⟨(R u65 Z1694 65),(R (R (R Z5336 u29 29) u90 90) u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z5831,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3616,(R Z6598 u119 119),Z3616,Z3616⟩⟩,⟨⟨(R (R Z754 u75 75) u80 80),(R Z4867 u106 106),(R (R Z7479 u80 80) u104 104),(R (R Z754 u75 75) u80 80)⟩,⟨Z1893,Z5447,Z1893,Z1893⟩,⟨Z2764,(R Z6034 u75 75),Z2764,Z2764⟩,⟨Z3818,(R (R (R Z6754 u28 28) u68 68) u75 75),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4199 u29 29) u93 93),Z6893,(R u65 Z25 65)⟩,⟨(R u88 Z1103 88),(R (R Z5150 u84 84) u106 106),(R (R Z7759 u28 28) u104 104),(R u88 Z1103 88)⟩,⟨Z2157,(R (R Z5576 u29 29) u93 93),Z2157,Z2157⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6258,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z296,Z4447,(R (R Z7077 u80 80) u104 104),Z296⟩,⟨(R Z1443 u90 90),(R Z5258 u106 106),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u62 Z2362 62),Z5704,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3428,(R Z6432 u104 104),Z3428,Z3428⟩⟩,⟨⟨Z555,(R Z4794 u90 90),Z7308,Z555⟩,⟨Z1729,(R Z5361 u90 90),Z1729,Z1729⟩,⟨(R u121 Z2550 121),Z5865,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3668,Z6639,Z3668,Z3668⟩⟩,⟨⟨(R u65 Z851 65),(R Z5060 u84 84),(R (R Z7530 u28 28) u119 119),(R u65 Z851 65)⟩,⟨Z1922,(R Z5469 u106 106),Z1922,Z1922⟩,⟨(R Z2848 u56 56),Z6078,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3863,(R (R Z6786 u68 68) u80 80),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4282 u90 90),Z6923,(R u1 Z41 1)⟩,⟨(R u88 (R u71 Z1161 71) 88),(R Z5188 u84 84),(R Z7808 u104 104),(R u88 (R u71 Z1161 71) 88)⟩,⟨(R u107 (R Z2240 u75 75) 107),Z5603,(R u107 (R Z2240 u75 75) 107),(R u107 (R Z2240 u75 75) 107)⟩,⟨Z3231,(R (R Z6310 u28 28) u80 80),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z326 71),Z4551,(R Z7130 u28 28),(R u71 Z326 71)⟩,⟨(R Z1579 u29 29),Z5288,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2429,Z5734,Z2429,Z2429⟩,⟨Z3498,(R Z6476 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R (R Z4818 u29 29) u93 93),Z7367,(R (R Z623 u14 14) u29 29)⟩,⟨Z1768,(R Z5391 u90 90),Z1768,Z1768⟩,⟨Z2629,(R Z5968 u68 68),Z2629,Z2629⟩,⟨Z3733,Z6690,Z3733,Z3733⟩⟩,⟨⟨Z909,(R (R (R Z5078 u84 84) u90 90) u106 106),(R Z7563 u119 119),Z909⟩,⟨Z1959,(R (R Z5509 u29 29) u93 93),Z1959,Z1959⟩,⟨(R u121 Z2950 121),Z6124,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z3903 u84 84),(R Z6810 u68 68),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4346,(R Z6972 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1276 121),Z5211,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2276 107),Z5636,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3325,Z6350,Z3325,Z3325⟩⟩,⟨⟨Z387,Z4671,(R Z7179 u75 75),Z387⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5316 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2454,(R Z5768 u106 106),Z2454,Z2454⟩,⟨Z3531,(R Z6554 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u78 Z703 78),Z4843,(R (R Z7445 u28 28) u80 80),(R u78 Z703 78)⟩,⟨Z1829,(R (R Z5419 u29 29) u93 93),Z1829,Z1829⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6000 u68 68),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3775,(R (R Z6733 u68 68) u80 80),Z3775,Z3775⟩⟩,⟨⟨Z940,(R Z5101 u84 84),Z7615,Z940⟩,⟨(R u7 Z1996 7),(R (R Z5528 u29 29) u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6178 u75 75),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨Z4018,(R (R Z6845 u28 28) u68 68),Z4018,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4151 u84 84) u106 106),(R (R Z6874 u68 68) u104 104),(R u1 Z12 1)⟩,⟨(R Z1073 u93 93),(R Z5125 u84 84),(R Z7741 u28 28),(R Z1073 u93 93)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z5561 u29 29) u93 93),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z3059 121),(R (R Z6230 u75 75) u119 119),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4403 u29 29) u93 93),(R Z7033 u119 119),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1388 u75 75),Z5239,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2336,Z5686,Z2336,Z2336⟩,⟨Z3385,Z6402,Z3385,Z3385⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4774 u106 106),(R Z7262 u75 75),(R (R Z490 u90 90) u106 106)⟩,⟨(R u65 Z1701 65),(R Z5341 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2509 57),Z5838,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3641,Z6606,Z3641,Z3641⟩⟩,⟨⟨(R Z780 u14 14),Z4882,(R Z7491 u28 28),(R Z780 u14 14)⟩,⟨Z1898,(R Z5454 u106 106),Z1898,Z1898⟩,⟨(R Z2771 u119 119),(R Z6044 u80 80),(R Z2771 u119 119),(R Z2771 u119 119)⟩,⟨Z3825,(R (R Z6760 u68 68) u75 75),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4224,Z6897,(R u65 Z29 65)⟩,⟨(R u88 Z1113 88),(R (R Z5156 u84 84) u106 106),(R (R Z7765 u28 28) u119 119),(R u88 Z1113 88)⟩,⟨Z2162,(R (R Z5582 u29 29) u93 93),Z2162,Z2162⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6272,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4474 u106 106),Z7086,(R u7 Z310 7)⟩,⟨(R u126 Z1541 126),Z5264,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z5711 u106 106),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3443,Z6440,Z3443,Z3443⟩⟩,⟨⟨Z564,Z4802,(R Z7319 u119 119),Z564⟩,⟨Z1739,(R Z5366 u90 90),Z1739,Z1739⟩,⟨Z2579,Z5898,Z2579,Z2579⟩,⟨Z3690,(R Z6654 u104 104),Z3690,Z3690⟩⟩,⟨⟨Z859,(R Z5065 u84 84),Z7535,Z859⟩,⟨Z1927,Z5484,Z1927,Z1927⟩,⟨(R u57 Z2938 57),Z6090,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3873,(R (R Z6790 u68 68) u80 80),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4291 u90 90),(R Z6927 u104 104),(R u1 Z45 1)⟩,⟨(R u71 Z1172 71),(R Z5195 u90 90),(R Z7834 u104 104),(R u71 Z1172 71)⟩,⟨Z2254,(R Z5609 u106 106),Z2254,Z2254⟩,⟨(R (R Z3258 u119 119) u128 128),(R Z6318 u80 80),(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4570 u106 106),Z7141,(R u71 Z330 71)⟩,⟨Z1588,Z5296,Z1588,Z1588⟩,⟨(R u107 Z2433 107),Z5739,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3505,(R Z6490 u119 119),Z3505,Z3505⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4822 u29 29) u93 93),(R Z7403 u80 80),(R u78 Z632 78)⟩,⟨(R Z1791 u43 43),(R Z5396 u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2635 u52 52),(R Z5976 u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3739,(R Z6708 u119 119),Z3739,Z3739⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5083 u84 84) u90 90),(R Z7590 u28 28),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z5514 u29 29) u93 93),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u121 Z2954 121),Z6138,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z3943,(R Z6814 u68 68),Z3943,Z3943⟩⟩⟩,⟨⟨⟨Z157,(R (R Z4374 u29 29) u93 93),(R Z6992 u28 28),Z157⟩,⟨(R (R Z1310 u28 28) u30 30),Z5217,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2287,Z5645,Z2287,Z2287⟩,⟨Z3337,(R Z6363 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z398 1),Z4691,(R (R Z7198 u75 75) u80 80),(R u1 Z398 1)⟩,⟨(R u88 Z1637 88),(R Z5321 u90 90),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨Z2461,(R Z5774 u106 106),Z2461,Z2461⟩,⟨Z3566,(R Z6560 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z710 7),(R Z4849 u106 106),(R (R Z7450 u28 28) u80 80),(R u7 Z710 7)⟩,⟨(R Z1839 u52 52),(R (R Z5424 u29 29) u93 93),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 Z2706 116),(R Z6008 u68 68),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3782,(R Z6739 u68 68),Z3782,Z3782⟩⟩,⟨⟨(R Z964 u84 84),(R (R (R (R Z5105 u29 29) u84 84) u93 93) u106 106),(R Z7629 u119 119),(R Z964 u84 84)⟩,⟨(R u71 Z2021 71),(R (R Z5534 u29 29) u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6186 u75 75),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z4030,(R (R Z6851 u68 68) u104 104),Z4030,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4172 u84 84),(R Z6884 u75 75),(R u1 Z16 1)⟩,⟨Z1082,(R Z5136 u84 84),(R (R Z7747 u28 28) u119 119),Z1082⟩,⟨Z2140,(R (R Z5566 u29 29) u93 93),Z2140,Z2140⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6238,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4408 u29 29) u93 93),(R (R Z7043 u28 28) u75 75),(R Z269 u14 14)⟩,⟨(R Z1392 u75 75),Z5243,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2345,Z5692,Z2345,Z2345⟩,⟨Z3412,Z6416,Z3412,Z3412⟩⟩,⟨⟨(R Z518 u43 43),Z4779,(R (R Z7273 u75 75) u104 104),(R Z518 u43 43)⟩,⟨Z1712,(R Z5346 u90 90),Z1712,Z1712⟩,⟨(R u57 Z2522 57),Z5846,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3647,Z6614,Z3647,Z3647⟩⟩,⟨⟨(R u1 Z814 1),Z4887,Z7503,(R u1 Z814 1)⟩,⟨Z1903,Z5459,Z1903,Z1903⟩,⟨(R u62 Z2789 62),Z6052,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3837,(R Z6766 u68 68),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4251,(R Z6905 u75 75),(R u65 Z33 65)⟩,⟨Z1129,(R Z5171 u84 84),(R Z7777 u104 104),Z1129⟩,⟨(R u107 Z2221 107),(R Z5588 u106 106),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6284,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4494,(R Z7097 u28 28),(R u7 Z317 7)⟩,⟨Z1558,(R Z5270 u106 106),Z1558,Z1558⟩,⟨Z2401,(R Z5716 u106 106),Z2401,Z2401⟩,⟨Z3469,(R Z6456 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R (R (R Z593 u68 68) u75 75) u80 80),Z4807,Z7339,(R (R (R Z593 u68 68) u75 75) u80 80)⟩,⟨Z1757,(R Z5372 u90 90),Z1757,Z1757⟩,⟨Z2585,(R Z5956 u68 68),Z2585,Z2585⟩,⟨Z3696,(R Z6670 u119 119),Z3696,Z3696⟩⟩,⟨⟨Z875,(R Z5069 u84 84),Z7546,Z875⟩,⟨Z1936,Z5489,Z1936,Z1936⟩,⟨(R u57 Z2942 57),(R Z6104 u75 75),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3877,(R (R Z6796 u28 28) u68 68),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4311 u90 90),(R Z6939 u80 80),(R u65 Z69 65)⟩,⟨(R u120 (R u88 Z1223 88) 120),(R Z5200 u90 90),(R u120 (R u88 Z1223 88) 120),(R u120 (R u88 Z1223 88) 120)⟩,⟨Z2258,(R Z5613 u106 106),Z2258,Z2258⟩,⟨Z3317,(R (R Z6330 u80 80) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z334,(R Z4587 u106 106),Z7152,Z334⟩,⟨(R Z1600 u93 93),Z5301,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u107 Z2438 107),Z5748,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3517,(R Z6538 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u78 Z686 78),(R Z4828 u106 106),(R Z7408 u80 80),(R u78 Z686 78)⟩,⟨Z1814,(R Z5401 u90 90),Z1814,Z1814⟩,⟨(R u116 Z2647 116),(R Z5984 u68 68),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3756,(R Z6718 u68 68),Z3756,Z3756⟩⟩,⟨⟨Z919,(R Z5091 u84 84),(R Z7594 u28 28),Z919⟩,⟨(R u7 Z1981 7),(R (R Z5519 u29 29) u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2958 121),Z6148,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z3986 u90 90),(R (R Z6824 u68 68) u104 104),(R Z3986 u90 90),(R Z3986 u90 90)⟩⟩⟩,⟨⟨⟨Z161,(R (R (R Z4382 u29 29) u93 93) u106 106),(R Z6997 u28 28),Z161⟩,⟨Z1341,(R (R Z5223 u29 29) u93 93),Z1341,Z1341⟩,⟨Z2297,Z5658,Z2297,Z2297⟩,⟨Z3353,Z6370,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z422 65),Z4730,(R Z7211 u75 75),(R u65 Z422 65)⟩,⟨(R u1 Z1663 1),(R (R (R Z5327 u29 29) u90 90) u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2472,(R Z5785 u106 106),Z2472,Z2472⟩,⟨Z3572,Z6576,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z719 7),Z4854,(R Z7461 u80 80),(R u7 Z719 7)⟩,⟨(R u116 Z1847 116),(R (R Z5429 u29 29) u93 93),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2723,(R Z6015 u68 68),Z2723,Z2723⟩,⟨Z3787,(R (R Z6743 u68 68) u104 104),Z3787,Z3787⟩⟩,⟨⟨Z973,(R (R (R Z5110 u29 29) u84 84) u93 93),(R Z7649 u28 28),Z973⟩,⟨Z2041,(R (R Z5538 u29 29) u93 93),Z2041,Z2041⟩,⟨(R u57 Z3020 57),(R Z6198 u75 75),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z4047,(R Z6857 u68 68),Z4047,Z4047⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4190 u90 90),Z6888,(R u65 Z20 65)⟩,⟨(R (R Z1098 u24 24) u30 30),(R Z5142 u84 84),(R (R Z7753 u28 28) u119 119),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2147,(R (R Z5571 u29 29) u93 93),Z2147,Z2147⟩,⟨(R u116 Z3106 116),Z6246,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z289,(R (R Z4418 u29 29) u93 93),(R Z7050 u75 75),Z289⟩,⟨Z1430,Z5251,Z1430,Z1430⟩,⟨(R u62 Z2351 62),Z5698,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3422,Z6424,Z3422,Z3422⟩⟩,⟨⟨Z548,(R Z4787 u90 90),(R (R Z7283 u75 75) u104 104),Z548⟩,⟨Z1720,(R (R Z5353 u90 90) u106 106),Z1720,Z1720⟩,⟨(R u121 Z2542 121),Z5855,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3656,Z6632,Z3656,Z3656⟩⟩,⟨⟨(R u65 Z843 65),Z4900,(R Z7524 u28 28),(R u65 Z843 65)⟩,⟨Z1918,(R Z5465 u106 106),Z1918,Z1918⟩,⟨Z2837,Z6068,Z2837,Z2837⟩,⟨Z3859,(R (R Z6779 u68 68) u80 80),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4266 u90 90),(R Z6917 u80 80),(R u1 Z37 1)⟩,⟨(R u7 Z1146 7),(R Z5177 u84 84),(R Z7798 u104 104),(R u7 Z1146 7)⟩,⟨(R u107 Z2236 107),(R Z5598 u106 106),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 Z3206 126),(R Z6298 u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4510,Z7111,(R u71 Z321 71)⟩,⟨Z1572,(R Z5275 u106 106),Z1572,Z1572⟩,⟨Z2415,Z5728,Z2415,Z2415⟩,⟨Z3473,Z6466,Z3473,Z3473⟩⟩,⟨⟨(R (R Z598 u68 68) u80 80),(R (R Z4813 u29 29) u93 93),(R Z7358 u28 28),(R (R Z598 u68 68) u80 80)⟩,⟨(R Z1762 u106 106),(R (R Z5377 u90 90) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u116 Z2602 116),(R Z5960 u68 68),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3710,(R Z6678 u104 104),Z3710,Z3710⟩⟩,⟨⟨Z884,(R (R (R (R Z5074 u29 29) u84 84) u90 90) u93 93),Z7553,Z884⟩,⟨Z1949,Z5495,Z1949,Z1949⟩,⟨(R u57 Z2946 57),Z6114,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3881,(R (R Z6801 u68 68) u104 104),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4322,(R Z6961 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1235,(R Z5204 u90 90),Z1235,Z1235⟩,⟨Z2262,Z5626,Z2262,Z2262⟩,⟨Z3321,(R Z6338 u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z339 7),Z4654,(R Z7163 u104 104),(R u7 Z339 7)⟩,⟨Z1604,Z5309,Z1604,Z1604⟩,⟨Z2443,(R Z5762 u106 106),Z2443,Z2443⟩,⟨Z3524,(R Z6548 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z4834,(R (R Z7418 u80 80) u104 104),(R (R u78 Z699 78) u80 80)⟩,⟨Z1822,(R Z5413 u90 90),Z1822,Z1822⟩,⟨(R u120 (R u116 Z2693 116) 120),(R (R Z5992 u28 28) u68 68),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3760,(R (R Z6726 u68 68) u104 104),Z3760,Z3760⟩⟩,⟨⟨Z930,(R Z5096 u84 84),(R Z7607 u104 104),Z930⟩,⟨(R u7 Z1990 7),(R (R Z5524 u29 29) u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2962 121),(R Z6168 u119 119),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z3998,(R (R Z6841 u28 28) u68 68),Z3998,Z3998⟩⟩⟩,⟨⟨⟨Z166,(R (R Z4391 u29 29) u93 93),(R Z7011 u104 104),Z166⟩,⟨Z1359,(R (R Z5228 u29 29) u93 93),Z1359,Z1359⟩,⟨Z2310,(R Z5664 u106 106),Z2310,Z2310⟩,⟨Z3372,Z6380,Z3372,Z3372⟩⟩,⟨⟨Z440,(R Z4755 u84 84),(R (R Z7248 u28 28) u75 75),Z440⟩,⟨(R u1 Z1674 1),(R (R (R Z5332 u29 29) u90 90) u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2480 u64 64),Z5822,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3610,(R Z6584 u104 104),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z725 7),(R Z4861 u106 106),(R Z7470 u80 80),(R u7 Z725 7)⟩,⟨Z1871,Z5441,Z1871,Z1871⟩,⟨Z2735,(R (R Z6026 u68 68) u119 119),Z2735,Z2735⟩,⟨Z3803,(R (R Z6748 u68 68) u75 75),Z3803,Z3803⟩⟩,⟨⟨Z1027,(R Z5115 u84 84),Z7682,Z1027⟩,⟨(R Z2054 u56 56),(R (R (R Z5544 u29 29) u93 93) u106 106),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z3033 57),(R Z6206 u75 75),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R Z4132 u84 84),(R (R Z6862 u68 68) u119 119),(R Z4132 u84 84),(R Z4132 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4142 u84 84),(R (R Z6868 u68 68) u119 119),(R u1 Z6 1)⟩,⟨Z1056,(R Z5121 u84 84),(R (R Z7736 u28 28) u104 104),Z1056⟩,⟨(R u57 Z2093 57),(R (R (R Z5550 u29 29) u93 93) u106 106),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6218 u75 75),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4399 u29 29) u93 93),(R Z7026 u119 119),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1368,(R (R Z5234 u29 29) u93 93),Z1368,Z1368⟩,⟨Z2326,(R Z5671 u106 106),Z2326,Z2326⟩,⟨Z3380,Z6392,Z3380,Z3380⟩⟩,⟨⟨Z464,(R (R Z4770 u29 29) u93 93),(R (R Z7254 u28 28) u75 75),Z464⟩,⟨(R u65 Z1695 65),(R (R (R Z5338 u29 29) u90 90) u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z5833,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3619,(R Z6600 u119 119),Z3619,Z3619⟩⟩,⟨⟨Z777,Z4877,(R Z7483 u80 80),Z777⟩,⟨Z1894,Z5448,Z1894,Z1894⟩,⟨(R (R Z2766 u118 118) u119 119),(R Z6036 u75 75),(R (R Z2766 u118 118) u119 119),(R (R Z2766 u118 118) u119 119)⟩,⟨Z3821,(R (R Z6756 u68 68) u75 75),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4200 u29 29) u93 93),Z6894,(R u65 Z26 65)⟩,⟨(R u88 Z1104 88),(R (R Z5151 u84 84) u106 106),(R (R Z7760 u28 28) u104 104),(R u88 Z1104 88)⟩,⟨Z2159,(R (R Z5577 u29 29) u93 93),Z2159,Z2159⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6260,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z304 7),Z4467,(R Z7078 u80 80),(R u7 Z304 7)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5260,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u62 Z2365 62),Z5707,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3430,Z6434,Z3430,Z3430⟩⟩,⟨⟨Z557,(R Z4798 u90 90),(R Z7310 u28 28),Z557⟩,⟨Z1732,(R Z5362 u90 90),Z1732,Z1732⟩,⟨(R u121 Z2551 121),Z5871,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3672,Z6644,Z3672,Z3672⟩⟩,⟨⟨(R u65 Z853 65),(R Z5061 u84 84),Z7532,(R u65 Z853 65)⟩,⟨Z1923,(R Z5471 u106 106),Z1923,Z1923⟩,⟨(R Z2849 u56 56),Z6080,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3864,(R (R Z6787 u68 68) u80 80),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4284 u90 90),Z6924,(R u1 Z42 1)⟩,⟨(R u88 (R u71 Z1163 71) 88),(R Z5192 u84 84),(R Z7809 u104 104),(R u88 (R u71 Z1163 71) 88)⟩,⟨(R u107 (R Z2241 u75 75) 107),Z5604,(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨(R Z3232 u64 64),(R (R Z6312 u28 28) u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4558 u106 106),(R (R Z7132 u28 28) u104 104),(R u71 Z327 71)⟩,⟨Z1584,Z5290,Z1584,Z1584⟩,⟨Z2430,Z5736,Z2430,Z2430⟩,⟨Z3500,Z6478,Z3500,Z3500⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4819 u29 29) u93 93),(R Z7378 u104 104),(R Z625 u29 29)⟩,⟨(R Z1787 u43 43),(R Z5392 u90 90),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2632,(R (R Z5970 u68 68) u80 80),Z2632,Z2632⟩,⟨Z3735,(R Z6698 u119 119),Z3735,Z3735⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5080 u84 84) u90 90),Z7574,(R (R Z911 u84 84) u90 90)⟩,⟨Z1968,(R (R Z5510 u29 29) u93 93),Z1968,Z1968⟩,⟨(R u121 Z2951 121),(R Z6130 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3915,(R Z6811 u68 68),Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4350,Z6973,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1277 121),(R Z5212 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2277 107),Z5637,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3326,Z6354,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z389 1),Z4674,(R Z7185 u75 75),(R u1 Z389 1)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R Z5317 u90 90) u106 106),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2455,(R Z5770 u106 106),Z2455,Z2455⟩,⟨Z3534,(R Z6555 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),Z4845,(R (R Z7446 u28 28) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨Z1831,(R (R Z5420 u29 29) u93 93),Z1831,Z1831⟩,⟨(R u116 Z2700 116),(R Z6002 u68 68),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3776,(R Z6734 u68 68),Z3776,Z3776⟩⟩,⟨⟨Z941,(R (R (R Z5102 u29 29) u84 84) u93 93),(R Z7623 u104 104),Z941⟩,⟨(R u7 Z1997 7),(R (R Z5530 u29 29) u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6180 u75 75),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨Z4022,(R (R (R Z6847 u28 28) u68 68) u119 119),Z4022,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4162 u84 84),(R (R (R Z6877 u68 68) u104 104) u119 119),(R u1 Z13 1)⟩,⟨(R Z1074 u93 93),(R Z5127 u84 84),(R Z7742 u28 28),(R Z1074 u93 93)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z5562 u29 29) u93 93),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z6232 u75 75) u119 119),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4404 u29 29) u93 93),(R (R Z7038 u75 75) u80 80),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1389,Z5240,Z1389,Z1389⟩,⟨Z2339,Z5688,Z2339,Z2339⟩,⟨Z3386,Z6404,Z3386,Z3386⟩⟩,⟨⟨Z514,Z4776,(R Z7265 u75 75),Z514⟩,⟨(R u65 Z1703 65),(R (R Z5342 u90 90) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2512 57),Z5839,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3642,Z6608,Z3642,Z3642⟩⟩,⟨⟨(R Z782 u14 14),Z4883,Z7492,(R Z782 u14 14)⟩,⟨Z1899,Z5456,Z1899,Z1899⟩,⟨(R u62 Z2777 62),Z6046,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3830,(R (R Z6761 u68 68) u75 75),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4228,Z6898,(R u65 Z30 65)⟩,⟨(R u88 Z1114 88),(R Z5165 u84 84),(R (R Z7767 u28 28) u119 119),(R u88 Z1114 88)⟩,⟨(R u107 Z2216 107),(R (R Z5583 u29 29) u93 93),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6276 u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4482,Z7088,(R u7 Z314 7)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5266,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u126 Z2388 126),(R Z5712 u106 106),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3445,(R Z6446 u119 119),Z3445,Z3445⟩⟩,⟨⟨(R Z569 u28 28),(R Z4803 u106 106),(R Z7322 u28 28),(R Z569 u28 28)⟩,⟨Z1744,(R Z5368 u90 90),Z1744,Z1744⟩,⟨(R Z2581 u52 52),(R Z5915 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3691,(R Z6656 u104 104),Z3691,Z3691⟩⟩,⟨⟨Z864,(R Z5066 u84 84),Z7539,Z864⟩,⟨Z1928,Z5486,Z1928,Z1928⟩,⟨(R u57 Z2939 57),Z6092,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3874,(R (R (R Z6792 u68 68) u80 80) u119 119),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4294 u90 90),Z6929,(R u65 Z66 65)⟩,⟨(R u120 (R u88 Z1212 88) 120),(R Z5196 u90 90),(R Z7843 u104 104),(R u120 (R u88 Z1212 88) 120)⟩,⟨Z2255,(R Z5610 u106 106),Z2255,Z2255⟩,⟨(R (R Z3259 u119 119) u128 128),(R Z6322 u80 80),(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4572 u106 106),Z7145,(R u71 Z331 71)⟩,⟨Z1589,Z5297,Z1589,Z1589⟩,⟨(R u107 Z2434 107),Z5741,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3509,(R Z6492 u119 119),Z3509,Z3509⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4824 u29 29) u93 93),(R Z7404 u80 80),(R Z651 u93 93)⟩,⟨(R u107 Z1793 107),(R Z5397 u90 90),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R Z2637 u52 52),(R Z5978 u68 68),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3750,(R Z6713 u68 68),Z3750,Z3750⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5086 u84 84) u90 90),(R Z7591 u28 28),(R Z915 u90 90)⟩,⟨(R Z1975 u118 118),(R (R Z5515 u29 29) u93 93),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2955 121),Z6142,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3947,(R Z6815 u68 68),Z3947,Z3947⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4377 u29 29) u93 93),(R Z6993 u28 28),Z158⟩,⟨(R (R Z1311 u28 28) u30 30),Z5218,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2288,(R Z5653 u106 106),Z2288,Z2288⟩,⟨Z3341,(R Z6364 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z404 1),Z4702,(R Z7203 u75 75),(R u1 Z404 1)⟩,⟨(R u88 Z1643 88),(R Z5322 u90 90),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2463,(R Z5775 u106 106),Z2463,Z2463⟩,⟨Z3568,(R (R Z6566 u28 28) u119 119),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z713 7),Z4851,(R (R (R Z7452 u28 28) u80 80) u119 119),(R u7 Z713 7)⟩,⟨(R Z1842 u52 52),(R (R Z5425 u29 29) u93 93),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R (R Z6010 u68 68) u104 104),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3783,(R Z6740 u68 68),Z3783,Z3783⟩⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5107 u29 29) u84 84) u93 93),(R Z7646 u28 28),(R Z966 u84 84)⟩,⟨(R (R Z2024 u104 104) u119 119),(R (R Z5535 u29 29) u93 93),(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6188 u75 75),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨Z4034,(R Z6852 u68 68),Z4034,Z4034⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4176 u84 84),Z6885,(R u1 Z17 1)⟩,⟨Z1086,(R (R Z5138 u84 84) u106 106),(R (R Z7749 u28 28) u104 104),Z1086⟩,⟨Z2141,(R (R Z5567 u29 29) u93 93),Z2141,Z2141⟩,⟨(R (R Z3094 u28 28) u64 64),Z6240,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z270,(R (R Z4414 u29 29) u93 93),(R Z7046 u75 75),Z270⟩,⟨(R Z1393 u75 75),Z5245,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2346,Z5694,Z2346,Z2346⟩,⟨Z3413,Z6418,Z3413,Z3413⟩⟩,⟨⟨(R Z519 u43 43),Z4782,(R Z7274 u75 75),(R Z519 u43 43)⟩,⟨Z1713,(R Z5347 u90 90),Z1713,Z1713⟩,⟨(R u121 Z2535 121),Z5848,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3649,Z6618,Z3649,Z3649⟩⟩,⟨⟨(R u1 Z817 1),Z4888,Z7508,(R u1 Z817 1)⟩,⟨Z1905,Z5460,Z1905,Z1905⟩,⟨(R u62 Z2790 62),Z6054,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3840,(R (R Z6769 u28 28) u68 68),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4254 u90 90),(R Z6909 u75 75),(R u65 Z34 65)⟩,⟨(R u7 Z1141 7),(R Z5172 u84 84),Z7778,(R u7 Z1141 7)⟩,⟨(R u107 Z2223 107),Z5591,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u126 Z3198 126),(R Z6292 u119 119),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4498,Z7100,(R u71 Z318 71)⟩,⟨Z1560,(R Z5271 u106 106),Z1560,Z1560⟩,⟨Z2403,Z5725,Z2403,Z2403⟩,⟨Z3470,Z6460,Z3470,Z3470⟩⟩,⟨⟨(R (R (R Z594 u68 68) u75 75) u80 80),Z4809,Z7340,(R (R (R Z594 u68 68) u75 75) u80 80)⟩,⟨(R Z1759 u106 106),(R (R Z5374 u90 90) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2586 u52 52),(R Z5957 u68 68),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3703,(R Z6672 u119 119),Z3703,Z3703⟩⟩,⟨⟨Z877,(R Z5071 u84 84),(R Z7547 u104 104),Z877⟩,⟨Z1937,Z5492,Z1937,Z1937⟩,⟨(R u57 Z2943 57),Z6108,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3878,(R Z6797 u68 68),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4314 u29 29) u93 93),(R (R Z6941 u80 80) u104 104),(R u65 Z70 65)⟩,⟨(R u120 (R u88 Z1224 88) 120),(R Z5201 u90 90),(R u120 (R u88 Z1224 88) 120),(R u120 (R u88 Z1224 88) 120)⟩,⟨Z2259,(R Z5615 u106 106),Z2259,Z2259⟩,⟨Z3318,(R (R Z6332 u80 80) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z335 7),Z4630,(R Z7153 u104 104),(R u7 Z335 7)⟩,⟨(R Z1601 u93 93),Z5302,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u107 Z2439 107),Z5749,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3519,(R Z6542 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u78 Z687 78),Z4830,(R (R Z7410 u80 80) u119 119),(R u78 Z687 78)⟩,⟨Z1818,(R Z5402 u90 90),Z1818,Z1818⟩,⟨(R u116 Z2648 116),(R (R Z5989 u28 28) u68 68),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3757,(R (R Z6721 u28 28) u68 68),Z3757,Z3757⟩⟩,⟨⟨Z922,(R (R Z5092 u84 84) u106 106),(R (R Z7596 u28 28) u119 119),Z922⟩,⟨(R u7 Z1984 7),(R (R Z5520 u29 29) u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2959 121),(R Z6150 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z3990,(R Z6825 u68 68),Z3990,Z3990⟩⟩⟩,⟨⟨⟨Z162,(R (R (R Z4383 u29 29) u93 93) u106 106),(R (R Z7000 u28 28) u119 119),Z162⟩,⟨Z1352,(R (R Z5224 u29 29) u93 93),Z1352,Z1352⟩,⟨Z2299,Z5659,Z2299,Z2299⟩,⟨Z3355,Z6374,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z430 65),(R Z4751 u84 84),(R (R Z7217 u28 28) u75 75),(R u65 Z430 65)⟩,⟨(R u1 Z1666 1),(R (R (R Z5328 u29 29) u90 90) u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2475 u64 64),(R Z5788 u106 106),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3574,Z6577,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z720 7),Z4857,(R (R Z7463 u80 80) u104 104),(R u7 Z720 7)⟩,⟨(R u116 Z1852 116),(R (R Z5430 u29 29) u93 93),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2725,(R Z6016 u68 68),Z2725,Z2725⟩,⟨Z3789,(R Z6744 u68 68),Z3789,Z3789⟩⟩,⟨⟨(R (R (R Z992 u24 24) u28 28) u52 52),(R (R (R Z5111 u29 29) u84 84) u93 93),(R (R Z7651 u28 28) u119 119),(R (R (R Z992 u24 24) u28 28) u52 52)⟩,⟨Z2048,(R (R Z5540 u29 29) u93 93),Z2048,Z2048⟩,⟨(R u57 Z3022 57),(R Z6200 u75 75),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R (R Z4126 u84 84) u90 90),(R (R Z6858 u68 68) u104 104),(R (R Z4126 u84 84) u90 90),(R (R Z4126 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4192 u90 90),Z6889,(R u65 Z21 65)⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z5146 u84 84),(R (R Z7754 u28 28) u104 104),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2149,(R (R Z5572 u29 29) u93 93),Z2149,Z2149⟩,⟨(R u116 Z3117 116),Z6248,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4419 u29 29) u93 93),(R Z7063 u104 104),(R u78 Z290 78)⟩,⟨Z1439,Z5254,Z1439,Z1439⟩,⟨(R u62 Z2354 62),Z5700,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3424,Z6426,Z3424,Z3424⟩⟩,⟨⟨Z550,(R (R Z4789 u90 90) u106 106),(R (R Z7284 u75 75) u104 104),Z550⟩,⟨Z1723,(R Z5355 u90 90),Z1723,Z1723⟩,⟨(R u121 Z2544 121),Z5856,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3658,(R Z6634 u104 104),Z3658,Z3658⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5057 u84 84) u90 90),(R (R Z7526 u28 28) u104 104),(R u65 Z845 65)⟩,⟨Z1919,(R Z5466 u106 106),Z1919,Z1919⟩,⟨Z2839,Z6070,Z2839,Z2839⟩,⟨Z3860,(R (R Z6780 u68 68) u80 80),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4267 u90 90),Z6919,(R u1 Z38 1)⟩,⟨(R u7 Z1148 7),(R Z5181 u84 84),Z7799,(R u7 Z1148 7)⟩,⟨(R u107 (R Z2237 u75 75) 107),Z5600,(R u107 (R Z2237 u75 75) 107),(R u107 (R Z2237 u75 75) 107)⟩,⟨(R u126 Z3209 126),(R Z6300 u80 80),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4511,Z7114,(R u71 Z322 71)⟩,⟨(R Z1574 u29 29),(R Z5276 u106 106),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2423 u43 43),Z5730,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3475,Z6468,Z3475,Z3475⟩⟩,⟨⟨Z599,(R (R Z4814 u29 29) u93 93),(R Z7359 u28 28),Z599⟩,⟨(R Z1763 u106 106),(R (R Z5380 u90 90) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2611 u118 118),(R (R Z5962 u68 68) u75 75),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3712,(R Z6680 u104 104),Z3712,Z3712⟩⟩,⟨⟨Z885,(R (R Z5075 u84 84) u90 90),(R Z7557 u104 104),Z885⟩,⟨Z1950,Z5498,Z1950,Z1950⟩,⟨(R u57 Z2947 57),Z6118,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3882,(R Z6802 u68 68),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4330 u106 106),Z6964,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1239 57),(R Z5206 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2273 107),Z5630,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3322,(R Z6340 u80 80),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z341 7),Z4666,(R Z7164 u104 104),(R u7 Z341 7)⟩,⟨(R Z1605 u93 93),Z5312,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u107 Z2444 107),(R Z5763 u106 106),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3525,(R (R Z6550 u28 28) u104 104),Z3525,Z3525⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z4836,(R Z7419 u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z1823,(R Z5414 u90 90),Z1823,Z1823⟩,⟨(R u116 Z2694 116),(R Z5994 u68 68),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3762,(R Z6727 u68 68),Z3762,Z3762⟩⟩,⟨⟨Z932,(R Z5097 u84 84),Z7608,Z932⟩,⟨(R u7 Z1992 7),(R (R Z5525 u29 29) u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2963 121),(R Z6172 u75 75),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4002,(R (R Z6842 u28 28) u68 68),Z4002,Z4002⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4392 u29 29) u93 93),Z7016,Z194⟩,⟨Z1361,(R (R Z5229 u29 29) u93 93),Z1361,Z1361⟩,⟨Z2316,(R Z5666 u106 106),Z2316,Z2316⟩,⟨Z3373,(R Z6382 u104 104),Z3373,Z3373⟩⟩,⟨⟨Z450,(R Z4762 u84 84),(R (R Z7249 u28 28) u75 75),Z450⟩,⟨(R u1 Z1675 1),(R (R (R Z5333 u29 29) u90 90) u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2481,Z5824,Z2481,Z2481⟩,⟨Z3611,Z6586,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z745 71),(R Z4862 u106 106),(R Z7471 u80 80),(R u71 Z745 71)⟩,⟨Z1879,Z5442,Z1879,Z1879⟩,⟨Z2740,(R (R Z6028 u68 68) u119 119),Z2740,Z2740⟩,⟨Z3805,(R (R (R Z6749 u68 68) u75 75) u80 80),Z3805,Z3805⟩⟩,⟨⟨(R Z1044 u29 29),(R Z5116 u84 84),(R Z7684 u119 119),(R Z1044 u29 29)⟩,⟨(R Z2055 u56 56),(R (R (R Z5545 u29 29) u93 93) u106 106),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z3045 121),(R Z6208 u75 75),(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨(R (R (R Z4134 u29 29) u84 84) u93 93),(R Z6863 u68 68),(R (R (R Z4134 u29 29) u84 84) u93 93),(R (R (R Z4134 u29 29) u84 84) u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4146 u84 84),(R (R Z6869 u68 68) u104 104),(R u1 Z7 1)⟩,⟨Z1062,(R Z5122 u84 84),(R Z7737 u28 28),Z1062⟩,⟨(R Z2105 u43 43),(R (R Z5559 u29 29) u93 93),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u121 Z3057 121),(R Z6220 u75 75),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4400 u29 29) u93 93),(R Z7027 u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1369,Z5236,Z1369,Z1369⟩,⟨Z2332,Z5683,Z2332,Z2332⟩,⟨Z3382,(R Z6398 u119 119),Z3382,Z3382⟩⟩,⟨⟨(R u78 Z467 78),Z4772,(R Z7258 u75 75),(R u78 Z467 78)⟩,⟨(R u65 Z1698 65),(R (R (R Z5339 u29 29) u90 90) u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),Z5834,(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3620,Z6602,Z3620,Z3620⟩⟩,⟨⟨Z778,Z4878,(R (R Z7485 u80 80) u119 119),Z778⟩,⟨Z1895,Z5452,Z1895,Z1895⟩,⟨(R (R Z2767 u118 118) u119 119),Z6040,(R (R Z2767 u118 118) u119 119),(R (R Z2767 u118 118) u119 119)⟩,⟨Z3823,(R (R Z6757 u68 68) u75 75),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4216 u106 106),Z6895,(R u65 Z27 65)⟩,⟨(R u88 Z1105 88),(R (R Z5153 u84 84) u106 106),(R (R (R Z7762 u28 28) u104 104) u119 119),(R u88 Z1105 88)⟩,⟨Z2160,(R (R Z5579 u29 29) u93 93),Z2160,Z2160⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6264,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z305 7),Z4469,Z7083,(R u7 Z305 7)⟩,⟨(R Z1445 u84 84),Z5261,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u126 Z2377 126),(R Z5709 u106 106),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3433,Z6436,Z3433,Z3433⟩⟩,⟨⟨Z559,(R (R Z4799 u29 29) u93 93),Z7311,Z559⟩,⟨Z1734,(R (R Z5363 u90 90) u106 106),Z1734,Z1734⟩,⟨Z2560,(R Z5886 u75 75),Z2560,Z2560⟩,⟨Z3675,(R Z6650 u119 119),Z3675,Z3675⟩⟩,⟨⟨(R u65 Z854 65),(R Z5062 u84 84),Z7533,(R u65 Z854 65)⟩,⟨Z1924,(R Z5472 u106 106),Z1924,Z1924⟩,⟨(R Z2850 u56 56),(R Z6082 u104 104),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3866,(R (R (R Z6788 u68 68) u80 80) u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4286 u90 90),Z6925,(R u1 Z43 1)⟩,⟨(R u71 Z1167 71),(R Z5193 u90 90),(R Z7823 u104 104),(R u71 Z1167 71)⟩,⟨Z2242,Z5606,Z2242,Z2242⟩,⟨(R Z3233 u64 64),(R Z6314 u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4562 u106 106),(R Z7133 u28 28),(R u71 Z328 71)⟩,⟨Z1585,Z5292,Z1585,Z1585⟩,⟨Z2431,Z5737,Z2431,Z2431⟩,⟨Z3501,Z6480,Z3501,Z3501⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z4820 u29 29) u93 93),(R Z7399 u80 80),(R u78 Z626 78)⟩,⟨Z1788,(R Z5393 u90 90),Z1788,Z1788⟩,⟨Z2633,(R (R Z5972 u68 68) u80 80),Z2633,Z2633⟩,⟨Z3737,(R Z6700 u119 119),Z3737,Z3737⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5081 u84 84) u90 90),(R Z7588 u28 28),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R (R Z5511 u29 29) u93 93) u106 106),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u121 Z2952 121),Z6134,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3931,(R Z6812 u68 68),Z3931,Z3931⟩⟩⟩,⟨⟨⟨Z155,(R (R Z4370 u29 29) u93 93),Z6976,Z155⟩,⟨(R (R Z1282 u90 90) u93 93),Z5215,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u107 Z2278 107),Z5639,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3328,Z6356,Z3328,Z3328⟩⟩,⟨⟨(R u1 Z392 1),Z4679,(R (R (R Z7192 u28 28) u75 75) u80 80),(R u1 Z392 1)⟩,⟨Z1633,(R Z5319 u90 90),Z1633,Z1633⟩,⟨Z2458,(R Z5772 u106 106),Z2458,Z2458⟩,⟨Z3563,(R Z6556 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z705,Z4847,(R (R (R Z7448 u28 28) u80 80) u104 104),Z705⟩,⟨Z1833,(R (R (R Z5421 u29 29) u93 93) u106 106),Z1833,Z1833⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6004 u68 68),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3778,(R Z6735 u68 68),Z3778,Z3778⟩⟩,⟨⟨Z943,(R (R (R Z5103 u29 29) u84 84) u93 93),(R Z7624 u104 104),Z943⟩,⟨(R u71 Z2016 71),(R (R Z5531 u29 29) u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6182 u75 75),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨Z4026,(R Z6848 u68 68),Z4026,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4166 u84 84),(R Z6878 u68 68),(R u1 Z14 1)⟩,⟨(R Z1075 u93 93),(R (R Z5128 u84 84) u106 106),(R (R Z7743 u28 28) u104 104),(R Z1075 u93 93)⟩,⟨(R u121 Z2126 121),(R (R Z5564 u29 29) u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3071,(R Z6234 u80 80),Z3071,Z3071⟩⟩,⟨⟨Z247,(R (R Z4405 u29 29) u93 93),(R Z7039 u75 75),Z247⟩,⟨(R Z1390 u75 75),Z5241,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2342,Z5689,Z2342,Z2342⟩,⟨Z3388,(R Z6410 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R Z515 u43 43),Z4777,(R Z7266 u75 75),(R Z515 u43 43)⟩,⟨(R u65 Z1704 65),(R Z5344 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2518 57),Z5842,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3644,(R Z6610 u104 104),Z3644,Z3644⟩⟩,⟨⟨Z783,Z4884,Z7493,Z783⟩,⟨Z1900,Z5457,Z1900,Z1900⟩,⟨(R u62 Z2780 62),Z6048,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3833,(R (R (R Z6763 u68 68) u75 75) u119 119),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4230,(R Z6900 u119 119),(R u65 Z31 65)⟩,⟨(R u88 Z1116 88),(R Z5166 u84 84),Z7769,(R u88 Z1116 88)⟩,⟨(R u107 Z2217 107),(R (R Z5586 u29 29) u93 93),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u62 Z3181 62),Z6278,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z315 7),Z4486,(R Z7090 u104 104),(R u7 Z315 7)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5267,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z5713 u106 106),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3446,(R Z6448 u119 119),Z3446,Z3446⟩⟩,⟨⟨(R Z572 u28 28),Z4805,Z7337,(R Z572 u28 28)⟩,⟨Z1750,(R Z5369 u90 90),Z1750,Z1750⟩,⟨(R Z2582 u52 52),Z5930,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3692,Z6660,Z3692,Z3692⟩⟩,⟨⟨Z866,(R Z5067 u84 84),(R Z7541 u104 104),Z866⟩,⟨Z1931,Z5487,Z1931,Z1931⟩,⟨(R u57 Z2940 57),(R Z6098 u119 119),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3875,(R Z6793 u68 68),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4300 u90 90),(R Z6931 u119 119),(R u65 Z67 65)⟩,⟨(R u120 (R u88 Z1217 88) 120),(R Z5197 u90 90),(R (R Z7845 u104 104) u119 119),(R u120 (R u88 Z1217 88) 120)⟩,⟨Z2256,(R Z5611 u106 106),Z2256,Z2256⟩,⟨(R Z3260 u128 128),(R Z6324 u80 80),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4582 u106 106),Z7146,(R u71 Z332 71)⟩,⟨Z1597,Z5298,Z1597,Z1597⟩,⟨Z2435,Z5742,Z2435,Z2435⟩,⟨Z3512,(R Z6534 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4825 u29 29) u93 93),(R (R Z7406 u80 80) u104 104),(R u78 Z683 78)⟩,⟨(R u107 Z1799 107),(R Z5398 u90 90),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u116 Z2642 116),(R Z5980 u68 68),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3753,(R Z6715 u68 68),Z3753,Z3753⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5087 u84 84) u90 90),(R (R Z7592 u28 28) u104 104),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R Z5516 u29 29) u93 93),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u121 Z2956 121),Z6144,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z3955,(R (R Z6819 u28 28) u68 68),Z3955,Z3955⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4379 u29 29) u93 93),(R Z6995 u28 28),Z159⟩,⟨(R Z1312 u28 28),Z5220,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2294 u106 106),Z5656,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3351,Z6366,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z418 65),Z4707,(R Z7206 u75 75),(R u65 Z418 65)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5325 u90 90),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2467,(R Z5778 u106 106),Z2467,Z2467⟩,⟨Z3569,(R (R Z6568 u28 28) u119 119),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z714 7),Z4852,(R Z7455 u80 80),(R u7 Z714 7)⟩,⟨(R Z1844 u52 52),(R (R Z5426 u29 29) u93 93),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R (R Z6012 u68 68) u104 104),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3784,(R Z6741 u68 68),Z3784,Z3784⟩⟩,⟨⟨(R Z967 u84 84),(R (R (R Z5108 u29 29) u84 84) u93 93),(R (R Z7647 u28 28) u104 104),(R Z967 u84 84)⟩,⟨Z2031,(R (R Z5536 u29 29) u93 93),Z2031,Z2031⟩,⟨Z3018,(R (R Z6194 u28 28) u75 75),Z3018,Z3018⟩,⟨Z4042,(R Z6853 u68 68),Z4042,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4182 u84 84),(R Z6886 u80 80),(R u1 Z18 1)⟩,⟨Z1095,(R Z5140 u84 84),(R Z7750 u28 28),Z1095⟩,⟨Z2143,(R (R Z5568 u29 29) u93 93),Z2143,Z2143⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6242,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z4415 u29 29) u93 93),(R (R Z7048 u75 75) u104 104),(R u78 Z287 78)⟩,⟨Z1426,Z5247,Z1426,Z1426⟩,⟨Z2347,Z5696,Z2347,Z2347⟩,⟨Z3415,Z6420,Z3415,Z3415⟩⟩,⟨⟨Z546,Z4783,(R Z7275 u75 75),Z546⟩,⟨Z1714,(R Z5350 u90 90),Z1714,Z1714⟩,⟨(R u121 Z2538 121),Z5849,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3651,(R Z6626 u119 119),Z3651,Z3651⟩⟩,⟨⟨(R u1 Z823 1),Z4893,(R Z7522 u28 28),(R u1 Z823 1)⟩,⟨Z1911,Z5462,Z1911,Z1911⟩,⟨(R u62 Z2792 62),Z6056,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3854,(R Z6771 u68 68),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4258 u29 29) u90 90) u93 93),(R Z6911 u75 75),Z35⟩,⟨(R u7 Z1143 7),(R Z5173 u84 84),(R Z7787 u104 104),(R u7 Z1143 7)⟩,⟨(R u107 Z2226 107),Z5593,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3199 126),(R Z6294 u80 80),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4500,(R Z7102 u104 104),(R u71 Z319 71)⟩,⟨Z1562,(R Z5272 u106 106),Z1562,Z1562⟩,⟨Z2404,Z5726,Z2404,Z2404⟩,⟨Z3471,Z6462,Z3471,Z3471⟩⟩,⟨⟨(R (R Z596 u68 68) u75 75),Z4811,(R Z7356 u28 28),(R (R Z596 u68 68) u75 75)⟩,⟨(R Z1760 u106 106),(R (R Z5375 u90 90) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u116 Z2589 116),(R Z5958 u68 68),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3707,(R Z6674 u104 104),Z3707,Z3707⟩⟩,⟨⟨Z879,(R Z5072 u84 84),Z7548,Z879⟩,⟨Z1942,Z5493,Z1942,Z1942⟩,⟨(R u57 Z2944 57),(R Z6110 u80 80),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3879,(R Z6798 u68 68),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4315 u29 29) u93 93),Z6952,(R u65 Z71 65)⟩,⟨(R u120 (R u88 Z1228 88) 120),(R Z5202 u90 90),(R u120 (R u88 Z1228 88) 120),(R u120 (R u88 Z1228 88) 120)⟩,⟨Z2260,(R Z5616 u106 106),Z2260,Z2260⟩,⟨Z3319,(R Z6334 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z336 7),Z4650,(R Z7157 u119 119),(R u7 Z336 7)⟩,⟨(R Z1602 u93 93),Z5306,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u107 Z2440 107),Z5752,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3521,(R Z6544 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u78 Z695 78),Z4831,(R (R Z7413 u28 28) u80 80),(R u78 Z695 78)⟩,⟨Z1819,(R Z5406 u90 90),Z1819,Z1819⟩,⟨(R u116 Z2649 116),(R (R Z5990 u28 28) u68 68),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3758,(R Z6723 u68 68),Z3758,Z3758⟩⟩,⟨⟨Z924,(R Z5094 u84 84),Z7601,Z924⟩,⟨(R u7 Z1986 7),(R (R Z5521 u29 29) u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2960 121),Z6160,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z3994 u29 29) u93 93),(R (R Z6839 u28 28) u68 68),(R (R Z3994 u29 29) u93 93),(R (R Z3994 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨Z163,(R (R (R Z4384 u29 29) u93 93) u106 106),Z7003,Z163⟩,⟨Z1355,(R (R (R Z5225 u29 29) u93 93) u106 106),Z1355,Z1355⟩,⟨Z2300,Z5661,Z2300,Z2300⟩,⟨Z3357,Z6376,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4752 u84 84) u90 90),(R Z7220 u75 75),(R u65 Z431 65)⟩,⟨(R u1 Z1668 1),(R (R (R Z5329 u29 29) u90 90) u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2477 u64 64),Z5817,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3575,Z6580,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z722 7),Z4858,(R Z7464 u80 80),(R u7 Z722 7)⟩,⟨(R u116 Z1858 116),(R Z5433 u106 106),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2729,(R Z6018 u68 68),Z2729,Z2729⟩,⟨Z3792,(R Z6745 u68 68),Z3792,Z3792⟩⟩,⟨⟨(R (R (R Z996 u24 24) u28 28) u52 52),(R (R (R Z5113 u29 29) u84 84) u93 93),(R Z7668 u104 104),(R (R (R Z996 u24 24) u28 28) u52 52)⟩,⟨Z2052,(R (R Z5541 u29 29) u93 93),Z2052,Z2052⟩,⟨(R u57 Z3029 57),(R Z6202 u75 75),(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R (R Z4127 u84 84) u90 90),(R Z6859 u68 68),(R (R Z4127 u84 84) u90 90),(R (R Z4127 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4196,(R Z6891 u28 28),(R u65 Z22 65)⟩,⟨(R Z1101 u30 30),(R Z5147 u84 84),(R Z7755 u28 28),(R Z1101 u30 30)⟩,⟨Z2151,(R (R Z5573 u29 29) u93 93),Z2151,Z2151⟩,⟨(R Z3120 u128 128),(R Z6254 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u78 Z291 78),Z4422,(R (R Z7072 u28 28) u80 80),(R u78 Z291 78)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5256,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u62 Z2356 62),Z5701,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3425,Z6428,Z3425,Z3425⟩⟩,⟨⟨Z551,(R Z4792 u90 90),(R Z7295 u80 80),Z551⟩,⟨Z1724,(R Z5356 u90 90),Z1724,Z1724⟩,⟨(R u121 Z2547 121),Z5858,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3663,(R Z6636 u104 104),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z847 65),(R Z5058 u84 84),(R Z7527 u28 28),(R u65 Z847 65)⟩,⟨Z1920,(R Z5467 u106 106),Z1920,Z1920⟩,⟨Z2842,Z6074,Z2842,Z2842⟩,⟨Z3861,(R (R (R Z6783 u28 28) u68 68) u80 80),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4271 u90 90),Z6920,(R u1 Z39 1)⟩,⟨(R u7 Z1149 7),(R Z5182 u84 84),(R Z7802 u119 119),(R u7 Z1149 7)⟩,⟨(R u107 (R Z2238 u75 75) 107),Z5601,(R u107 (R Z2238 u75 75) 107),(R u107 (R Z2238 u75 75) 107)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z6302 u80 80),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R u71 Z324 71),Z4546,(R Z7128 u28 28),(R u71 Z324 71)⟩,⟨(R Z1577 u29 29),Z5285,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R Z2426 u43 43),Z5731,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3488,Z6472,Z3488,Z3488⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R Z4815 u29 29) u93 93),Z7364,(R (R Z620 u14 14) u29 29)⟩,⟨(R Z1764 u106 106),(R (R Z5381 u90 90) u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2613,(R (R Z5964 u68 68) u75 75),Z2613,Z2613⟩,⟨Z3713,(R (R Z6686 u104 104) u119 119),Z3713,Z3713⟩⟩,⟨⟨Z887,(R (R Z5076 u84 84) u90 90),(R Z7558 u104 104),Z887⟩,⟨Z1955,Z5499,Z1955,Z1955⟩,⟨(R u57 Z2948 57),Z6120,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3883,(R (R Z6808 u28 28) u68 68),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4338,Z6965,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1244 57),(R Z5207 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u107 Z2274 107),Z5632,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3323,(R (R Z6346 u80 80) u119 119),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z343 7),Z4668,(R (R Z7166 u104 104) u119 119),(R u7 Z343 7)⟩,⟨Z1606,(R (R (R Z5313 u29 29) u90 90) u93 93),Z1606,Z1606⟩,⟨(R u107 Z2446 107),(R Z5766 u106 106),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3528,(R (R Z6551 u28 28) u104 104),Z3528,Z3528⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z4838,(R Z7430 u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨Z1825,(R Z5417 u90 90),Z1825,Z1825⟩,⟨(R u116 Z2695 116),(R Z5996 u68 68),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3763,(R (R Z6731 u68 68) u75 75),Z3763,Z3763⟩⟩,⟨⟨Z935,(R Z5098 u84 84),(R Z7613 u104 104),Z935⟩,⟨(R u7 Z1993 7),(R (R Z5526 u29 29) u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2964 121),(R (R Z6174 u75 75) u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z4006,(R (R (R Z6843 u28 28) u68 68) u104 104),Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4394 u29 29) u93 93),(R Z7017 u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1363 u28 28),(R (R Z5230 u29 29) u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2318,(R Z5667 u106 106),Z2318,Z2318⟩,⟨Z3375,(R Z6384 u104 104),Z3375,Z3375⟩⟩,⟨⟨Z456,(R Z4767 u84 84),(R (R Z7250 u28 28) u75 75),Z456⟩,⟨(R u65 Z1689 65),(R (R (R Z5334 u29 29) u90 90) u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2501 u104 104) u128 128),Z5827,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3613,Z6588,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z746 71),(R Z4864 u106 106),(R (R Z7474 u80 80) u104 104),(R u71 Z746 71)⟩,⟨Z1885,Z5443,Z1885,Z1885⟩,⟨Z2744,Z6030,Z2744,Z2744⟩,⟨Z3806,(R (R Z6750 u68 68) u75 75),Z3806,Z3806⟩⟩,⟨⟨Z1046,(R (R Z5117 u84 84) u106 106),(R Z7733 u28 28),Z1046⟩,⟨(R Z2056 u56 56),(R (R (R Z5546 u29 29) u93 93) u106 106),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6212 u75 75),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,⟨(R (R (R Z4135 u29 29) u84 84) u93 93),(R (R Z6864 u68 68) u104 104),(R (R (R Z4135 u29 29) u84 84) u93 93),(R (R (R Z4135 u29 29) u84 84) u93 93)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36818 ok36818)
