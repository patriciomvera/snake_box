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
private def s19784 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 123158187999296) (lf 155653) (lf 155653)) (node (lf 65425170161703) (lf 738671708118220820) (lf 65425170161703) (lf 65425170161703)) (lf 1108012517094375590) (lf 126452897726516)) (node (node (lf 13758734477) (lf 9150566957436944203852) (lf 13758734477) (lf 13758734477)) (node (lf 15235342531) (lf 972886383511928902) (lf 15235342531) (lf 15235342531)) (lf 1693419988264583256) (lf 100065759117336)) (node (node (lf 1270064574955216906) (lf 138000118136854) (lf 1270064574955216906) (lf 1270064574955216906)) (lf 112713499443340) (lf 3244315) (lf 17046683688)) (node (node (lf 127005875298467) (lf 138003206307928) (lf 127005875298467) (lf 127005875298467)) (lf 137453853434058) (lf 3424613) (lf 981884780365135924))) (node (node (node (lf 1597575) (lf 128656551526476) (lf 1597575) (lf 1597575)) (node (lf 105565532897432) (lf 891820483057057814) (lf 105565532897432) (lf 105565532897432)) (lf 137454725906602) (lf 15301959780)) (node (node (lf 1695903) (lf 9371999951612480929882) (lf 1695903) (lf 1695903)) (lf 1630279) (lf 2056381) (lf 139648178307096)) (node (node (lf 2080595991) (lf 1130511268944838682) (lf 2080595991) (lf 2080595991)) (lf 14966972619) (lf 3195179) (lf 1116987273641361452)) (node (node (lf 8633859947400709554314) (lf 138001997496390) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 17114587355) (lf 3449251) (lf 918844280247222324))) (node (node (node (lf 13221601413) (lf 136354743648356) (lf 13221601413) (lf 13221601413)) (node (lf 96114251527134608588390430) (lf 108857020432416) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 974899) (lf 1026932874555457612)) (node (node (lf 10403094675) (lf 138001460477960) (lf 10403094675) (lf 10403094675)) (lf 48933703852041) (lf 3449251) (lf 900814488306286632)) (node (node (lf 1335331) (lf 138003608223776) (lf 1335331) (lf 1335331)) (lf 16577667271) (lf 3408193) (lf 139649520484396)) (node (node (lf 7449468971) (lf 108856348950536) (lf 7449468971) (lf 7449468971)) (lf 15101313240) (lf 3539327) (lf 1144039658134208564))) (node (node (node (lf 79791760605864921497911300) (lf 8412724209487914467392) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 175926223028256) (lf 909828290939273254) (lf 175926223028256) (lf 175926223028256)) (lf 2023543) (lf 1026904284635398168)) (node (node (lf 18143619768341) (lf 137998105182220) (lf 18143619768341) (lf 18143619768341)) (lf 129207314784459) (lf 3211535) (lf 139646432870440)) (node (node (lf 29140078370853) (lf 1130522264866586662) (lf 29140078370853) (lf 29140078370853)) (lf 15101272265) (lf 3391821) (lf 8265123224305089069100)) (node (node (lf 105564794618000) (lf 118759604551688) (lf 105564794618000) (lf 105564794618000)) (lf 1876069) (lf 1143997877296545816) (lf 8633977046484216512566)))) (node (node (node (node (lf 286731) (lf 136352327729216) (lf 286731) (lf 286731)) (node (lf 105015777091763) (lf 101165002522644) (lf 105015777091763) (lf 105015777091763)) (lf 2040039) (lf 12214919222)) (node (node (lf 1187979) (lf 9150593979034708475980) (lf 1187979) (lf 1187979)) (node (lf 55530505183301) (lf 7969885260326791331908) (lf 55530505183301) (lf 55530505183301)) (lf 16711884985) (lf 8264961083723387158552)) (node (node (lf 10403094669) (lf 138001997414422) (lf 10403094669) (lf 10403094669)) (lf 1695823) (lf 3277089) (lf 1026940568519524392)) (node (node (lf 1035927981061849222) (lf 1130512370872401982) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 6510321755) (lf 3359083) (lf 13690830900))) (node (node (node (lf 1597603) (lf 125358956118106) (lf 1597603) (lf 1597603)) (node (lf 1116998273120780440) (lf 118753162035222) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 7315742797) (lf 15704612970)) (node (node (lf 1140957193) (lf 9371999957110039068772) (lf 1140957193) (lf 1140957193)) (lf 12027736546106338197510) (lf 14093884496544902529118) (lf 8633977029991542095896)) (node (node (lf 6375596055) (lf 1130522264061280282) (lf 6375596055) (lf 6375596055)) (lf 53331750395977) (lf 3391789) (lf 7527091331768779194412)) (node (node (lf 1417261) (lf 1130522267282505802) (lf 1417261) (lf 1417261)) (lf 1843297) (lf 3187075) (lf 1117002666804314164))) (node (node (node (lf 882795696851353733) (lf 139653412798566) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 140200686117047) (lf 855785095276511268) (lf 140200686117047) (lf 140200686117047)) (lf 679987) (lf 1117004867103031372)) (node (node (lf 1243006692703223812) (lf 16844980232) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 14564270279) (lf 3211529) (lf 1026915279751708712)) (node (node (lf 11208532131) (lf 1130507971080994852) (lf 11208532131) (lf 11208532131)) (lf 16510550214) (lf 3178821) (lf 8265006130714777223212)) (node (node (lf 1433771) (lf 5368971272) (lf 1433771) (lf 1433771)) (lf 6913040483) (lf 83571943735320) (lf 109963377180726))) (node (node (node (lf 614411) (lf 9150620994035402981440) (lf 614411) (lf 614411)) (node (lf 12953559225) (lf 101166210727974) (lf 12953559225) (lf 12953559225)) (lf 8523800679) (lf 7379472332187444281368)) (node (node (lf 48929945346057) (lf 137998641659924) (lf 48929945346057) (lf 48929945346057)) (lf 8634058124478226456714) (lf 3326223) (lf 1008906378532012072)) (node (node (lf 88255274378863047984037892) (lf 1130507971483648042) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 14564270233) (lf 3260753) (lf 8486511174787770613804)) (node (node (lf 12282388643) (lf 999907975236206600) (lf 12282388643) (lf 12282388643)) (lf 13134604253569890156580) (lf 11543863340) (lf 9371927874227233570870)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126457259802696) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1107989974287311026) (lf 81371243085844) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 2040009) (lf 1035927978913873974)) (node (node (lf 1695889) (lf 9371972922318135263308) (lf 1695889) (lf 1695889)) (lf 13758931139) (lf 1007723) (lf 109961363914776)) (node (node (lf 12617728148) (lf 138003608223766) (lf 12617728148) (lf 12617728148)) (lf 7449747535) (lf 3162407) (lf 1144050653250650152)) (node (node (lf 162730472669192) (lf 1130525565012131902) (lf 162730472669192) (lf 162730472669192)) (lf 53332690034767) (lf 3309935) (lf 15435874356))) (node (node (node (lf 2483101701) (lf 139652607492186) (lf 2483101701) (lf 2483101701)) (node (lf 1548461) (lf 101166478606368) (lf 1548461) (lf 1548461)) (lf 7315497005) (lf 900825487650652224)) (node (node (lf 5435957257) (lf 137998641561608) (lf 5435957257) (lf 5435957257)) (lf 1646665) (lf 140204511772862) (lf 8634058094784834912280)) (node (node (lf 14966841503) (lf 137999849668640) (lf 14966841503) (lf 14966841503)) (lf 12396644407632502259728) (lf 3424565) (lf 109962706092076)) (node (node (lf 11611234469) (lf 16845226064) (lf 11611234469) (lf 11611234469)) (lf 53332689952801) (lf 3416479) (lf 1026940568519524404))) (node (node (node (lf 319495) (lf 8265042170506912530496) (lf 319495) (lf 319495)) (node (lf 140200551833759) (lf 882795692287361060) (lf 140200551833759) (lf 140200551833759)) (lf 2023603) (lf 1117018060974129252)) (node (node (lf 10268876933) (lf 137998104707084) (lf 10268876933) (lf 10268876933)) (lf 58829979639883) (lf 3326217) (lf 1144008871808172072)) (node (node (lf 11476983971) (lf 1130525563267301412) (lf 11476983971) (lf 11476983971)) (lf 53332287234073) (lf 3211591) (lf 8633977040986658373676)) (node (node (lf 12819226795) (lf 90165322481672) (lf 12819226795) (lf 12819226795)) (lf 15772459235) (lf 10201686040) (lf 125356540198966))) (node (node (node (lf 1663115) (lf 9150566955237920948296) (lf 1663115) (lf 1663115)) (node (lf 5570601027) (lf 972868784883367974) (lf 5570601027) (lf 5570601027)) (lf 16712130743) (lf 8486276976612030644248)) (node (node (lf 10330573015638421438472) (lf 1130512368053829652) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 44535388921925) (lf 3162391) (lf 13422362664)) (node (node (lf 1026915284114751620) (lf 138000118448170) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 14564270233) (lf 3318163) (lf 9150611975841031946284)) (node (node (lf 1387172460461703204) (lf 828753600296828940) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 15369543845) (lf 1026915282369413164) (lf 9371954895824997842998)))) (node (node (node (node (lf 1335429) (lf 119860458373196) (lf 1335429) (lf 1335429)) (node (lf 106115288719513) (lf 107764488110102) (lf 106115288719513) (lf 106115288719513)) (lf 61030076604459) (lf 13422878792)) (node (node (lf 1302663) (lf 9150593986731289870426) (lf 1302663) (lf 1302663)) (lf 15369609413) (lf 2056411) (lf 125354526933016)) (node (node (lf 2214846491) (lf 1130494776270176282) (lf 2214846491) (lf 2214846491)) (lf 6375989319) (lf 3408169) (lf 918828887084269612)) (node (node (lf 90068884478223274941366282) (lf 107760394567748) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 12913153249393756454942) (lf 3252619) (lf 900825483422728244))) (node (node (node (lf 4630618117) (lf 136354475212896) (lf 4630618117) (lf 4630618117)) (node (lf 69823350956079) (lf 12348686368) (lf 69823350956079) (lf 69823350956079)) (lf 69826438291535) (lf 1117002667811340360)) (node (node (lf 1543675923) (lf 137999715434504) (lf 1543675923) (lf 1543675923)) (lf 44535120453641) (lf 3252619) (lf 9371999915328597213208)) (node (node (lf 10625612834976808763408) (lf 138001997414432) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 14497120404) (lf 3244351) (lf 125355869110316)) (node (node (lf 846771849111306380) (lf 882786895388639240) (lf 846771849111306380) (lf 846771849111306380)) (lf 12986944728738600517664) (lf 3539325) (lf 1035951066443415604))) (node (node (node (lf 22541666230281) (lf 8265060184905422045248) (lf 22541666230281) (lf 22541666230281)) (node (lf 1144019871287591070) (lf 972867685371740196) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 137455464104114) (lf 1144050653854679160)) (node (node (lf 10256632912558071889926) (lf 1130494775330652172) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 99740291233317385855918090) (lf 3260685) (lf 112155286732840)) (node (node (lf 15235113123) (lf 1130507971215212582) (lf 15235113123) (lf 15235113123)) (lf 1843417) (lf 3342663) (lf 8412634126500250615852)) (node (node (lf 12953428113) (lf 104465953177608) (lf 12953428113) (lf 12953428113)) (lf 15504007363) (lf 1026904286984699928) (lf 139650191573046))) (node (node (node (lf 81000834017446539126980612) (lf 9371981927318366765128) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 13356277955) (lf 972881985465417790) (lf 13356277955) (lf 13356277955)) (lf 2023655) (lf 900803493190074392)) (node (node (lf 14497022105) (lf 137999044263958) (lf 14497022105) (lf 14497022105)) (lf 44535388872717) (lf 3293463) (lf 15301640232)) (node (node (lf 56628540153895) (lf 138001461477438) (lf 56628540153895) (lf 56628540153895)) (lf 52233044189211) (lf 3490145) (lf 9150638997438796218412)) (node (node (lf 1499191) (lf 972858889278242836) (lf 1499191) (lf 1499191)) (lf 13208400238163494748198) (lf 1138740) (lf 9371981917422762115126))))) (node (node (node (node (node (lf 286725) (lf 125357211287616) (lf 286725) (lf 286725)) (node (lf 65424633159703) (lf 828753600833699860) (lf 65424633159703) (lf 65424633159703)) (lf 1892581) (lf 136348502523956)) (node (node (lf 7527046280383705464964) (lf 9371927886321861476428) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 15235375299) (lf 118759604551760) (lf 15235375299) (lf 15235375299)) (lf 206716307161204) (lf 7379517368183718068248)) (node (node (lf 10404368998033136959498) (lf 16845832214) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 13758972044) (lf 3178785) (lf 1026926274868150312)) (node (node (lf 127005875364007) (lf 138003608961118) (lf 127005875364007) (lf 127005875364007)) (lf 137453853434010) (lf 3457381) (lf 1144014369366392884))) (node (node (node (lf 1597579) (lf 136353133035596) (lf 1597579) (lf 1597579)) (node (lf 136352328261814) (lf 107757508788246) (lf 136352328261814) (lf 136352328261814)) (lf 137454725709994) (lf 15436177510)) (node (node (lf 1695919) (lf 9372063002007264231514) (lf 1695919) (lf 1695919)) (lf 12027628456416746422278) (lf 2048188) (lf 8412580072309605793816)) (node (node (lf 4228112411) (lf 1130512368456482842) (lf 4228112411) (lf 4228112411)) (lf 14966972615) (lf 3244331) (lf 1144008871808237612)) (node (node (lf 1053937981860438154) (lf 1130525565549002822) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 17114587343) (lf 3473785) (lf 1008916274136809524))) (node (node (node (lf 11074183301) (lf 139653278580836) (lf 11074183301) (lf 11074183301)) (node (lf 11732696719070564040734) (lf 972886377069330464) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 1007715) (lf 1035940073541779532)) (node (node (lf 12013756563) (lf 138001863180296) (lf 12013756563) (lf 12013756563)) (lf 12101460473106039095364) (lf 3514795) (lf 918828887084204072)) (node (node (lf 2617548835) (lf 16845226016) (lf 2617548835) (lf 2617548835)) (lf 135254830153926) (lf 3440961) (lf 7379562415175108132908)) (node (node (lf 4228243495) (lf 891797393312530440) (lf 4228243495) (lf 4228243495)) (lf 1843422) (lf 83571943604235) (lf 1144040757645852724))) (node (node (node (lf 106507) (lf 8486511185782886891584) (lf 106507) (lf 106507)) (node (lf 21475368992) (lf 101166210482214) (lf 21475368992) (lf 21475368992)) (lf 8523817079) (lf 774702702281457688)) (node (node (lf 13745439023113) (lf 1130525561656688652) (lf 13745439023113) (lf 13745439023113)) (lf 129207314768067) (lf 3244303) (lf 12214255656)) (node (node (lf 55528357437477) (lf 1130525563401519142) (lf 55528357437477) (lf 55528357437477)) (lf 16711950553) (lf 3490125) (lf 8412697176895033917484)) (node (node (lf 1466419) (lf 12348932104) (lf 1466419) (lf 1466419)) (lf 55531981545509) (lf 112159246352424) (lf 9371846809433940754486)))) (node (node (node (node (lf 286739) (lf 119860189937736) (lf 286739) (lf 286739)) (node (lf 105015777091751) (lf 7305793440084505690132) (lf 105015777091751) (lf 105015777091751)) (lf 1892553) (lf 900819990092513334)) (node (node (lf 1187975) (lf 9371954907919625748556) (lf 1187975) (lf 1187975)) (node (lf 11953832472922519257092) (lf 909834882237677636) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 136905708208312) (lf 8412535036313332006936)) (node (node (lf 12684845205) (lf 138002265882646) (lf 12684845205) (lf 12684845205)) (lf 5436465227) (lf 3293473) (lf 1026943867054456872)) (node (node (lf 1035927981531652230) (lf 1130514569895690302) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 6241869901) (lf 3391851) (lf 14630469684))) (node (node (node (lf 7158066364012550996100) (lf 126458467762266) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 136352328261784) (lf 828753601236353050) (lf 136352328261784) (lf 136352328261784)) (lf 7315742765) (lf 16644104312)) (node (node (lf 2214731789) (lf 137999716098084) (lf 2214731789) (lf 2214731789)) (lf 15503794375) (lf 14093884496544902529086) (lf 9150485864056349065240)) (node (node (lf 6375858207) (lf 1130525562596212762) (lf 6375858207) (lf 6375858207)) (lf 53331750363153) (lf 3457325) (lf 8486322023603420708908)) (node (node (lf 24741897609229) (lf 1130525565817438282) (lf 24741897609229) (lf 24741897609229)) (lf 53332690051161) (lf 3219847) (lf 1144024264971190324))) (node (node (node (lf 1105927) (lf 136355146301546) (lf 1105927) (lf 1105927)) (node (lf 140200686117039) (lf 891813892295540772) (lf 140200686117039) (lf 140200686117039)) (lf 111830139851395718072385586) (lf 1008926172627337306)) (node (node (lf 10268876947) (lf 138003205521416) (lf 10268876947) (lf 10268876947)) (lf 14564270277) (lf 3227913) (lf 1035922479140667432)) (node (node (lf 11476967587) (lf 1130512369127571492) (lf 11476967587) (lf 11476967587)) (lf 16510599366) (lf 3195205) (lf 8412580083304722071596)) (node (node (lf 1433767) (lf 118753161641992) (lf 1433767) (lf 1433767)) (lf 7181475939) (lf 83571943833624) (lf 112162400469046))) (node (node (node (lf 1155211) (lf 9150639008433912496192) (lf 1155211) (lf 1155211)) (node (lf 106115624304824) (lf 882796791798988838) (lf 106115624304824) (lf 106115624304824)) (lf 8523800631) (lf 7527046284777389129752)) (node (node (lf 18143619751945) (lf 1130494775867523092) (lf 18143619751945) (lf 18143619751945)) (lf 8634058123378647646346) (lf 3178773) (lf 1026920777309929512)) (node (node (lf 94569074278532) (lf 1130511270018580522) (lf 94569074278532) (lf 94569074278532)) (lf 16711884953) (lf 3342673) (lf 8634085127377715462188)) (node (node (lf 12282388627) (lf 108859033698312) (lf 12282388627) (lf 12282388627)) (lf 107598678076771388835266596) (lf 900814492534374444) (lf 8412724203990356328502)))) (node (node (node (node (lf 1106053) (lf 128656283091016) (lf 1106053) (lf 1106053)) (node (lf 1107986675685277862) (lf 12348293142) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 136354878750920) (lf 1116992772206690358)) (node (node (lf 1302667) (lf 9150639015030982262860) (lf 1302667) (lf 1302667)) (lf 15369543875) (lf 1007707) (lf 112160387203096)) (node (node (lf 12617728140) (lf 16845226006) (lf 12617728140) (lf 12617728140)) (lf 5302214727) (lf 3227943) (lf 11543150636)) (node (node (lf 1400875) (lf 138001460871230) (lf 1400875) (lf 1400875)) (lf 69825498701915) (lf 3482023) (lf 15704342580))) (node (node (node (lf 4630585349) (lf 125359358771296) (lf 4630585349) (lf 4630585349)) (node (lf 1564735) (lf 104465953177632) (lf 1564735) (lf 1564735)) (lf 69826438324327) (lf 918839886160166976)) (node (node (lf 5436088337) (lf 16844505096) (lf 5436088337) (lf 5436088337)) (lf 44535120453701) (lf 1148555360443547838) (lf 8412724187497681911832)) (node (node (lf 122058542669978) (lf 138000118136864) (lf 122058542669978) (lf 122058542669978)) (lf 14564237461) (lf 3473717) (lf 112161729380396)) (node (node (lf 11611234445) (lf 138003205701720) (lf 11611234445) (lf 11611234445)) (lf 53332555800609) (lf 3441021) (lf 1035947767908483124))) (node (node (node (lf 581639) (lf 8412616123096857378880) (lf 581639) (lf 581639)) (node (lf 864796144030826654) (lf 7969876235535350530084) (lf 864796144030826654) (lf 864796144030826654)) (lf 2056419) (lf 1144040758250029158)) (node (node (lf 1220741) (lf 1130488178260787212) (lf 1220741) (lf 1220741)) (lf 58829979607107) (lf 3178765) (lf 426024)) (node (node (lf 12013854883) (lf 137999716040740) (lf 12013854883) (lf 12013854883)) (lf 66526963769369) (lf 3227975) (lf 9150485875051465343020)) (node (node (lf 12819226791) (lf 972867685371379720) (lf 12819226791) (lf 12819226791)) (lf 15369789635) (lf 864774700399067160) (lf 126456051843126))) (node (node (node (lf 1155085) (lf 8412724213885960978504) (lf 1155085) (lf 1155085)) (node (lf 5033746499) (lf 7969885246033140170794) (lf 5033746499) (lf 5033746499)) (lf 17114783975) (lf 9371720692151699734552)) (node (node (lf 119309428007061) (lf 1130514567077117972) (lf 119309428007061) (lf 119309428007061)) (lf 44535388921869) (lf 3211543) (lf 13690830888)) (node (node (lf 125355869642884) (lf 1130522265135022122) (lf 125355869642884) (lf 125355869642884)) (lf 16711884953) (lf 3342687) (lf 9371972904725949218860)) (node (node (lf 1387172460461703188) (lf 101165002047508) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 125909249589412) (lf 1053936880133685292) (lf 8634103147273783115830)))) (node (node (node (node (lf 1597573) (lf 123158993305676) (lf 1597573) (lf 1597573)) (node (lf 136902151184567) (lf 108863999754262) (lf 136902151184567) (lf 136902151184567)) (lf 109412288176133265261609034) (lf 13691347020)) (node (node (lf 1433735) (lf 9371954915616207143002) (lf 1433735) (lf 1433735)) (lf 13758931077) (lf 1007725) (lf 126454038577176)) (node (node (lf 2214846487) (lf 1130496975293464602) (lf 2214846487) (lf 2214846487)) (lf 7449731143) (lf 3424553) (lf 981879282806980652)) (node (node (lf 10994736874783047434250) (lf 138001863278660) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 15101321435) (lf 3375481) (lf 1008911876090232884))) (node (node (node (lf 2483200005) (lf 139653010145376) (lf 2483200005) (lf 2483200005)) (node (lf 69823350956063) (lf 118759604551712) (lf 69823350956063) (lf 69823350956063)) (lf 13503584176538181550126) (lf 1144024265575612488)) (node (node (lf 1812111379) (lf 137999849668616) (lf 1812111379) (lf 1812111379)) (lf 48933166964745) (lf 3260675) (lf 9372062965723380514840)) (node (node (lf 10625756950164884619280) (lf 138002265882656) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 1605780) (lf 3277119) (lf 126455380754476)) (node (node (lf 1433647) (lf 891794094777597960) (lf 1433647) (lf 1433647)) (lf 12986944728738332016672) (lf 3359103) (lf 1144037459110920244))) (node (node (node (lf 40134926082057) (lf 8633995066380284166208) (lf 40134926082057) (lf 40134926082057)) (node (lf 1144019320927797406) (lf 855785095410728998) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 991349) (lf 774702701744554008)) (node (node (lf 10256632915856673923078) (lf 1130496974353940492) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 99740291233317385788735498) (lf 3293453) (lf 119852807651368)) (node (node (lf 1351717) (lf 1130511269750145062) (lf 1351717) (lf 1351717)) (lf 1777865) (lf 3457353) (lf 8633995055385167888428)) (node (node (lf 1581229) (lf 107764488110088) (lf 1581229) (lf 1581229)) (lf 15504007331) (lf 1035911486239457304) (lf 8412580088802280210486))) (node (node (node (lf 13758505101) (lf 9372062992111659581512) (lf 13758505101) (lf 13758505101)) (node (lf 13624713411) (lf 891820490707484740) (lf 13624713411) (lf 13624713411)) (lf 16577781943) (lf 918817891967991832)) (node (node (lf 1269787) (lf 16844587030) (lf 1269787) (lf 1269787)) (lf 100344827939109294114947140) (lf 3326231) (lf 15435874344)) (node (node (lf 88858040197222780681601030) (lf 138001998348358) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 52232909905947) (lf 3514795) (lf 9371999926323713490988)) (node (node (lf 34638307680295) (lf 999880487445118996) (lf 34638307680295) (lf 34638307680295)) (lf 15504007367) (lf 109960223064116) (lf 109964048269376))))) (node (node (node (node (node (lf 548869) (lf 126456722931776) (lf 548869) (lf 548869)) (node (lf 11437512784544503578646) (lf 747678907372978196) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 16711999717) (lf 136348770959412)) (node (node (lf 385035) (lf 8412724216084984234060) (lf 385035) (lf 385035)) (node (lf 1017924579749298371) (lf 7969885257028256448574) (lf 1017924579749298371) (lf 1017924579749298371)) (lf 1693419988264583256) (lf 7527091320773662916632)) (node (node (lf 14698111123) (lf 138001460477974) (lf 14698111123) (lf 14698111123)) (lf 112713499443340) (lf 3211553) (lf 1053952271081603112)) (node (node (lf 819750800901554310) (lf 16845832302) (lf 819750800901554310) (lf 819750800901554310)) (lf 137453651968154) (lf 3539301) (lf 12885426228))) (node (node (node (lf 1335443) (lf 139651667968076) (lf 1335443) (lf 1335443)) (node (lf 1116998273120780440) (lf 108857020432406) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 1126029114627145898) (lf 15704342535)) (node (node (lf 7600842271574581133446) (lf 9371972933313251541088) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 98531217785703672605851654) (lf 2089087) (lf 8265042148516679974936)) (node (node (lf 6375596059) (lf 1130514567479771162) (lf 6375596059) (lf 6375596059)) (lf 122059683872966) (lf 3260715) (lf 100067101294636)) (node (node (lf 1053936882281627786) (lf 138001997742150) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 17114587295) (lf 3506553) (lf 1026930672914726964))) (node (node (node (lf 13221666949) (lf 128658296356966) (lf 13221666949) (lf 13221666949)) (node (lf 106115691372719) (lf 118753162035232) (lf 106115691372719) (lf 106115691372719)) (lf 1007667) (lf 1053954472319729740)) (node (node (lf 97866870849683) (lf 138001997414408) (lf 97866870849683) (lf 97866870849683)) (lf 12101460473106039078920) (lf 3383707) (lf 981879282806915112)) (node (node (lf 2885984291) (lf 1130496975964553252) (lf 2885984291) (lf 2885984291)) (lf 14899937478) (lf 3522881) (lf 7527136367765052981292)) (node (node (lf 7449468967) (lf 12348293128) (lf 7449468967) (lf 7449468967)) (lf 1843416) (lf 9060024331) (lf 1144050653250650164))) (node (node (node (lf 221195) (lf 8634085138372831739968) (lf 221195) (lf 221195)) (node (lf 12953575613) (lf 972878685722574886) (lf 12953575613) (lf 12953575613)) (lf 8121147495) (lf 94568200896536)) (node (node (lf 18143619768329) (lf 137998641578004) (lf 18143619768329) (lf 18143619768329)) (lf 8043708269824413548682) (lf 3260687) (lf 900819985864507432)) (node (node (lf 55528894308389) (lf 137999850258470) (lf 55528894308389) (lf 55528894308389)) (lf 15101272217) (lf 3178833) (lf 8634058105779951190060)) (node (node (lf 3691421747) (lf 909835981346619400) (lf 3691421747) (lf 3691421747)) (lf 13134604257418382426180) (lf 136348502523944) (lf 8633995060882726027318)))) (node (node (node (node (lf 548883) (lf 123158724870216) (lf 548883) (lf 548883)) (node (lf 855785096552530086) (lf 882786896194338836) (lf 855785096552530086) (lf 855785096552530086)) (lf 2040037) (lf 918834388602028086)) (node (node (lf 1302673) (lf 8634103159368411021388) (lf 1302673) (lf 1302673)) (node (lf 11953940561512800755716) (lf 972885277557784644) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 2056315) (lf 8633895965198249279512)) (node (node (lf 12684796045) (lf 16844980246) (lf 12684796045) (lf 12684796045)) (lf 5436465223) (lf 3326241) (lf 1117018059967332392)) (node (node (lf 22542605918217) (lf 138001460625470) (lf 22542605918217) (lf 22542605918217)) (lf 6510321741) (lf 3441003) (lf 15033172020))) (node (node (node (lf 872488965) (lf 128657491050586) (lf 872488965) (lf 872488965)) (node (lf 12953559213) (lf 972867685371379744) (lf 12953559213) (lf 12953559213)) (lf 7315693645) (lf 16644137080)) (node (node (lf 5435957261) (lf 138002266234954) (lf 5435957261) (lf 5435957261)) (lf 15503777987) (lf 14093884496544902398014) (lf 9371846792941266337816)) (node (node (lf 12819095707) (lf 137999044952090) (lf 12819095707) (lf 12819095707)) (lf 101553310987325458780586000) (lf 3375413) (lf 8633895976193365557292)) (node (node (lf 1351139264859291684) (lf 138002266177610) (lf 1351139264859291684) (lf 1351139264859291684)) (lf 53332690051105) (lf 3375485) (lf 1008918473160097844))) (node (node (node (lf 73735) (lf 139653681234026) (lf 73735) (lf 73735)) (node (lf 140200686117023) (lf 101166076264484) (lf 140200686117023) (lf 140200686117023)) (lf 2056439) (lf 1117015862219309152)) (node (node (lf 1220755) (lf 138003608223752) (lf 1220755) (lf 1220755)) (lf 1663051) (lf 3260681) (lf 1053936877918584872)) (node (node (lf 12013838499) (lf 1130514568150859812) (lf 12013838499) (lf 12013838499)) (lf 1777753) (lf 3342661) (lf 8486367059599694495788)) (node (node (lf 1564847) (lf 101166075904008) (lf 1564847) (lf 1564847)) (lf 7181492323) (lf 819738704125280280) (lf 119858981978166))) (node (node (node (lf 1269899) (lf 8412634141893413404744) (lf 1269899) (lf 1269899)) (node (lf 1597507) (lf 891803991053746214) (lf 1597507) (lf 1597507)) (lf 17114800375) (lf 8043555118842196099096)) (node (node (lf 48930482233365) (lf 1130496974890811412) (lf 48930482233365) (lf 48930482233365)) (lf 8634058124478159274122) (lf 3227925) (lf 1144014369366392872)) (node (node (lf 125355869642914) (lf 1130512369530224682) (lf 125355869642914) (lf 125355869642914)) (lf 15101272265) (lf 3277145) (lf 9371954890327439704108)) (node (node (lf 100067571941522) (lf 118753162035208) (lf 100067571941522) (lf 100067571941522)) (lf 13134604257418382180388) (lf 918828891312324652) (lf 8486511180285328752694)))) (node (node (node (node (lf 1138821) (lf 136352864600136) (lf 1138821) (lf 1138821)) (node (lf 1107989974287311014) (lf 108856349032470) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 61030211084331) (lf 1116992772475125814)) (node (node (lf 1433739) (lf 9371999943915899535436) (lf 1433739) (lf 1433739)) (lf 13758963909) (lf 2089211) (lf 119856968712216)) (node (node (lf 12617678988) (lf 137999044313114) (lf 12617678988) (lf 12617678988)) (lf 6375989323) (lf 3260711) (lf 864785690750517292)) (node (node (lf 58827026571307) (lf 1130512371275055172) (lf 58827026571307) (lf 58827026571307)) (lf 69825498701855) (lf 3359091) (lf 16643981364))) (node (node (node (lf 1409392645) (lf 126458870415456) (lf 1409392645) (lf 1409392645)) (node (lf 35738356211759) (lf 107764488110112) (lf 35738356211759) (lf 35738356211759)) (lf 61030076833871) (lf 1026930675263766600)) (node (node (lf 1187981) (lf 137999044263944) (lf 1187981) (lf 1187981)) (lf 40136939708425) (lf 3187075) (lf 8634085116382599184408)) (node (node (lf 35736342700049) (lf 16845832224) (lf 35736342700049) (lf 35736342700049)) (lf 1769668) (lf 3522869) (lf 119858310889516)) (node (node (lf 95119232770189) (lf 138003608354910) (lf 95119232770189) (lf 95119232770189)) (lf 53332287299617) (lf 3473789) (lf 1144034160575987764))) (node (node (node (lf 1368199) (lf 8486403099391829803072) (lf 1368199) (lf 1368199)) (node (lf 1144019871287656622) (lf 891802891542118436) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 2056371) (lf 1144040757645852683)) (node (node (lf 84022336846697872777953286) (lf 137998104789004) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 99739700883462732043010058) (lf 3195149) (lf 105557411659816)) (node (node (lf 15235080355) (lf 1130496976098770982) (lf 15235080355) (lf 15235080355)) (lf 66526426767385) (lf 3260743) (lf 9371846803936382615596)) (node (node (lf 1433773) (lf 101166210138120) (lf 1433773) (lf 1433773)) (lf 15369789603) (lf 918817895927611416) (lf 128655075131446))) (node (node (node (lf 9887652990688889487364) (lf 8634103157169387765832) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 5570617411) (lf 891817192172601406) (lf 5570617411) (lf 5570617411)) (lf 2089207) (lf 819738698689445912)) (node (node (lf 12349284500) (lf 1130525562193559572) (lf 12349284500) (lf 12349284500)) (lf 51132727140421) (lf 3227927) (lf 14630469672)) (node (node (lf 1368103) (lf 1130525563669954602) (lf 1368103) (lf 1368103)) (lf 1794139) (lf 3408225) (lf 8634112148975479734316)) (node (node (lf 11363716796102272647188) (lf 891794094777614356) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 1892455) (lf 1116987274916986924) (lf 9371972910223507357750)))) (node (node (node (node (lf 1204359) (lf 125358016593996) (lf 1204359) (lf 1204359)) (node (lf 136901614297241) (lf 12348686358) (lf 136901614297241) (lf 136901614297241)) (lf 109412288167125515646877738) (lf 15033491552)) (node (node (lf 1695879) (lf 8634112174264247173210) (lf 1695879) (lf 1695879)) (lf 15369543813) (lf 893021) (lf 128653061865496)) (node (node (lf 4228128799) (lf 138001058578458) (lf 4228128799) (lf 4228128799)) (lf 7449862223) (lf 3457321) (lf 1008900880973856812)) (node (node (lf 129204227498147) (lf 138001863524420) (lf 129204227498147) (lf 129204227498147)) (lf 140202833862875) (lf 3408249) (lf 1026926274868150324))) (node (node (node (lf 4630683653) (lf 126459138850916) (lf 4630683653) (lf 4630683653)) (node (lf 11732417495893667069982) (lf 891820483057057824) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 1007735) (lf 981896878281670732)) (node (node (lf 5570207763) (lf 138000118136840) (lf 5570207763) (lf 5570207763)) (lf 48933703852101) (lf 3318163) (lf 11543085096)) (node (node (lf 10625756967207516225552) (lf 16844980256) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 14497120404) (lf 3309887) (lf 128654404042796)) (node (node (lf 3154468903) (lf 81369229328392) (lf 3154468903) (lf 3154468903)) (lf 12986944727638820388896) (lf 3383707) (lf 1035953265466703924))) (node (node (node (lf 79790579942186610048679940) (lf 9150503900445091135552) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1581121) (lf 882806693175001126) (lf 1581121) (lf 1581121)) (lf 958565) (lf 83566373699608)) (node (node (lf 10256632915856606773254) (lf 1130507969470382092) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 120410282221763) (lf 3326221) (lf 123151745187880)) (node (node (lf 29139809902627) (lf 1130512369261789222) (lf 29139809902627) (lf 29139809902627)) (lf 2040025) (lf 3490121) (lf 9150503889449974857772)) (node (node (lf 1417361) (lf 108863999754248) (lf 1417361) (lf 1417361)) (lf 15772442819) (lf 1053925884748972056) (lf 8265042165009354391606))) (node (node (node (lf 11610988677) (lf 8486484170782192386124) (lf 11610988677) (lf 11610988677)) (node (lf 15235326147) (lf 107764488208452) (lf 15235326147) (lf 15235326147)) (lf 2023607) (lf 1008889885857579032)) (node (node (lf 1270031589404983306) (lf 137999715434518) (lf 1270031589404983306) (lf 1270031589404983306)) (lf 112713566560397) (lf 3490073) (lf 15704342568)) (node (node (lf 88859811084653856798556166) (lf 138002266783818) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 52232909840411) (lf 3375461) (lf 9372062976718496792620)) (node (node (lf 30239992635415) (lf 101165002129428) (lf 30239992635415) (lf 30239992635415)) (lf 16577781959) (lf 112159246352436) (lf 112163071557696))))) (node (node (node (node (node (lf 155659) (lf 128655746220096) (lf 155659) (lf 155659)) (node (lf 11437512780695877238806) (lf 891813891221798932) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 15504023753) (lf 139647037456436)) (node (node (lf 81605370723245044590002182) (lf 8634085144969901506636) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1613893) (lf 891820483728162884) (lf 1613893) (lf 1613893)) (lf 206716307144792) (lf 8043600154838469885976)) (node (node (lf 981871590588432522) (lf 138001863180310) (lf 981871590588432522) (lf 981871590588432522)) (lf 13758922892) (lf 3244321) (lf 1026932871938015272)) (node (node (lf 1035923583015338118) (lf 1130511271360757822) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1126021967331803290) (lf 3457383) (lf 13422362676))) (node (node (node (lf 1597587) (lf 123159932829786) (lf 1597587) (lf 1597587)) (node (lf 136351858475160) (lf 972886377069330454) (lf 136351858475160) (lf 136351858475160)) (lf 7315742821) (lf 15704342539)) (node (node (lf 1187857) (lf 9371981942711529554020) (lf 1187857) (lf 1187857)) (lf 12027736546106405347334) (lf 69826438225983) (lf 8412616101106624823320)) (node (node (lf 4228112407) (lf 137999044706330) (lf 4228112407) (lf 4228112407)) (lf 53331750412361) (lf 3309867) (lf 7379517379178834346028)) (node (node (lf 1053937981793255562) (lf 138002265931850) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 9371954918371161129118) (lf 3539321) (lf 1035937872303685684))) (node (node (node (lf 13221798021) (lf 136354877866086) (lf 13221798021) (lf 13221798021)) (node (lf 106115691372703) (lf 7969741127546529169444) (lf 106115691372703) (lf 106115691372703)) (lf 811059) (lf 1117004866834595916)) (node (node (lf 1220629) (lf 138002265882632) (lf 1220629) (lf 1220629)) (lf 13490512069) (lf 3178761) (lf 1008900880973791272)) (node (node (lf 2886000675) (lf 138001058660388) (lf 2886000675) (lf 2886000675)) (lf 16510599384) (lf 3547567) (lf 8043645201829859950636)) (node (node (lf 7449600047) (lf 108856349032456) (lf 7449600047) (lf 7449600047)) (lf 1859683) (lf 100064618266635) (lf 105565330604086))) (node (node (node (lf 352267) (lf 9150593972437638709312) (lf 352267) (lf 352267)) (node (lf 12953575609) (lf 999900283486847014) (lf 12953575609) (lf 12953575609)) (lf 8121147447) (lf 7084324427007554584600)) (node (node (lf 48930482233367) (lf 1130488178797658132) (lf 48930482233367) (lf 48930482233367)) (lf 8634004080183119200394) (lf 3293455) (lf 918834384642424872)) (node (node (lf 55528894341157) (lf 138001058709546) (lf 55528894341157) (lf 55528894341157)) (lf 16711885001) (lf 3244369) (lf 8412724198492798189612)) (node (node (lf 3557187603) (lf 972886377069330440) (lf 3557187603) (lf 3557187603)) (lf 13134604257418382426148) (lf 136348770959400) (lf 8634058111277509328950)))) (node (node (node (node (lf 548899) (lf 125357748158536) (lf 548899) (lf 548899)) (node (lf 9076653869361651925158) (lf 891794095449096212) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1876169) (lf 1026920779659116598)) (node (node (lf 1433745) (lf 9150611993433217990732) (lf 1433745) (lf 1433745)) (node (lf 13490495683) (lf 972886377069412422) (lf 13490495683) (lf 13490495683)) (lf 1040507) (lf 105563317338136)) (node (node (lf 10335977612) (lf 138003205521430) (lf 10335977612) (lf 10335977612)) (lf 6376005711) (lf 3195173) (lf 1144039658134208552)) (node (node (lf 162730472685604) (lf 1130522266477199422) (lf 162730472685604) (lf 162730472685604)) (lf 1826911) (lf 3285391) (lf 15301640244))) (node (node (node (lf 1409359877) (lf 136354072559706) (lf 1409359877) (lf 1409359877)) (node (lf 1581245) (lf 101166210138144) (lf 1581245) (lf 1581245)) (lf 7315693613) (lf 17046757502)) (node (node (lf 2214731785) (lf 137998104625160) (lf 2214731785) (lf 2214731785)) (lf 8486430125394151096454) (lf 140204511772894) (lf 8412634115505134338072)) (node (node (lf 14966579355) (lf 137999715434528) (lf 14966579355) (lf 14966579355)) (lf 12396576851988690042896) (lf 3391797) (lf 105564659515436)) (node (node (lf 1351139264859242508) (lf 138003608223824) (lf 1351139264859242508) (lf 1351139264859242508)) (lf 53332690018385) (lf 3391869) (lf 1144026463994478644))) (node (node (node (lf 188423) (lf 139654620758136) (lf 188423) (lf 188423)) (node (lf 140200551833775) (lf 101166076510244) (lf 140200551833775) (lf 140200551833775)) (lf 2023651) (lf 1035953267681312868)) (node (node (lf 1253525) (lf 16845225992) (lf 1253525) (lf 1253525)) (lf 58829979623499) (lf 3293449) (lf 1116987273641295912)) (node (node (lf 15235063971) (lf 137999715794980) (lf 15235063971) (lf 15235063971)) (lf 66526963769417) (lf 3162439) (lf 8265042159511796252716)) (node (node (lf 11745452199) (lf 891802890870751240) (lf 11745452199) (lf 11745452199)) (lf 15504023779) (lf 10201653272) (lf 123157516910646))) (node (node (node (lf 1400971) (lf 8633995070778330677320) (lf 1400971) (lf 1400971)) (node (lf 4765294659) (lf 7969885243834116915238) (lf 4765294659) (lf 4765294659)) (lf 2040055) (lf 8412490000317058220056)) (node (node (lf 48930482233353) (lf 1130507970007253012) (lf 48930482233353) (lf 48930482233353)) (lf 1679437) (lf 3277077) (lf 12885426216)) (node (node (lf 125355399856260) (lf 1130514568553513002) (lf 125355399856260) (lf 125355399856260)) (lf 15101272217) (lf 3244383) (lf 8634103141776224976940)) (node (node (lf 29140480991253) (lf 101164465258508) (lf 29140480991253) (lf 29140480991253)) (lf 15369789637) (lf 981879286095626284) (lf 8634085132875273601078)))) (node (node (node (node (lf 1204357) (lf 139651399532616) (lf 1204357) (lf 1204357)) (node (lf 1107989974220161190) (lf 101166210138134) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 61030076801067) (lf 12886007872)) (node (node (lf 1695883) (lf 9372062994310682837068) (lf 1695883) (lf 1695883)) (lf 15369576645) (lf 2056427) (lf 123155503644696)) (node (node (lf 1302559) (lf 1130493676758532122) (lf 1302559) (lf 1302559)) (lf 7449731147) (lf 3309863) (lf 900814488306352172)) (node (node (lf 10994466657705893576714) (lf 107759991914564) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 69825364451407) (lf 3391859) (lf 17046683700))) (node (node (node (lf 2483134469) (lf 128657893703776) (lf 2483134469) (lf 2483134469)) (node (lf 69823350956087) (lf 108863999754272) (lf 69823350956087) (lf 69823350956087)) (lf 69826438324303) (lf 1035937874518523976)) (node (node (lf 1204243) (lf 16844587016) (lf 1204243) (lf 1204243)) (lf 48933703852103) (lf 3195139) (lf 9371972893730832941080)) (node (node (lf 53330676293657) (lf 138001460477984) (lf 53330676293657) (lf 53330676293657)) (lf 1769620) (lf 3359031) (lf 123156845821996)) (node (node (lf 11611185293) (lf 101165002031112) (lf 11611185293) (lf 11611185293)) (lf 12986944728738600517712) (lf 3506557) (lf 1026943867054456884))) (node (node (node (lf 1630343) (lf 8043699256020504772672) (lf 1630343) (lf 1630343)) (node (lf 1144019871287656606) (lf 7969885242734605287460) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 1859763) (lf 1144042956669141003)) (node (node (lf 10256524826167014998022) (lf 1130493675819008012) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 99740291179273090748661770) (lf 3244301) (lf 109955995041832)) (node (node (lf 12013887651) (lf 138001058676774) (lf 12013887651) (lf 12013887651)) (lf 1549291054346862616) (lf 3293511) (lf 8265060173910305767468)) (node (node (lf 1581231) (lf 891803990382395400) (lf 1581231) (lf 1581231)) (lf 15772475619) (lf 1008889888475185176) (lf 136351656640566))) (node (node (node (lf 9887797105876965343236) (lf 9150611991234194735176) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 6644359235) (lf 104465953325118) (lf 6644359235) (lf 6644359235)) (lf 17114783927) (lf 10200973336)) (node (node (lf 14496768148) (lf 137998642298900) (lf 14496768148) (lf 14496768148)) (lf 59928820162629) (lf 3277079) (lf 15033172008)) (node (node (lf 30239724216359) (lf 138000118693930) (lf 30239724216359) (lf 30239724216359)) (lf 52233044189259) (lf 3440993) (lf 9371981911925203976236)) (node (node (lf 1387172460461588500) (lf 81369229344788) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 61029808136231) (lf 100064618266676) (lf 8634112154473037873206)))) (node (node (node (node (lf 1335431) (lf 126457528238156) (lf 1335431) (lf 1335431)) (node (lf 136902151184537) (lf 118759604551702) (lf 136902151184537) (lf 136902151184537)) (lf 137454725906634) (lf 15033524320)) (node (node (lf 1433759) (lf 9150639022727563657306) (lf 1433759) (lf 1433759)) (lf 8412634141899923931268) (lf 1711434936395595868) (lf 136349643374616)) (node (node (lf 6375612447) (lf 1130507970409906202) (lf 6375612447) (lf 6375612447)) (lf 13893198023) (lf 3522857) (lf 1035922479140732972)) (node (node (lf 783720904639398026) (lf 1130514570432561222) (lf 783720904639398026) (lf 783720904639398026)) (lf 17114603743) (lf 3424633) (lf 1116998268757737524))) (node (node (node (lf 11074117765) (lf 128658162139236) (lf 11074117765) (lf 11074117765)) (node (lf 11732696719620923834398) (lf 107757508788256) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 974947) (lf 1008918476045942860)) (node (node (lf 1812127763) (lf 16845832200) (lf 1812127763) (lf 1812127763)) (lf 44535120437257) (lf 3350935) (lf 864785690750451752)) (node (node (lf 87046201075363972919787536) (lf 138003205521440) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 14967054535) (lf 3350935) (lf 136350985551916)) (node (node (lf 4228243499) (lf 12348211208) (lf 4228243499) (lf 4228243499)) (lf 15101313240) (lf 3441023) (lf 1117018059967332404))) (node (node (node (lf 79791760533807327459983364) (lf 8265123235300205346880) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 21475369022) (lf 891813892429758502) (lf 21475369022) (lf 21475369022)) (lf 958517) (lf 10200875032)) (node (node (lf 1253401) (lf 1130512367516958732) (lf 1253401) (lf 1253401)) (lf 129206375243971) (lf 3162383) (lf 136347495333928)) (node (node (lf 55528894275619) (lf 1130514568285077542) (lf 55528894275619) (lf 55528894275619)) (lf 1777817) (lf 3195211) (lf 9371864818334892130348)) (node (node (lf 1581201) (lf 12348686344) (lf 1581201) (lf 1581201)) (lf 15772442787) (lf 1116976279532273688) (lf 8412616117599299239990))) (node (node (node (lf 13758472325) (lf 8634058123372137234508) (lf 13758472325) (lf 13758472325)) (node (lf 13624729795) (lf 108863999836230) (lf 13624729795) (lf 13624729795)) (lf 2039929) (lf 1026904284635496472)) (node (node (lf 10404368998033136959498) (lf 137999849668630) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 13758972100) (lf 3195163) (lf 16643981352)) (node (node (lf 88859811120685952352403462) (lf 16845832272) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 122610245001371) (lf 3391845) (lf 12214255668)) (node (node (lf 34638307581975) (lf 891794094777696276) (lf 34638307581975) (lf 34638307581975)) (lf 15503777959) (lf 125353386082356) (lf 119859653066816))))))
set_option maxRecDepth 524288 in
private def p19784 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21c573805e81cf039c47d80ef1165039e07480e7116d0d9e487893f01ca232a10fc367043e23e2551c3b51229087e1b38aa9043e2a8c0608ae1025e2e2e48884a712252a8e1b3833706ba2b44113890286cf2b4424b869d043e2dec5c08233170a0d9c48a80e511690d9e24b869d093220b455484a117160304570812f04d62a8c113836706c6204c41b805b072623325c5cb8b092e1a7447480e511612e2e25080c7066e0d74587c22704d5087e24b8b0f120a247c4bc8b8f11de087c5c5869c843f25e45c780f712f22e3c477836b043e088a5c7c499092e20b455480c115c204bc4c88393154620dc0798363044d087e4bc84970f26117c49b80e1043e1a72587cb91161d087e24c8497105a2aa410f8b8f10951ae6250809f011a1ae40f04b91892a099c12a4b8f971a166c2de85bb15ba0e3c1c98aa306ca20da5c6c46309052c3e587812d12392e260368499020e12840128017018205ac35cc1b702291ad61ff818a8d630e3c24c844d092a125c35c86b107262e2435a4b8b81c224da5c4c363068d2e1e2d0859e970b125c37e4b83834e25a25bdc49716f62aa25c0c497100d2dfe48c891f08aa113424b88f9042e07fc3ea4b7d84ce24725bdc2370fa92dde036849716ed2de6096825a96ef06940d18025013e2b825bac02d005e237408488ee96e7039407188e896e316f42dd8adc96df246c20c8924969b0c6418a8b4c96db03045804b6b892a096c10c825896d324ec08d890a96532ca447c811911f52d9e499811b12012cae5958b6580a2139428a8087087205fa5b1c199162f021c58b852096c3126424b896f158225b25afc5990a252d7648088ed117a2d6e07180d496b3141c5abc59909952d5624c8497118e2b044624b53809e035a5a8c0e502712d3e24c8497062e0c6c5a6c95f1582257225cc04f09712d2605b80bf16912d2e13d830696932c0448c4b478932125c5a2cac113412ca608d812112292b3e4af83f7133d2a6e2d584d48ab3126424b8919124a0fdc56089228a23112c24f8a9b0b29131626285bb159d12f626f85a909a512d601684bd00c205f4263800f096a153c15244e9862e0c6c4cf44bf8ab2021c25f84e8897b144428b84b5097a131c2ab8b289687138c0434b29965201825a0c5990aa52cfe0a081a6967b0fdc13982a8967700940d34b399582268a59bc4f501a92cd602e800101a92cce5978086965b2cb40434b318b3213d2597c4f50b32138a596c4e516572af406a44b9810e138c25c84f501b92ca600282a4964310644854b0d80ca019c48d4b098b5213c257cc04f16112bb60278031015e039402e808715cf2bb42634985892e05440d3417382e607644c24aa784ba04e20ecc49504ce082c12a41739642254c4b28173031a233a0b9c1731642254c4b2814300a22a9c03581d9161a12540e681b312ee019c0de8b2915f2096c12c81f904ce05ec289859915ce138c0528309010d2be65868aa7036625dc0de806700a2125409889b515d6021c27184b90a262bbc0fc8af89653250c05788ce95f32be412a4b27839a125422a844d164b096c12c8b2384ce084a590caa7036e2c3258fc25d03f2095258dc4b509e2035a553c4a1154e04b40894aa7839a125457c825883b32c3424a808d011e076412c499d85de126424b849515820bf44d2899d1362014c186826f05662c6c4da8321074e0ea45534b1d8b52153a58dc30d00a6049404384e3163312e42a982a2962f16ac2704b0d961a261258ac50302752c1605f804f16092c4e24a8259014a09741848139010e2c465768502961f12540e6825a95cf1154226805504262b9a586c495039a099c12c8b0b811a0782584c0bf160f021c582c4e3160712e427a80d6960304b45704aff89ee163c28a4afd8942044257dc0d500ba13c42d484c695f3099c4c24af7892e2bc60378af095eb2b041a5458b8b62162a579c517010e12f42734af183a2068a0b9caf1128505b60b6801902e52bc608d891295df051c0bd4aed8b52137a575c499092e0c6418a8ae9934a2b044d64ae7892a026404d825a95cb118c56b84aa95c716ec26285ad8b5a127a570c49915bf01b40834257889a0abc191834684ab095c04f8254852b0a5419a415586ba122a0a9c15302aa116256bc5bb098a2b5a03dc07b060d2b762318ace95b7167456cc5b10a5d13062cf84c10a86097a56bc59b09012b56238821b091512b623584ac95a704dc13045378b7a14da568c35f019e0cda567c48f09592b362608542956707cc298c49f156614c2565c2ad050913f624a846d0961130e26184fc9593168429841d783be075c0524ac7845e128a562c1d1033d06860e781a095870edc2bbc59f0b4215da552c27f15492b06038831f04fe0bb2116c22d09452afe2aa8abd8b1e13da55dc2af07f60ff422c4ab9812e02740154ab788ba0fb455ac49f0b022ace2d085b2829f05340a78458956311e41a28057063e0aba557c071092e233419082ec955b113c1a34aab88da122a554c495092e2132553c2a3065a153c2d48564954b01c418f82e4954711341a34aa1893e097c2d785b10a812a7e233835309092a7611884a2953716f42d64a9982a2067a54bc45b09060f9c2bfc59d0a5716c42bf41ad89260e2c21881ad093e14ac2c985b4952b16f42dd4a9388b6119c2424a9182f2063a240c45b0901) (ReplayFast.packedGroup 6 0x10d435c8085025a11542268175042e12544a78ba10dd91ae6042812d022e01345ba8937015e0394473805c886b03ec02c812d031a1ae421a8b6b129110d604f86b9031a2de4042812d08aa11340ba821701f601640978117009a1fc40338147086a163c5c2841911ca2d445d28950970b253c4a14b8189321f32472c04d031a2de407d80590142045c0978085025a11542268175042e1fc421a858f028e019c0498499092e10645a888e513552d460e18085022e013424c8497063a021c27185990a2605fc1fb894f12a724ec5608938929f13dc08b804d01ca036a3f8c49516fe2e0424a895112a61fc44a746b9831a2de4042812d08aa11340ba821704ba1ae45a88b7f170a25140ed8b76970b04bc24a8b818b7625d44bb89710fe30f0c25383b10fe12dfe49985bb125d2de605780b112792d460e1808501f601640978117009a10d42c785090a7609045d18b11822e2d4235cc08501f60164097812d022e013449b8949015e03942dd896902ef10d42c785090271021607d8059025e04b408b804d0d7207fc0428937132206340bb80af01ca25242dd896900ce2dac12e8993131a0c741d88087162204fa5b5c5bb12d2028404f80930932125c5d289930832262c472c2e916960bb235cc12f12222a9c0968905038623ec05781170142027c049804d0932125c5b5808709be16a426986b911a200b403b82ef05d2242c179890c8d7304bc4888aa7025a24140e188fb015e045c026809f16d6021c26f85a90a06131c08488e5005e03ac02e818d0d712dae033806312022b360d988d0954f126424b83150632242c5608908810b04b404f804d03fe2dd449b80af01ca017426384c90b5216ac26f84f109aa2a9c04281bd12d22ddc0d981a900ea2372553c12d126e039408b804d154e23bc05c80d6954f04b449b80af025e264408b804d021223740318087062a0c3c18c8b4713151ae608b88fd11f62a9c35c4435837a051c03384e50a2a021c0bf843515992d6608d849900da041c05b81bd028e019c06a84f109ee16a42c7850309ca145409d808702fe0ea424c8495061210d41d38acd95d626d2554c495039a2de24c2c0bf0242019c0ff88b581fa121459885009157039449a45bb829616ea0d9c06b092e06cc0d141b5897a021a01fc03f036a22860a5816a8d6302bc498465780de0e5a313cb9f04c516ee24b806f036206922cfc0e3116914f65ac813886cf039c1b3452f817e14760728b7c836f06dc089451b96ae135a242c0bf01a910e624a812d039a09620f7c067032d016626580590722087c21c816f08aa11340f78099013e04b410b8403030d07be2658b8900b1057622d8b8c80b3057445584cb0a362aa4036821f170a128422a844d00b207bc09e84630a5e085c0ba83970372042407b834d090a14742d1451b8996087c02c813d0432146c297c12d039a2daa28dc455089a085c285c4a10396078404680b515c2030408a443988aa113401281491602085a1c8c4a1008600fc08a42c3959a146a0aec1ef092e05743c942398392069a0f7c21f00b2132c09e821d092e212a0aecb8502ca05840ae815b043e0164265813d0432117c554804d00da128422a844d092e118c5c682c30b36167c0f785bd0b42201c39e883f0b76150c131825f015e08cc08e8239042e0e5c21c81b9021223b2161cb8508be087c2658059027a2aa45c6859f0b42150c2cd85bd0b76168c2c9855b0b3a16c4297846302ca05840ae815b0432013403681f909321154229844d091a125c0f980c701ee0d341c880af1702097c119811d0472085c4168627107e0fcc14382cb102610e4161808709c6166427a8397120202e45ae4397892e2e6a161c39709520c4418d82c28873125c3138499105a12340cc85210b5613842018087108a0e5c21c84a88723125c1318806827b115422680f516da084202cc04d099601b410f81f9170a126422a844d092a125c358825d16fe027c08b812d025e085c4c28b9d00b22e2c4508657175203944828911120206fc120853d0ae2139c2858087072204f25d4c04d126e250449981bf048214f42b884e7010e0c3c18a8319168e24ea5c5c12d025e2e2c49b8ba392822e862538942971704b409780e5171624125bfc4cb092e24a434e4b7d809a02bc08d813901aa2dce598850692532b840608b7311ca22d607588fa8d63132c10f8455089a12543588211042604b40e982588d632e7407386b106cd132e45a84cb16fa24a257ec553054924a6265821f08aa113424b88f90422086448a80e50d391ac6244822a8997132c358892911f2039448a4aa38ad614fc26e46b18d62013410f81f9092a073448a8259175202bc08b88f901ca017c473c4c70b5213c406d46b189962bf44738b85092a016c49481cd04b204c4495891d01e61ac4115492995fa239c10f8455089a2e740798210899724a45518ba109952a8e2268495039a09640988346899724a42658b7e8a4f149c2b884da899701340e58ba91746132c02f80e911f1132e26585990ace249c496831115460cc25d4c02d0062234c5d3c917174b02d40db81e0974702c44934ba18582249a5cfcb870a852e7624b869c95fb031c57e4b9b82a2073c0d34b99839606125cbc483172b127c2ce85b10b5d2e4e09c8b8f9606141a28ec5930a3a063a573c5930a3924fe1ff834a921f)) (q (ReplayFast.packedGroup 6 0x2b044858317010e137c27085a90b56134c290817f120210640cd4235813e024c24b8141028e069c48041b981ba23ec057800911f2019447f8131120a070c08b804d0a2e15c427380870a26166429c852309b605fc4808147047e066c21b891282ff002447c806511f602bc04f8093092e068c0d981a90a0a2342096c499092e0c5c18d895281bb04b40bf81b9046a11542268233042e070c0ff84f901ba002448a44f9801224540c681ff0386045c24a806516f22dfc0a387d9047a14ec2c78b65128508d60968937025a14544a0817f0012245427c82350a4b099c49a44f98012245405f8065022e063449a8b7f0a4a2e420dcc12d001206e428a84f912291456098893689f302fc03281b904ba05fc0968117092a250427c818d0a2a09545bf852583f22de40de8943063a12e228ac117011a027c02688eb129207842dd8ba516d606a44b488dd132606f4054831d16c513e609681b904ba08d449b4435855e0ac403043678b62165c225423582fe04b424a825503f203740e2894281bb013405f8117086a145c2b884f901b906e612e817f025a002422a844d046607fc10b81b9122a08d437180650386045c046809f009a06344a881e10b762e940d4897511c626d44d7814701520c4458b8196846b01940ff81c3022e023404f804d046a0d9c24284f70b1e14542928435031a2dfc0f08391828e06a40cb4235817e019419f8939127a045c058830d097106e61198009071e04ca0bfc12d126105de24c8495170208dc418412d825a05fc0bb81b903f22e444ab41b9825a05fc0bb8b490a3905de0bb81f9026203940578009022e01345c8891d130602fc0dc894711ea06da0dcc009123a019407280af022e01342dd8967160a06f4043830f062a0c645a3897c82ef04c407280af0012045c026852f00b208d448b85bb02ee246a0dbc04d031a00c402e417f825a0394004839102fe22d448f417f872206e409680e5015e070c0db88b50012125c04f809303462c3408b804d00b2246c0a38927125a0c4420c80870ab2138c5af817e836f06e408b80e5072202bc0e18003031a04b400484a10a5e06dc48b41b9872206e245ac0bf16f90e460968391116924be0d485048723002407280af022e01340ff891f017e2e4a096c25d025a0e4445a48f59636131a475c09f0126125c0a0814717050e46004849503f209540ff891f017e03940578117009a0e445c7813a8723002424a81f904aa07fc48f80bf0266039408b804d01ae13c42d484c7072223ac4c7833f13120ae44c648eb876a26321c8c4a10012044c24a81f904aa07fc48f8133071e0394057804d00be00c41c848b581ca002408b804d12321bb603280bf0d6303f42cfcb030a0114160168074846b03940578009022e063400181c5125904b612e80090942044c0dc823500ca12840048113009a039408b812d0469136605f80fc8723027c0d98ba512a225140988985129108d607280af0012045c04f8235000606f40d9891a846b002404f818d174d06e600480e5022e013448c8065025b02fc45a40098142027c0498499092e04bc00481b9046a04b43588963126223ac49f895516ee069c0d4802905da257c034894f0366163c46c84d900e9052603a88d8825b04bc32b850502921fc409641498932113424b806700d22bd44b7412d8cae04b408b804d029225a449980af0b3e0e44043459f8cae23921c8c1b90cae24cc07286ec829306e40968117009a2de447a859f01ca24dc1c881bf005a021c26f85a909a601d40d481ab029224ba47ac12d022e01345bc86ed010e23a60df88e78382264a376c2350372045c02686ed09c50e4646a810911d105260a4839102d51bb62cc84f501b5141632b8235037204bc0968117011a027c0268991128225d405780e500ce06fc282808709be138c2d4859909a6140c27a8b1101aa097400080b911ea078408481a900ea238a282c12f0932125c26a89ab1582268c18689ae89ab0c5c4da4235846a04bc0fc800912c6195c4ba80fb00b2028404f80990126126424b818500520bb44da8419135508d60dc8009025a045c050809f0126013424c84970dda1ac44ac893101ca239c475893f12aa2ddc0d381a900520bb44af8069046a16ac26a80750366236211ac4e10a0a021c11a8138927f0024473812d12b21ac407d8059022e013403381bf010e138c2cc8553127e256e4af841912c923ae016802f11b20424475493f8012239c0508093009a126424b8ac105da2574136827b05460ad44ad48e78932125c5a648e5838e25da376c1f9025e027c04c844d127e062a0dcc12f12222a9c0968905001223fc32b8901037e23ec0578117009a019c04384e70ae2164407d80590142027c04c80930932125c489841912160bb401481b90d730fd40c344cf87620cc20dcc4a70875021604081b8801304bc0968455089a12540ba8217010a002448289111226129c3ec4435813e024c24b8aef02f62cfc4994003809a133c2b8851702f6002c0018afa801302140978117013e024c0268497086a1ae40e186ed0012250407284cf0ae2145c577817b167e25d2267c04d099e13e459a46ed886a1ae40e18085022e027c02680af0152235408481b311d224cc07180b915de2bfc06a4009886a1ae40e18085022e0134376858f09ca14540bd8009010e1fc618e8aea8ddb) (q (ReplayFast.packedGroup 6 0x164421d412d86fa1fc40928065009a269c058812d0376021c272858f0a7607244b781b9039a262a0dcc1cb06fa06e44d6412d86fa269c05889ad0fe204940328009009a125416981fb12de070404384e30b3213d426c898b04b607e4096837b127513664d684a7134e12541e1893b076220ea0fdc04d092e01bc1cb81a712be007c0148141029607144a68087031a00c426f823f0b520fd40fd8ace85a70df44d380b1135a1fc409280650012013424a809d064a0a8426c896f0382021c272858f0a76136c169851384b2099c4be44db86fa26b40e08125094e090c0fc86b5037304940e081b889b3025c1be89ad0fe204940328009009a125424b8397034e257c0a0814b038a2534043818d09c61664289817b03f2096c09681ff13150a9608c8940832f0c2c0268273032d08f6026819785720a92099c2671305002e0268497072e069c4b1814b0386002c4a841178b52159419740dd809a0ae4153400b810e063401884e316ae0182004cb790012126424b81970016248c56088ac8017002c00480dd0cae2c3408b804d0932125424b81330262136411e8ac1020213fc2d584e1010e1454418882d09b610dc4a1413381ba195c09984d902e6070426ac1d912cd04ce06e819709aa002c0048657161a045c026808709c216ac27f8b0d022e0402096c91106fa242a005c0dd022e126424b813302621364005823d1582145426d812c8a2b244c18b890a89b7013426d423d832e002406e8657161a045c0268939121208f405f80e50b3d136647486570a7225a2005c1970012037432b8b0d022e013424c8497010e13842d584ff0a4208f456088d101fa002c05f819b1642244a11ec4d9121104b60968942827314e44734133832e002406e8657161a045c0268495047a135409981730382021c26f84e30b52166428184f50a2a244409c89408a2b037432b8197047a002409981730382135458681170932125c1be8597158224ec28a890a8b2f065c00480dd0cae2c3408b8939121214560728af889ab126424b87f11346135421a44f98932125c57442d38932125c4c4899115820df44c5423d96c20df44ba41978012037432b8b0d022e01341698197125a246c11e81c1010d065e0cb80dd0cae126424b84f9105a14bc09889691326165c20c898a89f3065c08b804d09f204c428a84db120913e6169800901ba195c5868117009a04cc0b984f9010e070447280bf1201239e473896891cb037432b8009022e0284049804d0932125c0998173038224cc480897506fa22d44b784f705da163c136827b0aaa0a8c15a896a89f3138c2cc84f509be16a428180dd0012045c02684950266076449a84f90273039409c8b1f090913e616980dd0142027c04c80930932125c488837d12160bb427c827b120d165e00480dd0cae2c341698117009a065c4c989690382021c050809f0132024c24c849705da13e413d8986832f03740048657161a0b4c08b804d0a72021c0cb823d85a6037400480a1013e02640498499092e22b417684f904f624820cbc0dd0cae165c00480dd0cae2c341698117009a14e404384e10b56148427f80fd001a002c05f8197035208f415c890c91a3037432b85978b2e24ca45ac04d01ca035a11ec00901ba195c58682d3022e013429c808709ca163c29d84e30b32154c046809f01320a941fa818b03c207e412e823c915b037432b80090ddb016435ccb6f12590b6e20c82da8b2f002406e86571236045c02684db120114e60df88e48a5f0a84288c44d069513e627185990aa609b4014804d056a1ae415244e983f20612169c009022e013418d892d1286136c4894103837e0034007810305a6066a26dc0e50dd9123625f82a6886b2b044d544178336002c07e44158b322cda1bdc0e509090de627489a5062626b2164c4df010d08d611a81c5038e256211ac9650386264a100cb39135507ee2638434837312642468495092e129c4188243109a0df41bd8379082e10544af88ad040207ec288417f883220b206ec17f01ba002408b809f0126013424b88f911fe24440328235154e06e448081a70052052c47e818d12260714164823f01522b32164c0a1013211341fa83f712120abc1648346847f2bcc0be41b981ba244c06e88ff037a05fc4888aa7001223e40328117009a06e4485837d083223ec057808709c216ac27f855f05b603fe00680fe8373002447c8065022e0284049804d0932125c56082ed121209b413d83f7120e0ad415285530b32138c04380af11f505fe06e8455089a125424b8131042e23fc0bf8913037205e43ec84330fa906e606e88ff02fe002447c8131120a063447e85bb120208d403281c311f602bc08b804d092a136c0dc823f1091136e489849908a6113424b819b108a148420085ab158213844858317010d08fe06e88ff02fe244c00488f9026224140c688fd0b76240403281c311f602bc08b80a10126013424c8497083210dc485808715820bb4271890d121209b42cc82b915f906e624c8453089a125c489840108322b04485417f81ba23fc098890511f61154226821702fe2dec0bb8913046a002447c8065038602bc08b804d0372145c2b884e7010e0b44188831b168e242a0dcc1c3092a05ec11b870082ff037447f8235001223e40328131120a070c47d80af022e013424c8497037205f448983f71212) (ReplayFast.packedGroup 6 0x8d41bd808709c216ac27f855f08760b6a100c499092e0c3c185820089b708d40328123009a136a273c1c9092e01bc0d181dd83ba029216dc2db05aa25a417981b311b9136e04384e10b5613fc091800b00ca040226ac499092a268c4d28391894e20c2178c96d0366068c46f81a900f1040e0e18091012e019417782f105e6265446f81b3008225b41c8808280c3048c032804d000a040c030896d031a16ec4a542a785420a8c153826d04e6062c56789ac891b0ae41868065009a13544c88959024a0dec11a83f7091913561868065009a048c11a808709c616642a984e10b5613fc09182b9061a002c032804d01ff03fc151443b8016019407f400b96f2002a09fc503027d0df60048b2681d30734592407393120cfc482898f017e04840748b06801712640058495001201cc0cd83a6854b03ec594419b86b20f120c5c499092e052603882ec81af153c2d48565066101ce00484950146035c00583230876002424a80a301ae01cc4c6825904ce25fa0a0c2b9009a062a039c0d700160c840a48073131607644be40738292035c1bd807303820ae418480a3013a0194026827308320a940c3814103362c6429142a5892e0ae42058812831709cc151414981ae002c03983210146002424a81490a26262a0a4c00b089a0c8c229840101ae0dec0518009092a125c20c884507ee0df2039c0d700e6195c26a896880e7035c005837b06420c8c18480a3012e0194004804d08a6113420084db00e605240d98955038a062c5b384be8293052408c88d480e701cc17983030549136e24a849712de262c0d181db04b10a9624a84971042209411cc433103d052606b837b0612236c46c81c5029106ee0ff84190fa9035e5bc80d682f723840d98970826713fc29082a481af035c0bd8133092e126456082cd09f20c444d0413382f6035c09981bf063601c424c849700160c8400482e900ca03ec250899d022505ee24c800b0012035c1908071092e0bb413d826d026606fc0918065009a021c27185990aa613d40bd82390376105e0388499092e0e5e176827b00420ba40e5807b014908e606b80710932125c005832105da09ec560826d026606fc0328123009a021c27185990aa605ec096c12d121105ee026817b05460ad44cd40d78246002c032804d01ae08e41cb899f067e242c4d480bf01d21ac21cbc0d7062e0c2c4d8423985420de206bc133037e048c0058065009a021c27084e30b56166427f852109ea08e41cb82a5133e242c05f833f01ae03a44d44397847204cc0df80650246013404384e30b3213d400582d3809a2694489833f017e035c07489b2825b048c032812c84870c8c4d24239826606fc0328123009a021c27185990aa613842d5852109fe08e415282d104860a8a168c2b9134d090e27f806504850a960df812300ca105a121c00d01f908e64d68133037e0194091804d010e138c2cc855309c216ac29084ff020626c40bdc04d048504ce0058499092e04cc038832105da00a40bd8239059a2d84186897082f712641908071092e0bb40148239093212540048321074e0ea4038849705da09ec13682e905de0b345b0896b054a0ad42a785a90aca0cb44b8413380160024099823f06f104ce0bd81c70246002c032804d010e138c2cc855309ea04cc32b896f05a225b448080bf067e035c074897285a3195c13982a5809a25c4121c2b9054504ce0bd81c70246052409941bb809a257447f80bf067e035c0748960829301bc032804d010e002c0048497039216ec0d981a3034e06a40a08149037608fe24c849506460e9c11ec33f078906ee26f85a909a601944a588df006201d20a4c065009a021c26f85a909a606ec0188149009a0fdc0c6823e8377137c2d484d300ca141446b4133838e019409181328317013459e417b846611542268977135a01bc1cb896502f60b4410b891316f602fc0ff851d128505ee4bb806f072e25941198235024601940968912800707fc001413392aa2404096c0bf03fe12e2005c12d054a002c0bd8133132105ee26d80650246125c24c8ac109ce26d44d1831b0382013404384df0b52138c2cc855302f60154272858f0a7613842d585210aca072c4d781bb047a0fd40c3818b028207e40cd8433048506ee0388499092e09b4169417b936a268c18d804d12c60fdc153400b825a26d424b8499054a2b044d1831b00ca25d40dd817b1322048c00541bb825a25d40e481ba89cf125c24c8ac109ce268a005c49709322b044d180710392002c273c2b9135d0a9609682a509b702c44d741b3839206ca152c12d1356136c4c8812d0267002424a81cd026609620bdc0650012013424a849700de0e5c0e88963034e096c0e28141029607e44a8818d02f6145c2b884e7054a021a26dc12d136a0c5c032804d0246071c04384e10b5613fc29084db0cae25d420bc419082d136e09689b5062e0194091804d038e021c27085ab0a42258c26d89750832051c0cd44db825a26d418b8065024601340e3808700de137c2d484d3025a019424b81c90366068c49788e289b3021c26f85a90aca138c2cc855300e2126424b82b9065e0bbc151826d05d510ee4c4825904ce25ea1bec95906fa0962096c497093204b4560851086fb099c4ab437b82e6264a169c2eb03f70bbc19741bb815202c44b881b311c106e604384e70ae2)))) (q (q (ReplayFast.packedGroup 6 0x2c4c04380d511f5039e03080d9001212540e9825b0416002c48e40dd88722c8c55440d986fa018206ac04d09c6166427a84e901a9018600580590012013424c849700c2247c482837b00da041c5ba8027018223bc07180d900ce070420c898b15820bb44c4830906422de44c68991057204a448740d980c2039c0e4896880c3002424c849700c2036432b81cb01ae025c038839681b3018400580090932125c06e80d900e22b041768923004e041a06cc0dd046a018400580590012013424c80e900da041c06b80b70182072409280ff0832257c48588f303fe00bc071811701b103fe4b78901024e03fa092c91311ee049c01780e3024a045e27885a909d6032207fc49900da002408380c1016e002c02c804d00d20c5c20c895511da240407181ff01aa13dc2c784e5010e02bc49940e980160024491809700ae139a06ec061001600240268499092e0374166807105d20bb4177802704da09ec5708921125a156401982b506360aa42a785a90a920a2a06ec06109321254004852f074e0a8411a800b00b2113406e80d7069207241b2836116f224a4074869105720b4420c897081d30024494800b00b20134489897712ca250c0ff8b5881bb0a841bc800b009a24b448c8925012e0fdc13985bb0552245c2ab8143031a15c428b817c81af128424c8116812f002c376406180c2037406b80e90cae14e404e865701fe126404b8009020e009405b8309173207e45bc890d12e2019c25c412d9202147449940ff8016249a074c00b00c2037406b80a3012e002424c8497046a14bc4938107004a02dc06081a7168a2de407440dd8146025c00580590012126424b89b10642249c4d38107083200940d3897080c30c24051809d012e00240268499092e02c403080ff01ae04b432b853901ba041c01280b70182061c09f82cd15822d8448488f100ce038c0438b9909c607e420a413f87fe0c92096c06101fe035c11a812c81ff028c04b800b00b20024121823f064203fc20c899e825b02c418480a3012e00240268499092e03740838025016e03040d380e9059a2b045b0895d121223c403381ff01c62cb2074c3090016016402680e900ce021c271859909ea049420c895f121604fc4794125809a244c47b813f12c903a618480a3012e01340748955120201a40ff8087165e2d7206ec0b10612028c04b800b00b2013424c8497124624b45608b6f124a16ec0d981a300d2245c46981a9010e00c417984bd00f10186051809d012e002c02c80090932125c06e8107004a03040d38539024a061c1fa852f064204b415c80b10612028c04b804d00c203a448588f300ce00bc071890e824b028c24b8097093200240838025034e030405b800b00b2115422682170a5e0c84092812d824e244c48584191201049629c80b10612002c02c804d025a0494033808709c6166427a895b009a0fdc48988f7027f07fc5ad412d85421134229840101620c240518097009a125403089ad12be03a448588f3028e019c0ff80e316561fe2092c97707ee255206ec0b10612002c02c804d125a071c06e8657161a2dbc19080d709b10376005892d038e0ae4058830900b224641fb812516de0c8406e4125801601342dd81b3122e234c0c684b481bb002c496891907ee0a8422684530802071c0588309009a125406b892b094e195404384e30b32154c06e411780da041c00e80c1014a02d408a4101963a131a073c00b0012126424b891f12d201b407340ff8016002424c84971246039c4b640e98016002424c8497124a25bc073cb3b020d035e093812b122101ce043811709bd01860268069097e065a005c00b00c202bc06b400b8012002c03080a901621264229844d092a125c4c689b102f603a44168831135e106421989a710562b0419080ff0801018600480610cae01cc09681010fe2002c00480e7047e2682080c12d06120c4c07fc417134d03a624c84950721039e24c8497134625d44da8ac102fe26aa039c0610396195c004849500e6096c0ec82a503f205cc032804d12ce070404384e30b3213d448188ab090901ce039812302422412039c0610cae04e4039406180121154226849501d2018206bc009092a0734292825880c301844c680610016002424c8455089a125424b812309b60c2406b83a7075203fc4d08ac1067e085c28a817701ce2d3c0ff87e9086e1f9a073c2d3136613c407389430b5204fa07fc31b1361035e24c84970fe226d418d8317086a1352039c065009a021c27085ab09fe002c0804061825a01844ac812500ca00240268499092a05041d383a9046a01cc15c80d701fd0506005806506460c844c4837b13160fdc139819705b615442d5855e80c30184096c30d06220c2c27c4061824a002424c849500c20e9c11a823d00ca048c026808709c616642a980ff025a2572081c07105d103fe02682b9054d0186091812500ca01341918321046a021c27185990aa601844ae814112bd01860328123009a021c27085ab0abe148426f85a909a60c8419180a3012e002c24b80610572090c4cf810305b20b5420c800505e101860328123009a021c27085ab0abe148427f84df0b52131c1918321001603fc4cf810300c20b5207fc0650246013404384e30b32154c27085ab09fe002c07f4125801601940268499092e123410084db132226240928ac11316) (ReplayFast.packedGroup 6 0x151e038806d02ed1516035806d022514fe295823d08860c921b5c46f06d6122a29ec5a7070514ee02080828a73055c0ac8458891b09e42464535839206c40a5819e8a5f2dc42cd45298afe0e0a292c3cb0709148e14482cf1515148622d8b951525040608082a28a3f11bc1b1851d8442122a28dc0570689145e01682f300ed145601e80c88a270bb40644511839a094a061c0c315bd143e0278b068a170f6423d845889df0c7c277450993f227ec19f89f48a0b046c59980da89ff074412944f9816a020a27bcac90a8513d6040811489e30f2419244ef84fe051a276c39307120ee225bc427096d13ae1ac833689d3125c25144e785320cea272c47d069508160f282370409138e14c83f289c32e1c1c144df87a204f226dc2e102e513662ba83b689ab11f41af834689a7118c24044cf81a60cea0eec3d507a600aa0eac1d503b9132e5cf8260897f090421e8480897b0e840be44b780d2019c25b44bb972a120225bc3cb072d12d600b816a8967040c5a581488963010c0b744af87ae04f2080c101009912b623a819489570e6c0b9408787be021a254c47702fd127e1408458891b0b1c0a3426984d2128a243c02d057e0be402684858a3601da241c2c1009a1344153833088a303dc1b5822288970e2410f443b8262094a21cc35b052910de13782a2886b0f4409f442585da135a211c2f900ed10860f88ad90a82097a20fc029053d0b6e5b98b5285930b2458a405981920b6c275401180b20042090c47502fd02fe09080bf16a510765988b5284fb09f422c441b88ea0e7c0bf42db96122d4a11fc2db047d085623e8216841b083422882148833015c55d441782362bb220acab1068d0fb618784ce84af015c12b43eb823622d21f4c04302d50f9e2478ae487cb123c256405f89322aba026c04d00bd0e5e248841c8723124420d438788ba0fa21c2c45d07d501d603180748547014c15142a980a60aa206dc04f01b501de031807683eb117c0fa41f388be07ca0fbc45f03ed07c622f81f08707116c2414381891e12a21bec45b090d0dee24784aa86f311741f6436588ba0f92192c45d07cd0c562d08580847b16c411e43098b621582178c5b10a510bb62cc84ec859316a416442eb8a8e1512174c5470a690b9e2a3851e85cb15ec2bc42db8af6158a16cc57b0ab90b5e2c9858685ab164c2ad42d38b26160a100c5bd04010b462de8588855f14fc2b942a78a7e15aa152c53f0a990a862c7856c84db163c28442598b56152a121c5ab0a1d09062dc849e847f16dc24f423d8b5e127a11ac5b5093d087e2d9849e8403165422540118976004202ec0af009a017205bc119016d076602a8b9882ab11bc0aa41a180de06820e5c06f158906ee03882e4810701ac041418580aa06120dac07105cd06ce03882ea834f125c210418980aa06220c3c055030d069603781a6833f01bc0cf41a380de068a0ccc06f1531065e03781a4832b1254258417f892a12ba0bec495096505ee24c838282ef12641c2417389320e020a3c057055d050624b8422827f125c212413d892e107a09cc499070d01861668060826700245aa412d8012233a092c0091199048e00488ca823b002446441078012231207ec009118503ee00488ba81cf002445c40dd801222da06bc0091165035600488ae80bb14f402e40b780ca039a043c3dd005501e61c283a680c3003c22a844d01ba01840078b9101fd0186030844d08aa084a030c4a101ae018400781cd092a099c12c8131011a2ca406a8069001222ec46688bd062a06f40a381e10352066407e852080c3128406b8009010d003e06c806101f6003c10f80790cae00244638087917a1064467400f80f2018400488c7119e002432b88bd08320c5c0df88b3009e22dc08e806903962324005808709c216ac290855f016e142c0d48199001e051416b88b905e62e9445740b789ca163c29d84e10b5612dc0df80091166013c45b811d00d207e4036849904ba090425388cd025e08fc0838b89118a02dc06088b904e622c40a2803b002103fe00488be80f303640308455089a085c03c40d5809e014447f407981f6087c03680090932125424b88bb118e22dc4598051038601a408e81ff119e0c5c20c88bd16ee16ec0d981c9034e06a445c88af004a02ac01b807915c20b3c09787e9094e2332030c0d50cae018406c80e901aa195c58681230cae04e40048497119e22f418b84190c4a04cc07ec5ab09c2002c04340e98012231a073c0bb01f9035606c8009118e128406b80d481b3002446040d78366044a03cc1b500f1035604b8455089a085c0048497117622cc0dd88ce812f002445e40618d72132a005c009116e02cc4644009892a0024030809701b2074c12c825b04ba07e40058b2901aa0c8406b400b80c2036432b800b02e501662c784ee8017025c005805916ce10645b440d5893201b40048107016e025c06a851d0252250206ac8fb023e244204bc061012e2de406c8009092a074c12d81f904b2097432b80710932039c08380d5016e04b40e08172812f2de403080d9001212540e9825b0416195c0748499012e01b40048107016e018424a825b03f2096412e800b00b224a409e812d032a076c33240e981b2039c06ac49900da002408380b7004a018424a81d304b607e412c825d0cae015402680d7125204b4048830900ce)) (q (ReplayFast.packedGroup 6 0x5a453181b7003a293220bc003098e2c2404582b9147228741fcc11b07ef02e45a94319823e04ea134c12916a5026e04d813a800f0ea4003409b8a26141a045c08b00ae041c251408b8136022c118822f03c1080604d808b04d20782003c3b1000d032601a80ab00ed012e01a80ab0191000e00183f900ae08041fc800300960fdc0798416840327744ed82b313bd012e2d789bc803f0e3c1e1400380060afc025800907ee015c53f8a0f0912007a001c04b07f20fdc001805714f6282c1ac8057150e03cc5108201076203942eb42b585aa177c157c5a306f907161cc82af09f5012e15c82b507f20fdc02b8a0d009603cc0b4404b80060e3c15c82b506320fe41fb834d00ae015453e8a231332265c535848902520d2c23e8475147e012c05780e50b86177c28281c50bc10fe61fb835f07ee0fe420bc48900060e3c02b834b08fa089a1fcc3f700ae0ccc4db8a07057228221fbc003071e146a1f3c38306572b6c0f941c5838a0f9a16cc2b915050b5e1608a7e855310bc0b381f704eb14cc1bc400384ea0f1400142778a5e05720e1c53d0aad03a625184890385027604e80550042062c030c06101d109d61ac8002840728e415c8a36840328f415c8a3e8007000c30e41fd888207ca0e2c3f7038a2d0c5a082a9001a09dc13a84b9040607f4018c4810402166a001c3a9000e000c4de83a90061090e1e58427064906f61be85de81f3113c1a44031800600c202ec37d058a0b642d24031800e164c018824313d900c600389df0b6e164c00fc0f30386128a001c00700aa03e40de8003066603cc00f805d056a0b5c535803114450b5e1998a3e80bb03cc02e80571481070e117822a80bb015c02a8a6d144a00c60c680e50b91007e0de80030b2603e407980070b6e007c02e82b50062015c52a405d837a000c199800714a206f400180f901e616dc2c9801f00630fa4116822a800706f4003801f05ae0aec195837d0b4a169c17282eb0776000c1fc83348007015419380af00aa28a45388a5901ca046c018805d04be070c001432b85ae0aec15a81bd000e164c02a801f151a0cac1fcc3f109610cae2f2832794b2063453842d7837a164c121800700ae2a3a121c34f06a2033c2ef41ff95b207da0dec00700ae283c00382b5057628340de81ff0aaa28020ffc055140a27dc2c9818d0b8a17941be85a514220b9418d81c5082e0eea0dec055140a164c14c83f1140206342f285e306fa0e3456140f9800e282407c83510b220ad42cc83331432039451a40f9800e164c0de80f90bbe0d3c54141bd86be173a0b4ca7f00d30ad453e400780ae109400389dd058216ac54080690666281a034c007018e03d42128057000e277450d80e3018e01a200ec3f10aa9001e00e82bf0582109402b800702d216a41998a2101ca28f20b4c007003a0b04212816901d60394284416980ae285407189fe81ef16041be4007803a001c03480db86be03da034c2bf0582109419485930bbe17541be859d0b4614ac16b806909ce1762034c0db00d2176a0a1c4630701036e23283c907f20e1c0c685c880d3015c02a847908020f1c1eb8365084e1772032c2e10279001e00e82bf05821094193832b0562164c2e780570042004c0798a891486001c032829e800f015c513811b00aa29bc00f83e107e2295c0c68031036e050c26384c91612090c1f580db02d2001c0ff81a9082e2a140de81cb14e501962cf829908f2104a00ec42500ae00741da89c6803b109402b89e9003a0c9c19589e70b6a037c07989bb138e015c4e0811b017201544eb85c70a1d007602b806900ca27944e1837f003916d602b8425138e109402b89c10236279c02a89d7064e0ca419585c1137602e407085b50b8f07144f545c180ae279c2db83330b82175409b8ac70c6517062db85bd860e0434251409981020c1a00ec099003a2b7a212c2b9056e16dc21289e10b6e164c2cf847d066e16f42514505809607fc0e185c70a0916f611780cf044916de04e8099092a12641d38124884b109456385b68b7716742dccad903e116de2c9835f045516ce0b3842f06f1109615982b913b60ccc193832b0b2e01544ea85b3137e26dc05c85b502362712064c077084a03222dac50f06be170a2d9c1c513c516c62d589dc8b5f015c2d782b9057e282a2d7c05713760acc4dc45ab85720afc53d45a980ae0ae451380e5148510860f284208b4314cc0f8459f80ae0d222c9c59300ae11bc1a44599943e039451d45978b2e16644db80e1137d16664e285978b2e039407589f28b2f27f40718a128b2b0bac2e044f5846213d22c9c48902a9164602b8a1b13ba039451b45558026007c0b74005899a155415c82a3000a01322c7c2fd0b1309ec0dd458788ee06522c1c13709960df22c0c59d0a560d922bdc47302fd15e621882fa8ae711f422c456b885a15aa0fac44703e915c61e583648adb05cc277834a8ad70a241b2456588820e0a1b7c36f066d158e2c282e7031d158624885490c51157e23981948a9710c42a5455b80e201bc2ad455d83e60ba42d384808ab710b421485f1086a17ca2acc3250a670b4c299455783ca07ca2a9c07100d60c0a2a8c3cb0649152e038806f085610bc2a5454f845e15122a6c38d043d08d611a82d306c9152e32284350c8104e6038806d074204e22a4c07100de050229ec2e90a79) (q (ReplayFast.packedGroup 6 0x1f5423487d28a4b149441b48f9891e118c4468239065210a440942398472208247bc37d0b4a0b94412838d076e23d6194881691e711f40f5845891e300ac066833691df08dc3eb48ed8ffe0e2c3fe47d980061862107c21d041d1f0e31c87d88b070e0c0ae87c28287160c0a1467395a219ca475c3cb0ad51ed63d7838b0f6923a600185ea872f064c1668396841b08ac10648e787960e42472c23704bd238e143801c86c30d841e248e1826e0ee246ec1e511ba22ba46fc291159523761a68337018e227a2d0c5a106490f6623c845901d30f6407448d7885e235a46dc59b152a2b741198b0e8a5f118c29748d9855e0c9244dc463085e059c44d48d788ba059c10f88d5862a2b241c2c1f703e2031c22383850675234e143833c8aff109c2bf48d1869a0cda467c35b066d0abe16982ae8aa315441be403188ce00c22bfc4810aa315fc2a848cd818e232a35dc1670d751b160b286c491970d7419b46bb8d761c8a0d6c161035916ce44482870b650ece1ae888907660cda1c2c28707090dce0678373066d19760b1865c91930e2435848c795a613dc0f945fb850e22222f9c5f30bf5177622e85dc8cdb04dc33646b1826e1ac412048c58642040a45bc8b709c1230e166828705fd230619081b48ab70e342ad4887871e05f2396c13704c512fe25f843108521cb225fc7e508561ca225dc4bf05d207c4222844109751dae3b5842908561d5a3b5c88708621daa2b2c56503e11f0e23287c28bbf10ac2ef48bf869e19e245ec3550f45227e22f8ab2912b124c248889e897f169c25f4579853209ec0da423f847e15e23bdc77b085210ac3af477b8ef610c444a48bb865215e2449c353069e2b4435646a986a60d3c56886a88ef31de4214842b0eb91de63bc8431112516a60678114889311242d448b982c207c245bc15d0ab6166c54a837786ee11a22d4c5a9067522d60a7816a9167059436648b182c218e2457c4670bbd22b600e8774822f11cc08b48ab84f606ca1f2c3e5087a11142ae489b82ba16e654b859d088e16e22d0c4410b4122660ff837c8ff308cc3fc488b82ce0594363488986ba0cd2440c88107160e24444488191320e3444043db88f60f6c22c488382ce059436740f180b603c242fc45b0a090f9622d83e490b321641c4838d11051b2e0b286ca90b3222c1c5889a90af215c42c838b10bd215e1c4838d10ad1b160b386c4911b116c25d470b869a0cd235ac57f090116560b186d88aef011414f43e58bbe087c220857687670a1c06383aa875b058438543ab8d6a10921b8c371066d098611b83ad07660eac130859507c90eb611b8a930b5e166c1d68a9507c92216452838d112121160238043067520ae11b8276903f06cc0ed82da8eb3117c3ac47f989820e0a3f8c237084114a621385290ae11fa6217823c8fcf059c0b286be8edf0c542a144e189c218923adc4650bbd11a62198469070100c60f280308eb3059c2ee46ed8b4213c235dc1650da11ae6119825e8d6b14cc0fb46b185d6098a2ddc5bb1525195e236817e8c8b0b6c322465588ca0e0a322c6330369190622d8b968c77059c31cc1e503e117ce21385f285b700a400d82da8c67028c318c09103c118961e68433072117ee2fd842f085a1d6a2fdc76f086222322f9c42b08521d6216dc28304f60b6a2f8c429084e22122f2c16509e1178e216801c8bbf117c25d431f84fe0c7c0da45dd89220f2c21385db956a0c922ddc1e50b7517661e785d788f211622e2c4950b8917560ff84808b93171c43983550d65171e1a783530d4d171623a84588b870a6c26745c188b611743df45bf800618ea2dbc0030c7116d600186308b5f08dc2c845a9818e07ca1bdc46b046e0dea2ccc4790801160e2c185be8b1b16ec1be455b891e156a270c46309c216320fec23d043e167456481fd070507fe0ff859c82df006c0b7452f8a5e12022c9c2e903e516462658a928b072e1c0ae4577959207ca2adc23d0b3a05722aac0030bf506960a881cf0349149641a84331075143e247850988c612ea282cb9506f913ee23c853889730d4c2c1400581620012258c34d0b3d108e0568422890f02b424341ef837e07ba1f6c0b307d90176097805c884b109c292405f846e0f92004c00900bd107622d8a9e882f10c42ad4199839e06621dfc35b06690eee06381f686d30db41df42b586da0cd213ec2490b0d06f61b48344836f058c21784f0834311f410941698d76016c388411788b209f4074c3db0055037623180dc81c705440d0405d86420dfc1d3405987ba0b7c09e401d88ca0f242c08382800f10b454b40038006001c06b84a2800f000c00e80d7036d000e0038003018e0cea003c41702d20d3400e8003050e001c24480e301c2177c02e800301c6038408d80b9005e0162071c169003a122420b8003000e038c143834d01d20ad416240e98006031c01784eb000600740b48417000e038c244834d01d215dc0de40e9869a02e42eb83bb022e09a2071c0e31391037656b8380800f000c06e80e1000e02cc08d820081bb105c0b4801d01ba03a220bc35f02d10b6e0b583f2840304ec08d80b905b506de118820082d3000c045c0c7066d015606384ea803b000c0638597003a277c00189bf0172271408d80b3000e10744df811b0a0e04ea00ec01d015e015c101401d81160ae402b8055082e) (ReplayFast.packedGroup 6 0x5a6412884910620e2c3ad414d87d203740398645029a1cfc255882f10460e2c11c414d87d20374039864507520534255816909a6169c17585a315ce167456c82f108c6116c2ad823f04be098c287823b04ce1e241c5878a84cf05842ea81f1035e06440f380ab006a03ac04d416988b615e4476850e829b241c1c7817308b61cf439a87330e7610a445b407380120ef41f4814d01ba0b14115807304ce1df4388887b0f8a05a40b083f1139901ce1e88072858b033c1b7426787d2064c0a683d1058a0fcc26f884505b6099a162c293053a099e2a3837d0b3a2b642df8700829b00241de83e90326099c16a873f108a05ac0a684df05b61e5442285b70a8e0f4424b88090dfe0b142b988ee85ab0f441f98293053a1cfc3ca8497101216dc2a386ff058a215447742c582c2108442a87d684cf0f4403983d1053a207c14e829307d2037424b87d90326151c1e8826705aa0b1423184810b4e0bac47288550efd0b1624b84630902169c17587d905aa0b142a382fb02c2097c11b88550dc50bee23184810b4e0bac2ea80c706de08ac4e68a4b149a0ae43e9826285ab125c3c284630902167456c86ef02c207c445087c284cf125c13342c589de12aa133c72f0fb2151c35f8463098212020c9c03f09f1037606e800903260b141838267109d0b1606e8193109e0a64133c77b035a116c4128505071a20ea0d6c4911099064e1e8826701ba0a1c14c8193109e06b4412883b058a0b340b9838f11ed0b161be859d061210c41c688f505f506b63be875f0eda1b443aa837d0652168c16a82c500b619ca0c9c0dd0532201c42c819307220e4c0d6877c8727116c1be8b870e82087c21888248723124c41840dd880603720a5c14b104e0e2c40d423f886210ac410414b87120e3440c40dd80120ef40a5848f07d208fc06e8779101220e419d82cf819e1e54411869f08be0e343584239891e212c3ca8823105e117c16785ac83670b6c0d940dd847e052c1c985470676033406983b7072211ac0b9838f01ba116c247823888d71f6416682db00560f5448284bf08d50e461f4814b0726136416d831f118213941c844d982e60e3c3cf43b7847e0fa40a583930676034c06685470fb2241c1c7817305b600ac1ea8905072223fc235423f8296123c14383b70e7e1de4284881510721e544118329047e117c1c682cd047a13640b94509891e212c41c8823105e0b3c11f43b7829614d41c98173071e0eda11cc2390a4a10c41c6850887270e4c47e455b88b61bf437d86f5085622da1c9c3b708b60e4c3b58837104e22dc41a43938ab60e4c40c4579886210ac42d453587d2052c3198578829700241de83d100e6052c26f8287059a1cfc41c848f047f20543ca88230652117c218838d047d052e004814b077b0a64183414b87a20ef4039c3f3108a207a01fc4df100e00fc0a58072877b137c1f487d90cce23a414e8535053a0a4c1e883e907e201c41de89090ab61e340b086f692131e240b086f28ab7116c2ad43bd95a224141158255077a293c2538a488ab710c42ad45358a6a13e2474c28707d2199c269859d11760b3426f48bb86121ff440087fb071a22ea333c3d10cce099e13383f2822b034c08a466789be134c2d182d5050e199c14e829311d20f4424b80710d7e242439b46bf91fe240c35f490989722b4433246bf8ae623fa333c7450e861afc3a48329058a016c568866689b30e3c26c45ad909610ac2d682d10c4a211a041c07101051c0638089058932215247fc2370e4923f647e87369143078c2b947c38f0a16ec3e341e1811202540f047018f2e1d0438081610f8521564818572836b0b6c0da481f9142069a0e4c1c9034d18c60e4819e813f027c58545359142201a27cc3d107e6137c0d3827b039218c40dd43e98012076c1f444b585b60522211c03908450fa611784a308a603041f9822f0226045442a83e884cf14d440341bf804a12d2060c09d02260454036885501822db4022800f010709ec01540738146067a01fc2db037500260048083045e128c22983f30082138c0ed84f88013020c11784a301fe099c11784a3007e025c0338499092e036400781bf059a207c099811d05de020414c8053061a0b6c07e8009056604ac005c00b00e523f648287350726050a435c25706912156014802509322b7c58080a10316003a403c3d1034d020e0418ad110a9020e041810d06751f4e075869089c3074c0c3446b898205721e6c323028d08162358204872321ac1c78173059a23f40ae859d0b161cbc4028807079a10ac1c844bf846e12fc3ea84e10fa5080e10189c491f7041447d88c102ed23ee0b9817b036a041455c48a388f6240c22c489791de2022435c8fb11fd06b644b87c50e22228c22f81ac810721ac02080b50532020a483c90501b9240e0f48902920b1cec219873c920707ac01549018932128a47cc22b01fd21ae56888678462215611587cb81fe128a1dec4630902166c2d28a9505ca017c34087cb0f9e1f2409b838d07791aa643388691012050c354834f08662152434c8fb11dd219e53b83b514650ef619483bc80f301e41a2486588fa0d22431c8650866218a1dbc15d01ba169417282390a4a0e3447c83b68f3f123c47f886b0f3e219c434885d08be11a41c6842915c523fe06e88fd900e10cc40248fb82ba09dc2cd8237152a))))) (q (q (q (ReplayFast.packedGroup 6 0x4e2ba8541026e2b4c00983b888c308cc256422d879a03e20a9c45702a504661f984d90459000e001859e81a3118442140cb8196034401540ab823202aa198c0b30661005e0128016852b0db414a44c1861a1302103c0a9040d12ee1af8864894f11d41b743db88be12ea00bc01711f5030625080c0838b07a41ed41b9838a0fda055c0ab02750106020827b05fa0a7a095c12b094e06e22adc5b114fd155606980cd01d10c5622d821f111a0c5421f856a8a9f0d7429a453f88de14f61d0856c8887223424084430b0114e61178900842706dc3b7826284230f242b541d3881e00220a9c2110426074c0a940e5945e285c07289d48a6b0cdc19a8045053e09e41a444db88ce19020c2c3a109b500e601c828b030a01da299c42f02ce14ac1c2cad907090dae10e836a84330bec37841a184320682000c30d0001052619081488a63203409b87fa86cb087c22183648a4b00a402c81968a13059428481f6864b04c42af41f58a562b640fa83248a3710b4213887e8a1f110c54b4117892a0cdc432833501a2032c1568903022d1426299838686070c1c181814984f60522282c463066e0cec1a68287076d13e629888b089ef0a4419d44e585fa22aa26ec6810d4208dc34744518082020a0c3c4510441054e0a9818689b30f441f940c583d603121ccc3750731132e05780ef00991306159843687ff0ffc0c3449f893e051a25fc25f09ee22e2210c491084112ce33784b188621aba241c42f085a1d7a235c42d0cd5118640182370fa10d061a084588883225c427443595261fd2210c49310590cc618683b5056e0cc2058c0b109050c661368318865f2a8c197441f846e1f2220ec6d50fce1c0a1fcc48f102d0fc6248862887d70a6403c425384a618fc1c4863c84a70e2c1c6864a812b0a5c1df4093812a024c2a7825280df01c4037813e83ff05940ff815c87d313bc18143d5845e08521dec1b30a5216142208592876f1ad40d943ad80de01c421a4393874204821c8c4670a7a18e21c0c6dd0f6e058c38e437191160eb43b3432b885e0caa080c0b10201042e233810a86df0e8c0bf421788f6085a1a2c16304850cae0b382728627274415d8a548613006420f42d585aa0cda17dc16504e5046e14c8334817311d41d2817c813702e408d809a85c31ce438981650d790b6e275835905ab011419a42cf87ae069a152c70d0dbe059c367428382c2058c3df419f8a72067a13bc32106fe16220e5c5390395081e016804c82e70b340b941cf802e073a0b8c04700560a4c0b841cf804e0a7a0c2c2a509b905460a881cf030901460278051040d05de170817684e709cc21f85a084e716e41c1403188be00c20b8c04702e1099e2328433070108b60bd8177050623020ddc321037506f6023808283470e840b9415982520fda02fc31304e60a8a02bc1a3033e056409e40138466221a001c46f0c3a000c31583530026017c23a805680bf2b442e940578c3a000c3158353069a11f428d838f00ae20ac56885cc80af2b442f04003800611bc31540038026017c1c780030b6a0d6c28d40038c3a000c02f838f00ae08b409b85cf037a1862116c4610c4e120204ec38d0479017e009861708fa11d423084810b362a54304805f0c5d00860678370802711bc009860308de11f430981e50c3a11d432c848f0b6e0d6c21c83370c8e031c1c68335052e1944216889e802711bc23a847908fa187413380030026194c3088637091e0d6c21c8643071a0cd414b864f085a2372009c47d08f211d423782670006118413b860b03ca004c19d80c7066a0d342ae401388ea09dc237809d0042004c004829e813b0a1c001809d053218d400e842f045a17aa13bc47d06b610e419b80c7066a0a1c14b827703ca0cac32a42778c1a178c30742678c3a181c300826706be0cd4143855508720a5c2fe85e30bfd099e2fb85cb083a15541ad851b071e08bc46d424b87420d2a002c30d000908fe07083f8847702041824239884e239a10ac495094506ce2138570835b123c0d6419388be1702080c2bf00660132000c0e5000a0ae455e83eb001a0004080414d88ba1fa20a1c45d0a7d044e1c5821e8217132c1c140dd849a092c05240a1834e0664200407980d601c4182405d86920f341a3400980120fa402e82310f9616a411540738ff2085202ec40300ba01cc1a683c480bb017400483bc80bb01cc02e884f112620ea02ec073069a0cd424783e900e60d34050805d0ef2202441c82cf066d0176050807907d201cc1a6854705260a7402e8173071e03741a6844f07aa12c447840dd869a0cdc067822b0a8e1f640a18277120a08cc354886910c5017614988c100ba05ea050c07907d201cc1a683d10a8e0cdc149829d019e08ac050810b02ee05ec16684ef071e03742db8809120a09544778a7513b228cc07782bb0d5503761e882870fb2057413b89050b4e0bac06e823704c61f3c09b868081bb05742ce88bb0e5d028626f8073069a0a4c004811300bb017420a407980e60d3419a83e90142064c0d984a100e6037414983e900e60d343198147013e01e206ec34d02160cda050c0730012044c14e829300da0d343ec88f1004a2b7c050812f091a0d12039c40301ba0fa40048073029a0c0c31984b302d30e6c1e1414d81ba01cc0a681ad0ef60fa4322884f0956116c0b487b50a09) (ReplayFast.packedGroup 6 0xa1c2ab81b30f6d08961b4847f044a160454e825509ba25e21b4c03106a60d5423f836906da08c414a859286d300c41aa847f07820fe414ac2950b022a741b482550932231400743f980620d4c400436d812a2142102c2490a5100c601887d50afe119c240859d15b200c43c986fd11621cf2042c1650c7100c60188681010a00c4102413586fa169c17585a315ce04d2102c7c70dc61dfc1be85a705d6168c5738725026b098c0b0819101d62262042c13508fe08a401880850efe08143e8408586fa16742c5852b0922116c3758427079623640d9815b050e08f404286e711d60e3437286e906da143a102c3cb084e059446c403188fe00c410283b7881e168218fc0d3019a0772102c031081e11fc004820508ce1204130c5a705d60fe2102c4670902167456c820502b618e43c24205840a00c423f840f0012098427384e301a603341f581dc84c3124426d885f063e215a102c031026b11fc078c2310137103c2c9403180621e3c01884ab08ce12042d382eb0b3614dc2ce8ad9092218e42ab80c7007613ac22485810b6a026c45784290be21abc448823715a5026e442820504c216bc04d81350d6500c623384810b3a14ac0d982870956162c56c8491048200c41df833b0892031c1db85810b6e16e4078867b11d619e2078c5a5098604dc07885af0f5516e63d188eb0f5916de36c88eb0dad12ae23384810b3a14ac56c84ab0aff11fc114854f81fe2a72287c981153912ae25587030e9622c43ce44ab848610563f3841d02c61c521cdc4ab0736105226dc42b08521d1218fc47503460e8418f449b8f3618ec3a4444988ce12042d382eb0b3a2b64224878f0922119c2ab80c709d61a6424d85df0e71126e419831d15a60e4c068444988ce12042ce852b0922109c0d9844909b60a1c120878d071209843cb83930f1503761d280dc876f109c2bf83cb076e056c143808487c702cc04d40318b760a1c1f18030847710f411d4001815e000200bc027002d0d9622e8364872f11bc2a7423b8936143a0e5caf7039502160428397047511261be859d15b214ac24883cb089206ca18fc31f069501fe129885e809301fc02442ad855a10021ecc4990a8e0f6218ec833071220a2090c3a502410aae23c82ab06b60d22095c31d0255168620d80088b270854004459190660e3440e4579952615b62d382eb11c909ae56c88b081e703cc135455189221cf2127c24f0b0d14c63128173871e05ca1d3c131074d017623e805c8a5f16a42b9452788fe00220a0c42d0139015e02b81408a431b1436d44c58932116216ac2d50055032e19b83350522032a20fc41f0b2621d225ec555066d107e2c9842910d90b6e16d8359053e0cd2001c4970005106624784911151091e248883e81c3091c052409b81c2026a1e0c01f10290e8e1ac8a7884930a1c120c3590669007e00f8241101e076c398889b0f0d007e06f81550f9209043fd801f101a2b44348853106a6164200fc467003e0d342758787018e0f040f281f3071e1314296401f803e14ba120c0df102d055620f87fa81bf0f5406f856d01be09041b5841b101e1604236815506ba0e8c3fd857908ba09221d1c4a7092a065410485c50b3e106407c42498356203440588c90d21090606f815506e608820f7c3a3032907460e881ee81bf0f5440a8ad101be12541208a9d0cd1090633c832b0d4d051611984750979037e20d80df101a0e240a240df8836125454e80df101e10bc39840df8a4e125454e80df048209242d085508483125454e819303561484120823d05d2167454987530c761ea2290c1ab0a4221da293c495153a149c407842f0e861c9c3a9874f0b0e08cc25c4527892a2a7406f8527049215441a9880c8aa306ac3a988d70f51149e0c98527092a2a740d584750b6e154446b885f0f5116de0d5874311ae1e622a8c1ab0aa21d3a293c1ab10a61f7c43984770aa10e8e29381ee849321dc2e3887282fb11cc0be40dd87460292049c249012603722dac557018e13d2224c287006311240184551847a004a1dcc7a3071a1e821c0c5510f250216118808483bf077c25383808007000c1dc40cb8006032a2aac0030aa9045e001811681d3000c07443d980060f621c0c003070111460018450837b000c0de45b18006228a0eec00303b905c6001817081bb000c06e40838006020a2d6c00311e116a6001890283ab000c0ea41d78006075a052c003014900ae001802a8b4306ac26d459f87ba17122b6c46d074215ec2b64593885a109c437439d873a048210cc80f102a1cc421782190f0d160624a8a9c8af310bc213875081430f5c0504575845e13a2293c495039507be0a081ef034d021e001808688c30e740bf43f988c2097a0f7c3dd037506ae1fc8493028b0e4c405407585220cd201bc0370356051403a852703dd09be137828a87bf079406383e680071f641b0800284a310a432041138926044a001c35b0005070e23381c28173094405c438181ba12b21b8c3710701096e0bf825a833b0f7c0ce81a6845b08b4556457185061bfa2b5c6bb0dc2062e0b181650e4504be097832115c2009c0c5455d8aba223c21887708abb10bc216875c81e30d44078454186be15021b7c47504f20dbc0a34541866a12ec2a084d483fb116c0fe454184f20f3220fc41f102d0ee6481802b07be15ca18ac42d0629)) (q (ReplayFast.packedGroup 6 0x34c19d81bd00aa0664118807c833311ec167819903962b4410642df87ae01bc25782df0b8604520a8c2cf092e0f7427d80d3019a0b3c0a883d700de12bc015827f0b310f7620583e10392125c1eb833b039e0c2423c81ed08b101260698048874f138427e405980b2000a18fc3ef063d050622e8140870b123c3a0437b82ca058c38b436d82ca17721b3c6cb0e3d0d0629086c502c61c6a19ec79302ce1b3218ac3150cb6059433140a187ae04f455280a0853701d42d6829b01a60cf2191c42f02ce028a116c3dd0459012614d8048862b059c32e4227844e0d4c45e41fd87c2105208ac49703f901f603e8114839303c40088497153a03c4008849708720c541eb82cf08f207240cf431588fe0f84209417d82fa0cfc05040f188fe2b4411780f109450b6622684a282df00a40b7429d8612073c228429583b608ee0b68054823310bc08c4235891e210a0fec3d70b6107461c981d080a3116c028843f087a08d20cdc34f085a066a0fac323074d066e18a828905b1062e0fe843d088a0f9a02ec02700b904ae0e3812a822f0d7c08b414d88ea14f202ac3d500a902762a481de81370d34469405583b6005c14a805501360d0419582fb0da1026e00b829500aa0d0437087af0316066c3dd838d04760d9c3204055852a027444d8733002e015444d809b029a1b1a04dc017045e026c0ae859d0a5605941c240ed850e0cea02ac89b045e026c399822f113605742ce852b00aa0d8436088eb09d21b3202ac15d0b3a059402a81f4813b0a541b680ed085e05742ce848f08b60274117837a81db0a541b6815d0b3a14ac117829d01da1b6214ec22f02ba167429583df06c20a7436b43df845e0db41bdc15d0b3a14ac076c34501d90db60ae8b87091e116c38c842d06da153438e436d8e3205742ce852b045e0d8438b829d91d603b214ac0171086005c24784630e720db43c786410b2205742ce8ad9170e005c22d82950e0e044c0b48708852b0584138c05503ed077623f8412813b027436e414d871a0532076c4e90f25026e27485f280ff12cc138846a80db08c448040178806103c2938495153a0fec04d852708ee0fc400b842100fe0fcc19d831f018e00c414a83df00d901fe04d807f069a0e6a03fc29d0526149c1fd83f1013601b42d4849506f501b614a807e802f005c2a380ed03ba01b426282930b510fee04d852708ee12541278807153a067a1f8c09b02aa0fea1efc1fd0c8211941ef415388a6054a1cdc29300b9065e14e8293021501fe2a383f100fd038e57880e3032e055c10b409d813a1b62113cad1117e19f2078c22701fd026e23f80f107360044117847f01350e6e1fd8575073613621fdc47f03a50fe61f9831f863e0cea1efc7a7069e1ee21cfc16107210e6e1c984df0c6616221bdc3ef0ae50db640e84310e710536231848f02ba19042ce836d029a10b4361436d8d9210c438341b9825206e21b4c2330b0d05f616781cb02f9074623a84ad06d207440bf411982c6028a036c11907e601b40ee4369832a10ec0bf434189060d021b3c43f014507be23a839303de05fa1b2c42d085e1d5a1a0c89108621dca193c4ef05ae015a16cc43d088504fe1ee8525027d0b5e1ee813c852b152c20b85ec84e310bc25840a388ba176a02bc14709de028c02b413f85be04fa11cc3fb06810816102823884a705444034225844a275211cca8105b22782112ca5f0572298a0c6c9d314b20ae452b4173864e063415f8a52820f292c15c8a4c81fb047407e82b3020d01a62ad817300d2277a102c20513be0adc4ee420585760b5a0b9c5ab0566276a0afc519032105561cf84a88217077429740ed853a133a05ec52b0b1606cc4618238812b142c07485b081171274312817308d101461c1859d170e14ac1b2403b88561ce2008cad1002100c62a38252802300c4008803b0d1a0d541a987e10fde10e412082ab0fca025414387f70bc61fca01dc0310022119c1a6833707be1e4a008c01100761244018834d00a2046c3428429069a046c3428337012a0cd433a80c70d060a4c0fe834f07161a241cd868680a3004401d8031069a1a2c19b833500a219d201dc03100220d5401d80950f9100ee018834d00220d541a9803b066e031c120828708361f4429483bd08c61e0a028c0c7050e0ef201dc7eb0fba109c15583bf11c61fb2008c011007600c41a6847f0216168414b8334802300ec01884670706167456c834d066e031c00885570cfd00460088676807700c423f835506a600ec1db8095101900ee233803b0706166c54a859d15b214ac018835500a2090420d84eb050e031c0d985570f4a1f04155837b08661ef2028c369006100ee01883530076119c1c1859d00a2119c1c1859d15b214ac12084eb050e031c0d985570f39014656c849b10c1004623383830b3a2b642ab83910b3614dc0f28051002100ee01880ed0115004601d83830b3a162c248845b079612dc294815f06ce02f413880110a29022e23383830b3a2b641a6847f0216022c10280f10cfd042e23383830b3a14ac1a6810b0cfa0d3c33c8335052e0a1c0d9867e8217119c1c1859d15b20d3404540ed80620d5423382250706167456c8231052a085404a8155021603b42ab87868117022c2ab429580620d5423f8369052a0f021b4c35308ce0e0c2ce8ad90a560d3419b8335018e) (q (ReplayFast.packedGroup 6 0xcc501800d067e297c50b830d056610dc016cabf047d00365178a6301660394533811f076204ec281800114ba001458e8b090982003452f4005800229745178033140600b451580bb01ca145417680a68003001400089f0805b298c532800513e200b4533832106fe163c52e8033140600f450b8a2f076a0f8a016ca6314ca03941d78a2f023e02cc09d850d054e00d452e802d07d900d605983af01ca047c09d850d054e0af41f6402d856e028452f400d867e0134533400594c602b40198a03006a03940028a65005a297415e84230072135c0068512805b00145328a630066280c01a802d14c20bcc1858063009d00b603b80a1000a29945318a2f076a00b44ea4077800a29945318033140600d452f82b7061a013c1798a6104f628bc1868033140600d415b804f05e6298417780ad01ca0ed4198856904da04ec055811f1456025c533400594c600cc501803501ca27542438a5d011a01dc179800514c1023653180e513aa121c52e80ad044a028419f8a6114ce145c26b8b31009b00cc50180e5011d00060008033066d000600082fd0a7608c4165829d06ba164a002c0331406039400280a1067e299c50b812907ee2af4266808c800b298c4ea80ad044a297c1868033140600d413d80e5009a131c2688b1d054e0a8c0068a1701ca001455e830d017e09a45158a6703f6025a050c0a101522752050ca67016e2a941ba8a630066280c072830f142e02840dc40b785de0bf44f88a170066280c072812907ee13cc54d80c9145d02a619f8a650582298a053c0331406140405b408f82b2285a019c03313e204344ab84a2806700cc1d4808f14ba27545178a63005a0b041998a64805b02a40728207005a133418c8a66811f03944ea848714c501de10380a9090900b605980e5005a081c26484cd153609b403b851701560bbc07e403381ca298c0198a65011e018c05380cf0d49029e5318033014e2992047c2b10066299453180e5011e297c4ea800505420d5c053c3b5145d023e16383be80670d6c531803306ba0d7c047403386be298c1998a5d01fe039435289d50066040426384c916120964137828b051a297c00683e101be0cfc3568a67072a2d4c50b408f866629741a680c701ca0bd417b89d5057e19e41f286aa811b081c4ea404f815a0cbc03b403985f200e2000c08d145e2754016800114ca023c0278a63076a132c07784c9099a2a6c13680ab1456041452e80a705de0bcc07d410593aa0004532802d009e132c2648a9b0846298a053c0a700ed03f651580fb84ee2982000ca6301f6297c4ea8a2f0002285a07dc33f011f023c5318a6701430ec4517408f94ce02d44f88a2f13aa047c531830f009e029c048808f0ace15bc19682ef05e60be45308a5d07321622047c04f16ae03ea046c0b513e1013e531804f14ca018e16089d4809f089453180a70122255c534831101fa299c0828a5d091a09e411c83fd142e013c09489d5016a27c451780e500c60ec41008a03008a023452d81c701410236046808f011216a412d410594c603fe15f89d481fb0cfc11240fb81ca081a07bc76f036d012e0b0849d0b3a169c1788ad9009606ba074c563036d038e17d86f681af093c05240d5880e0022062c10502ed02c6238820e815f12742988266809722e40fb81e705d60b9c131819101d6012a050c0af0591026e20680de805f00bc058409786fe06ea04ac095012e272415b89ca812f0ae415d8a44812b29044e382c11485018615280610506220c39040618e1a0a0c3b84027805202540ec80610932125c00d802700522b0404180fc812b00a404a83c10812062407d87c90de205e44084095894210342c9407d83ca08dc4634067831a014e18982c1056e273a023c40d03a500de0fe841d0f3a05843a5402b80fa003c23d8ad10017002c1f0802b006e0154023816f08160a7a01bc03708fe219a015c02b067500de03e83e1001617cc015803700ce0f840298491012a0e341c5837106821414230856a812b014404d885e80cf019c2ca871880cf0cac17d86c280a71e4c17d833c806f002c03e83e10be600ac2058037050e0de416985a300a609cc113837c80a700ac275403786720d34033402b801601f41f080cf005608c4117810d0be6014c01b870b00cf09cc1c04037801e11fc11580e307c207f418a824106e204dc25c89ef138a28c40548036805700ac029c07d019e11fc1f0800b052a08ac0698333050e031c205829f04f2081420f805100a60f141dc405385f60ef4382402b866a151420580d300fa003c067847f07c2002c14a822b01fe033404a81e3038a00ac2aa834d018e0ab40c183ff00d20df42ce852b15b207cc3c986d7153a0dec121400f81e20042005c07d0016126429c85470b86004400785b105ba237a007c00b0a8e01f429c80110b8603a42aa81050189002e00583c70aa612f42aa833b050e13d41a6807d001e10bc07b400f869a0abc0d9838711661e4a005c07d0392014c005800f01fe082c03040538aa6170c0e485b1052216f427b400b95820b3417783f50142069404b811d01fe04cc09680670416014c18d81c101b2035c09380d501fa002a06ac2cd0266014c0a484e5024a0354056812a81432b04200407d82a211ec257849705be01f41718a9d014101f616f847b07ae01bc257849708fe071422c811503d6) (ReplayFast.packedGroup 6 0x1224523804f13a5027e555833f0cad024e0c8805b06d619da029c0890b02129405982b108da0f841a68aab081205b40f08633013e13f405280b500a60dbc0a384ef01260a041808209027a02e40c38585018e0b9c17481f70f661b6c5488780812711b424a80a081230c942bd40898112093427e40898112129c0494089812202240eb4093812613f204ac2030912025205cc51b09e202e4144887c81731094278889c804f009c28e40b3906202cc05c80df082220ba05cc40f013621c2059c0b30f1620a405bc32b0b021cd2059c40f101502b61588008815711fc06a408b807a006a03ec35d004d007e09b84ec803b00fc045842d010201f400f874f051200740158768803f022c03e83e1003e0e340cd408b8102072401f873280fb02cc056842d01560204568803f077e0aac04588cf050e031c00e87770e5619c403e871e816702b421680f1010200fc1df82ab050e00743a640ad81e207243fe80ab039202040008ad1007e19ac3af8729119e1c64063807c815703c400781c903a1022e0e480810ed20d9400e8287077d0206040832b0f2e118c1c1859b152a16742c5842f091e190444d8001071a0e2401585f90f121e2c3c8802f01161e4a040c32b010102a61b4825e810302043c280a904c20df2054c00106a62b4433b408184fa03c2036c24501c1013613c8576807f2b4401681db0442153a016cad1005a2a740ed88f8805b0d74444803f05260a5c016840504ae2192016c03f11120d7401685d9009900fe1ae8889153a00fc04080c0807f11f429a82c710c900c600d8046805b115454e401b803600c424a83ef11e6065a00dc01b08ee092c253806d006202a401f8103015602e424a802d037e02b201fc3d1034e06c401f40ad8676034c08540ab87a60a12054c03107f1006e0188403081e129c0a3802900360dbc1e983f302d602e40ea406d806201b414c807a80630fac2b083ad081a100c01886230c5a18a430d846504a1029e1e48118804f10242088ac715aa009c226886a814b02940e681948143129c24f409d80b604dc0c882c304c502661e48322812f025c1ae8018812f0064204869b081a1a641e486770cbe059404b849d09e2161419b82e90775025e03286a1091e0db408c869d011e1992032c065011b106c0004065803211b4032869d011a1a6c0ca840d04661a6432f85750b021a3c0398664811f08c42744065811a019434d408d88120062032c08d0d2a0e2400c840d00ca1a62046c3f50032104429f40658b0219943ac86768033019400c8699002e0022032c019081e1a6200cc69f00320194213869d002e1a8433b889b0cca02042e8819d060e13d4199829a80cb1a7c032867680331a7c33b8693085a019200bc69f0cee005c00c869880db129c05c80d680330cac04740178d3e19dc00c806d002e056c5c38ac90ac901b65c3837d069a046a00cc69f0cee006434a839d000202343498017071a056c03686650862062c1ed80c711a1023e2c08664811b006434a83a102f60a642738109060d00662a184750d3e116c249803d00020e242c08665043e10ac34e809d00321a3a042c3c9010a05942ac407782c603a2039c0f704bd019617d865e80c71034407405f87ae08b2028c44f02a5013e0ba8172809b0a5c1cd402586c60f1200cc6b90329001e08389cc8003000400384111071001e003840b0001001e3c68001000e1cdc1958018800f20d4232878d0002001c207805f1065001e1c1859d15b214ac3c6800103e2111c0038019881e20ca003c387000e0a1c04c881a8003006430f8051107200040ad831f00990006000858100a2002400c40018f1a014441c880d0dee0094000804f106a1194240859d15b21cdc45c81e30b462b9c0c7819102ea016c34b806303422002031c4650902167456c88b903c601ca027c403003100060288839004a00643e784670902167456c8001106a0f3c027804c800301440004025804a20e4028c40d00310096406835515a21a5a000c78d00021bda00cc61f1066018c032883900a201dc34b808d069a032c00c802503d2150425d84d5022e0f640c081f5042d0236419878d00c6019441c808d018e0cac27a8736811b017c44c407790661e34032883906561cdc03b8581107501de37b880d10661e34032883906aa0df42ce852b02ca07fc2c680c7088e03b41c34065881220cc3c686f7106a17ec032407582ca14cc0af406587922334284406380c620e4406883310360a24216878d00ca1bdc0b283790b0a0b9c03a836b0d2d01d602d819080cb2034419881b0f1a1f3c37b8289085a059413a808480c7206c3c68833085a038a000c06310721f3c0bc822300220e44000816504a620ca031c8390f9e076c1cf873680a31e3440683e10f9e003c0e4881b038610b414480c7003a014441a814b067611e41eb84c5039e0c240f6405f82ca1bda027c15b0c721e32026c4e3002d00f620683b680730f4c1f940358ad61c3c3b981610f81001618a8004806701d416a402f818a01942e18086805b129c0ea400d88be13e2002c66f0cfe05843304001945e00cc50180e50002047c53180b3076204ec2838b31011d00060008a61000a0c5c5344005800a29940198a0301ca298c1da802f13a90016533833f044a299c19f8a5f000229840198a0300be00b450b400194c628bc0008a5d000a)))) (q (q (ReplayFast.packedGroup 6 0x2342c0801f0016003401580a5001a002c020402b80560bbc02180170b3a002c22d80ad0082010c00b83d5001600be3c7800b0096200a015c3a90086005c2ce800b08b617cc2c880ac803f002c37c801d88fe00e40e9400b807e002c00e80f1002e167400f85330aea1e4a00fc00b0e7a15d400e400b803a03c400b859d0a560f541f08243006a007407880170b3a14ac0058533003d002e015800f003a03c400b8427170e116c026801d01e2005c2ce852b0486056c02a81b3050e01e411782d909460f0c17f83c500f602f4190812f00da10cc08880f300160d9a015c5390039007e1a286d2803b11fc015802f087200740298080803b00ac00f80330a560074055824900b90076028802b003e007400b859b152a2e1c019845b0156015c026800e80af06b42c5845b047a1d0439e80af0e7500be00f8033005e00cc295801f00560f842f9805900ba015c399405980660204299805880a3007400f80330a5601440aa80810e7a06cc143805f842a0cec086830680bb06cc4564051803e007400b8b87006601741f085f308b600bc089805080bb1ccc2998788805f0f84040806700bd007e017801f00ba0204019838500bf00040a08732805f07bc00fc05d0102007400b85a705d6007c3a080a90e5d007e21c805d0102007400b85a505ca11fc00480010bd21cbc1a7802f001e007c568801880bb017400e83610aa604fc24b802b0b860c9c2d4835901f215ca02ec361001200cc29580590a661ccc108802b0e7500761f0801c80670f842ce8017003b00cc1b0801c80b300ac3c4836100120a242f1879080af0a1c14482b5001101461ce800e809b006c0004049834e08ac02840338052007407880110066034c06681c904820b6c184808305ad00ce01484eb003900a6078800900521f6c3ce803310c20d3c01f80370b7500ce07880290012106c23f825501a22b441ac82290d460d5453c40298fa200cc01480418b021ce2019cad10052019423380f108fe01242e484810b4a0b940d48029002201341148041006501360d481ee808301340c284750082167c02b834b071e000418e88e08083013423a845700820d2c277813c808306141d2833f08ae04f4061805906760104087405980120ccc034404d88ea05f2019c475092e0cdc19a834900be0d1c0668279009a01bc22c83cd0066055c1674049883600a642187d100922b442e4802880931f4411b80f1007e11fc00482c50452095439c80490cee0d541d14049846e079425f865f06aa15e2014c56d09a610d2007c029001e1ffa014c07d00c5003e3c580590092018c007802910620d043f8405980c6003c0148831009208dc0fc825d153a095406c404980c601241b587cc8093003c04b8059026e01240b3842f04c623542a14059801e0004024816700b21614174827080b316cc0314049807e0122027c35100110126031835d00920974027876100e6025c0318763082200241a0816d06a228b2024c25d00c6147c039803f00ee018c2f7876308220d040b6836300ba0ecc1cb804900b21d9203bc40900c501ce2068062801f003c031c073106200e44148073105e20c42c0803900ee106c031407780e620bc05b883080e700fc39a882f00e6226c3c54073894a074c41440638e3602043d8400f881a20a2004c009001e2042004c4090011003e0318009081a203c378800f0f0e0db44094063892e2a743788063101e01cc38b800f0356029a03ac0e7158d01ce004840d001e06ac40780990e61018e2068008801f00fc03180df0116003a031c00f00e61d543d581f900c5003e0398009001e026c3f140738f0e01cc24e8009081a203c39886f10bca15f454a82d1093a2a7404784991026202c1bb862480e7003c3c380638012103440786f1036e16141748163035207dc0b687c900c61fec10d8947158d018e0db858505d222e40f1800900e601d41098077046603ac0ba80b10d21003e378800900c6127404287868013003c40780b9102a02ec40780430011003e1f08219102a02ec016800e817702ec04782188177028400440b981160022059c3d508ea06540bf81310a2102b6123823c8157109c39e40a5885620fa033c5510102091a021c3d5002100f601c8046806300f401840398b02003200dc4930895003605080a5094e06d40d180a107aa00f400d8011014a10343bc8881112a00e430a85f50c0a00342f340398086019c149803880cf11d4201840f00861034253814700ce0d2419983f880cf00f400d83d50446019a021c475092a053c0df804302e20cea052c403092a128c14c80a1094e0cec21c814d096a043418240438086125445a40a18142201c01e84ad0036048427f40a1875a077a04fc4390475022613f8864802f028400b802b013d005e0448017007a0df40ae880f06aa0b1435b40a18816027e044838308ca057400b803d114e0e0c232815d0b060cac01687768113106c00bc47f002e0224056801701120e0c232815d013e005c0558088813f103c43c4089805a0df41c1846502ba02241a7809f08161ddc04088a6813f203c040875481132294040876c802f0df423f800106a62b4400b40678b2e03d400c4053807a104a027c7470cda1d82014c3e10b0205b420483410dea12940598029000f001c2448066805316040448633094a02cc02982b106de051c01483a7013e) (q (ReplayFast.packedGroup 5 0x103400785f308220054002836f09de0bfa002c0170b021034059816d0822002423680230836001c1b880130916087400281370129004e1ae8016801f02cc20d80010046005c208800908da103400a858102da0dac04b83510052004c1c6800f0d7a1b4c379816700be0dbc003400f8046005c20684110012160400a836b012e00a409b800f0e26084c3c8400f802e104400480230b020054206836b012e11b41a8802900260e24007816511aa150c0a28ad280531ce437c878f02c20272009c1370052004c3c882130da5004e299801280530b840a18012803f0dac0024017802a02cc0458017016616040458015008600ec00f802900161114010801d008e1bb2014c0b30b02022c00a80430836002c1e4804101460e34000402380460f5401540238b021034059827d100602cc13e86ef00521034059827d004600dc39781b70b0a0ba446681f68053103420880b304fa008c01b80090daa1c540db858505ce024a011c805002b102c1c984a7002a100c20481930016012420d80350abe003c2498009046602440ea81d70076010455b82890051005600480490836005401180710a9204e40078409080600bc006803300160a7c19485228093125454e855f039a01242398495042a099431983930606067c167404980d6157c2bd81cd016a0372014caa10051002e0058840808f002c2b840438016211a020c00b00c100ee005855c8073002c220403580162202019c00b0c9100be005864c8057002c404402980162172010c00b0f29007e0058822803b002c39f401b801618b2008c00b0dfd0036425800b80560074008800b107a003400d801d003e002c32a859d04d61e3a006c01d001a002c3e8401b803a002c39c40178872104a006c00d0aea11fc01781d3002e10e4014401788fe00bc0e9802908fe00bc0e9800b046a005c2ce801f08b600841b08001003608f403f8353006500be008800d08fe0f542c080b308ee125c050824f082600840cf804880530774008c0110806002c2058028802300440f4800d005618c4167402b811e0032008c00d07ae125c2eb400d801a011c0088039003e00ac007803b005e2a7423f82c511f100be00b8b870016116c01a8113005d00ee005801f03b61ce40b6878f02c201d2017c59d0016116c01a802f015900e60b480108067002c39c8803026a1e3a015c01100160d840144011807e004200dc00b0b210046005801b0052027c008401b8016116c00b8b87000200ac29c800f006a006a015c0170b3a002c006802b05de00cc01ac03b107d00ce2ce800b001a106400f845b047a00be005802f0e7100ae005841908b617cc2c8823c801b) (ReplayFast.packedGroup 3 0x1bc001400b88121dd2000c00711120a1c00480c7005a000428482a90d790006003847d08220e5c1ae800b15a2002420480010cee013c09184a3021a0fa41a44003819a01141ae8003010e022409e400b804a001e00480d3019a00b40638007077e0a3c143801b00060034005804107560082003c00f15a20064016804102da08ac4e680070021003e117802d008205b407384a2801313ac00088cb0016002421780db003200b4007802102ce23542a1872d0055003e020816d00e90026465802d0039001e02d8008800b16040598017081a05b420880090046005420d8005064e001c1b88095026e007a002c581002e))) (q (ReplayFast.packedGroup 2 0x2224022800306ba043400585550822001c1ae802d00020024063847d072e00141f4883f001a0d0c0fb838f0a5a2a5442184691079003639c81610df1002e23e800e8003001c444800900020f1c1e5800b001a1e4a007c45910ca09e42d4400b800200240638007005a0f1c1e483cb11120a1c154800b001b) (q (ReplayFast.packedGroup 1 0x1c5638229007209540208a48800f0104073400386ba00042378373004d000601880010c4200043c7802d0002000c0b6800d01cd000e2518009000e) (ReplayFast.packedGroup 0 0x7e00f40b68003007a000401f8ad1000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19784 : (runProg 6 (evenMask 217) (s19784,get4 s19784 0) p19784).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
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
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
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
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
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
  have u42 := (R u106 Z2136 106)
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
  have u105 := (R u121 (R u107 (R u106 Z2112 106) 107) 121)
  have u110 := (R u126 (R u106 (R u78 Z2393 78) 106) 126)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s19784 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5514 u29 29) u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1359,(R Z7090 u104 104),Z1359,Z1359⟩,(R Z2665 u119 119),(R Z4294 u90 90)⟩,⟨⟨(R u78 Z293 78),Z5730,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u65 Z1701 65),(R Z7750 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z3092 u52 52) u64 64),(R (R Z4799 u29 29) u93 93)⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R Z6188 u75 75),(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,(R (R Z1973 u104 104) u118 118),Z3445,(R (R (R Z5114 u29 29) u84 84) u93 93)⟩,⟨⟨Z958,(R Z6556 u28 28),Z958,Z958⟩,(R (R Z2342 u105 105) u110 110),Z3778,(R Z5319 u90 90)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5538 u29 29) u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z7265 u75 75),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,(R (R Z2767 u118 118) u119 119),(R (R Z4400 u29 29) u93 93)⟩,⟨⟨(R u71 Z331 71),Z5834,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1765,(R u126 Z3199 126),(R (R Z4825 u29 29) u93 93)⟩,⟨⟨(R u7 Z716 7),Z6264,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u71 Z2018 71),Z3519,(R Z5206 u90 90)⟩,⟨⟨Z1072,(R Z6636 u104 104),Z1072,Z1072⟩,(R u107 Z2439 107),Z3861,(R Z5352 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5575 u29 29) u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1578,(R (R Z7469 u80 80) u104 104),Z1578,Z1578⟩,(R u57 Z2941 57),Z4532⟩,⟨⟨(R u65 Z418 65),(R Z5996 u68 68),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1836,Z3333,(R Z5061 u84 84)⟩,⟨⟨Z811,(R Z6340 u80 80),Z811,Z811⟩,(R u107 Z2223 107),Z3615,(R (R Z5234 u29 29) u93 93)⟩,⟨⟨(R u7 Z1145 7),(R (R Z6757 u68 68) u75 75),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R (R Z2503 u80 80) u110 110) u128 128),Z3886,(R Z5407 u90 90)⟩⟩,⟨⟨⟨Z164,Z5632,Z164,Z164⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7591 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z3018,(R Z4762 u84 84)⟩,⟨⟨Z547,(R Z6084 u104 104),Z547,Z547⟩,Z1905,Z3384,(R (R Z5087 u84 84) u90 90)⟩,⟨⟨Z875,Z6436,Z875,Z875⟩,(R u107 Z2273 107),Z3672,Z5285⟩,⟨⟨(R u88 (R Z1229 u84 84) 88),(R (R Z6844 u28 28) u68 68),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,Z2560,Z4046,Z5450⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5519 u29 29) u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1368,(R (R Z7132 u28 28) u104 104),Z1368,Z1368⟩,(R u120 (R u116 Z2697 116) 120),(R (R Z4314 u29 29) u93 93)⟩,⟨⟨(R u71 Z318 71),Z5736,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1724,Z7799,Z1724,Z1724⟩,(R u116 Z3117 116),Z4806⟩,⟨⟨(R u78 Z683 78),(R Z6208 u75 75),(R u78 Z683 78),(R u78 Z683 78)⟩,Z1977,Z3472,(R Z5166 u84 84)⟩,⟨⟨(R Z967 u84 84),Z6576,(R Z967 u84 84),(R Z967 u84 84)⟩,(R u62 Z2351 62),Z3801,(R (R (R Z5329 u29 29) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5560 u29 29) u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1445 u84 84),(R (R Z7283 u75 75) u104 104),(R Z1445 u84 84),(R Z1445 u84 84)⟩,(R u62 Z2780 62),(R (R Z4408 u29 29) u93 93)⟩,⟨⟨(R u7 Z335 7),Z5859,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1791 u43 43),(R Z3232 u64 64),Z4845⟩,⟨⟨(R u7 Z723 7),Z6280,(R u7 Z723 7),(R u7 Z723 7)⟩,Z2041,Z3528,Z5211⟩,⟨⟨Z1076,Z6660,Z1076,Z1076⟩,Z2454,Z3866,(R Z5361 u90 90)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z5580 u29 29) u93 93),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1586,(R Z7522 u28 28),Z1586,Z1586⟩,(R u57 Z2947 57),Z4548⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z6012 u68 68) u104 104),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,(R u116 Z1852 116),Z3352,(R Z5067 u84 84)⟩,⟨⟨(R u65 Z840 65),Z6368,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u107 (R (R Z2239 u75 75) u105 105) 107),Z3632,Z5240⟩,⟨⟨(R u88 (R u71 Z1158 71) 88),(R (R (R Z6788 u68 68) u80 80) u104 104),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,(R u57 Z2509 57),(R Z3978 u84 84),(R (R Z5419 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5645,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u88 Z1643 88),(R (R Z7596 u28 28) u119 119),(R u88 Z1643 88),(R u88 Z1643 88)⟩,(R u57 Z3029 57),Z4772⟩,⟨⟨Z555,(R Z6112 u80 80),Z555,Z555⟩,Z1921,Z3390,(R Z5095 u84 84)⟩,⟨⟨Z887,Z6460,Z887,Z887⟩,(R u107 Z2277 107),Z3692,Z5293⟩,⟨⟨(R u121 Z1276 121),(R Z6866 u68 68),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2584 u52 52),(R (R Z4200 u29 29) u93 93),Z5487⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5527 u29 29) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1390 u75 75),(R (R Z7166 u104 104) u119 119),(R Z1390 u75 75),(R Z1390 u75 75)⟩,(R u120 (R u116 Z2709 116) 120),Z4350⟩,⟨⟨(R u71 Z322 71),Z5742,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u106 Z1743 106),(R u62 (R u57 Z3129 57) 62),(R (R Z4814 u29 29) u93 93)⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),(R Z6224 u75 75),(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,(R u7 Z1987 7),Z3498,(R Z5192 u84 84)⟩,⟨⟨(R (R (R Z996 u24 24) u28 28) u52 52),Z6592,(R (R (R Z996 u24 24) u28 28) u52 52),(R (R (R Z996 u24 24) u28 28) u52 52)⟩,Z2403,Z3824,(R (R (R Z5335 u29 29) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5565 u29 29) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R Z7424 u28 28) u80 80),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,(R u62 Z2792 62),Z4422⟩,⟨⟨(R u7 Z341 7),(R Z5960 u68 68),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1818,(R (R Z3259 u119 119) u128 128),Z4879⟩,⟨⟨(R u71 Z751 71),(R Z6300 u80 80),(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z2055 u56 56),Z3566,(R (R Z5223 u29 29) u93 93)⟩,⟨⟨(R u88 Z1103 88),(R (R Z6688 u104 104) u119 119),(R u88 Z1103 88),(R u88 Z1103 88)⟩,Z2463,Z3875,(R Z5391 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5591,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1598,(R Z7541 u104 104),Z1598,Z1598⟩,(R u121 Z2957 121),Z4686⟩,⟨⟨(R u106 Z481 106),(R Z6036 u75 75),(R u106 Z481 106),(R u106 Z481 106)⟩,Z1885,Z3359,(R Z5072 u84 84)⟩,⟨⟨(R u65 Z849 65),Z6392,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2260,Z3644,Z5254⟩,⟨⟨(R u71 Z1169 71),(R (R Z6801 u68 68) u104 104),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u121 Z2538 121),(R (R Z3996 u29 29) u93 93),(R (R Z5425 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5685,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u1 Z1668 1),(R Z7623 u104 104),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u121 Z3048 121),Z4779⟩,⟨⟨(R Z572 u28 28),Z6144,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1925,Z3422,(R (R (R Z5103 u29 29) u84 84) u93 93)⟩,⟨⟨(R Z915 u90 90),(R Z6476 u104 104),(R Z915 u90 90),(R Z915 u90 90)⟩,(R u106 Z2283 106),Z3756,Z5301⟩,⟨⟨(R (R Z1310 u28 28) u30 30),(R Z6961 u28 28),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R u116 Z2602 116),Z4232,Z5493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5534 u29 29) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1426,(R (R Z7249 u28 28) u75 75),Z1426,Z1426⟩,Z2735,(R (R Z4374 u29 29) u93 93)⟩,⟨⟨(R u71 Z327 71),Z5821,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u106 Z1755 106),(R u126 (R u121 Z3156 121) 126),(R (R Z4820 u29 29) u93 93)⟩,⟨⟨(R u7 Z707 7),Z6244,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u7 Z1995 7),Z3509,(R Z5197 u90 90)⟩,⟨⟨Z1046,(R Z6611 u104 104),Z1046,Z1046⟩,(R Z2423 u43 43),Z3854,(R Z5340 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5570 u29 29) u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1562,(R (R (R Z7448 u28 28) u80 80) u104 104),Z1562,Z1562⟩,Z2842,Z4506⟩,⟨⟨(R u1 Z389 1),(R Z5976 u68 68),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1825,Z3322,Z4900⟩,⟨⟨(R Z779 u14 14),(R Z6324 u80 80),(R Z779 u14 14),(R Z779 u14 14)⟩,(R (R u106 (R Z2186 u105 105) 106) u122 122),Z3609,(R (R Z5229 u29 29) u93 93)⟩,⟨⟨(R Z1127 u118 118),(R Z6740 u68 68),(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R Z2477 u64 64),Z3879,(R Z5398 u90 90)⟩⟩,⟨⟨⟨Z158,Z5601,Z158,Z158⟩,⟨(R Z1603 u93 93),(R Z7557 u104 104),(R Z1603 u93 93),(R Z1603 u93 93)⟩,(R (R u121 (R Z2964 u105 105) 121) u122 122),Z4730⟩,⟨⟨(R Z517 u43 43),Z6052,(R Z517 u43 43),(R Z517 u43 43)⟩,Z1895,Z3376,(R (R Z5077 u84 84) u90 90)⟩,⟨⟨(R u65 Z856 65),Z6416,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u107 (R u106 Z2269 106) 107),Z3651,Z5262⟩,⟨⟨(R u88 Z1222 88),(R (R Z6839 u28 28) u68 68),(R u88 Z1222 88),(R u88 Z1222 88)⟩,(R u121 Z2547 121),Z4026,(R (R Z5430 u29 29) u93 93)⟩⟩,⟨⟨⟨Z270,Z5701,Z270,Z270⟩,⟨(R u65 Z1689 65),(R Z7737 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 (R u107 Z3058 107) 121),(R Z4787 u90 90)⟩,⟨⟨(R (R (R Z597 u68 68) u75 75) u80 80),(R Z6172 u75 75),(R (R (R Z597 u68 68) u75 75) u80 80),(R (R (R Z597 u68 68) u75 75) u80 80)⟩,Z1937,Z3428,(R (R (R Z5109 u29 29) u84 84) u93 93)⟩,⟨⟨Z926,(R Z6536 u28 28),Z926,Z926⟩,Z2299,Z3762,Z5308⟩,⟨⟨Z1341,(R Z7049 u75 75),Z1341,Z1341⟩,(R Z2637 u52 52),(R (R (R Z4260 u29 29) u90 90) u93 93),Z5502⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5515 u29 29) u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1361,(R Z7097 u28 28),Z1361,Z1361⟩,(R u120 (R u116 Z2693 116) 120),(R Z4306 u90 90)⟩,⟨⟨Z296,Z5731,Z296,Z296⟩,⟨(R u65 Z1704 65),(R (R Z7759 u28 28) u104 104),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),Z4801⟩,⟨⟨(R Z625 u29 29),(R (R Z6196 u28 28) u75 75),(R Z625 u29 29),(R Z625 u29 29)⟩,(R (R (R Z1974 u104 104) u110 110) u118 118),Z3469,(R Z5121 u84 84)⟩,⟨⟨Z961,(R Z6560 u28 28),Z961,Z961⟩,(R (R Z2344 u105 105) u110 110),Z3780,(R Z5326 u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5540 u29 29) u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z7267 u75 75) u104 104),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R (R Z2769 u118 118) u119 119),(R (R Z4404 u29 29) u93 93)⟩,⟨⟨(R u71 Z332 71),Z5837,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1787 u43 43),(R (R u126 (R (R (R Z3210 u110 110) u118 118) u122 122) 126) u128 128),Z4832⟩,⟨⟨(R u7 Z719 7),Z6268,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u71 Z2021 71),Z3521,(R Z5207 u90 90)⟩,⟨⟨(R Z1073 u93 93),Z6644,(R Z1073 u93 93),(R Z1073 u93 93)⟩,(R u107 Z2444 107),Z3862,(R Z5356 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5576 u29 29) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1579 u29 29),(R Z7470 u80 80),(R Z1579 u29 29),(R Z1579 u29 29)⟩,(R u57 Z2942 57),Z4534⟩,⟨⟨(R u65 Z430 65),(R Z6000 u68 68),(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1839 u52 52),Z3337,(R Z5062 u84 84)⟩,⟨⟨(R u1 Z814 1),(R (R Z6348 u80 80) u119 119),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u107 (R Z2236 u105 105) 107),Z3616,Z5235⟩,⟨⟨(R u7 Z1146 7),(R Z6772 u68 68),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),Z3895,(R Z5411 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5633,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R Z7592 u28 28) u104 104),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,(R u57 Z3019 57),(R Z4768 u90 90)⟩,⟨⟨Z548,Z6092,Z548,Z548⟩,Z1914,Z3385,(R (R (R Z5088 u29 29) u84 84) u93 93)⟩,⟨⟨Z877,Z6440,Z877,Z877⟩,(R u107 Z2274 107),Z3677,Z5286⟩,⟨⟨Z1235,(R (R (R Z6847 u28 28) u68 68) u119 119),Z1235,Z1235⟩,Z2570,(R Z4146 u84 84),Z5453⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5524 u29 29) u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1372,Z7145,Z1372,Z1372⟩,(R u120 (R u116 Z2698 116) 120),Z4322⟩,⟨⟨(R u71 Z319 71),Z5737,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1734 u42 42),(R Z7803 u104 104),(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R (R Z3120 u122 122) u128 128),Z4807⟩,⟨⟨(R u78 Z684 78),(R Z6212 u75 75),(R u78 Z684 78),(R u78 Z684 78)⟩,(R u7 Z1981 7),Z3473,(R Z5172 u84 84)⟩,⟨⟨(R Z968 u84 84),Z6580,(R Z968 u84 84),(R Z968 u84 84)⟩,(R u62 Z2356 62),Z3803,(R (R (R Z5332 u29 29) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5561 u29 29) u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z7322 u28 28),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,(R u62 Z2781 62),(R (R Z4414 u29 29) u93 93)⟩,⟨⟨(R u7 Z336 7),Z5898,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u107 Z1799 107),(R Z3233 u64 64),Z4847⟩,⟨⟨(R u7 Z725 7),Z6284,(R u7 Z725 7),(R u7 Z725 7)⟩,Z2048,Z3531,Z5217⟩,⟨⟨Z1082,Z6664,Z1082,Z1082⟩,Z2455,Z3868,(R Z5362 u90 90)⟩⟩,⟨⟨⟨Z88,(R (R Z5582 u29 29) u93 93),Z88,Z88⟩,⟨Z1588,(R Z7524 u28 28),Z1588,Z1588⟩,(R u57 Z2948 57),Z4624⟩,⟨⟨(R u106 Z470 106),(R Z6016 u68 68),(R u106 Z470 106),(R u106 Z470 106)⟩,(R u116 Z1858 116),Z3353,(R Z5068 u84 84)⟩,⟨⟨(R u65 Z843 65),Z6376,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u107 (R (R Z2241 u75 75) u105 105) 107),Z3633,Z5241⟩,⟨⟨(R u88 (R u71 Z1161 71) 88),(R (R Z6789 u68 68) u80 80),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,(R u57 Z2512 57),(R Z3986 u90 90),(R (R Z5420 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5648,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z7607 u104 104),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R u57 Z3031 57),Z4773⟩,⟨⟨Z557,Z6120,Z557,Z557⟩,Z1922,Z3412,(R Z5096 u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6464,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u107 Z2278 107),Z3696,Z5294⟩,⟨⟨(R u121 Z1277 121),(R (R Z6868 u68 68) u119 119),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2585,Z4206,Z5488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5528 u29 29) u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1391 u75 75),(R (R (R Z7192 u28 28) u75 75) u80 80),(R Z1391 u75 75),(R Z1391 u75 75)⟩,(R u116 (R Z2716 u84 84) 116),Z4362⟩,⟨⟨(R u71 Z324 71),Z5748,(R u71 Z324 71),(R u71 Z324 71)⟩,(R u106 Z1746 106),(R u62 (R u57 Z3130 57) 62),(R (R Z4815 u29 29) u93 93)⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),(R (R Z6232 u75 75) u119 119),(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,(R u7 Z1990 7),Z3501,(R (R (R Z5194 u29 29) u90 90) u93 93)⟩,⟨⟨Z1023,(R Z6600 u119 119),Z1023,Z1023⟩,Z2404,Z3830,(R (R (R Z5336 u29 29) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5566 u29 29) u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1553,(R (R Z7444 u28 28) u80 80),Z1553,Z1553⟩,Z2836,Z4426⟩,⟨⟨(R u7 Z343 7),(R (R Z5964 u68 68) u75 75),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1819,(R Z3260 u128 128),Z4883⟩,⟨⟨(R (R Z754 u75 75) u80 80),(R Z6304 u80 80),(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,(R u106 Z2177 106),Z3568,(R (R Z5224 u29 29) u93 93)⟩,⟨⟨(R u88 Z1105 88),(R Z6700 u119 119),(R u88 Z1105 88),(R u88 Z1105 88)⟩,Z2467,Z3876,(R Z5392 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5592,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1600 u93 93),Z7542,(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u121 Z2958 121),Z4706⟩,⟨⟨(R u106 (R u78 Z484 78) 106),Z6040,(R u106 (R u78 Z484 78) 106),(R u106 (R u78 Z484 78) 106)⟩,Z1888,Z3372,(R (R (R (R Z5074 u29 29) u84 84) u90 90) u93 93)⟩,⟨⟨(R u65 Z851 65),(R Z6400 u119 119),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2261,Z3645,Z5256⟩,⟨⟨(R u71 Z1172 71),(R Z6802 u68 68),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u121 Z2541 121),Z3998,(R (R Z5426 u29 29) u93 93)⟩⟩,⟨⟨⟨Z247,Z5687,Z247,Z247⟩,⟨(R u1 Z1672 1),Z7669,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z3055 121),Z4783⟩,⟨⟨Z588,Z6148,Z588,Z588⟩,Z1928,Z3424,(R (R (R Z5104 u29 29) u84 84) u93 93)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6480,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u106 Z2284 106),Z3757,Z5302⟩,⟨⟨(R (R Z1311 u28 28) u30 30),(R (R Z7043 u28 28) u75 75),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R (R Z2611 u118 118) u122 122),Z4240,Z5495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5535 u29 29) u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1427,(R (R Z7250 u28 28) u75 75),Z1427,Z1427⟩,Z2740,(R (R Z4380 u29 29) u93 93)⟩,⟨⟨(R u71 Z328 71),Z5822,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u106 Z1756 106),(R u62 Z3181 62),(R (R Z4821 u29 29) u93 93)⟩,⟨⟨(R u7 Z710 7),Z6248,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u7 Z1996 7),Z3510,(R Z5200 u90 90)⟩,⟨⟨(R Z1049 u29 29),(R Z6612 u104 104),(R Z1049 u29 29),(R Z1049 u29 29)⟩,(R u107 Z2428 107),Z3858,(R Z5345 u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5571 u29 29) u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1563,(R (R Z7449 u28 28) u80 80),Z1563,Z1563⟩,(R Z2850 u56 56),Z4510⟩,⟨⟨(R u1 Z392 1),(R Z5980 u68 68),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1827,Z3323,Z4903⟩,⟨⟨(R Z780 u14 14),(R Z6328 u80 80),(R Z780 u14 14),(R Z780 u14 14)⟩,(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),Z3610,(R (R Z5230 u29 29) u93 93)⟩,⟨⟨Z1129,(R Z6741 u68 68),Z1129,Z1129⟩,(R Z2479 u64 64),Z3880,(R Z5402 u90 90)⟩⟩,⟨⟨⟨Z161,Z5604,Z161,Z161⟩,⟨(R Z1605 u93 93),(R Z7588 u28 28),(R Z1605 u93 93),(R Z1605 u93 93)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4751 u84 84)⟩,⟨⟨(R Z518 u43 43),Z6056,(R Z518 u43 43),(R Z518 u43 43)⟩,Z1897,Z3378,(R (R Z5080 u84 84) u90 90)⟩,⟨⟨Z864,Z6420,Z864,Z864⟩,(R u107 (R u106 Z2270 106) 107),Z3656,Z5264⟩,⟨⟨(R u120 (R u88 Z1223 88) 120),(R (R Z6840 u28 28) u68 68),(R u120 (R u88 Z1223 88) 120),(R u120 (R u88 Z1223 88) 120)⟩,(R u121 Z2548 121),Z4030,Z5437⟩⟩,⟨⟨⟨(R u78 Z288 78),Z5707,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u65 Z1692 65),(R Z7741 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z3059 121),(R Z4788 u90 90)⟩,⟨⟨Z599,(R (R Z6176 u75 75) u80 80),Z599,Z599⟩,Z1945,Z3430,(R (R (R Z5110 u29 29) u84 84) u93 93)⟩,⟨⟨Z938,(R Z6544 u28 28),Z938,Z938⟩,Z2308,Z3763,Z5309⟩,⟨⟨Z1352,(R Z7050 u75 75),Z1352,Z1352⟩,(R u116 Z2642 116),(R Z4266 u90 90),(R (R Z5509 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5516 u29 29) u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1364 u28 28),(R Z7102 u104 104),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u116 Z2694 116),(R Z4308 u90 90)⟩,⟨⟨(R u7 Z309 7),Z5732,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1706 u105 105),Z7778,(R Z1706 u105 105),(R Z1706 u105 105)⟩,(R (R Z3094 u28 28) u64 64),Z4802⟩,⟨⟨(R u78 Z632 78),(R Z6200 u75 75),(R u78 Z632 78),(R u78 Z632 78)⟩,(R (R Z1975 u110 110) u118 118),Z3470,(R Z5134 u84 84)⟩,⟨⟨(R Z964 u84 84),(R (R Z6568 u28 28) u119 119),(R Z964 u84 84),(R Z964 u84 84)⟩,(R (R Z2346 u105 105) u110 110),Z3783,(R (R (R Z5327 u29 29) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5541 u29 29) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1443 u90 90),(R (R Z7273 u75 75) u104 104),(R Z1443 u90 90),(R Z1443 u90 90)⟩,(R Z2771 u119 119),(R (R Z4405 u29 29) u93 93)⟩,⟨⟨(R u71 Z333 71),Z5842,(R u71 Z333 71),(R u71 Z333 71)⟩,Z1788,Z3211,Z4842⟩,⟨⟨(R u7 Z720 7),Z6272,(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R Z2024 u104 104) u119 119),Z3522,(R (R Z5208 u29 29) u93 93)⟩,⟨⟨(R Z1074 u93 93),(R Z6652 u119 119),(R Z1074 u93 93),(R Z1074 u93 93)⟩,(R u107 Z2446 107),Z3863,(R Z5357 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5577 u29 29) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1584,(R (R Z7479 u80 80) u104 104),Z1584,Z1584⟩,(R u57 Z2944 57),Z4540⟩,⟨⟨(R (R Z436 u75 75) u105 105),(R Z6004 u68 68),(R (R Z436 u75 75) u105 105),(R (R Z436 u75 75) u105 105)⟩,(R Z1844 u52 52),Z3341,(R Z5065 u84 84)⟩,⟨⟨(R u1 Z817 1),Z6356,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u107 (R (R Z2237 u75 75) u105 105) 107),Z3619,Z5236⟩,⟨⟨(R u7 Z1148 7),(R (R (R Z6783 u28 28) u68 68) u80 80),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R Z3903 u84 84),(R Z5417 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5634,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u88 Z1634 88),(R Z7593 u28 28),(R u88 Z1634 88),(R u88 Z1634 88)⟩,(R u57 Z3020 57),(R (R Z4770 u29 29) u93 93)⟩,⟨⟨Z551,(R Z6104 u75 75),Z551,Z551⟩,Z1919,Z3386,(R Z5090 u84 84)⟩,⟨⟨Z879,(R Z6448 u119 119),Z879,Z879⟩,(R u107 Z2275 107),Z3689,Z5288⟩,⟨⟨(R u57 Z1239 57),(R Z6863 u68 68),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2581 u52 52),(R Z4182 u84 84),Z5460⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5525 u29 29) u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1388 u75 75),(R Z7147 u104 104),(R Z1388 u75 75),(R Z1388 u75 75)⟩,(R u120 (R u116 Z2703 116) 120),Z4326⟩,⟨⟨(R u71 Z320 71),Z5739,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1738 u42 42),(R Z7808 u104 104),(R Z1738 u42 42),(R Z1738 u42 42)⟩,Z3124,Z4809⟩,⟨⟨(R u78 Z695 78),(R (R Z6216 u75 75) u104 104),(R u78 Z695 78),(R u78 Z695 78)⟩,(R u7 Z1984 7),Z3475,(R Z5181 u84 84)⟩,⟨⟨Z973,(R Z6584 u104 104),Z973,Z973⟩,(R u62 Z2362 62),Z3805,(R (R (R Z5333 u29 29) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5562 u29 29) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u126 Z1541 126),(R Z7407 u80 80),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u62 Z2789 62),(R (R Z4416 u29 29) u93 93)⟩,⟨⟨(R u7 Z338 7),Z5930,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u107 Z1805 107),(R Z3234 u64 64),Z4848⟩,⟨⟨(R u71 Z745 71),(R Z6292 u119 119),(R u71 Z745 71),(R u71 Z745 71)⟩,Z2052,Z3563,Z5218⟩,⟨⟨(R (R Z1098 u24 24) u30 30),(R Z6672 u119 119),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,Z2458,Z3873,(R Z5366 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5583 u29 29) u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1589,(R (R Z7526 u28 28) u104 104),Z1589,Z1589⟩,(R u121 Z2954 121),Z4668⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z6020 u68 68),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,Z1871,Z3355,(R Z5069 u84 84)⟩,⟨⟨(R u65 Z845 65),Z6380,(R u65 Z845 65),(R u65 Z845 65)⟩,Z2242,Z3641,Z5242⟩,⟨⟨(R u88 (R u71 Z1163 71) 88),(R (R Z6796 u28 28) u68 68),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,(R u57 Z2518 57),Z3990,(R (R Z5423 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5657,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1659,(R Z7613 u104 104),Z1659,Z1659⟩,(R u121 Z3045 121),Z4776⟩,⟨⟨Z559,Z6124,Z559,Z559⟩,Z1923,Z3415,(R Z5101 u84 84)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6468,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u106 Z2279 106),Z3729,Z5297⟩,⟨⟨(R (R Z1282 u90 90) u93 93),(R (R Z6874 u68 68) u104 104),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,(R Z2586 u52 52),Z4212,Z5489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5530 u29 29) u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1392 u75 75),(R (R Z7195 u75 75) u80 80),(R Z1392 u75 75),(R Z1392 u75 75)⟩,Z2723,Z4364⟩,⟨⟨(R u71 Z325 71),Z5749,(R u71 Z325 71),(R u71 Z325 71)⟩,(R u106 Z1749 106),(R u126 (R u121 Z3151 121) 126),(R (R Z4818 u29 29) u93 93)⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),(R Z6236 u80 80),(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,(R u7 Z1992 7),Z3503,(R Z5195 u90 90)⟩,⟨⟨Z1027,Z6604,Z1027,Z1027⟩,Z2411,Z3833,(R (R (R Z5338 u29 29) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5567 u29 29) u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1558,(R (R Z7445 u28 28) u80 80),Z1558,Z1558⟩,Z2837,Z4490⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R Z5968 u68 68),(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,Z1822,Z3318,Z4885⟩,⟨⟨Z775,(R (R Z6312 u28 28) u80 80),Z775,Z775⟩,(R (R (R u106 (R Z2183 u105 105) 106) u110 110) u122 122),Z3570,(R (R Z5227 u29 29) u93 93)⟩,⟨⟨Z1108,(R Z6708 u119 119),Z1108,Z1108⟩,Z2472,Z3877,(R Z5396 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5593,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1601 u93 93),(R Z7547 u104 104),(R Z1601 u93 93),(R Z1601 u93 93)⟩,(R u121 Z2960 121),Z4707⟩,⟨⟨Z514,(R Z6044 u80 80),Z514,Z514⟩,Z1893,Z3373,(R (R Z5075 u84 84) u90 90)⟩,⟨⟨(R u65 Z853 65),Z6404,(R u65 Z853 65),(R u65 Z853 65)⟩,Z2262,Z3647,Z5257⟩,⟨⟨(R u120 (R u88 Z1212 88) 120),(R (R Z6808 u28 28) u68 68),(R u120 (R u88 Z1212 88) 120),(R u120 (R u88 Z1212 88) 120)⟩,(R u121 Z2542 121),Z4006,(R (R Z5427 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z268 u14 14),Z5694,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u1 Z1674 1),(R Z7734 u28 28),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u121 (R u107 Z3056 107) 121),(R Z4784 u90 90)⟩,⟨⟨(R (R (R Z593 u68 68) u75 75) u80 80),Z6160,(R (R (R Z593 u68 68) u75 75) u80 80),(R (R (R Z593 u68 68) u75 75) u80 80)⟩,Z1935,Z3425,(R (R (R Z5107 u29 29) u84 84) u93 93)⟩,⟨⟨Z917,Z6484,Z917,Z917⟩,Z2295,Z3759,Z5303⟩,⟨⟨(R Z1312 u28 28),(R Z7046 u75 75),(R Z1312 u28 28),(R Z1312 u28 28)⟩,Z2613,Z4248,Z5498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5536 u29 29) u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1430,(R (R (R Z7252 u28 28) u75 75) u104 104),Z1430,Z1430⟩,Z2744,(R (R Z4394 u29 29) u93 93)⟩,⟨⟨(R u71 Z329 71),Z5828,(R u71 Z329 71),(R u71 Z329 71)⟩,(R u106 Z1758 106),(R u62 Z3191 62),(R (R Z4822 u29 29) u93 93)⟩,⟨⟨(R u7 Z713 7),(R Z6256 u28 28),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u7 Z1997 7),Z3512,(R Z5201 u90 90)⟩,⟨⟨Z1056,(R Z6628 u119 119),Z1056,Z1056⟩,Z2430,Z3859,(R Z5346 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5572 u29 29) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1574 u29 29),(R Z7461 u80 80),(R Z1574 u29 29),(R Z1574 u29 29)⟩,(R u57 Z2938 57),Z4524⟩,⟨⟨(R u1 Z396 1),(R Z5984 u68 68),(R u1 Z396 1),(R u1 Z396 1)⟩,Z1829,Z3326,(R (R (R Z5059 u29 29) u84 84) u93 93)⟩,⟨⟨(R Z782 u14 14),(R (R Z6332 u80 80) u104 104),(R Z782 u14 14),(R Z782 u14 14)⟩,(R (R (R u106 Z2188 106) u110 110) u122 122),Z3611,(R (R Z5231 u29 29) u93 93)⟩,⟨⟨(R u7 Z1141 7),(R (R Z6743 u68 68) u104 104),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2480 u64 64),Z3881,(R Z5403 u90 90)⟩⟩,⟨⟨⟨Z162,Z5606,Z162,Z162⟩,⟨Z1606,(R Z7589 u28 28),Z1606,Z1606⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4752 u84 84) u90 90)⟩,⟨⟨(R Z519 u43 43),Z6068,(R Z519 u43 43),(R Z519 u43 43)⟩,Z1902,Z3380,(R (R Z5081 u84 84) u90 90)⟩,⟨⟨Z866,Z6424,Z866,Z866⟩,(R u107 (R u106 Z2271 106) 107),Z3658,Z5266⟩,⟨⟨(R u120 (R u88 Z1224 88) 120),(R (R Z6841 u28 28) u68 68),(R u120 (R u88 Z1224 88) 120),(R u120 (R u88 Z1224 88) 120)⟩,(R u121 Z2550 121),Z4034,Z5447⟩⟩,⟨⟨⟨(R u78 Z290 78),Z5727,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u65 Z1695 65),(R (R Z7743 u28 28) u104 104),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 (R u107 Z3060 107) 121),(R Z4792 u90 90)⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z6180 u75 75),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,Z1957,Z3437,(R (R (R Z5111 u29 29) u84 84) u93 93)⟩,⟨⟨Z940,(R Z6548 u28 28),Z940,Z940⟩,Z2310,Z3775,Z5312⟩,⟨⟨Z1355,(R (R Z7072 u28 28) u80 80),Z1355,Z1355⟩,(R u116 Z2647 116),(R Z4270 u90 90),(R (R Z5510 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5517 u29 29) u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1365 u28 28),(R Z7130 u28 28),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u116 Z2695 116),(R Z4310 u90 90)⟩,⟨⟨(R u7 Z317 7),Z5734,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1712,(R Z7798 u104 104),Z1712,Z1712⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),Z4805⟩,⟨⟨(R Z651 u93 93),(R Z6204 u75 75),(R Z651 u93 93),(R Z651 u93 93)⟩,(R (R (R Z1976 u104 104) u110 110) u118 118),Z3471,(R Z5142 u84 84)⟩,⟨⟨(R Z966 u84 84),Z6572,(R Z966 u84 84),(R Z966 u84 84)⟩,(R Z2347 u105 105),Z3789,(R (R (R Z5328 u29 29) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5559 u29 29) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z7274 u75 75),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,(R u62 Z2777 62),(R (R Z4407 u29 29) u93 93)⟩,⟨⟨Z334,Z5856,Z334,Z334⟩,(R Z1790 u43 43),Z3231,Z4843⟩,⟨⟨(R u7 Z722 7),(R Z6276 u104 104),(R u7 Z722 7),(R u7 Z722 7)⟩,Z2035,Z3524,Z5210⟩,⟨⟨(R Z1075 u93 93),(R Z6656 u104 104),(R Z1075 u93 93),(R Z1075 u93 93)⟩,Z2451,Z3864,(R Z5358 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5579 u29 29) u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1585,Z7497,Z1585,Z1585⟩,(R u57 Z2946 57),Z4546⟩,⟨⟨Z440,(R Z6008 u68 68),Z440,Z440⟩,(R u116 Z1847 116),Z3351,(R Z5066 u84 84)⟩,⟨⟨(R u1 Z823 1),(R Z6364 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u107 (R (R Z2238 u75 75) u105 105) 107),Z3620,Z5239⟩,⟨⟨(R u7 Z1149 7),(R (R Z6786 u68 68) u80 80),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2507,Z3915,(R (R Z5418 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5636,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u88 Z1637 88),(R Z7594 u28 28),(R u88 Z1637 88),(R u88 Z1637 88)⟩,(R u57 Z3022 57),Z4771⟩,⟨⟨Z553,Z6108,Z553,Z553⟩,Z1920,Z3388,(R Z5091 u84 84)⟩,⟨⟨Z882,(R Z6456 u28 28),Z882,Z882⟩,(R u107 Z2276 107),Z3691,Z5292⟩,⟨⟨(R u57 Z1245 57),(R Z6865 u68 68),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R Z2582 u52 52),(R Z4184 u84 84),Z5484⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5526 u29 29) u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1389,(R Z7153 u104 104),Z1389,Z1389⟩,(R u120 (R u116 Z2704 116) 120),Z4346⟩,⟨⟨(R u71 Z321 71),Z5741,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u106 Z1740 106),(R Z7823 u104 104),(R u106 Z1740 106),(R u106 Z1740 106)⟩,(R u62 (R u57 Z3125 57) 62),(R (R Z4813 u29 29) u93 93)⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),(R Z6220 u75 75),(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,(R u7 Z1986 7),Z3489,(R Z5182 u84 84)⟩,⟨⟨(R (R (R Z992 u24 24) u28 28) u52 52),Z6588,(R (R (R Z992 u24 24) u28 28) u52 52),(R (R (R Z992 u24 24) u28 28) u52 52)⟩,Z2401,Z3823,(R (R (R Z5334 u29 29) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5564 u29 29) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R (R Z7413 u28 28) u80 80),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,(R u62 Z2790 62),(R (R Z4418 u29 29) u93 93)⟩,⟨⟨(R u7 Z339 7),(R Z5956 u68 68),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1814,(R (R Z3258 u119 119) u128 128),Z4853⟩,⟨⟨(R u71 Z746 71),(R Z6296 u80 80),(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z2053 u56 56),Z3564,(R (R Z5222 u29 29) u93 93)⟩,⟨⟨(R (R Z1102 u24 24) u30 30),(R Z6680 u104 104),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,Z2459,Z3874,(R Z5372 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5586 u29 29) u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1597,(R (R Z7530 u28 28) u119 119),Z1597,Z1597⟩,(R u121 Z2955 121),Z4674⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R (R Z6028 u68 68) u119 119),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,Z1879,Z3357,(R Z5071 u84 84)⟩,⟨⟨(R u65 Z847 65),(R Z6384 u104 104),(R u65 Z847 65),(R u65 Z847 65)⟩,Z2259,Z3642,Z5251⟩,⟨⟨(R u71 Z1167 71),(R Z6799 u68 68),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u121 Z2535 121),(R (R Z3994 u29 29) u93 93),(R (R Z5424 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5659,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u1 Z1663 1),Z7614,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 (R u107 Z3047 107) 121),Z4778⟩,⟨⟨Z564,Z6136,Z564,Z564⟩,Z1924,Z3417,(R (R (R Z5102 u29 29) u84 84) u93 93)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6472,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u106 Z2281 106),Z3753,Z5299⟩,⟨⟨Z1296,(R (R Z6936 u28 28) u80 80),Z1296,Z1296⟩,(R u116 Z2589 116),Z4224,Z5490⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5531 u29 29) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1393 u75 75),(R (R Z7217 u28 28) u75 75),(R Z1393 u75 75),(R Z1393 u75 75)⟩,Z2732,(R (R Z4370 u29 29) u93 93)⟩,⟨⟨(R u71 Z326 71),Z5752,(R u71 Z326 71),(R u71 Z326 71)⟩,(R u106 Z1752 106),(R u126 (R u121 Z3155 121) 126),(R (R Z4819 u29 29) u93 93)⟩,⟨⟨Z705,Z6240,Z705,Z705⟩,(R u7 Z1993 7),Z3505,(R Z5196 u90 90)⟩,⟨⟨(R Z1044 u29 29),(R Z6609 u104 104),(R Z1044 u29 29),(R Z1044 u29 29)⟩,Z2415,Z3835,(R (R (R Z5339 u29 29) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5568 u29 29) u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1560,(R (R Z7446 u28 28) u80 80),Z1560,Z1560⟩,Z2839,Z4494⟩,⟨⟨Z387,(R (R Z5972 u68 68) u80 80),Z387,Z387⟩,Z1823,Z3319,Z4893⟩,⟨⟨Z777,(R Z6316 u80 80),Z777,Z777⟩,(R (R (R u106 (R Z2185 u105 105) 106) u110 110) u122 122),Z3572,(R (R Z5228 u29 29) u93 93)⟩,⟨⟨(R u88 Z1114 88),(R (R Z6738 u28 28) u68 68),(R u88 Z1114 88),(R u88 Z1114 88)⟩,(R Z2475 u64 64),Z3878,(R Z5397 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5600,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1602 u93 93),Z7548,(R Z1602 u93 93),(R Z1602 u93 93)⟩,(R u121 Z2962 121),Z4719⟩,⟨⟨(R Z515 u43 43),Z6048,(R Z515 u43 43),(R Z515 u43 43)⟩,Z1894,Z3375,(R (R Z5076 u84 84) u90 90)⟩,⟨⟨(R u65 Z854 65),(R Z6412 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R Z2264 u42 42) u43 43),Z3649,Z5261⟩,⟨⟨(R u120 (R u88 Z1217 88) 120),(R Z6811 u68 68),(R u120 (R u88 Z1217 88) 120),(R u120 (R u88 Z1217 88) 120)⟩,(R u121 Z2544 121),Z4022,(R (R Z5429 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z269 u14 14),Z5696,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u1 Z1675 1),(R (R Z7736 u28 28) u104 104),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u121 Z3057 121),(R (R (R Z4785 u29 29) u90 90) u93 93)⟩,⟨⟨(R (R (R Z594 u68 68) u75 75) u80 80),(R Z6168 u119 119),(R (R (R Z594 u68 68) u75 75) u80 80),(R (R (R Z594 u68 68) u75 75) u80 80)⟩,Z1936,Z3427,(R (R (R Z5108 u29 29) u84 84) u93 93)⟩,⟨⟨Z922,(R Z6492 u119 119),Z922,Z922⟩,Z2297,Z3760,Z5306⟩,⟨⟨(R (R Z1314 u28 28) u30 30),(R (R Z7048 u75 75) u104 104),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,Z2632,(R Z4254 u90 90),Z5499⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5537 u29 29) u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1439,(R (R Z7253 u28 28) u75 75),Z1439,Z1439⟩,(R (R Z2766 u118 118) u119 119),(R (R Z4396 u29 29) u93 93)⟩,⟨⟨(R u71 Z330 71),Z5833,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1761,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z4824 u29 29) u93 93)⟩,⟨⟨(R u7 Z714 7),Z6260,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u71 Z2016 71),Z3515,(R Z5203 u90 90)⟩,⟨⟨(R Z1070 u93 93),Z6632,(R Z1070 u93 93),(R Z1070 u93 93)⟩,(R u107 Z2433 107),Z3860,(R Z5350 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5573 u29 29) u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1577 u29 29),(R (R Z7463 u80 80) u104 104),(R Z1577 u29 29),(R Z1577 u29 29)⟩,(R u57 Z2939 57),Z4528⟩,⟨⟨(R u1 Z398 1),(R (R Z5992 u28 28) u68 68),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1831,Z3328,(R Z5060 u84 84)⟩,⟨⟨Z783,(R Z6336 u80 80),Z783,Z783⟩,(R u107 Z2220 107),Z3613,(R (R Z5233 u29 29) u93 93)⟩,⟨⟨(R u7 Z1143 7),(R (R (R Z6754 u28 28) u68 68) u75 75),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R (R Z2501 u104 104) u110 110) u128 128),Z3883,(R Z5406 u90 90)⟩⟩,⟨⟨⟨Z163,Z5625,Z163,Z163⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z7590 u28 28),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,(R u62 (R u57 Z2972 57) 62),(R (R (R Z4754 u29 29) u84 84) u93 93)⟩,⟨⟨Z546,Z6076,Z546,Z546⟩,Z1903,Z3382,(R (R Z5086 u84 84) u90 90)⟩,⟨⟨Z873,Z6428,Z873,Z873⟩,(R u107 (R u106 Z2272 106) 107),Z3663,Z5267⟩,⟨⟨(R u120 (R u88 Z1228 88) 120),(R (R (R Z6843 u28 28) u68 68) u104 104),(R u120 (R u88 Z1228 88) 120),(R u120 (R u88 Z1228 88) 120)⟩,(R u121 Z2551 121),Z4042,Z5448⟩⟩,⟨⟨⟨(R u78 Z291 78),Z5728,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u65 Z1698 65),(R (R Z7749 u28 28) u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z3071,(R Z4793 u90 90)⟩,⟨⟨(R Z621 u14 14),(R Z6184 u75 75),(R Z621 u14 14),(R Z621 u14 14)⟩,(R (R (R Z1971 u104 104) u110 110) u118 118),Z3443,(R (R (R Z5113 u29 29) u84 84) u93 93)⟩,⟨⟨Z943,(R (R Z6552 u28 28) u104 104),Z943,Z943⟩,Z2336,Z3776,(R (R (R Z5313 u29 29) u90 90) u93 93)⟩,⟨⟨Z1358,(R Z7075 u80 80),Z1358,Z1358⟩,(R u116 Z2649 116),(R Z4290 u90 90),(R (R Z5513 u29 29) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19784 ok19784)
