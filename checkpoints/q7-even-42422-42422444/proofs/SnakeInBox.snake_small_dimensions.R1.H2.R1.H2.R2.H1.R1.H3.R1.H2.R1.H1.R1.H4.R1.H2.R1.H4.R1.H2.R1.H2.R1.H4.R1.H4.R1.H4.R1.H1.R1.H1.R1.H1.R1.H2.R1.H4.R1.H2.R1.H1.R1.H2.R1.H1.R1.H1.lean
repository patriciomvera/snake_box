import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s32194 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 123158725222496) (lf 90117) (lf 90117)) (node (lf 59926672416811) (lf 16643981364) (lf 59926672416811) (lf 59926672416811)) (node (lf 14295916691) (lf 1103458883646619656) (lf 14295916691) (lf 14295916691)) (node (lf 2039929) (lf 855785093665898508) (lf 2039929) (lf 2039929))) (node (node (lf 1269899) (lf 1144024266716463128) (lf 1269899) (lf 1269899)) (node (lf 29140480991253) (lf 954873084379824182) (lf 29140480991253) (lf 29140480991253)) (node (lf 52233044189211) (lf 138001058529300) (lf 52233044189211) (lf 52233044189211)) (node (lf 3244301) (lf 8781623047872106397734) (lf 3244301) (lf 3244301))) (node (node (lf 10182836929063844724740) (lf 954868679756480552) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1153027620096901296) (lf 136354072559706) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 6913040483) (lf 1130522264732368932) (lf 6913040483) (lf 6913040483)) (lf 3260743)) (node (node (lf 10625756950164884619280) (lf 139649520484396) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1663051) (lf 1144040762612105318) (lf 1663051) (lf 1663051)) (node (lf 69826438291503) (lf 138003206307928) (lf 69826438291503) (lf 69826438291503)) (lf 3441021))) (node (node (node (lf 1597579) (lf 1143997876691861528) (lf 1597579) (lf 1597579)) (node (lf 846773498580123788) (lf 954875276826345524) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 102762974726248130400518164) (lf 1103486371437723656) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2105595) (lf 828759098794573850) (lf 2105595) (lf 2105595))) (node (node (lf 7527046280383705464964) (lf 1143997876692402200) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819292339) (lf 9371900852629469298742) (lf 12819292339) (lf 12819292339)) (node (lf 1126021967331803290) (lf 134702523695130) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3211553) (lf 8191327243009885143088) (lf 3211553) (lf 3211553))) (node (node (lf 18143619751945) (lf 1035944469373550632) (lf 18143619751945) (lf 18143619751945)) (node (lf 55531042021443) (lf 954873085050912832) (lf 55531042021443) (lf 55531042021443)) (node (lf 15369789637) (lf 1103490771497566246) (lf 15369789637) (lf 15369789637)) (lf 3490133)) (node (node (lf 12013887651) (lf 1144024268058640428) (lf 12013887651) (lf 12013887651)) (node (lf 1679437) (lf 1008918473831350348) (lf 1679437) (lf 1679437)) (node (lf 974947) (lf 1130534361105285182) (lf 974947) (lf 974947)) (lf 327691))) (node (node (node (lf 9463472261) (lf 1026904284635496472) (lf 9463472261) (lf 9463472261)) (node (lf 12819243183) (lf 1035947767908483124) (lf 12819243183) (lf 12819243183)) (node (lf 2023641) (lf 1130488178260787212) (lf 2023641) (lf 2023641)) (node (lf 9445881521099733975230) (lf 130854232637472) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1695919) (lf 426024) (lf 1695919) (lf 1695919)) (node (lf 1548461) (lf 126456722931776) (lf 1548461) (lf 1548461)) (node (lf 15101321435) (lf 134701985955872) (lf 15101321435) (lf 15101321435)) (node (lf 3309867) (lf 999910180299456586) (lf 3309867) (lf 3309867))) (node (node (lf 1270031589404983306) (lf 139646433312808) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 117111478853765) (lf 8412697187890150195264) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407143297191) (lf 1130511270018580522) (lf 131407143297191) (lf 131407143297191)) (lf 3514795)) (node (node (lf 1026915284114751620) (lf 981879283881033772) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112713499443340) (lf 8486529211176512684116) (lf 112713499443340) (lf 112713499443340)) (node (lf 2023635) (lf 138002265931850) (lf 2023635) (lf 2023635)) (lf 125351036878859))) (node (node (node (lf 79790579942186610048679940) (lf 116558433779736) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11215908654132547092496) (lf 105565330604086) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 14564368585) (lf 134699570298892) (lf 14564368585) (lf 14564368585)) (node (lf 3252619) (lf 1071957877390688292) (lf 3252619) (lf 3252619))) (node (node (lf 96766755176584) (lf 1008906378532012072) (lf 96766755176584) (lf 96766755176584)) (node (lf 864796144030826654) (lf 125358016593996) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332690051161) (lf 1103475378200330276) (lf 53332690051161) (lf 53332690051161)) (lf 3211583)) (node (node (lf 12617678988) (lf 7822239236948668891180) (lf 12617678988) (lf 12617678988)) (node (lf 13490512067) (lf 1144026468960944204) (lf 13490512067) (lf 13490512067)) (node (lf 58830516477995) (lf 138000521101360) (lf 58830516477995) (lf 58830516477995)) (lf 3482023)) (node (node (lf 26940786647049) (lf 12214255668) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966972615) (lf 1026943867457142880) (lf 14966972615) (lf 14966972615)) (node (lf 2023543) (lf 972878683709308936) (lf 2023543) (lf 2023543)) (lf 15033524320)))) (node (node (node (node (lf 286731) (lf 1144026463994478603) (lf 286731) (lf 286731)) (node (lf 59926672416805) (lf 954868679756480564) (lf 59926672416805) (lf 59926672416805)) (node (lf 14698569923) (lf 1130488177992351752) (lf 14698569923) (lf 14698569923)) (node (lf 206716307144792) (lf 855785094202769428) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 9887652990688889487364) (lf 918817893981454360) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1387172460461588500) (lf 1117002670965456950) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 52232909905947) (lf 137998642053140) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211535) (lf 855785095679164458) (lf 3211535) (lf 3211535))) (node (node (lf 14295441557) (lf 1116998268757737512) (lf 14295441557) (lf 14295441557)) (node (lf 5570601027) (lf 15033253984) (lf 5570601027) (lf 5570601027)) (node (lf 15369789603) (lf 1130534359360454692) (lf 15369789603) (lf 15369789603)) (lf 3195211)) (node (node (lf 1335331) (lf 8043645201829859950636) (lf 1335331) (lf 1335331)) (node (lf 99739700883462732043010058) (lf 8043735291414593568844) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911055) (lf 138004682702958) (lf 16040911055) (lf 16040911055)) (lf 3359103))) (node (node (node (lf 873787397950750852) (lf 900814493674995736) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 3288719403) (lf 1035940071326974004) (lf 3288719403) (lf 3288719403)) (node (lf 119311307415701) (lf 1103490769484300296) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007229) (lf 999900282681540634) (lf 2007229) (lf 2007229))) (node (node (lf 385055) (lf 864785690750451752) (lf 385055) (lf 385055)) (node (lf 106115288719513) (lf 9150593966940080570422) (lf 106115288719513) (lf 106115288719513)) (node (lf 6241869909) (lf 1130512368456482842) (lf 6241869909) (lf 6241869909)) (node (lf 3227941) (lf 909831590682116158) (lf 3227941) (lf 3227941))) (node (node (lf 10268876937) (lf 1026940568519524392) (lf 10268876937) (lf 10268876937)) (node (lf 11953940561512599404548) (lf 1117002671636545600) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1892455) (lf 137999850012710) (lf 1892455) (lf 1892455)) (lf 3359067)) (node (node (lf 55528894275619) (lf 8412634126500250615852) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535388921869) (lf 9150611993433217990732) (lf 44535388921869) (lf 44535388921869)) (node (lf 1007667) (lf 138001863278660) (lf 1007667) (lf 1007667)) (lf 136348770959400))) (node (node (node (lf 10000375941) (lf 900819991233216536) (lf 10000375941) (lf 10000375941)) (node (lf 16040452267) (lf 1026943867054456884) (lf 16040452267) (lf 16040452267)) (node (lf 16577716423) (lf 1130493675819008012) (lf 16577716423) (lf 16577716423)) (node (lf 17249067233) (lf 999903577189629984) (lf 17249067233) (lf 17249067233))) (node (node (lf 2214731789) (lf 116553870114856) (lf 2214731789) (lf 2214731789)) (node (lf 69823350956063) (lf 13691846732) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101321375) (lf 138001460477984) (lf 15101321375) (lf 15101321375)) (node (lf 3178801) (lf 999917876880851032) (lf 3178801) (lf 3178801))) (node (node (lf 10671579283) (lf 864785690750517292) (lf 10671579283) (lf 10671579283)) (node (lf 125908377182341) (lf 8486511185782886891584) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504023753) (lf 1130522265135022122) (lf 15504023753) (lf 15504023753)) (lf 3457381)) (node (node (lf 88858040197222780681601030) (lf 1008900881645305900) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436465223) (lf 9371981933915436531796) (lf 5436465223) (lf 5436465223)) (node (lf 2056371) (lf 134705073340496) (lf 2056371) (lf 2056371)) (lf 139646432870411))) (node (node (node (lf 110511187435657) (lf 136349643374616) (lf 110511187435657) (lf 110511187435657)) (node (lf 106114751766673) (lf 119858981978166) (lf 106114751766673) (lf 106114751766673)) (node (lf 16711950553) (lf 1130525561656688652) (lf 16711950553) (lf 16711950553)) (node (lf 3318163) (lf 828755801064947750) (lf 3318163) (lf 3318163))) (node (node (lf 3422773267) (lf 1638440) (lf 3422773267) (lf 3422773267)) (node (lf 1144019320927797406) (lf 139651667968076) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 53332689952801) (lf 134702523777060) (lf 53332689952801) (lf 53332689952801)) (lf 3350935)) (node (node (lf 6375612447) (lf 9150404810258172526636) (lf 6375612447) (lf 6375612447)) (node (lf 1035941177416278210) (lf 1144030867007455316) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 109412288176132714901618730) (lf 1130534360165761072) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3375481)) (node (node (lf 10994466657705893576714) (lf 1035927976698888244) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12396644407632502292496) (lf 9372063005305799114848) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8523800679) (lf 8191327221019652587528) (lf 8523800679) (lf 8523800679)) (lf 15435874315)))) (node (node (node (node (lf 548899) (lf 1144039658134208523) (lf 548899) (lf 548899)) (node (lf 11068532859376786243596) (lf 112163608428596) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 51132995625029) (lf 1130493675550572552) (lf 51132995625029) (lf 51132995625029)) (node (lf 1040507) (lf 765696601867157530) (lf 1040507) (lf 1040507))) (node (node (lf 9887797121270329483268) (lf 8486457120597125791768) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11437512784544503578662) (lf 8412634131997808754742) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 104576584825608357357961242) (lf 1130525562193559572) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326223) (lf 1071957877793341482) (lf 3326223) (lf 3326223))) (node (node (lf 1253523) (lf 981896874993221672) (lf 1253523) (lf 1253523)) (node (lf 14161584323) (lf 136354743648356) (lf 14161584323) (lf 14161584323)) (node (lf 1876069) (lf 1130500274633703462) (lf 1876069) (lf 1876069)) (lf 3211601)) (node (node (lf 3422871587) (lf 864785693569187884) (lf 3422871587) (lf 3422871587)) (node (lf 120410416455883) (lf 954875278302806092) (lf 120410416455883) (lf 120410416455883)) (node (lf 1144045712428351662) (lf 1130512370872401982) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3506559))) (node (node (node (lf 2483101701) (lf 8486276976612030644248) (lf 2483101701) (lf 2483101701)) (node (lf 3154468903) (lf 981901273039798324) (lf 3154468903) (lf 3154468903)) (node (lf 1098997070629994644) (lf 134699301863432) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 69826438225983) (lf 101166210138144) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1302673) (lf 981879282806915112) (lf 1302673) (lf 1302673)) (node (lf 105565532897432) (lf 1035927976967716918) (lf 105565532897432) (lf 105565532897432)) (node (lf 6241820749) (lf 1130522264061280282) (lf 6241820749) (lf 6241820749)) (node (lf 3309863) (lf 1071961177267748926) (lf 3309863) (lf 3309863))) (node (node (lf 14563877001) (lf 1117015860944044072) (lf 14563877001) (lf 14563877001)) (node (lf 117111478853827) (lf 8412634137495366893632) (lf 117111478853827) (lf 117111478853827)) (node (lf 13208400242012121219142) (lf 1130525563401519142) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3490139)) (node (node (lf 55528894341157) (lf 8043735273822407524396) (lf 55528894341157) (lf 55528894341157)) (node (lf 51132727140421) (lf 8265123246295321624660) (lf 51132727140421) (lf 51132727140421)) (node (lf 111830139851395718072385586) (lf 1103512763743715396) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 11543085067))) (node (node (node (lf 13221666949) (lf 8264961083723387158552) (lf 13221666949) (lf 13221666949)) (node (lf 8781505959783715651750) (lf 1144037459110920244) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1108007568621060294) (lf 1130496974353940492) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 17249018049) (lf 828755800930730020) (lf 17249018049) (lf 17249018049))) (node (node (lf 3288473609) (lf 126450682724392) (lf 3288473609) (lf 3288473609)) (node (lf 96114251527134608588390430) (lf 15302459492) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 17114587355) (lf 16442327072) (lf 17114587355) (lf 17114587355)) (node (lf 3309873) (lf 999903577189777470) (lf 3309873) (lf 3309873))) (node (node (lf 10403094669) (lf 981879282806980652) (lf 10403094669) (lf 10403094669)) (node (lf 8412670170696942895236) (lf 1035933474525855808) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876169) (lf 138001058758704) (lf 1876169) (lf 1876169)) (lf 3457383)) (node (node (lf 127005875298467) (lf 9150611975841031946284) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989323) (lf 9371954915616207143002) (lf 6375989323) (lf 6375989323)) (node (lf 9224480056518695862450) (lf 1103512765085892696) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1116992772475125814))) (node (node (node (lf 109961364447364) (lf 8265006119719660945432) (lf 109961364447364) (lf 109961364447364)) (node (lf 864788446912544912) (lf 12214681654) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709622493385) (lf 134700106776596) (lf 123709622493385) (lf 123709622493385)) (node (lf 3383707) (lf 891813892429758502) (lf 3383707) (lf 3383707))) (node (node (lf 12013707411) (lf 15033172008) (lf 12013707411) (lf 12013707411)) (node (lf 175926223028256) (lf 126458065109076) (lf 175926223028256) (lf 175926223028256)) (node (lf 12986944728738600517712) (lf 1103489671851704356) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3547567)) (node (node (lf 1302683) (lf 112161729380396) (lf 1302683) (lf 1302683)) (node (lf 14564270279) (lf 1144034165542338650) (lf 14564270279) (lf 14564270279)) (node (lf 7315693645) (lf 134703463465030) (lf 7315693645) (lf 7315693645)) (lf 3473785)) (node (node (lf 96218878664867) (lf 1638452) (lf 96218878664867) (lf 96218878664867)) (node (lf 1513262256791060496) (lf 1144039658134257764) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 2040055) (lf 101164465258508) (lf 2040055) (lf 2040055)) (lf 1138794)))) (node (node (node (node (lf 1335429) (lf 83566373699608) (lf 1335429) (lf 1335429)) (node (lf 95119232770189) (lf 126457259802676) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933972254741) (lf 1103478674856214536) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056411) (lf 828755800259641370) (lf 2056411) (lf 2056411))) (node (node (lf 112711552868493) (lf 8486511163792654336024) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015777091751) (lf 8412670160794827784246) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245001371) (lf 1130493676758532122) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195163) (lf 972878686393663536) (lf 3195163) (lf 3195163))) (node (node (lf 1499283) (lf 1144026463994478632) (lf 1499283) (lf 1499283)) (node (lf 15235342531) (lf 139653412798566) (lf 15235342531) (lf 15235342531)) (node (lf 13134604257418382426148) (lf 1103486373450989606) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3342673)) (node (node (lf 15235063971) (lf 954873083708735532) (lf 15235063971) (lf 15235063971)) (node (lf 927853687049044106) (lf 981896876067078220) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2105521) (lf 1103500668712976446) (lf 2105521) (lf 2105521)) (lf 109961364463640))) (node (node (node (lf 4630618117) (lf 10200973336) (lf 4630618117) (lf 4630618117)) (node (lf 7449468967) (lf 1117009263874179124) (lf 7449468967) (lf 7449468967)) (node (lf 16577716441) (lf 1130525561388253192) (lf 16577716441) (lf 16577716441)) (node (lf 140204310388927) (lf 108863999754272) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1433739) (lf 94565113888808) (lf 1433739) (lf 1433739)) (node (lf 1116998273120780440) (lf 116561118134336) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 12913153249393756454942) (lf 137999715434528) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522857) (lf 972886383511928902) (lf 3522857) (lf 3522857))) (node (node (lf 119309428007061) (lf 1117018059967332392) (lf 119309428007061) (lf 119309428007061)) (node (lf 117111747322053) (lf 8265096213702441074752) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040911047) (lf 134702523826218) (lf 16040911047) (lf 16040911047)) (lf 3318163)) (node (node (lf 94569074278532) (lf 954857686116761644) (lf 94569074278532) (lf 94569074278532)) (node (lf 100344827939107644646129676) (lf 8412724220483030745172) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2007251) (lf 138001997496390) (lf 2007251) (lf 2007251)) (lf 1116987274916986924))) (node (node (node (lf 581639) (lf 9371765728147973521432) (lf 581639) (lf 581639)) (node (lf 91880723694654925561987088) (lf 1117019159478976564) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526426865689) (lf 1103490769752735756) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162371) (lf 855785095276511268) (lf 3162371) (lf 3162371))) (node (node (lf 5436219409) (lf 12214255656) (lf 5436219409) (lf 5436219409)) (node (lf 140200686117039) (lf 17047289982) (lf 140200686117039) (lf 140200686117039)) (node (lf 17114587343) (lf 138003608223776) (lf 17114587343) (lf 17114587343)) (node (lf 3473717) (lf 1071975465952673872) (lf 3473717) (lf 3473717))) (node (node (lf 10335977612) (lf 1116987273641361452) (lf 10335977612) (lf 10335977612)) (node (lf 1468216364241534982) (lf 1144019866924957760) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 61030211084331) (lf 1103490772168654896) (lf 61030211084331) (lf 61030211084331)) (lf 3457387)) (node (node (lf 126456052433063) (lf 9371981911925203976236) (lf 126456052433063) (lf 126456052433063)) (node (lf 7449862223) (lf 1117012562409242714) (lf 7449862223) (lf 7449862223)) (node (lf 958517) (lf 828752500516749320) (lf 958517) (lf 958517)) (lf 14227767307))) (node (node (node (lf 221195) (lf 1008916277895102488) (lf 221195) (lf 221195)) (node (lf 3557187603) (lf 7822284278442500816950) (lf 3557187603) (lf 3557187603)) (node (lf 123709622395033) (lf 1130494775867523092) (lf 123709622395033) (lf 123709622395033)) (node (lf 3260681) (lf 999900283486847014) (lf 3260681) (lf 3260681))) (node (node (lf 12013756563) (lf 16643981352) (lf 12013756563) (lf 12013756563)) (node (lf 9445602264933595545776) (lf 123159932829786) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 140752589668568) (lf 1130514568150859812) (lf 140752589668568) (lf 140752589668568)) (lf 3342661)) (node (node (lf 1826975) (lf 125355869110316) (lf 1826975) (lf 1826975)) (node (lf 119310502109321) (lf 1144037464077221984) (lf 119310502109321) (lf 119310502109321)) (node (lf 69826438324327) (lf 16443179088) (lf 69826438324327) (lf 69826438324327)) (lf 3219847)) (node (node (lf 95668988559498) (lf 15033172020) (lf 95668988559498) (lf 95668988559498)) (node (lf 12470404363979179180050) (lf 138001997799494) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 17114783927) (lf 7010528436916257636364) (lf 17114783927) (lf 17114783927)) (lf 17046790270))))) (node (node (node (node (node (lf 155653) (lf 981896878281670732) (lf 155653) (lf 155653)) (node (lf 24741897609229) (lf 17046683700) (lf 24741897609229) (lf 24741897609229)) (node (lf 1794259) (lf 1130480481410842632) (lf 1794259) (lf 1794259)) (node (lf 1693419988264583256) (lf 1071957875780075532) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1400971) (lf 7822338305145354944536) (lf 1400971) (lf 1400971)) (node (lf 1387172460461703204) (lf 1008916279908368438) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 51133398278219) (lf 1103486372243030036) (lf 51133398278219) (lf 51133398278219)) (node (lf 3293453) (lf 828759099868315690) (lf 3293453) (lf 3293453))) (node (node (lf 10182981044251920580612) (lf 981890277923356712) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1597507) (lf 139652607492186) (lf 1597507) (lf 1597507)) (node (lf 7181475939) (lf 1103503965503078436) (lf 7181475939) (lf 7181475939)) (lf 3293511)) (node (node (lf 10625756967207516225552) (lf 900825490133614636) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 58829979623499) (lf 136352864600170) (lf 58829979623499) (lf 58829979623499)) (node (lf 13503516619794991923246) (lf 134705074077790) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3473789))) (node (node (node (lf 1335443) (lf 774702702281457688) (lf 1335443) (lf 1335443)) (node (lf 846771849111306380) (lf 981896874993221684) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 119311307530437) (lf 1130507969201946632) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056381) (lf 855785094605422618) (lf 2056381) (lf 2056381))) (node (node (lf 253969) (lf 94561490010152) (lf 253969) (lf 253969)) (node (lf 12819292327) (lf 8412724203990356328502) (lf 12819292327) (lf 12819292327)) (node (lf 1126020317460381850) (lf 138001058578458) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3244321) (lf 8781623053369664536624) (lf 3244321) (lf 3244321))) (node (node (lf 48930482233365) (lf 116555346772008) (lf 48930482233365) (lf 48930482233365)) (node (lf 55531042086981) (lf 1008916280579457088) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789605) (lf 1130512369261789222) (lf 15369789605) (lf 15369789605)) (lf 3539285)) (node (node (lf 15235113123) (lf 7822338316140471222316) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921925) (lf 9150593979034708475980) (lf 44535388921925) (lf 44535388921925)) (node (lf 974931) (lf 1103490773510832196) (lf 974931) (lf 974931)) (lf 1138728))) (node (node (node (lf 10000343173) (lf 1035911484024455192) (lf 10000343173) (lf 10000343173)) (node (lf 16040468655) (lf 119853881704500) (lf 16040468655) (lf 16040468655)) (node (lf 14967005383) (lf 134699569905676) (lf 14967005383) (lf 14967005383)) (node (lf 9445881521099197104318) (lf 909831583300042784) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 927837191354318986) (lf 105557411659816) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1564735) (lf 12885770304) (lf 1564735) (lf 1564735)) (node (lf 140202833862875) (lf 138000520839200) (lf 140202833862875) (lf 140202833862875)) (node (lf 3391789) (lf 118759604551760) (lf 3391789) (lf 3391789))) (node (node (lf 10404368998033136959498) (lf 1144050653250650152) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 125908377247941) (lf 9150566950839874437184) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870067985174806694) (lf 1130512369530224682) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375461)) (node (node (lf 125355869642884) (lf 9150566939844758159404) (lf 125355869642884) (lf 125355869642884)) (node (lf 13758922892) (lf 1026937270387376212) (lf 13758922892) (lf 13758922892)) (node (lf 2023603) (lf 1130525565817438282) (lf 2023603) (lf 2023603)) (lf 125353654517812))) (node (node (node (lf 9739988966106397196292) (lf 123155503644696) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 106114751783085) (lf 13423263798) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711885013) (lf 137998105182220) (lf 16711885013) (lf 16711885013)) (node (lf 3260675) (lf 7969849213937586257956) (lf 3260675) (lf 3260675))) (node (node (lf 1204243) (lf 1026920777309929512) (lf 1204243) (lf 1204243)) (node (lf 1144019871287656622) (lf 126457528238156) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 53332690051105) (lf 1130496975964553252) (lf 53332690051105) (lf 53332690051105)) (lf 3244351)) (node (node (lf 1302559) (lf 8264961094718503436332) (lf 1302559) (lf 1302559)) (node (lf 13893181639) (lf 1026937276695609428) (lf 13893181639) (lf 13893181639)) (node (lf 109412288176133265261609034) (lf 1103500667773452336) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3359091)) (node (node (lf 1333091880732508196) (lf 954863182198259764) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 16040714439) (lf 9371972933313251541088) (lf 16040714439) (lf 16040714439)) (node (lf 8523817079) (lf 999900281473581064) (lf 8523817079) (lf 8523817079)) (lf 15301640199)))) (node (node (node (node (lf 548875) (lf 1144030862041055243) (lf 548875) (lf 548875)) (node (lf 11068262641749675245580) (lf 1008911876090232884) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14698569875) (lf 134699301470216) (lf 14698569875) (lf 14698569875)) (node (lf 16711884985) (lf 972878684514615316) (lf 16711884985) (lf 16711884985))) (node (node (lf 9887797105876965343236) (lf 9150503878454858579992) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1499191) (lf 1144024268729729078) (lf 1499191) (lf 1499191)) (node (lf 52232909840411) (lf 1103500665894404116) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244303) (lf 909828291207708714) (lf 3244303) (lf 3244303))) (node (node (lf 14295408773) (lf 119860189937704) (lf 14295408773) (lf 14295408773)) (node (lf 5033746499) (lf 136354475212896) (lf 5033746499) (lf 5033746499)) (node (lf 15504007363) (lf 1103475378334548006) (lf 15504007363) (lf 15504007363)) (lf 3244363)) (node (node (lf 2617548835) (lf 8265006130714777223212) (lf 2617548835) (lf 2617548835)) (node (lf 99740291179273090748661770) (lf 8265096220299510841420) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911023) (lf 1103489673596534846) (lf 16040911023) (lf 16040911023)) (lf 3383707))) (node (node (node (lf 1089541) (lf 7822194189957278826520) (lf 1089541) (lf 1089541)) (node (lf 3288719399) (lf 112157300195380) (lf 3288719399) (lf 3288719399)) (node (lf 1098997070630109380) (lf 1130512367248523272) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 140754267570364) (lf 1071957876719599642) (lf 140754267570364) (lf 140754267570364))) (node (node (lf 647199) (lf 109962705862696) (lf 647199) (lf 647199)) (node (lf 136902151184567) (lf 8486529194683838267446) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241869901) (lf 1130514567479771162) (lf 6241869901) (lf 6241869901)) (node (lf 3162407) (lf 104465953325118) (lf 3162407) (lf 3162407))) (node (node (lf 12416393365) (lf 1144034160575987752) (lf 12416393365) (lf 12416393365)) (node (lf 11953940565910645915652) (lf 7822338327135587500096) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 61029808365607) (lf 1103500667102363686) (lf 61029808365607) (lf 61029808365607)) (lf 3391835)) (node (node (lf 29140078370853) (lf 918828889097732140) (lf 29140078370853) (lf 29140078370853)) (node (lf 59928551710789) (lf 9371972922318135263308) (lf 59928551710789) (lf 59928551710789)) (node (lf 811091) (lf 1103500669115629636) (lf 811091) (lf 811091)) (lf 139646432772107))) (node (node (node (lf 11074117765) (lf 7527091320773662916632) (lf 11074117765) (lf 11074117765)) (node (lf 12819226791) (lf 1035951066443415604) (lf 12819226791) (lf 12819226791)) (node (lf 1827015) (lf 1103473177566429196) (lf 1827015) (lf 1827015)) (node (lf 17249067201) (lf 999917870841004064) (lf 17249067201) (lf 17249067201))) (node (node (lf 3288473613) (lf 119852807651368) (lf 3288473613) (lf 3288473613)) (node (lf 69823216672799) (lf 14228717652) (lf 69823216672799) (lf 69823216672799)) (node (lf 140202833862863) (lf 134703328296992) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211569) (lf 1071975470918910040) (lf 3211569) (lf 3211569))) (node (node (lf 14698143899) (lf 109962705928236) (lf 14698143899) (lf 14698143899)) (node (lf 8412670172896167502018) (lf 1008911876761583680) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2040039) (lf 1130525563669954602) (lf 2040039) (lf 2040039)) (lf 3506533)) (node (node (lf 88859811084653856798556166) (lf 9150593961442522431532) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6376005711) (lf 1144030862041235540) (lf 6376005711) (lf 6376005711)) (node (lf 1859795) (lf 138003608223824) (lf 1859795) (lf 1859795)) (lf 12214255627))) (node (node (node (lf 83572548509828) (lf 139648178307096) (lf 83572548509828) (lf 83572548509828)) (node (lf 12953460909) (lf 123157516910646) (lf 12953460909) (lf 12953460909)) (node (lf 15101272217) (lf 1103512759985618956) (lf 15101272217) (lf 15101272217)) (node (lf 3350935) (lf 828759099599880230) (lf 3350935) (lf 3350935))) (node (node (lf 5570256915) (lf 13690830888) (lf 5570256915) (lf 5570256915)) (node (lf 1581121) (lf 119860995244116) (lf 1581121) (lf 1581121)) (node (lf 53332555800609) (lf 138001058660388) (lf 53332555800609) (lf 53332555800609)) (lf 3408193)) (node (node (lf 4228112411) (lf 9371765739143089799212) (lf 4228112411) (lf 4228112411)) (node (lf 119310502125765) (lf 1026940575230492762) (lf 119310502125765) (lf 119310502125765)) (node (lf 7315742821) (lf 134702926594110) (lf 7315742821) (lf 7315742821)) (lf 3408249)) (node (node (lf 90068884478223274941366282) (lf 1116992771199516724) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1513254010252525584) (lf 9150621013826612281444) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 8523800631) (lf 8781623031379431981064) (lf 8523800631) (lf 8523800631)) (lf 15436177510)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144040757645852683) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390292645) (lf 116561655005236) (lf 97318390292645) (lf 97318390292645)) (node (lf 46734814781461) (lf 1103473177297993736) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007723) (lf 909811792090497050) (lf 1007723) (lf 1007723))) (node (node (lf 9731940485) (lf 954846691000483864) (lf 9731940485) (lf 9731940485)) (node (lf 1396180759832092722) (lf 918834386655871030) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 104576584825608357357895706) (lf 1130534358286712852) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195157) (lf 855785096081817648) (lf 3195157) (lf 3195157))) (node (node (lf 1302681) (lf 1008918473160097832) (lf 1302681) (lf 1302681)) (node (lf 15235326147) (lf 139653278580836) (lf 15235326147) (lf 15235326147)) (node (lf 55531981545509) (lf 134702523793446) (lf 55531981545509) (lf 55531981545509)) (lf 3244369)) (node (node (lf 11208532131) (lf 9150449846254446313516) (lf 11208532131) (lf 11208532131)) (node (lf 120410282221763) (lf 9371900864724097204300) (lf 120410282221763) (lf 120410282221763)) (node (lf 2105583) (lf 1130514569895690302) (lf 2105583) (lf 2105583)) (lf 3539327))) (node (node (node (lf 4630585349) (lf 9150359763266782461976) (lf 4630585349) (lf 4630585349)) (node (lf 4228243499) (lf 1008922871206674484) (lf 4228243499) (lf 4228243499)) (node (lf 14967054547) (lf 137997836746760) (lf 14967054547) (lf 14967054547)) (node (lf 14093884496544902529118) (lf 101166478606368) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1433745) (lf 1008900880973791272) (lf 1433745) (lf 1433745)) (node (lf 136352328261814) (lf 9371981917422762115126) (lf 136352328261814) (lf 136352328261814)) (node (lf 1826911) (lf 1130525562596212762) (lf 1826911) (lf 1826911)) (node (lf 3326247) (lf 972885284000301124) (lf 3326247) (lf 3326247))) (node (node (lf 14564139161) (lf 1144037459110920232) (lf 14564139161) (lf 14564139161)) (node (lf 117111747289283) (lf 918839884214009920) (lf 117111747289283) (lf 117111747289283)) (node (lf 13208400242012121219110) (lf 1103512761730449446) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3162463)) (node (node (lf 88255274378863047984037892) (lf 8265096202707324796972) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 59928820162629) (lf 8486484175180238897236) (lf 59928820162629) (lf 59928820162629)) (node (lf 2023669) (lf 1130534361507938372) (lf 2023669) (lf 2023669)) (lf 11543863340))) (node (node (node (lf 13221798021) (lf 8412535036313332006936) (lf 13221798021) (lf 13221798021)) (node (lf 1450033) (lf 1035953265466703924) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 134702523580428) (lf 1777753) (lf 1777753)) (node (lf 2105569) (lf 7969759141945038684196) (lf 2105569) (lf 2105569))) (node (node (lf 5435957257) (lf 7113965608) (lf 5435957257) (lf 5435957257)) (node (lf 11732696719070564040734) (lf 15436677222) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 14967070879) (lf 16844980256) (lf 14967070879) (lf 14967070879)) (node (lf 3375413) (lf 8191327250706466537534) (lf 3375413) (lf 3375413))) (node (node (lf 12684845205) (lf 1008900880973856812) (lf 12684845205) (lf 12684845205)) (node (lf 8412670172895966150788) (lf 9150620994035402981440) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16711983305) (lf 1103486374122078256) (lf 16711983305) (lf 16711983305)) (lf 3359083)) (node (node (lf 100067236438178) (lf 9371972904725949218860) (lf 100067236438178) (lf 100067236438178)) (node (lf 7449731147) (lf 1026940568922259546) (lf 7449731147) (lf 7449731147)) (node (lf 991349) (lf 1130534362850115672) (lf 991349) (lf 991349)) (lf 12885426187))) (node (node (node (lf 109961364504713) (lf 8412580072309605793816) (lf 109961364504713) (lf 109961364504713)) (node (lf 1466419) (lf 136351656640566) (lf 1466419) (lf 1466419)) (node (lf 123709622493337) (lf 137998641659924) (lf 123709622493337) (lf 123709622493337)) (node (lf 3178761) (lf 909828290939273254) (lf 3178761) (lf 3178761))) (node (node (lf 14161191059) (lf 15301640232) (lf 14161191059) (lf 14161191059)) (node (lf 175926222913568) (lf 14227947604) (lf 175926222913568) (lf 175926222913568)) (node (lf 12986944728738600517664) (lf 1103490771363348516) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3178821)) (node (node (lf 12819095707) (lf 116559775957036) (lf 12819095707) (lf 12819095707)) (node (lf 119310502125705) (lf 1026943873765376096) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315693613) (lf 138001998348358) (lf 7315693613) (lf 7315693613)) (lf 3506553)) (node (node (lf 783720904639398026) (lf 13690830900) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1728595) (lf 1144050653250650218) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 7969732107153134878732) (lf 16712130743) (lf 16712130743)) (lf 16643981323)))) (node (node (node (node (lf 1597573) (lf 10200875032) (lf 1597573) (lf 1597573)) (node (lf 97318390243469) (lf 13422641204) (lf 97318390243469) (lf 97318390243469)) (node (lf 102762974726248130400632900) (lf 1130500272620437512) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1007725) (lf 7453250302382673575962) (lf 1007725) (lf 1007725))) (node (node (lf 11610988677) (lf 1008889886529028120) (lf 11610988677) (lf 11610988677)) (node (lf 12819308727) (lf 8486457137089800208438) (lf 12819308727) (lf 12819308727)) (node (lf 120410684874907) (lf 1130494776270176282) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244315) (lf 999900284157935664) (lf 3244315) (lf 3244315))) (node (node (lf 1499295) (lf 981901273039798312) (lf 1499295) (lf 1499295)) (node (lf 15235375299) (lf 16643981418) (lf 15235375299) (lf 15235375299)) (node (lf 13134604253569890156580) (lf 1130507971215212582) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3277139)) (node (node (lf 11476983971) (lf 1008916279237279788) (lf 11476983971) (lf 11476983971)) (node (lf 981897982156300426) (lf 9150566957436944203852) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 17181819056) (lf 1130522266477199422) (lf 17181819056) (lf 17181819056)) (lf 1143997876691730443))) (node (node (node (lf 2483200005) (lf 109961363750936) (lf 2483200005) (lf 2483200005)) (node (lf 7449600047) (lf 1144030862041055284) (lf 7449600047) (lf 7449600047)) (node (lf 1827033) (lf 1103512759717183496) (lf 1827033) (lf 1827033)) (node (lf 140203773386943) (lf 111063023042592) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1695883) (lf 1116987273641295912) (lf 1695883) (lf 1695883)) (node (lf 136352328261784) (lf 119859653066816) (lf 136352328261784) (lf 136352328261784)) (node (lf 105785658228184424664121374) (lf 134701314785312) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162411) (lf 999907981276201030) (lf 3162411) (lf 3162411))) (node (node (lf 119309428007049) (lf 1144039658134208552) (lf 119309428007049) (lf 119309428007049)) (node (lf 125907840344261) (lf 8412670166292385923136) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040911015) (lf 138001058709546) (lf 16040911015) (lf 16040911015)) (lf 3408225)) (node (node (lf 125355869642914) (lf 9150539918246993887276) (lf 125355869642914) (lf 125355869642914)) (node (lf 112713566560397) (lf 8486511196778003169364) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007219) (lf 1103503967784779846) (lf 2007219) (lf 2007219)) (lf 1144008871808172043))) (node (node (node (lf 1122313) (lf 105563317338136) (lf 1122313) (lf 1122313)) (node (lf 11215841098488869093392) (lf 136347495776308) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526963769369) (lf 1130512367516958732) (lf 66526963769369) (lf 66526963769369)) (node (lf 3187075) (lf 101166076264484) (lf 3187075) (lf 3187075))) (node (node (lf 9731940489) (lf 109963377033256) (lf 9731940489) (lf 9731940489)) (node (lf 140200686117023) (lf 116561923440716) (lf 140200686117023) (lf 140200686117023)) (node (lf 17114587295) (lf 138004682096672) (lf 17114587295) (lf 17114587295)) (node (lf 3522869) (lf 8781650096957661364312) (lf 3522869) (lf 3522869))) (node (node (lf 12617728148) (lf 1144008871808237612) (lf 12617728148) (lf 12617728148)) (node (lf 12027736546106338197510) (lf 9372062987713613070400) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 59930564976683) (lf 1130512369932877872) (lf 59930564976683) (lf 59930564976683)) (lf 3211631)) (node (node (lf 26940786663461) (lf 1116987273641803820) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893198023) (lf 1144034160576118874) (lf 13893198023) (lf 13893198023)) (node (lf 2040053) (lf 828753600028393480) (lf 2040053) (lf 2040053)) (lf 14228217940))) (node (node (node (lf 352267) (lf 1026930676404617240) (lf 352267) (lf 352267)) (node (lf 12282388643) (lf 8265006136212335362102) (lf 12282388643) (lf 12282388643)) (node (lf 9150593986187708924056) (lf 1130496974890811412) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3326217) (lf 1071957877524906022) (lf 3326217) (lf 3326217))) (node (node (lf 1220629) (lf 17046683688) (lf 1220629) (lf 1220629)) (node (lf 1153027620231151800) (lf 125358956118106) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 17181712606) (lf 134701180911652) (lf 17181712606) (lf 17181712606)) (lf 3162439)) (node (node (lf 14966841503) (lf 126455380754476) (lf 14966841503) (lf 14966841503)) (node (lf 13490495625) (lf 125357748207716) (lf 13490495625) (lf 13490495625)) (node (lf 61030076833871) (lf 16845832272) (lf 61030076833871) (lf 61030076833871)) (lf 3375485)) (node (node (lf 1417261) (lf 15301640244) (lf 1417261) (lf 1417261)) (node (lf 1745107) (lf 138002266234954) (lf 1745107) (lf 1745107)) (node (lf 2023655) (lf 7453250294686092181516) (lf 2023655) (lf 2023655)) (lf 109964048203783))))) (node (node (node (node (node (lf 286725) (lf 1008918476045942860) (lf 286725) (lf 286725)) (node (lf 59926403964941) (lf 109964048203828) (lf 59926403964941) (lf 59926403964941)) (node (lf 1728707) (lf 1103463281693196296) (lf 1728707) (lf 1728707)) (node (lf 206716307161204) (lf 7453340366678639755276) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1663115) (lf 8265060162915189489688) (lf 1663115) (lf 1663115)) (node (lf 1387172460461703188) (lf 1026930678417883190) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 51133398212635) (lf 1130507970007253012) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326221) (lf 7453277332776530870314) (lf 3326221) (lf 3326221))) (node (node (lf 14295408787) (lf 1026926274868150312) (lf 14295408787) (lf 14295408787)) (node (lf 4765294659) (lf 125359358771296) (lf 4765294659) (lf 4765294659)) (node (lf 7181492323) (lf 1130525563267301412) (lf 7181492323) (lf 7181492323)) (lf 3342663)) (node (node (lf 87046201075363972919787536) (lf 7527136367765052981292) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 58829979639883) (lf 139651399532650) (lf 58829979639883) (lf 58829979639883)) (node (lf 13503584176538181550126) (lf 138003608961118) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3506557))) (node (node (node (lf 1597587) (lf 6715389545532692463640) (lf 1597587) (lf 1597587)) (node (lf 846773498580074636) (lf 1008918473160097844) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 119311307530389) (lf 1103489669972656136) (lf 119311307530389) (lf 119311307530389)) (node (lf 2105589) (lf 909828290133966874) (lf 2105589) (lf 2105589))) (node (node (lf 385041) (lf 819749693805658152) (lf 385041) (lf 385041)) (node (lf 16577454263) (lf 8486511180285328752694) (lf 16577454263) (lf 16577454263)) (node (lf 9224371956382669815962) (lf 1130507970409906202) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277089) (lf 882809992917844030) (lf 3277089) (lf 3277089))) (node (node (lf 48929945329673) (lf 1144030862041055272) (lf 48929945329673) (lf 48929945329673)) (node (lf 55531042021381) (lf 1026930679088971840) (lf 55531042021381) (lf 55531042021381)) (node (lf 15369543845) (lf 1130514568285077542) (lf 15369543845) (lf 15369543845)) (lf 3178841)) (node (node (lf 8338730055520019054755) (lf 8043699245025388494892) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 51132727140427) (lf 9371954907919625748556) (lf 51132727140427) (lf 51132727140427)) (node (lf 974899) (lf 1130512371275055172) (lf 974899) (lf 974899)) (lf 125353654517800))) (node (node (node (lf 11074084997) (lf 1143997876691959832) (lf 11074084997) (lf 11074084997)) (node (lf 11745452199) (lf 1117012562409111604) (lf 11745452199) (lf 11745452199)) (node (lf 1827027) (lf 137998104789004) (lf 1827027) (lf 1827027)) (node (lf 17249067257) (lf 104458973855776) (lf 17249067257) (lf 17249067257))) (node (node (lf 1187857) (lf 13422198824) (lf 1187857) (lf 1187857)) (node (lf 69823350956087) (lf 136352327729216) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101321423) (lf 16443179040) (lf 15101321423) (lf 15101321423)) (node (lf 3457325) (lf 122058139484240) (lf 3457325) (lf 3457325))) (node (node (lf 1270064574955216906) (lf 819749693805723692) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 117111747289221) (lf 9371927879724791709760) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892581) (lf 1130514568553513002) (lf 1892581) (lf 1892581)) (lf 3391845)) (node (node (lf 1368103) (lf 9371927868729675431980) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 9371972926716181774420) (lf 1695823) (lf 1695823)) (node (lf 2056419) (lf 1130534361910591562) (lf 2056419) (lf 2056419)) (lf 9329000500))) (node (node (node (lf 9740061023700435124228) (lf 125354526933016) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11879702701) (lf 112162400469046) (lf 11879702701) (lf 11879702701)) (node (lf 14564368537) (lf 1103500665357533196) (lf 14564368537) (lf 14564368537)) (node (lf 3285391) (lf 8191327236412815376420) (lf 3285391) (lf 3285391))) (node (node (lf 1812111379) (lf 1116992771199516712) (lf 1812111379) (lf 1812111379)) (node (lf 1144019871287656606) (lf 13691076684) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 53332690018385) (lf 1103478676735262756) (lf 53332690018385) (lf 53332690018385)) (lf 3277119)) (node (node (lf 2214846491) (lf 8412535047308448284716) (lf 2214846491) (lf 2214846491)) (node (lf 15503794375) (lf 116561655185492) (lf 15503794375) (lf 15503794375)) (node (lf 109412288176133265261609002) (lf 1103503966308384816) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3391859)) (node (node (lf 1333091880732491784) (lf 1008906378532012084) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 16040845519) (lf 9150621011627589025888) (lf 16040845519) (lf 16040845519)) (node (lf 8121147495) (lf 1071957875511640072) (lf 8121147495) (lf 8121147495)) (lf 15301640203)))) (node (node (node (node (lf 286739) (lf 1008926172627337306) (lf 286739) (lf 286739)) (node (lf 11068532859376786292772) (lf 1026926274868150324) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1744981) (lf 137997836353544) (lf 1744981) (lf 1744981)) (node (lf 9445854497302812229816) (lf 999900282278887444) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 81000834017446539126980612) (lf 8265096191712208519192) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34638307680295) (lf 7822338321638029361206) (lf 34638307680295) (lf 34638307680295)) (node (lf 50033349713947) (lf 1130522263658627092) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260687) (lf 972878685991010346) (lf 3260687) (lf 3260687))) (node (node (lf 954846693886673028) (lf 13422641192) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 13356277955) (lf 139653010145376) (lf 13356277955) (lf 13356277955)) (node (lf 15504007331) (lf 1130496976098770982) (lf 15504007331) (lf 15504007331)) (lf 3391821)) (node (node (lf 2885984291) (lf 8412580083304722071596) (lf 2885984291) (lf 2885984291)) (node (lf 99740291233317385788735498) (lf 8412670172889455689804) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17114718415) (lf 1130511271360757822) (lf 17114718415) (lf 17114718415)) (lf 3408255))) (node (node (node (lf 872488965) (lf 8264916047727113371672) (lf 872488965) (lf 872488965)) (node (lf 4228259887) (lf 1117004865827602484) (lf 4228259887) (lf 4228259887)) (node (lf 1098997070630109332) (lf 1103492968507588616) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2089087) (lf 7453340374375221149722) (lf 2089087) (lf 2089087))) (node (node (lf 81605370723245044590002182) (lf 918828887084204072) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 136901614297241) (lf 1026920777712959542) (lf 136901614297241) (lf 136901614297241)) (node (lf 6510321749) (lf 134700509823002) (lf 6510321749) (lf 6510321749)) (node (lf 3211559) (lf 972881985465417790) (lf 3211559) (lf 3211559))) (node (node (lf 14563877013) (lf 1026943867054456872) (lf 14563877013) (lf 14563877013)) (node (lf 11953940565911115702276) (lf 8043699256020504772672) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 65428391780391) (lf 1130522264866586662) (lf 65428391780391) (lf 65428391780391)) (lf 3440987)) (node (node (lf 55528357437477) (lf 9150503889449974857772) (lf 55528357437477) (lf 55528357437477)) (node (lf 42336231399437) (lf 1117004865827848268) (lf 42336231399437) (lf 42336231399437)) (node (lf 811059) (lf 1103503967650562116) (lf 811059) (lf 811059)) (lf 94567328546860))) (node (node (node (lf 13221601413) (lf 7822239225953552613400) (lf 13221601413) (lf 13221601413)) (node (lf 16040452263) (lf 123152416636980) (lf 16040452263) (lf 16040452263)) (node (lf 2023647) (lf 1130494775330652172) (lf 2023647) (lf 2023647)) (node (lf 2105593) (lf 1071975465952673824) (lf 2105593) (lf 2105593))) (node (node (lf 5435957261) (lf 123151745187880) (lf 5435957261) (lf 5435957261)) (node (lf 11732417495893667069982) (lf 14631370842) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 140202833862815) (lf 138001997414432) (lf 140202833862815) (lf 140202833862815)) (node (lf 3244337) (lf 1071978769453793374) (lf 3244337) (lf 3244337))) (node (node (lf 14698111123) (lf 918828887084269612) (lf 14698111123) (lf 14698111123)) (node (lf 7822338331541218279556) (lf 9150593972437638709312) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892553) (lf 1130534359763107882) (lf 1892553) (lf 1892553)) (lf 3539301)) (node (node (lf 88859811120685952419553286) (lf 9371954890327439704108) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449747535) (lf 9372062998708729348180) (lf 7449747535) (lf 7449747535)) (node (lf 1859763) (lf 138004682096720) (lf 1859763) (lf 1859763)) (lf 12214951990))) (node (node (node (lf 900803498022609028) (lf 900825488791437336) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11879686289) (lf 125356540198966) (lf 11879686289) (lf 11879686289)) (node (lf 14564270233) (lf 1130534357749841932) (lf 14564270233) (lf 14564270233)) (node (lf 3449251) (lf 855785095410728998) (lf 3449251) (lf 3449251))) (node (node (lf 1220755) (lf 14227767336) (lf 1220755) (lf 1220755)) (node (lf 35738356162593) (lf 123159530176596) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332555735073) (lf 1103486373316771876) (lf 53332555735073) (lf 53332555735073)) (lf 3440961)) (node (node (lf 6375596059) (lf 105564659515436) (lf 6375596059) (lf 6375596059)) (node (lf 13490512069) (lf 119860190068826) (lf 13490512069) (lf 13490512069)) (node (lf 7315742797) (lf 138001461477438) (lf 7315742797) (lf 7315742797)) (lf 3424633)) (node (node (lf 10994736874783114616842) (lf 1144014369366392884) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 12396644407632502292496) (lf 9371981942711529554020) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7986798647) (lf 6272586616372495335436) (lf 7986798647) (lf 7986798647)) (lf 868359)))) (node (node (node (node (lf 1138821) (lf 139646433312779) (lf 1138821) (lf 1138821)) (node (lf 103915728511147) (lf 123158724870196) (lf 103915728511147) (lf 103915728511147)) (node (lf 51133264076869) (lf 1130494775062216712) (lf 51133264076869) (lf 51133264076869)) (node (lf 1007707) (lf 828752501724708890) (lf 1007707) (lf 1007707))) (node (node (lf 11611021453) (lf 8412697165899917639704) (lf 11611021453) (lf 11611021453)) (node (lf 1396180759362289702) (lf 8043735279319965663286) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 104576584816600607743361050) (lf 137999044313114) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3227925) (lf 909828291610361904) (lf 3227925) (lf 3227925))) (node (node (lf 1499289) (lf 1026932871938015272) (lf 1499289) (lf 1499289)) (node (lf 13624729795) (lf 15435907174) (lf 13624729795) (lf 13624729795)) (node (lf 59930162274341) (lf 101166210834470) (lf 59930162274341) (lf 59930162274341)) (lf 3260753)) (node (node (lf 11476967587) (lf 9371810775139363586092) (lf 11476967587) (lf 11476967587)) (node (lf 120410416439491) (lf 8265123241897275113548) (lf 120410416439491) (lf 120410416439491)) (node (lf 1958065) (lf 134702925742142) (lf 1958065) (lf 1958065)) (lf 10200743947))) (node (node (node (lf 1409392645) (lf 9371720692151699734552) (lf 1409392645) (lf 1409392645)) (node (lf 7449468971) (lf 1026937269984591924) (lf 7449468971) (lf 7449468971)) (node (lf 1777875) (lf 1103500665089097736) (lf 1777875) (lf 1777875)) (node (lf 14093884496544902529086) (lf 101166881308704) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1695889) (lf 1026915279751708712) (lf 1695889) (lf 1695889)) (node (lf 1116998273120780440) (lf 13423345728) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 69825498701915) (lf 1130534358689366042) (lf 69825498701915) (lf 69825498701915)) (node (lf 3408169) (lf 999906881764573252) (lf 3408169) (lf 3408169))) (node (node (lf 101715094446217) (lf 1035953265466703912) (lf 101715094446217) (lf 101715094446217)) (node (lf 125907840311491) (lf 9150503900445091135552) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007367) (lf 1130534359494672422) (lf 15504007367) (lf 15504007367)) (lf 3244383)) (node (node (lf 125905692565667) (lf 8412670155297269645356) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388872717) (lf 981901274113589332) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056437) (lf 1130514570432561222) (lf 2056437) (lf 2056437)) (lf 918828891312324652))) (node (node (node (lf 73735) (lf 819738702179123224) (lf 73735) (lf 73735)) (node (lf 26941189365801) (lf 1117018059967332404) (lf 26941189365801) (lf 26941189365801)) (node (lf 66526963769429) (lf 1130507969470382092) (lf 66526963769429) (lf 66526963769429)) (node (lf 2105537) (lf 828759099465662500) (lf 2105537) (lf 2105537))) (node (node (lf 3288604689) (lf 136347495333928) (lf 3288604689) (lf 3288604689)) (node (lf 106115691372703) (lf 1638506) (lf 106115691372703) (lf 106115691372703)) (node (lf 140202699612367) (lf 134704670638112) (lf 140202699612367) (lf 140202699612367)) (node (lf 3391797) (lf 8191327255104513048646) (lf 3391797) (lf 3391797))) (node (node (lf 12684845197) (lf 1026915279751774252) (lf 12684845197) (lf 12684845197)) (node (lf 8412670172896167501956) (lf 9371981922920320254016) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 2040009) (lf 1130507971886301232) (lf 2040009) (lf 2040009)) (lf 3391851)) (node (node (lf 126455515504802) (lf 1035922479409578028) (lf 126455515504802) (lf 126455515504802)) (node (lf 6375989319) (lf 1035947768177016922) (lf 6375989319) (lf 6375989319)) (node (lf 958565) (lf 1130534363252768862) (lf 958565) (lf 958565)) (lf 12886040640))) (node (node (node (lf 1138699) (lf 864774698452910104) (lf 1138699) (lf 1138699)) (node (lf 3691421747) (lf 139650191573046) (lf 3691421747) (lf 3691421747)) (node (lf 119311307448473) (lf 1103472078591655956) (lf 119311307448473) (lf 119311307448473)) (node (lf 3211529) (lf 101166210482214) (lf 3211529) (lf 3211529))) (node (node (lf 1269907) (lf 15435874344) (lf 1269907) (lf 1269907)) (node (lf 106115691389105) (lf 136353669906516) (lf 106115691389105) (lf 106115691389105)) (node (lf 140752589668568) (lf 1130512369127571492) (lf 140752589668568) (lf 140752589668568)) (lf 3195205)) (node (node (lf 14966579355) (lf 119858310889516) (lf 14966579355) (lf 14966579355)) (node (lf 13490512009) (lf 123158724952160) (lf 13490512009) (lf 13490512009)) (node (lf 7315497005) (lf 134703731900490) (lf 7315497005) (lf 7315497005)) (lf 3539321)) (node (node (lf 95669055742090) (lf 14227767348) (lf 95669055742090) (lf 95669055742090)) (node (lf 6107603027) (lf 137999045009434) (lf 6107603027) (lf 6107603027)) (node (lf 17114783975) (lf 828753600296828940) (lf 17114783975) (lf 17114783975)) (lf 16644137080)))) (node (node (node (node (lf 1204363) (lf 864774695634141208) (lf 1204363) (lf 1204363)) (node (lf 846773498580123812) (lf 136352864600116) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 102762974726248130400632852) (lf 134702523547656) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 893021) (lf 765696604417376282) (lf 893021) (lf 893021))) (node (node (lf 13758472325) (lf 8486529178191163850776) (lf 13758472325) (lf 13758472325)) (node (lf 12416639143) (lf 954863183674900534) (lf 12416639143) (lf 12416639143)) (node (lf 1126021967331868874) (lf 1130496975293464602) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3326235) (lf 1071957878195994672) (lf 3326235) (lf 3326235))) (node (node (lf 100066162573458) (lf 1008922871206674472) (lf 100066162573458) (lf 100066162573458)) (node (lf 8338874188302428700867) (lf 17046683754) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076771388835266596) (lf 1103489671985922086) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3391829)) (node (node (lf 12013854883) (lf 109962706370604) (lf 12013854883) (lf 12013854883)) (node (lf 981896882577490058) (lf 9371927886321861476428) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 958547) (lf 1103503967247908926) (lf 958547) (lf 958547)) (lf 94560953106443))) (node (node (node (lf 4630683653) (lf 954846689523826712) (lf 4630683653) (lf 4630683653)) (node (lf 11879702699) (lf 1008926169741606964) (lf 11879702699) (lf 11879702699)) (node (lf 16577667271) (lf 1130534357481406472) (lf 16577667271) (lf 16577667271)) (node (lf 9445881521099734106334) (lf 118759604551712) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1433759) (lf 1144008871808172072) (lf 1433759) (lf 1433759)) (node (lf 12953559213) (lf 123158187999296) (lf 12953559213) (lf 12953559213)) (node (lf 12913288357932668928030) (lf 137999849668640) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3195179) (lf 1071965575314260038) (lf 3195179) (lf 3195179))) (node (node (lf 972878684850651272) (lf 1144040757645852712) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 112713432342661) (lf 9150539929242110165056) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577781959) (lf 1130507971483648042) (lf 16577781959) (lf 16577781959)) (lf 3440993)) (node (node (lf 1026915284114751620) (lf 9371900847131911159852) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13758972100) (lf 1008922871877861460) (lf 13758972100) (lf 13758972100)) (node (lf 2056439) (lf 1130525565549002822) (lf 2056439) (lf 2056439)) (lf 425995))) (node (node (node (lf 22541666164741) (lf 13423018008) (lf 22541666164741) (lf 22541666164741)) (node (lf 11215908654132681342992) (lf 139646433312820) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1549291054346960920) (lf 1103492968776024076) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 3195139) (lf 972878685588357156) (lf 3195139) (lf 3195139))) (node (node (lf 11879456909) (lf 918834384642424872) (lf 11879456909) (lf 11879456909)) (node (lf 140200551833775) (lf 119860458373196) (lf 140200551833775) (lf 140200551833775)) (node (lf 9371954918371161129118) (lf 1103473179177041956) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3359031)) (node (node (lf 12617728140) (lf 100067101294636) (lf 12617728140) (lf 12617728140)) (node (lf 1468229558850871302) (lf 1026932878649098316) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 61030076801067) (lf 1130514568956166192) (lf 61030076801067) (lf 61030076801067)) (lf 3285391)) (node (node (lf 22542605918217) (lf 1144008871808679980) (lf 22542605918217) (lf 22542605918217)) (node (lf 14966972619) (lf 9372063002007264231514) (lf 14966972619) (lf 14966972619)) (node (lf 2007269) (lf 828759097586614280) (lf 2007269) (lf 2007269)) (lf 14630469643))) (node (node (node (lf 614411) (lf 109961364193304) (lf 614411) (lf 614411)) (node (lf 12282388627) (lf 8412580088802280210486) (lf 12282388627) (lf 12282388627)) (node (lf 1794139) (lf 1130500273425743892) (lf 1794139) (lf 1794139)) (node (lf 3178765) (lf 7969849215037097885734) (lf 3178765) (lf 3178765))) (node (node (lf 46732801155093) (lf 109964048203816) (lf 46732801155093) (lf 46732801155093)) (node (lf 1153027620231151792) (lf 126458467762266) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 17181712600) (lf 137999715794980) (lf 17181712600) (lf 17181712600)) (lf 3211591)) (node (node (lf 53330676293657) (lf 11543593004) (lf 53330676293657) (lf 53330676293657)) (node (lf 14564270217) (lf 1117018065336205412) (lf 14564270217) (lf 14564270217)) (node (lf 69826438324303) (lf 134704671424600) (lf 69826438324303) (lf 69826438324303)) (lf 3391869)) (node (node (lf 26941055131685) (lf 15435874356) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698586323) (lf 138003608412254) (lf 14698586323) (lf 14698586323)) (node (lf 16577781943) (lf 7969759128750899150860) (lf 16577781943) (lf 16577781943)) (lf 1144019866924613643))))) (node (node (node (node (node (lf 548869) (lf 112159515033676) (lf 548869) (lf 548869)) (node (lf 26941055082509) (lf 918839882200645684) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728659) (lf 1130484879457419272) (lf 1728659) (lf 1728659)) (node (lf 1693419988264583256) (lf 828753600833699860) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1155085) (lf 8412634115505134338072) (lf 1155085) (lf 1155085)) (node (lf 11363716796102272647188) (lf 109963377459254) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 52232909905995) (lf 134700107169812) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162383) (lf 7969786166841337839658) (lf 3162383) (lf 3162383))) (node (node (lf 10268876933) (lf 105560230330408) (lf 10268876933) (lf 10268876933)) (node (lf 5033730115) (lf 126458870415456) (lf 5033730115) (lf 5033730115)) (node (lf 15369789635) (lf 1103512761596231716) (lf 15369789635) (lf 15369789635)) (lf 3162443)) (node (node (lf 10625756967207516176400) (lf 7822284272944942678060) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 58829979607107) (lf 1144050658216755320) (lf 58829979607107) (lf 58829979607107)) (node (lf 17114718439) (lf 134706147819630) (lf 17114718439) (lf 17114718439)) (lf 3539325))) (node (node (node (lf 1597603) (lf 94568200896536) (lf 1597603) (lf 1597603)) (node (lf 1433647) (lf 1026932871938015284) (lf 1433647) (lf 1433647)) (node (lf 117112149942421) (lf 1130511267736879112) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105533) (lf 972878684917268506) (lf 2105533) (lf 2105533))) (node (node (lf 647185) (lf 11543085096) (lf 647185) (lf 647185)) (node (lf 9076653869361651925158) (lf 1008906379203444790) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321755) (lf 1130511268944838682) (lf 6510321755) (lf 6510321755)) (node (lf 3326241) (lf 891817192172601406) (lf 3326241) (lf 3326241))) (node (node (lf 48930482233353) (lf 1008926169741606952) (lf 48930482233353) (lf 48930482233353)) (node (lf 11953868503918561476612) (lf 1035937878343729216) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1099004218327990436) (lf 134701315129382) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3277145)) (node (node (lf 1351717) (lf 8265060173910305767468) (lf 1351717) (lf 1351717)) (node (lf 59928820162635) (lf 1026932872340865100) (lf 59928820162635) (lf 59928820162635)) (node (lf 1007715) (lf 134703328395332) (lf 1007715) (lf 1007715)) (lf 126450682626059))) (node (node (node (lf 13221568645) (lf 100065759117336) (lf 13221568645) (lf 13221568645)) (node (lf 12819226795) (lf 1144034160575987764) (lf 12819226795) (lf 12819226795)) (node (lf 1728711) (lf 1103472078054785036) (lf 1728711) (lf 1728711)) (node (lf 2105599) (lf 972881979022753824) (lf 2105599) (lf 2105599))) (node (node (lf 1140957193) (lf 112155286732840) (lf 1140957193) (lf 1140957193)) (node (lf 69823350956079) (lf 139650862661696) (lf 69823350956079) (lf 69823350956079)) (node (lf 17114603743) (lf 16845832224) (lf 17114603743) (lf 17114603743)) (node (lf 3522861) (lf 130854232637520) (lf 3522861) (lf 3522861))) (node (node (lf 10404368998033136959498) (lf 11543150636) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 125907840311429) (lf 8412724209487914467392) (lf 125907840311429) (lf 125907840311429)) (node (lf 16711999717) (lf 138000118448170) (lf 16711999717) (lf 16711999717)) (lf 3424613)) (node (node (lf 56628540153895) (lf 8412724198492798189612) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436465227) (lf 1035944469642133588) (lf 5436465227) (lf 5436465227)) (node (lf 2056403) (lf 134704670638160) (lf 2056403) (lf 2056403)) (lf 136348770959412))) (node (node (node (lf 9740061028098951421958) (lf 10201415704) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 12953460911) (lf 116560447045686) (lf 12953460911) (lf 12953460911)) (node (lf 15101272265) (lf 1103503963892465676) (lf 15101272265) (lf 15101272265)) (node (lf 3293443) (lf 8781623046772594769956) (lf 3293443) (lf 3293443))) (node (node (lf 5570207763) (lf 12885426216) (lf 5570207763) (lf 5570207763)) (node (lf 1144019871287591070) (lf 136353133035596) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 53332690018337) (lf 1130500274499485732) (lf 53332690018337) (lf 53332690018337)) (lf 3309887)) (node (node (lf 4228128799) (lf 819749697295401004) (lf 4228128799) (lf 4228128799)) (node (lf 15503777987) (lf 1117009269243183188) (lf 15503777987) (lf 15503777987)) (node (lf 109412288167125515646877738) (lf 1130525564072607792) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3252619)) (node (node (lf 1400875) (lf 1026920777309929524) (lf 1400875) (lf 1400875)) (node (lf 1071978770998051014) (lf 9371981940512506298464) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8121147447) (lf 7969849198544423469064) (lf 8121147447) (lf 8121147447)) (lf 15301959780)))) (node (node (node (node (lf 548883) (lf 125351439925259) (lf 548883) (lf 548883)) (node (lf 11068532857727317475340) (lf 1116998268757737524) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 48933972369429) (lf 1103472077786349576) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056315) (lf 1071957876316946452) (lf 2056315) (lf 2056315))) (node (node (lf 9887797121270329483274) (lf 8412670144302153367576) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 65425170161703) (lf 8265060179407863906358) (lf 65425170161703) (lf 65425170161703)) (node (lf 104576584825608357357961290) (lf 1103503964429336596) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293455) (lf 999900283755282474) (lf 3293455) (lf 3293455))) (node (node (lf 12282175635) (lf 136352864600104) (lf 12282175635) (lf 12282175635)) (node (lf 13624713411) (lf 15301689444) (lf 13624713411) (lf 13624713411)) (node (lf 1035953273856082082) (lf 1103478676869480486) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3178833)) (node (node (lf 2886000675) (lf 8486367059599694495788) (lf 2886000675) (lf 2886000675)) (node (lf 113813212455107) (lf 8486457149184428113996) (lf 113813212455107) (lf 113813212455107)) (node (lf 17114718383) (lf 1103490773108179006) (lf 17114718383) (lf 17114718383)) (lf 3441023))) (node (node (node (lf 1409359877) (lf 8412490000317058220056) (lf 1409359877) (lf 1409359877)) (node (lf 7449485359) (lf 1144026463994478644) (lf 7449485359) (lf 7449485359)) (node (lf 1098995421161226388) (lf 1130514566271811592) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 69826975096895) (lf 101166075904032) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1187979) (lf 954857684640038952) (lf 1187979) (lf 1187979)) (node (lf 136902151184537) (lf 9371972910223507357750) (lf 136902151184537) (lf 136902151184537)) (node (lf 6510321741) (lf 137999044706330) (lf 6510321741) (lf 6510321741)) (node (lf 3227943) (lf 999903583229689918) (lf 3227943) (lf 3227943))) (node (node (lf 12416393353) (lf 123152416636968) (lf 12416393353) (lf 12416393353)) (node (lf 112713432342723) (lf 8265060184905422045248) (lf 112713432342723) (lf 112713432342723)) (node (lf 61029808136231) (lf 1103503965637296166) (lf 61029808136231) (lf 61029808136231)) (lf 3473755)) (node (node (lf 55528894308389) (lf 9371864818334892130348) (lf 55528894308389) (lf 55528894308389)) (node (lf 51132458688525) (lf 1144026463994724428) (lf 51132458688525) (lf 51132458688525)) (node (lf 679987) (lf 1130525565414785092) (lf 679987) (lf 679987)) (lf 11543085063))) (node (node (node (lf 11074183301) (lf 8043600154838469885976) (lf 11074183301) (lf 11074183301)) (node (lf 16040583343) (lf 1117015860944044084) (lf 16040583343) (lf 16040583343)) (node (lf 2023623) (lf 1103475376589717516) (lf 2023623) (lf 2023623)) (node (lf 17249018081) (lf 828753601907441700) (lf 17249018081) (lf 17249018081))) (node (node (lf 2214731785) (lf 125351036878888) (lf 2214731785) (lf 2214731785)) (node (lf 11732696719620923834398) (lf 15034024032) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 14967070927) (lf 138002265882656) (lf 14967070927) (lf 14967070927)) (node (lf 3260721) (lf 972881979022901310) (lf 3260721) (lf 3260721))) (node (node (lf 981871590588432522) (lf 954857684640104492) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8412634141899923931268) (lf 1026926275271098432) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2040037) (lf 134702523875376) (lf 2040037) (lf 2040037)) (lf 3408231)) (node (node (lf 88859811120685952352403462) (lf 1026915280154820652) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5302214727) (lf 9150593986731289870426) (lf 5302214727) (lf 5302214727)) (node (lf 1728691) (lf 1103503968992739416) (lf 1728691) (lf 1728691)) (lf 1026920777309929483))) (node (node (node (lf 109960827576452) (lf 7822284261949826400280) (lf 109960827576452) (lf 109960827576452)) (node (lf 12953460881) (lf 126456051843126) (lf 12953460881) (lf 12953460881)) (node (lf 16711884953) (lf 1130488178797658132) (lf 16711884953) (lf 16711884953)) (node (lf 3514795) (lf 882806693175001126) (lf 3514795) (lf 3514795))) (node (node (lf 10403094675) (lf 14630469672) (lf 10403094675) (lf 10403094675)) (node (lf 175926223028272) (lf 125358553464916) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332287299617) (lf 1130507971080994852) (lf 53332287299617) (lf 53332287299617)) (lf 3522881)) (node (node (lf 6375858207) (lf 13423181868) (lf 6375858207) (lf 6375858207)) (node (lf 110514274869385) (lf 1117012567778066522) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742765) (lf 134703329247300) (lf 7315742765) (lf 7315742765)) (lf 3449251)) (node (node (lf 10994736874783047434250) (lf 12885426228) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1513262256791076880) (lf 1117018059967381604) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 17114800375) (lf 765688905285763084) (lf 17114800375) (lf 17114800375)) (lf 868363)))) (node (node (node (node (lf 1204357) (lf 774702701744554008) (lf 1204357) (lf 1204357)) (node (lf 97318390292621) (lf 125357748158516) (lf 97318390292621) (lf 97318390292621)) (node (lf 51133264076821) (lf 1130496974085505032) (lf 51133264076821) (lf 51133264076821)) (node (lf 2089211) (lf 828753601236353050) (lf 2089211) (lf 2089211))) (node (node (lf 13758505101) (lf 8412724187497681911832) (lf 13758505101) (lf 13758505101)) (node (lf 12416639155) (lf 8265096208204882935862) (lf 12416639155) (lf 12416639155)) (node (lf 122610245066955) (lf 1103472078994309146) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277077) (lf 101166881570864) (lf 3277077) (lf 3277077))) (node (node (lf 1302675) (lf 112157300195368) (lf 1302675) (lf 1302675)) (node (lf 14161600707) (lf 136354877866086) (lf 14161600707) (lf 14161600707)) (node (lf 13134604257418382426180) (lf 138001058676774) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3293521)) (node (node (lf 12013838499) (lf 918844286689706028) (lf 12013838499) (lf 12013838499)) (node (lf 8043708269824413548682) (lf 8412697194487219961932) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17248936113) (lf 138001460625470) (lf 17248936113) (lf 17248936113)) (lf 864774695634010119))) (node (node (node (lf 2483134469) (lf 819738698689445912) (lf 2483134469) (lf 2483134469)) (node (lf 4228243495) (lf 1035944469373550644) (lf 4228243495) (lf 4228243495)) (node (lf 14967054535) (lf 1103503963624030216) (lf 14967054535) (lf 14967054535)) (node (lf 14093884496544902398014) (lf 104465953177632) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1302667) (lf 1035922479140667432) (lf 1302667) (lf 1302667)) (node (lf 136351858475160) (lf 112163071557696) (lf 136351858475160) (lf 136351858475160)) (node (lf 69825364451359) (lf 134701180551200) (lf 69825364451359) (lf 69825364451359)) (node (lf 3457321) (lf 1071964475802632260) (lf 3457321) (lf 3457321))) (node (node (lf 119307280490633) (lf 125351439925288) (lf 119307280490633) (lf 119307280490633)) (node (lf 125908377182403) (lf 8043735284817523802176) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007335) (lf 1130500274902138922) (lf 15504007335) (lf 15504007335)) (lf 3277151)) (node (node (lf 125905692565637) (lf 8486457131592242069548) (lf 125905692565637) (lf 125905692565637)) (node (lf 51132458639373) (lf 9371927890719907987540) (lf 51132458639373) (lf 51132458639373)) (node (lf 2007267) (lf 134703462613062) (lf 2007267) (lf 2007267)) (lf 94567328989228))) (node (node (node (lf 319495) (lf 9150404799263056248856) (lf 319495) (lf 319495)) (node (lf 35737416605737) (lf 1144039658134208564) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332287332377) (lf 1103489670241091596) (lf 53332287332377) (lf 53332287332377)) (node (lf 17248821441) (lf 7969786163542802956324) (lf 17248821441) (lf 17248821441))) (node (node (lf 5436088337) (lf 139646432870440) (lf 5436088337) (lf 5436088337)) (node (lf 140200686117047) (lf 16644636792) (lf 140200686117047) (lf 140200686117047)) (node (lf 140202699612319) (lf 134705073340448) (lf 140202699612319) (lf 140202699612319)) (node (lf 3424565) (lf 8191327257303536304202) (lf 3424565) (lf 3424565))) (node (node (lf 12684796045) (lf 94565113954348) (lf 12684796045) (lf 12684796045)) (node (lf 1630279) (lf 1116998268758081600) (lf 1630279) (lf 1630279)) (node (lf 136354878750920) (lf 1103489672657010736) (lf 136354878750920) (lf 136354878750920)) (lf 3441003)) (node (node (lf 126456052375714) (lf 9150620983040286703660) (lf 126456052375714) (lf 126456052375714)) (node (lf 7449731143) (lf 9371981937213971415130) (lf 7449731143) (lf 7449731143)) (node (lf 958549) (lf 101164196823048) (lf 958549) (lf 958549)) (lf 13691347020))) (node (node (node (lf 106507) (lf 9150449835259330035736) (lf 106507) (lf 106507)) (node (lf 3557187619) (lf 900825490804703286) (lf 3557187619) (lf 3557187619)) (node (lf 136903762026649) (lf 1130493676355878932) (lf 136903762026649) (lf 136903762026649)) (node (lf 3227913) (lf 972878685722574886) (lf 3227913) (lf 3227913))) (node (node (lf 1466515) (lf 868392) (lf 1466515) (lf 1466515)) (node (lf 869299194305118384) (lf 139652204838996) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101313240) (lf 1103492970386636836) (lf 15101313240) (lf 15101313240)) (lf 3227973)) (node (node (lf 1564831) (lf 123156845821996) (lf 1564831) (lf 1564831)) (node (lf 14564270277) (lf 1117015866312949856) (lf 14564270277) (lf 14564270277)) (node (lf 1957999) (lf 138002266783818) (lf 1957999) (lf 1957999)) (lf 3187075)) (node (node (lf 94569476931722) (lf 14630469684) (lf 94569476931722) (lf 94569476931722)) (node (lf 5704933395) (lf 138000521404464) (lf 5704933395) (lf 5704933395)) (node (lf 2089207) (lf 828755799320117260) (lf 2089207) (lf 2089207)) (lf 17046683659)))) (node (node (node (node (lf 1335435) (lf 1026904284635398168) (lf 1335435) (lf 1335435)) (node (lf 792728653582860428) (lf 139651399532596) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 102762974726246480931749908) (lf 138001058430984) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1711434936395595868) (lf 8191120065332397817882) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 13758734477) (lf 9371972893730832941080) (lf 13758734477) (lf 13758734477)) (node (lf 105015642841255) (lf 9150539923744552026166) (lf 105015642841255) (lf 105015642841255)) (node (lf 1126021967331868826) (lf 1130500273828397082) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3178785) (lf 7969849220534656024624) (lf 3178785) (lf 3178785))) (node (node (lf 1253401) (lf 1026937269984591912) (lf 1253401) (lf 1253401)) (node (lf 1613893) (lf 139654620758136) (lf 1613893) (lf 1613893)) (node (lf 13134604257418382180388) (lf 1130511269750145062) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3424597)) (node (node (lf 15235080355) (lf 1117002670294368300) (lf 15235080355) (lf 15235080355)) (node (lf 981897982089117834) (lf 8412724216084984234060) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1007735) (lf 1130525565012131902) (lf 1007735) (lf 1007735)) (lf 9328558120))) (node (node (node (lf 4630814725) (lf 1008889885857579032) (lf 4630814725) (lf 4630814725)) (node (lf 11879702695) (lf 1026940568519524404) (lf 11879702695) (lf 11879702695)) (node (lf 1777863) (lf 1103463281961631756) (lf 1777863) (lf 1777863)) (node (lf 9445881521099734106302) (lf 122058139484192) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1695903) (lf 100059182432296) (lf 1695903) (lf 1695903)) (node (lf 1581245) (lf 125357211287616) (lf 1581245) (lf 1581245)) (node (lf 12913288357382577569822) (lf 138000118136864) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3244331) (lf 972888582535184458) (lf 3244331) (lf 3244331))) (node (node (lf 1269787) (lf 136347495776296) (lf 1269787) (lf 1269787)) (node (lf 125908377215173) (lf 8265123235300205346880) (lf 125908377215173) (lf 125908377215173)) (node (lf 15503777959) (lf 1103489672254357546) (lf 15503777959) (lf 15503777959)) (lf 3490145)) (node (node (lf 125355399856260) (lf 8265123224305089069100) (lf 125355399856260) (lf 125355399856260)) (node (lf 13758972044) (lf 9371954912317672259668) (lf 13758972044) (lf 13758972044)) (node (lf 2023651) (lf 1130534361642156102) (lf 2023651) (lf 2023651)) (lf 1138740))) (node (node (node (lf 22541666230281) (lf 112160387203096) (lf 22541666230281) (lf 22541666230281)) (node (lf 11215908654132681310224) (lf 1144050653250650164) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 15101272277) (lf 1130514566540247052) (lf 15101272277) (lf 15101272277)) (node (lf 3227907) (lf 999900283352629284) (lf 3227907) (lf 3227907))) (node (node (lf 11879456905) (lf 954863182198259752) (lf 11879456905) (lf 11879456905)) (node (lf 140200551833759) (lf 123158993305676) (lf 140200551833759) (lf 140200551833759)) (node (lf 1843297) (lf 1130494776941264932) (lf 1843297) (lf 1843297)) (lf 3424567)) (node (node (lf 103364428988556) (lf 7527091331768779194412) (lf 103364428988556) (lf 103364428988556)) (node (lf 12027736546106338197510) (lf 112163608674380) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61030076604459) (lf 134701986218032) (lf 61030076604459) (lf 61030076604459)) (lf 3309935)) (node (node (lf 26940786663433) (lf 9372062976718496792620) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040714443) (lf 8486529217773582450784) (lf 16040714443) (lf 16040714443)) (node (lf 2007253) (lf 855785093397463048) (lf 2007253) (lf 2007253)) (lf 14630871130))) (node (node (node (lf 1155211) (lf 1117002668952191000) (lf 1155211) (lf 1155211)) (node (lf 100067571941522) (lf 9150449851752004452406) (lf 100067571941522) (lf 100067571941522)) (node (lf 52233044189259) (lf 134702523645972) (lf 52233044189259) (lf 52233044189259)) (node (lf 3195149) (lf 8191327237512327004198) (lf 3195149) (lf 3195149))) (node (node (lf 46732801122309) (lf 918839882200645672) (lf 46732801122309) (lf 46732801122309)) (node (lf 1153027620231119024) (lf 14630600794) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1859683) (lf 1103500666968145956) (lf 1859683) (lf 1859683)) (lf 3227975)) (node (node (lf 10625612834976808763408) (lf 136350985551916) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 972888033719779464) (lf 126457259835494) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 69826438291535) (lf 118759604838488) (lf 69826438291535) (lf 69826438291535)) (lf 3416479)) (node (node (lf 26941055131661) (lf 868404) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916739) (lf 138004682154094) (lf 14295916739) (lf 14295916739)) (node (lf 2023607) (lf 7969786150348663422988) (lf 2023607) (lf 2023607)) (lf 123158724870151))))))
set_option maxRecDepth 524288 in
private def p32194 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f2e6ae8f1b1ab53f262af830b09160e327b4c0811ed13f1e78d8dbc9f8b32a478d8caa9f87010c0354fc18ece1a2a368c0ad0d1e097433486d09f7f001c1ad4fbd80f201ec64e4fbb81b203446194fb980823ede2a6806e9ec701840568f630ce53ed6125829903a53eb60bb86230496188430b82e705d20a641804fab85460ba27b0c6230c42185c0588f54916f185c47d857911e9154e30b88b9117a15e445b42e58c46154c7d5807f05ca3d841258fad043a3ece0cd81f89f5b3d846c48f718c2e0bd414c82e29ec30b946848fab1ec234d47b881dd187a36247c9c0411ef704bc0354f719ee23dea7c0c28b05d63ec212ccf1704b13dee1728d091a6a062c02b8fab00fe3d842a986171ef635a412082171a9a01ec1188f7f1f020ba414581c90d5e1d9c34580c3078a02b27c0c5531f56085c6a6823100f6015c30b817b1baa3d4c056868b0cc21abc7b5828b1f013dfe7bf8cda9f033e041714f7b85ca342469a818b1f5601fc2a981fb0c46094c10e824703f2008c6498cb500f23e4c7bd8f869f27091c7d5807f1ec20f147a980c302f637527c3c22b00ae185c0568f670d160bac33082e30d5e0a2c0e442e582ee0b92332cf870d550b9666d82e50cca30f47d9812f1f2519967d58553043235347d6824b1a6a086c6b482290c2e0b9417182eb0cc93ece7d5804b1ec201aa7d8c2591e2e07227d7c7770d553eb67d585530436188c310861705ce3e3c1804fab8c463eac0b9815c9f57154c7d382410c2e3e041734fa98ef21a627d3c6230442089404182471edd3d862a986230c2e02bc05880b305ce09a47b082211f4b08947b7c19503f13d862a980b10c2e02cc17382691ad20bac7af80b5015e07ec31186210c32026406d839b1b9a336c1808c3d1b8a3dbc14c805500fa34d411581df1ec13bf61d086190c2e3c6c1dd8dbf1b66373402c83c9060a3e846ea83dd09ba137c77e4fa38eee1bea7d0c3c900b205b4056868b1f3f198437f83589f3b1a647cdc7790d11154e2a98d889f331a7c0c04f7d9efa1a3a7abc6230c42185c7ab4f9782fe02b47cacf630d3d3e4e31186210c2e0b8c174824106013e4605882708aa7154c7c7c1770c2e3e3614d82e8992705cc7a645538aa63dcc6a686230c2e02cc05e82270496090469a8d6903fa07fc6848c6d00960a6c17182eb19b6199461e806b037204d40118f4d02b51996332811f0242324c367c0ed023919960ef80d51ede05fc35286650d9e097a7c5c13500d53e26311815a9f0f1ddc3394f858d421de434945539f0e362417a8d6902ee229c2a98617037634240ed8d351f0a0a641744f8782ee185c1738f85914e154c12582411a6a35a40ed81bb1a113e0e3c587629f030bd46c44f7381063dca7bfc0d71b993c260428f089efb072433486b09ef7035466d4f798f1a1d563bf87549eef1ac47bac0ad0cd21a3a7b4c6191ed13dce12381f49ee33dbc66d41bb837600640e14f6f82c618640b28cb51edb02047b44f6b831e07227b4c0f5029d3d9e12c8f65815a1b247b1c7770d0d3d8630c80d904b21b2432d8687015a0f1c1e48bfe9ea718641ea83d117ff36fc78d8dc48aa7154c1728f5f17fe185c30782c31ec2092c1208d351ad23d4c45d8ee511793d4e0ef8c3d1ea615440374f6185ca185c0bb82e89ebf185c7aec0b101660ba27adc24b1ba7064c0e945538c2e0b9417185470aa600647a981d7187a34d46c4860b055e0bd46e98d6919b6049c0ef88168aa7154c30b82e505c63d746c4860b055e0bd46e981b91ad2336c0c98f5b00e234d40ef8c3c9ebb185c1718d091b12182c15782f51ba635a466d8f5b03c201c461e4f5b902e01c40938c3c9eb3064c0ea413b8c46188430b807100de04ec0588f578166037c7aac30105cd3d4e2e285b5008a011c2934f518bc63cfc31a4f4f81b601ba338c7890ce21dee3bd861e9e9b18647a5c081029d3b962f18ee485cb0a6c6c442e385ca02f41714f498c2e093c2c880bf05cd3d1e32385870c7d3d162ef833908553c9e2ef84630c19067e0ce819f0ba119be15f8f268c0f107439086070cde1dca79fc7890ce23cfa7a1c09707853cce2f18f329e831dac36ac77f0da919b63b6866d0dda0bba79fc7690c053cf613d80289e7717cc2ed86510556183279cc199005118de2f586369e6f05f417846dd8f161b7279ac5df07f61194084842c9e67184431b4f0d850a1b5e30f8f0d0dad3cc61b3831c9e5f09d40e382908e3f1dbc38f4f2d8c2e17bc31f47298f161ca236fc66d0dbe0a4a795c76f0dad3ca6137826701853c9e04b815c9e4b17142db8eee9e4709140f9473d89e21db43b7873c9e43005c012834c9e3f037c0354f1d86fa01c277bc3151ded3c6e04283db062a0e7a78cc25b1e2f1aac3bb86c89e2b185c3258f13857a18aa29ec3db0a6b0da429a853d0ba13c4605d80289e1f187c3a38f0d8ede1e020ccc19703321742785c08518723c261ee839e9e0f0f940614f05878e0fb2399c7770e653c0e30b8b1c9e03037c0374eff86f601ba77ec35907d23bee37d8ef98eee1c3a77bc08507b60e5a77acc2f091630e2779c2c10c553bc62e385b91ddf0afc3154eed8f161dea775c24903e93ba62e986050a323b9e3b587458efe1d12772c6050c6a3b8e3b48ee18f161e2276fc5d30bce181a76ec3ff080200a2301c5d30c05) (ReplayFast.packedGroup 6 0x1adc10d82d103760284371851107421d9c37b832c98f331e40908cbca0cb3fd40565063809608640ca81b89f3b1a240564ef9815a3e740a04693815a0fbc77c8686820300bc02a80cf00c61a4c08050619e66326a82fc08320794176041821303ed416e806817ea0b309ac1104fb583263ed282bc055018e02240319055a0161a02829c17320a30904173504b80f607a235bc6b7205f174c81746b78d6e1dc2824cf4d01de0582822c25705e5410e3119039809e012c0b050178c4608941118f89847a07e2781cf33038531be2a281be83873c0c47b81c3193e31bc60481df19460a7464d4c6fa072070c7c48c6f0c42010c03580b3202e166a81cc1151e05070e7c48c6f0386010c06f860b825201aa0e1cc090c1640943058f8918de40e4433860b1f1231bc81c80ed11ee188c8218c9b03ba325464c8127009e32c4086815d085201fc06e821b038602842ca85510a8a0ef465a8b7f07023fea305cf03208a4124825811f208617242de82a70c160aea827c719209b1ba4342504b9f1231bc0968866a08b4114824c6170482411e0bb82e6a08b3e246378f0311ee16d42e485bd0b8e329482182a71936077411b80ed02563264027810d085614940dd81bf03f6086c1098189188232747de80c7005a07ac04486838d821ce434150439e060a74651504181ba086c138503f8eda1bb2335c66b0e313e2607d8f88a07b066c12281f883a708fc0e9503b8c0a40de30f876b0efe1df235bc7610d6e078a819c7610d6d3ece0588fc29e073ecc8118ac3058618647818aff1e6640cc0769039023a05e481b8cb2a073188c310812b05f540de25a8b090c4213ea303c5d307ea116425486069ba708fc6e94fb39f6640b281ac6230c420bf27d9c9ff11ee1fc47d990339e663e227d9c6231f26328c8188c9f206632640d581db0292326c10e824b1f6540ce7c99031193e3d7c7ad804f1936077c7c58c08a063185c17a82e2a05f178c3024f979f2e3442395c77f0e551db63b7876ca05b3ccc652502b9e66328a38ec77f0e3940a61cf8d92a04f07e469e5023a0463c0a812c2f51945408e1628a70a0433dac162825ea03f364c1e98da09ed302047b4501d82e60ba27b4c1f703ea008c05e8f4c9e6705c47b447898f161e2479946938d261de433a501b993a157c6554f559eaa406a7abc0b11ead406e12990129eab052412986230c2e188412781771ea93bd677a8c08a03308a41158d0c8293094c0a48f97049e3e3a80bc04320313e4e0778c928aa714ec2c841498c46154c12781491f2604d480b817302b5405e30b90169f2705242a9824f1f26406630b806b00e202d42a685908293052400b8f8d0aa6093c30b90188293154c1278617029240660bb901785d20aa4173414982923e360bb90189e33185c2c883c50da105262a9824f1f763e347b98617202e02fc2c88529003a009430c80bf073e008c11581c500ae05247de81b91fa622c445c8f65070a3c6280bc025003a008c2a9824f1f763e3411581c500ae3dcc30c861705ce0bac0dc8fd3116222e43ce8f67078a0e142c8839f0a523c6678c8d449f1b154c127861702c63e322a9c57b0aa6405c0b18f68a02f3fb480b50198536047280bc12f05363d7c035455392fa0b947b9857b202a157c0b181c50b8a16f47b4901702da059466c8c0d0896077c2a95017838a18642e285bd181232ac0ef8f1b0aa7150c2a9501582c632fc0b28f69193915ee129857a9f3702b47cd86bc8d771ddc35d50138c42166a808c0db00d53c760228f1c9e9f01047a7457b85ca15ec7cb46618c32351478d8d428cb7015c11780ad0d16198435786870cb61b248084f878106091c0fa81f903f606247c350118c2e3dac14582e305d6097a807c18f0a5e073a7e0cfc11ed540263b386ae9fa7076c0ef8c1099c7081c0ff8ce29f27188c00b8041192605722bdc61702ee0a6c1718f5f05d20bac123857b01aa032c7dd8f93188915ee7b48fbd0c4615ec65f9009023e04bc0958c1718f605fc7e9900d8d46402e3b386768af73da4311857b2013402c08e457b823e04bc095857b0cb619cc34f817f181a3f4c639457b80ae08bc30b86870d5602b41e983d72002077c7ed857b0afe2502800c619185e3c6c6154fd380ae077c8004f9785ca08bc7d68617200e40247e981771ed20a6c64d82e3197a0bac0b2900d023a047c0978c1500aa3e5a806cf690c46402e076815a9fa701d403c807b193634340b98fd2a013035465e50078c320f4c1eb8d251e36348a802c0bf05d1400e30c8f1b1b71400601780609fff34942978db48cff1de433f4f659eca096a7fec28b1ed53fee30c8c9b195614bc78d8ca89ddb16c430f8eed0ec53fe66dc844b1b953e0e28c85b11f061d0a7e0cfc10d5d3c666928c2f1fb6034478c4ff782ca02b40458ff58d0e1ddc33e4ff3809a02827f8c6231fda01b47f7c12902b53fb631180410086057a7f5c02d0cd201940e586730022196c37d835a9fd30f4c1eb8db49f7f1c14335c0ad0cd61a42334c6ab0d62196c33486730e063efa7f3c6611fcb1a2c0564fe3815a1a1c345865b0cc219cc37f8fbf9f7e01927f0c7670dfd3f7e26e84509fbb015c02c8d229fb7063c0e54fd98a5e3f5e185835e9fab14bc1ad4fd39e9a091c7e8c02303f13f3e02b81c91ed6062469b824703f13f3630c83d307ae)) (q (ReplayFast.packedGroup 6 0x1884311817705fa072414590950c62423c83b8ccf0916347a84ac0bd016e34f46aa81f5212707ec12d508f8c6241dc176908f1a3d41de03c83d90c32185c5a29077211f122c6ae47fd8c42188c0bb82fd07b23ccc0b186171936329464a8c9f0c62077c17687fd20ed41ee0bb84bf07b23ccc0b1807b20f6326c6528c95193e077c1769076897f0f6483f8f3302c602fc05b80550c3212fc7818c9b211e3ef464e901b015a157c78d839f0d163fec65483030ece424637f835aa11f3ccc0b180bd00aa1adc63b8c41193201dc01681dd211b02b4845c6870eee19cc03244bf87b241fc0b1805500f202b434587670dfe41ec842868d0eba1cdc34387770cfa05dc05e80b7211618c425f848b1a8a07d435b81fb20c2317a845c079017a02dc69e81f50d6e07ec8308c54897f058c25f50898c32185c69e8d450c62122c5eb5085817e02f405b80550c320e041cf8027060607e46868fd50cc141ee1ec907f02c6015403c80ad0d1a1d7437286890ef21c2434c81770c3217142de907b1e36150c05b80bf0c3205dc1ec816300aa01e405686890ef21a64384868d0eba1b9483d839f06063c6c34587670dfe421465e8fd5199942160bc862109f602dc30c80bf02ee0f640b1805500f202b434487790d321c24346875d0dca41ec1cd83a10d0e1ddc3878617210a18c458c8b0d09d2400c843c52f1a5142166cb84e907d141ee03c83d902c615646c9848b0abe41ea2acc6190c1e185c3188b0305a62c742458489090215742ac8d2517f6420e147828d1dd942062af8afea0ff033c83ec0d319a53dde7bb81caa0f70e340a1c00f02851b8e35787670dc60b3283cc61907a60f5c68041cd9e2e073283bc23900aa03446465075845602fc05e86170b2214a40e58f179e2e097a839c1f9197d41c63bf87658eca16c2837c18f03f607a268fc6190c2e347c1628b02a0db186455d506b80aa07740188060a0d3402c366506783f64182813c0bd016e06240c79026a0c300b4044505d8a52164281ac089189940c611982291aa940a605f80bd0c2e0f3c1e98dbd1baa408e2a085909f3b157c6e14f95847635327bac2ed04bd3dbe29481d49aa313a41f74d49813e088a6a0c0bf017a185c2a94d2d87b23d4a68fc61914d134066678f1b1999339e2ca8cda992302b47ca8184991b02b4642c6870eee1b2412f4c7b83f609c20a4c3d10159017602f814903be077402e8ceb18f6354263ed023158531ee63b8d3b046201ec3738cc68d831ce436046e780aa049c8158d8102ca10ec6c2843f1ae60f54056868b0ece1bfc1ae852f0b2a362202ec14903ba077c02e8227046e08c419686e718ee31cc69e432d99ce34dc168c0831edd01760a481df023e1804311862100ba330c0908c7d04aa347a02ec6010292077402e805f05a20cb4373cc7319dd0cb608f805518ee1b9c09081271e6631cc7de832c98e70a6c818432d9e66188c30c8c85205a366c02780ed02ca043421d840d085205746cf8d8d00fe037410d80a1037606e41d08511004e0cb437a87790d1202b41e283d120511b9e08f8cc905ea0aea168c62305a203ec799815a85a3180408f82bb05a231dc300814900ba017c08f805505d631ec65f8c7300f60adc1458f33192a05ac68082cd1a5a1b9c1e28f7498f70b44300814900ba017c08f8055024e0adc0b382eb051631ec6808c8d08763242680cf330c4616d42e3804f01da0434206815d00fe037410d80a103760e842888343085610ec6d7832d059a1bd43bc86e098f73ccc63b8fbd02ce0bac31186191a0234b463d8d49009e03b4086840d085205746a0807f01ba086c05081bb03720e842888027065a0e7c37a8d450ef20f447ce4d2d831e0b3430b86e30dce1d9c39c86af0d1e073c056852907b23d4c12185909a0331dc1758167078a3ef4056868d0eba1b941664c77832a4172168c6010292077402f811f00aa31dc65c812702ce340479980ed193210ec6828d2d05160aec175807905a21b9c39c868f015a0f642ca8f5285a30b4431885951a1134b621d8d051e66326403c8619023a02dc05f843f19ea0f54056868b0ece1bfc1ac830306160e7c67c46f78ece1bda0a4c1491a5a049c65e4c79837606fc0ca8220829331e468b90351a36052411d822d1a6a16546885035823e09560768f8c829305246268c791e66326c68b805d00be047c30080550c46188465e825520d6347e17e82ba84ab01dc12a80ad1fee1a2c1d087670dfe10fc691835906060c1468f805108520ddc1a6432b8dd21c1212ac2551a3605ac83042559f26095464d414998f2345c0a88c9b02920cac12ac1651979052681a8d1103c208b412a901919be346c10c8148a06b089c35b8d0d046a41a235bc07f042e07d2195cc791a2e047c30086170656419c15d82b7053640d412986b71405419e0a88c9b00f2012402f811f00aa0784688906b015a1a1c34587770ece1c3c37f906708520ddc23d84df20da0d341d083e91a5141b6181830d06b2348a833d06b00fe186468f8d2907de0fac1d083a31a4a0e6c1ee8cbd09d234c2195cc7902a2326c03c804900fe345c02e805f023e180402a82bb056e0bac145829b1a3640d4076810d081a10a468f9067035e0cac37a87790d1202b4835d00720d3165469a432b8c320cac1968303060e0e841ce8d24a0cf0374129807f19be) (ReplayFast.packedGroup 6 0x428c0f38233214e021478d83df07360e7c0618591004e006c181830f018a0f0c04c80dd0a7615140de8cfd1b72348c6668d5b0796077c3354cfd82da01e402a83d51f4233f46948cd31ac2077433550a7891605b403c80550c2e370406983cb015a1a2c3b386ff214e164429490af0a7236d2857c3cb215301541ae50a780f2122c6e080d302da01541e580ad0d161d9c37f86890ef21a641f18db50282003c1ac50a3891605b403c90a320f641ce8398660a14737041e58fc89eab07f47aa50a19f1e3612845cd93049e422a7becf7d0159422e7c78d76a0f7020c12481f9004e18641ef839ea0e70f542458079001a18647e4808507be0e6c1cf802706060c3c1e190731f42351c12481f89f4301e40698fa0a0e7089c11680c303f2037469b4fc980aa333c6a280cf010640f412481f91a4a065411b8f9d99f2350605681dd0062422a25fd0231b71003683f84bf1e6602fc05e86191f9200346548f1b20464282006c179097e417c0068d41017a02fc7e48f9d05ca08d483d90299ee234ea006c4bf1f9240a40068f3320be3ef40b18055015a1a243bc86991f7a058c0a244bb8d1a1d7439b8d3d197e352c6a68631097613a46a346918d2202b2006c17900193e767ce8233046a36448118da09f3b417c69e8d4320463e52167cf9520e5003625f8fc92052417c84c8f331f7a058c02a861902ee427411980ad0d121de434c86bd1a82050400681e903de07ec1678dbd1baa3c6c7ce42cf9e6612fc82f8fbd02c60154056868d0eba1b947e4907b016202f42458bff0c62428c1675029817e02f430c90a71a5a36f48149084a14f408c6de83cb1b712ffe30c8bfea13b18646c88d9f1e36122c6c950998cc2122c6a54fc99e6612fc82f8fbd02c601546a090991f9232d464e90a9046a02b2839cd3d046a36827e4d0a72132350479984bf20be3ef40b1805502ee41cc69e8da1046a02b434487790e1242747e48d92a13b3ccc25f905f1f7a42640b18055214e35046d08d3d046a02b405f80bd016e186484e50a7897e3504799905f1f7a42640b180551f2a02b485390a9a132350425f80bf017a02dc30c90a1213b42741cf50a79e6612fc82f8fbd2132058c02a8d411f2a02b4346875d0e6e429c6a68d47197e42a40bc8d4b0c6213a425d50a79e6612fc82f8fbd2132058c02a8d411f2a02b434487790d7a1a640a0800f001a07a40fd90a6a15b10a4855c12d08f542a679984bf20be3ef484c816300aa35047ca80ad0d0e1ddc38780bf016e18646a38cbf02f2352c24584e91a8a0fa41d0839aa14f3ccc25f905f1f7a42640b180551a823e54056868d0eba1b9434587670dfe41ec05880bd06b614a4852c1d904e20a2c17582cca1470bac13850a1897e417c799909f9e06406c65a438d8abe0e327cac2331f29427634587670dfe0c0c01380551edf3dbc1ad509b8c46057284ccd4107ae0f540bc8dd48d2713a434950979ee2361284ad00b0e25408e30b9022870f08cc0078011028e0e1c0f74fe380aa3f8a847cfbf06b9421678d8dc2a0fb07bc0068140a0f718846a0859a9fd33fa46df83cf1b893f160ff8fc4a0e705e46cf4fc78d0e02b27e2c2ed12d935066a084be9ea740c41168d3c8cd702b47b286870eee1b247ba8d3d03fa33ba25fc6230c4205e40bb866b197a346c69884bf05fa344417684fb1a52339e2748abc897f165425f466b817a12fc0bc80b700aa3f1c3358cd9019e3d4c2ca8d6705da41d40c4818f19cd3d4e33584bf02f2077c2ca8d6699cf07e46a5466b9ea602fc05e8617097e16442948f3302c602dc02a861919ce19ac64a80cf190a34040fc802703120e7c7bb807d195534067de8c9d031e3dda642c61907a20f547e2466b99ce3d4c05f80bd0c2e12fc2c8852902c6015430c80790cd6321483e8f7707a20f546804c85817a02dc0c4818f20e519ae067807919ce3f1c7a984bf02c601542ca907b0cd602b41768c84a0f702fc05e86170b2202dc1e883d5204e0bb483a8189031e07e433050278a72356a673c4bf0aee077c6738595019e19ac1e58d608cd73ccc25f907700f215dc6738f5302c601543359026a0ef165464f4ce799ce330a813c4bf0b2a35446b04fc79ea602fc05e8617097e1644294817702f2058c02a902d1992409c6cf8079019e3f1c7bb81df0b2a35527e3c61907a20f546c98f1b1b213d4e05e81771e66188c7e38237045608c469e8f531aa93f1e05e81771e66188c68d8233045a34346888f538d6e057225fc177097e1ff63fe82390476346a3fecd35046e368225fd07f02f212fc6ea8f33196a01e40b180551ea602b434487790d3218640a08145001e122c6e28f1b1b7e3e846e644bfa0fe05e430c84bf1a621ff41e983d7168b3f1c6e147fd8ffa352c0c78f33196601e40b180bf016e015430c80ad0d121a2c3bc87670d7a1bfc0f7855f1b863c6c1cf8dbd06063f523fecf33196601e40b180bf017a02dc02a861903f2009c0ca839f1a0a370c0ee803107a6423225fd07f02ee058c02a86230c32185c31083d9097e0bf483d87fd00f202b434587670dfe421483b8cbd1a3634946888631168941de05e908f20ee077c0ee832ca11f1884311817705fa02f405b86190c2e06240c5902703f20cb43188cbf1a8a2d16176848b168941de1ec816300aa01e4056868b0ece1abc34387770d92))) (q (q (ReplayFast.packedGroup 6 0x1d9c37f90ae8ab3120410085591fce157406880d31b2e09046b0455d8402120424485591fce3684042861901820e7c18182271e3634b40b6807900aa02b434587670dfe421c120855d19fa14bc7cb50878402368402a909d1faa346a7f3c0850c3203041cf830307360e8411385bd1e3617142a18d2d02da01e402a86171fce02b406990031b9a18c48438b189fcf089c2de85c50a8605b430b868d0eba1b947f3863105a62c6484588fb038e34a27f3c68b0ece1bfc696805506b236fa2acd07f091208047f38da1046a18642408f1b1a5a05b403c8055015a1a2c3b386af0ab215748518d2d00f205b46d0823500aa02b434587670dfe42d429790aea16b346c7cbcf971a2d15766d08d911a4615746ad4559840234b403c816d09123f9c6d0823500aa02b434587670d5e18642408f1b216e01e40b6823500aa02b42ac90b4a173364417382f51ae542de8518db88ab31a1c3bb869f001a1564841d08309d2333285ac00d0c2e3fce68d8ff305cd156634587670dfe1562851c235001a015430b8d291b2e063c29782e90516073a841c6171b220b9c175818319993f9e10085bd0c32120478d85c50a8612240b680790c2e08cc85186311632420c0698fe6a10718c46968055015a1a1c34687770eba1c3c372908305a542ce06e83c2a10718c430b85bd0c323c6c2e28543163234b4841852f216634a2841c6172106348a859c52f1aa232f2851d0a301a63732851cd35046616f430c8f1b0b8a150c6968055015a1a1c345868d0eee1d9c3ae870f0dfe1b9430c8f1b1b7e34b48518dcd18db015463650a38c2e2c641699083838e23ea636c0850c3212d41ac83e906060e841ce4489801a185c2448c6d20be34f47d0c24b1f5531b610084891b4234b40b680791f4231b41138247047a427468d8d550a5e03440ef8fe298db3e8410084891b42120400686170cb631b43fe822f04720b9c6888ff385ea345a636c619010a07e4013839d074206540fa81fb1e3634b40b6807900aa188405686870eee19f46364fe79a5214bc6dc4da185ca36827d0c4891a7a3f9c1008d4d1a1a08e484c8481010a1864060839f06063e827f3cf8f1a7512262448fe7047a08048094db380aa34d46b48db303be00cc0324fe78902021430c848901820e7c181822721323e867d08d4689131204100865b0912417c84c905f1a8e34b403c816d00aa3e54056868b0ece1bfc34387770e1e42a429480850c3207540138c63873a0e841f5465b81a2031c0698d471ac21adc631448984020b0c3fe861909023c6c0428d2d02da01e402a8621015a1a1c3bb867d0912196c0fa81f903f6009c0ca839d074231b62cd86b718da36be016808c98db313462d8c490a5e07747f1465b840234b403c816d05861ff402a80ad0d161d9c37f90991a1a156629790a88913021403c800d0c3235340fa81f903f6009c0ca839d1a120e8477e8031011a31b2240c20109163714696816d00f201546e080d30902089c056868d0eba1b942448d450ab2364c12582411a4a35742aec1df0cb515663108559047e166a2acc48b0ab23712244c621047a166a240c48b1b82034c1008dc509021224696816d00f2003402a86171b5e351411a80ad0d121a2c34687790ece1d7435e86af0dca15747ce8fab1b253e766e28bfb8c62370430b862109f6333c2748b0c8abb08d400686171a4a15746c982e905ce0a2c335455d9a4a063c11a8bfb02da01e4307863103d207bc169856f0aba420a6d7c055010640f40fc8d25032a08e47ce466b80aa3dac0ef8d7705ea35722acc16d046a1562100c6190cd608040428f1b07be0e6c1cf8dbd07420c0c1878daf0066372c03c805501a60f2477d8227048609341278d671a62367c0ef816b21193bee1e480d30c2e164429483eb1df60d6a100c66b1b8612142468bfd00f201543078dcb01a60f1c7f382270486093412782491ace34c46cf8d4b03be063c0b580ad0d121a2c3bc87670d7a1abc7b281ef1ed608042b090829fcf19ac6e58fe72146352c7f990b182ca3362853c1df1e2d3fce30b85910a5219ac6e1800d2162367c1748ff3214e3f5e1e380551fad42c630b85910a520f1c069807900aa08cc05686890d161de43b386990d7a1bfc1c3835b214f14e46de435b80aa0d6a851c00d0c46020c0fa81f9032a4286061826d012a08927f3c66b1b86372c7f390a11b3d3c5e78b8f6aa1230bd46c24ff39b860f1c069807900aa1bfc3b3868b015a08c41518d309fcf19ac05a80bb078e034c03c805502d635046a58233015a1a1c34487770ef21c3c35e83eb07420e0c1d183a903da36bc6348fc583f63fca6a0c055207a07e46988195046e35046824cfd80aa0f547f38055212119ae335824f044e030405c848b0c3233f484e8d931b2e0e7c1818fa099fb19ac1268243044e030405c84810912122c0b6807900aa186467e8fc51e360e6c1cf83a1061e422c6948d611b7236a40ef80d107aa00cc846508b82da01e402a80d3079641ce05686870eee1c3c1f54fc580aa183c5fd8dc11aba349406983cb031e077c0568f770d0e1a2434587770ef21d9c36486bd0d5e096c0f781c90ade14148414cfd8cd60924245816d20e519ae30b86210cd6164427d854d0c2e2b6425a8ace8cd719ac24583df2115317e62f82211f8919ae161816d00f2003402a86190c2e) (ReplayFast.packedGroup 6 0x8e462443f1a0fe0fc2242c6990d7a12121f8c201091a0e041ee85850d560fc480185538c2e0f342a98bfe87e3021430c820107ba0e7c1878f1b1b4a185c00684dd09be0e6c1d08d230d6e16546ad900303be00cc02a80650cee1d9c38983f08d6f186478d838117fe0f346dc46ab8b0a080430b848d07ba1adc11983d707923bf42a98659810a18641ee839f061e0c0c0128595046601e400680551a5235846d4818f03be00cc03286730eee196435580131ed603941458c89023a04ac6bd4efd810a186410083dd001a0e6c03c813f0c463bf40ae4ccd810a18645fec39f061e0e6c11f90b30185161624680850c3208041ee839f0c2e003426e839b07420c0c35b823300f205ac02a80ad0d0e1ddc387868b0ece1bfc2c284df07d2400a246c20117fa12346669082a04709348114ccd84022ff424683d3070a33342ca868e999b112c16186230c42356c66682fd210f0bb45614f05a01a06125fec6b7046605ac100807900aa02b434487790d321af45fe8f05090a420a782cbfd040236cc34790671e0a420e2258db4a0cf185c2a94f058c32080430b800d1b66137426f86b7046601e40b58055015a1a243bc86bd0d0e1ddc38784b3210e063c0f783831e0a3fe2830c0550a523ddc0ef90269b670f841f28dbe97fb1adc119807902d60154056868b0ece1bfc344877906b21a6403c8bfc890b08cc0b5807909092ff600781408d6f05ac10080790d6e0e045fe8db320f641845ff83cd200541861eb83c91b9936ce1c086611a830f246a34bfd8c320f74042839f061e0c0c0138f1b058601545fe903d20f607e43fe823d015a1a1c34587770ece19cc37f8db30b0a419c6914bfd8c32185c00683dd09ba137c042839f06060e6c1d083810cc2161437d87770e1e0fa46a346b784020b4c5fe86b7047605ac100807900aa02b434587670dfe350482f8d450cb633f26a0c6b7047605ac1008d4118924184100816b00f2420c843c44b1a45420e11d8055015a112c833507da12607da833c0830d161d9c35786870eee1b24339823b001a01546ad81df20ce07ec0fb8023031206540e48cf5051641ac08f811ca0cf08ec12d5061847601e40b58055015a1a2c3b386af0dfe0d5c81a8d251ffe35740ef81cb00220d7a81ac07900aa3f66056868b0ece1bfc1044fd586160154056868b0ece1bfc7ea4c49810601e402a80ad0402003411e8c770a5607d40fc81fb031231247ec8fe78c32185c31083e109ba3f8e21b84fc9fb31a1c3bb867d00f233d462d80310111312603c8055015a1a1c3bb867d189200c481a80550a5e07747bb4c498d0e1ddc33e807920c231226a0c23b00f205ac02a80ad0d161d9c37f8d451a1a318c67ec44b1a85318e02a8fd88d6f08041698dc50d6e2ff62258fe88d6f3534041903d05861ff40b5807900aa02b434587670dfe196c347c44b1b7d196e185858580aa0d62169c61707ca0b4c2a9c24d0aa50b4e2ca848105a6112c296c48d1b6a0f1c6dc448d879e0f246e04481845a08dc68842d38b2a0f940b5807900aa185c056868b0ece1bfc35782d30896350c240824920b9122630b82490a721642240c0551a46350c6ad8083049207e40ef818903950b4e02a8fc904130c2c1ac42018c32080424082091e3636f4244858505a6367c8588dd50a5a08d41eb807900aa063c246852f0d6e3dda169c58500f205ac80986191e3637546de83d7046a015405686870eee1a2c3b386ff0cb61a343ae86e50d121de435e870f047e372c347835b0a5207540ec8189051607bc2bc82d28d1f021430c830318c5196e6ea8dbd07ae0154698852f06b9122610084811baa18641048f1b1b7a0f5c04280791a9640f469882390a5e196c2448d9f02d61a3a32dc4811a96034432d823d1acd1a3e042903d1a62186478d8dbd0d1e3f8c35bc1df1acd1a3e042823d1a81082624082090b0b034c6e5455d9a6237542e285bd1b7a150c2acc52f162914ae11e86b6841308042408dd51b860f4c1048d9f0912352c2af852b0a5b34c484b8fac8a5712042468d6703be23da246c00d0c2e090484882e6891301e400680550c2e020c81e82471a6207e41748239031206541458d0503ba072435887390d1e42c40564209840212046ea83d300f201540b5823b015a1a243bc86990d7a082482f8d4b090b157c83e4209840212046ea83d300f205ac02a823b015a1a243bc86bd1a6208246a5855f031e07ba104c4811a6208046ea83d300f205ac02a823b015a121424684891ace077c041823b015a1a2c3b386af17fa183c7b281fb03ee06240ca8f7703923414296852b051a0824776448981061a1c3bb867d090201e411e86b703ea419c6344481a0fe122410084810ab215746d082351a5a05b403c8055015a1a1c34587770ece1c3c37f8cfd1f5a42742c28d9699fb08046968489090215642ae8cfd1b41161604280550b0933f603c816d046a33f46cb8f711af533f611f8055015a1a1c3bb869f0c323c6c006908300aa31b605686870eee1c3c34587670dfe02142c2c61907d60e841ac8303073915760b680790aba08fc809455da0fe08cc6968055015a1a3c39c875f0d1a1d74372855d0c620b4c1458cfd0b0915766968055015a1a343ae86e50d161d9c37f86870eee1c3c30c8f1b1b7e373463682d30516157467ec52903b1157602a80ad0d16)) (q (ReplayFast.packedGroup 6 0x311478c8f670a52077c7eb8d24988b003430b80c105d20a2c05d8d11065a07747e74bff80aa34dc686822b03be3232347c0c101760e3403c80550d1e12fc0fc8195091a346c6aa8cef0456077c018908c891b0e3403c805509021232347c3df016a02ec1c6807900aa40c405686870eee1c3c1f58da90742346c6c98d5507520e8c0ef8f6518aa3f146c644bf871a01e402a8d371a7a08b4246cda901590e36006838d20be08fc24683c50d1e2ffc25f8d2d040200346b98fe71b712ffe34783c5079e33346e0468f878a0f241e683c717fe408c6668db4891b0e3411f800d0d1e1232385c6190c2e3f22246c38d047e003430b8fab091a0e3482f820100aa01e46cb8d3b1a8d12361c6823f001a1234347c16b188912361c6823f001a185c7d5848d071a35ec385906720be080400686191ae61a3c6668cfd15fe157c7f38db49ae718646de8d4b1baa3c6c8408dc28e170e346bd905f040218642ca8d730e1535ee1c6905f00f201542ca82cf028535ce25982010c32185c7e48f9e891b0e3411f800d0c2e3eac246470587c635ca246c705091a05ac66383e11b211c2e69e8d911b423c6c8408d928e0b1c141c6820100f20154246816b198e36841ee8d930616405438587670dfe35ea246c38d20be1c14167848c9af735b411f829d03b214a41ae4705871a417c100807900aa0f941f18cc70e0a36446a18d3b8466051605686890ef21a640a24cc782d605b46cf470580f2015466380ad0e0a34ec1198d6c9a770e3482f87051a751b9e31084e909f61b9a663c7051b5235b2382c38d047e162414e81d88dcf186457c435b8d161d9c37f86890ef21a647eb835b1af6364a1c6c00d071a1b9c382859505ca34b41eb8ff88e0b0f141e48d7716891b9e1c6800d0c2e090417382f50dce059466346e78b2a0e341728241001a185c17382f51a2e003430b838d04820b9c17a82eb00f2015411c80ad0d0e1ddc663869f0dce05fa1c6c38d1b2e0e3410090030e0a16546d2844b1b7136961eb8dcc8e0b18642ca8d2d1baa0f5c1e990851fe5196e0938180891b01e402a83f1815a1a243bc8699040205121c6c65b071a346c1f8800d0c32185c6d284dd0b2a137c631848d0e093696100807907c20f941ee8d911b42364c297830b1fae405437e8cf58ef21c221c6c38d0cb70f241e683c70b2a2ffa1c6c3f1001a186430b86210cb613742ca87fd1fc60e3262dc083047a030a1c6c6190c2e00342ca807902d60154056868b0ece1bfc38286890ef21c2435e86990d0e1ddc387867309ba137c6918dbf07d20e841c68db5189b02141cd438d840201e467a83a9071a316c2958d428e0b0154626465b82d60fc403c805507c20f941ee87fd015a1a2c3b386ff0e0a348c32d8d248e0b01e40b58055015a1a243bc87090d7a1a6434387770ce60f841ee82010e0a36d46d28cf507111c1603c816b00aa050e056868b0ece1bfc34487790d3208040a143f1840201e402a86190e0a2d148018d9f1b2205b478d8d930b2a1ff46d080ad0d121de434c870907e240525a2c61907960f1c5a250038b2a1ff403c816b00aa400a814c23d2051413602a80ad0d0e1ddc3398065000a3dda814c08303ea409e13680c2874b0e947765015871a0e2469e83a90a563152801c0ad0d121de434c816b040201e40a24ff38c32185c6de8dbf1f9318c45814da5846e02d405d807907420e8c1d48da518b614ac0268d4320de028267ac16b00f20154003838700ca350c0ee8c7719e91c1603c805507921c142ca87fd1fe6367c0b68fc89fe71c142ca87fd079201e402a816b1f9302b434587670dfe31327cfc62109f6080430c8dd51ee3336c77ec4e915f131361ab835906ba0c0c1858b151ffe3712382c3c900f201543828d9f1a3605b42ca8da10ffa14bc8474705879201e402a816b0e0a1ff4056868b0ece1bfc34487790d3205ac1e4820100f201540a1c14306b11c161ef816b018202ec1e4807900aa36a40568233046e3f24686830b0a5607d41ac8c4d03f61c141d4904d1b5d36a602a86890d161de43b386990dfe0d646bdc16b07e3080403c8142840341fc100800d07e235de30c861709ba1884644c43b09f9073600680550c2e093c17382e90b220bac14585290a72409c69181df0399318e2258d90989302b4343868b0eee1d9c33986ff00c6001c1ac46ab87920154355824f091a0d64181830b162a364a622c61702ca3eac66446ab8792185c2c885290d552c5630c86b7810a0e7a355c35d091b1bec3bb870f07dd0fc6100862107ca166c006861701820fc410083e1217208041f286210b36003430b80c107e212346cb82e705ea35ea246c20107ca18842cd83f104020f74355848d1b263dc46bb448d8d560fc410083e51b42123411a83c5018201e402a830b0abe1adc0ea818903de3e7c35f46b78a9a2b52355c3f1040212341ee80c1001a185c3558d9305ce0bd46bb46ab84020f942de83e10b8a150c1f88da10182003430b855f162a14bc7f9448d84020f94310859b07e2123482f90291a7912361f8820107ca36841ee83e1078a030405d8079001a01542e285bd0a861adc355848d0a56343411c8c63202a3efa246c48d02ca3112355c08707520efc35546b78c2e35146c981f504d60b9a355c61715ca2ba42c2c57915c512361f8820107ca36841e28c51189a) (q (ReplayFast.packedGroup 6 0x1bec3bb867300ce049c64a428f80ba326c0ef828f049232740c783cf00fa08b40688f0300aa186430b8143015a1a1c34587770ece1b2438786af04be072465782c507d60e0c581428f8616017478186190c2e16442a68caf1df60e0c4854201a0623d4c69b414f828a3ccc02e83e5028641fc1f183c500aa327c6558ca9045a01f47ec414580ba40b42ca800d0c3205140a7905f047e08041c6808517f9053e0a2805d001a1864147839b010a3c6c1cf8ca9004a053a1cdc595028a3ccc006902907190a3e2ca87fd028a017400680550c320fc41c0808507360e7c1d08027004a0c0c1878f4d194e32d464d8ffb00660f5c1af86fb0dfa1c0c3bb87790e721bcc32e86b106520c9c7c4805d1e0615ac2818bf500aa183c7de8c9d031e3f6c807801303ba0a3c14683f71f050fc62ca87fd1e660d5c7f4805d00aa32d464d8cab071a14bc1858c7706be3264381818b03ba1ce435881ca8403188c30c8200871b017484f4145828a01741c641458b2a01741f88145028614c482f8f950a5914c602e83f1028a050c2ca87fd0a59051606080bb00ba3c0c0068db31fce0f740a2855f1b6914b679980d3078a030405d805d1e06015430c8ca9196a3c6c80d8cab18ee14ac0fa807d193231040fd80ad00620ea47fa808c87e3165479983f0897f35342978d0c87e3034c1e2805d1e06015465a823b07e2417c7de901b07ba050c63643f180ba32d411d80d3078a3c0c64d852f097e406c1ee83f0897f017402a8c770a56326462081dd1fd50fc602e8cb5193614bc1ab85bd0b8a150c11d80d3078a015430b8143196618c440980ad0d161d9c37f90a8871b3ccc6574387846e3432100c081029e03bc06180dd02c107367d18672828b017400686191952350c7e8814e828705bc7998cb281d3015403e8fbf1fad017683f8201071a03a40a2805d05ca3eb40e6900703be0e1a02ec38d00ba03a41e282010c3235848338142828b03a41c682010c46186430b8621028a07341f88aff160615f417e8cdb091b0bb455d43f181d2051402e8619203e368478d83d71b7105160a280e900ba18646cb83f11b723c6c6e083d11ff10fc607483c520ce01741e783d51b8219646e542d39a3e41b20a2c0e900ba0e3410086230c3218840a281cd05a60f5c1e98db905fa41e478d8d93074b0bb483642d38c4618643108da11a9a020c81e8d3505fa336c0ef82ed120507367e68d68828b03a40758d3d1a8219841c083d105a6352a075c3c520f6122429640e9871a08040758145039a3eb407483878c3223ba196c05503be0cb20e6c14500ba003430b824f05d207341518d28839b03ac0e68229001a185c0a2835b849e0ba414582e705d6015485341cd828a093c075805d001a185c174828b05ce0bac02a8d47010640f47b981f91a5207ec0c481df04563ec20a2c1cd00f20154075838d028a417c7a983f084c30154056868b0ece1abc34387770d92077c81041cd82d60594664414581d6017410086190287050c69440eb80ba0e346b0405d871a01741e283c9078e2d142a980eb08960f2410086191a46050e0ef88ee81d718647e5405d871a188402e859a81d3077c7cb405d8286003430b805d049e0ba4074906705321c12074c38d01d203ac0e690190456122469140eb801a185c12782e9051601e402a83e507c6348c6de81df045605b47c380ad1f82350a074cd5b07c6122481181cd0cd634da02ec143071a080403c80550c32183c30b826100ba417c8338f5307ca0f7c1f18cc717f236d46de8d911a8602b43448aff16061de42ad85610c5e1a6435e8709070e051c1c480eb01d20e9202ec14300ba05ac6318cc680bb050c130820100f2015402e8d1b0456051202ec14304c201e402a822d015a1a1c34487770ef219cc34c805c84c315dc1c6820100f2015430c860f0c2e35546ad8bf702d63c6c1f184891aba408c69b8d110902063c57f8b0320c202b42b08afd0d1217a43bc85310d321d3c0a3877f01d603a43b24143871a18840a1859a841318c42978bd68287082410086190c1e185c2bb81430586093c2c8854d0a8a152c5b88b6b16de175477241438412419c00686190c2e050c0b58cc709ba137c35541438286098202ec20100f2015430c8acd028e000c03280630aaa0174580414380f201541c69031028509861c6826106b612041158d1a86b70984104807900aa185c056848d20f6092482e835a891b01e402a80ad0d121de434c86870eee19cc1008d0d03be0194001814684c30e342468d5484130e34310859b04c20304006861707ca08247d58cc684130984060800d0c2e3eac1ef838d00f2015425f9031015a1a2c3b386ff00aa36a41048d92897f098482f84be84c30e34310859b01820e3400680550c2e0f9413080a902da331c6988d6705ce0ba40ef82eb05160cb478b8d4a865b030405d81f903ea06240fd8fb084c30e3413081e7065a4064335c2311a210cb6130800d0c2e030434782e905160b9c1ef807900aa02b434587670d5e40d43358d2484c3030400686170d1e0b9c17583df01760e3403c805517fe07e40fa819503f63114196822b19be00c40f080650cee1d9c3668260865b03041c680551a223574196830b00620774646c0650ce61ddc37d8358988b030405d800d0c2e0b9c1758bff03ea07ec1ef8055015a1a2c3b386ff0d5e) (ReplayFast.packedGroup 6 0x13e225fcd451aba188c62f42f989160be4246c12f20210d5e00486191836303477a848c84130d5c0518d110412188c30c86170c420bf484d8cbd01b601041768abb091612ec69842f98c4617242de8621054e0be416943578146082424086230c32185c31082fd2136036c020835709770f9426e84fd071b11ac233806c86af015c0b5807906ae063c0a486890ef21af40f481fb071905261fb8d6119a6372c06a814887ef0f1c05680d901ae330a1c6c04101b601fc2de85c701423fc41de837906de11421abc62109f6186469b8cbf1a96351c130c2ed091613a459f414181ca0502104c6190c2e188413083e519121372051c0a3016e02f40b18209194a32ac64d807d00ae08dc1ab909f196a31dc29581f507a6326462081fb006e0e341c380c919290e361d48cae86af094c83b420981460d5c1048009071a308a1f8c1a500510d5e2ca83571b8a028c0bc8bfb1b850e7e2af8c7c871b02c484d8041090d0d5e05181790b2a1ff4104835702c602f405b839b071a12240fc438d80f20e341ad8dd519b2372c1e9855f090a035c3bc86890fda02b21adc48b0e160d6a1cdc62109f6002430c8617187a3bd461c8c33181a18c42748bd0871b188427d86191a8e32fc84c8efd1a95098631084fb0012186477a8c3918663bf46064209814608240048c230c4635b40ad81351f6508262de80a30b2a17142a182091b8a3ffc6e086170c4205e466784fb1b8613a43188be68413028c2ca87fd1fd23f7403c80bd016e188c2e485bd0c4205e4104838d04c231dc0fc839f054e0bec169848b1a0a372c66c852b073631a2130c2611a950e6e1d480cd006e3fda051c39b001230240518083047a07e41cf8ca287370e6c2de80091846028c041823d03f2008c29586230b920fda1cdc0790b2a028c041823d03ea07ec2958c7702d60fc41cd448981be0064243c37500dd0e6e004839b185d0fc60518083047a07e41f8801901be030c1b1806e8737002461e83d3182a015c1cd439f81be0e7a1f8c16b00f216f42ca8fe91fba028c041823d03f2008c0fa81fb0a5631dc31185c907e20fde06f839f054e0474094815e841316f42e285430012186430b8c15187a30ac77a820918710fc6004839b185d0e7e00c8f7a8737002460a8c331822300c11b8037075203341c3d0650119028e2e285bd0146165484f816b198e364c68d8d3d1b42112c2af85430ab23642146cfed00d5028e051859505190d6e6ea8621070d0a361ad80df0c463fb4146438d8c2e0e342af8b1d0c6215721c6c6211baa122c1c3c4fb1b9a18643858f7086b7002430c85c50b7a30546178c3d0abe2bfc77a844b0a861564615432d9b82035c66742e58012303406b8c3284c335342e285bd1a86150c25f9088814735142ca8d4d07a6343402b8009182e037c64e80a31f7a188c65f8261015a03246288041051b182c0ad42619a9a0f4c68680570d161d9c37f82610896350c18584bf06bd09866a683d31a96122c25d414f81ae351a051c0a3046608c468d40a3870e34f202ec48b001b13a425c40098c2e00340048fa11e660a34042814f04c2028c054800900ba003430c86171936327c1728c9d048e0b9c17481f905d60a2c013832d073d0b960a7805d193e326c0ef8619051a3c6c0048f030b8a16f41ad82e50a8622da1adc261014602a4004800d0c2e0d6a146cf3305190a3e3ae8696851b053c13080a30152002402e800d00aa185c64d8c9f03be0a340418f73048e07e40fd82e705d206247c0428d80ba098405180a90012003430b838d06b63272130c00920fe098400686171f410986799828d029e186478d800900ba01542e285bd193632a464f81df04560984172854307ae14bc68087a71f0d0a36004800d0c2e3e8483f828d1e6600240068617044e0b9c02e8c9b0456409464f428d9e66053c02e8c9f1956326c14683c7195d0a360ef805d195601f4004800d00aa185c0568f870d160e3464e8767049e1abc7fe82e8829f002402e800d0c2e090417382f52055002602e8009205905161f2906681570f141e790231b2100260a2814f0012404c1ef9066801318640a78f1b028a017402a8009014602ac0a183dd162a0c0c1878f33194e327c6548c9b0066077c64640098c32053c78d805d00123ccc6544009828a053c799848104c20e0402e8055196a327c64d8ffb07ae03440ef904d0cd200240e542618c323c6c02e800d00aa0f7c83d8b15004a0c3c7a68ca7193e32a464d8fbd006603440ef80650ce61ddc34380ad079232ba0a7c14f051a09840a781450ffa3ccc02e8cb5071a327c6558ca9193601f41e9828f0896050a147c0d100aa02b4343868b0eee1d9c33986c90d5e077c0688083051e008c83e428f8106017402a828f20d6018464c802b00660654014830d194d0a3e0068055023e047414581c9000a0192130c14f04c20a3682f8f33071909860a781450ffa3ccc1ab8fe900ba32d46558c9b04c2059c64a426180fa017464f80d11fa9053e0a79067051e053c0a28f33090201746558ca91936112c02e8ca9091232740c78f030ab6158403e8c9f03be03445fa80550c32183c30b8143196632147bb80ad04c21a2c3b386af1ed617b41468b03090e11fc776428f9e66053c02e8cab20ce0c2c1e7814500ba327c0688c9b03be0a3c1cd843b19610e6e02e805506b2))))) (q (q (q (ReplayFast.packedGroup 6 0x1dbc3a3460b8efe182a352c77f0e191a663bf86c28ab71d9c2ad46978ece1aa234ac7670d291a3e3bb8fc68d1b1ddc383468b8de21bba344c6f10db51a1e37886c68cef1bc435c466b8e821cfa333c7410e61198e3a087208cc31d843ac465f8ec21d4232ec7610e9115863c585608cb31e2c3a946438dd21c62320c6e90df118fe39c875e87f31d741fc463d8eba1c9a317c75d0d4915663bc85588c3f1de437a460f8f0e187a306c7850c3d182e3be861e8b631e0c30f457d8f02187a2b0c7630b610fe638d83f88027199c009455d8cc6004a2adc65f0025156632e80128403033c02a8200828305940a045538be23c9a29dc6171e8d14c60418f22872f02141cb40a180fe02821ccc08507310e76042839c83f3020c0fc41f3810607ca0fac08303e907de04181f68a5b185c32145278c2e18fa25fc6170c7912ee30b8640885b177c216449f8c32127a250c6190941128e30c84a2893b186424e44a58bba149a218c5df086110ae2ef842a885f177c217448d8bb61832244c6190949050e0b58142890b0024800425582560952240c0451e010e960048c38873f0024619439b801230ba1c6c00918550e160048c2686b7002460d43578012305a196c00918290bfe0048c1085ef002460642d38012301a167c00918110b360048c22851b1924315420980824042100d05b00c1050603c814083db1d8436241e9857a08720e9c5930c55070e26e84030945062617f862705ed053e0228f1e828b010c30540ad814e31cc00640ab8d3e05fa053c009183d0036799800c80bb06bc774400d801a417c02e8cab213e070c65483cf0616029c82f8fbd194a32540b381c31952016464e8233193e0354056868b0ece1bfc176824d0156064c7b740ab993e070c6548059049a417c64e8fbd193207f429d8f18814f0174006905f0b2a427a048c193049a14ec0ea405d814e364c006905f1f7a024480980ab199205946aa80d520be08040e18d9100b202b4346875d0e6e365c83383e500ba367a053c6210c46024417e800d20be002430b80a7185e357466784bf05da010406d8ac715860e340a28dc50af23edc56040a7801a0244310862305fa426c0538fed0c463fbc80840a7a0be002460d8357028a0822048c0911b26003482f8d3d0b2a36842af80091846037c66486211b2e426c020806f06fa0dec6cd84fd077a363427783a31741024604880a703a6002461780df001a16546e2905f1a8a05ac167823f1f7a370419683cd015a053c0c441d380b2420a0c4c0df047e1a2434687790eba1af437281e903a631ea0a7d05f1a8a00246178189031a075467c80451f6d029e2ca800d20be3ef414681ed029e029c06f905f059e08fc7bf855f090a1de4370875b03a6160c1cf852903aa006408a806a829f417c0a78cbe83db003482f8fbd0122165414680df02d60b3c16981ed059a0f8424383750a7e006c1b442cd9fd202b402c87ed0abe36fa0f6c0df047e1a2434687790eba1af437281d304e207ec0f681e9031206340ea8fb7008a157c68441d381be05ac11f82eb04d60b34852828b1f6e00640e942d3a0be0b3c11f8d4d07a60b4c6a184890a7e0752169c0591fb10a360b5905f059e002461e8c1707a6157c3f684850ef21a2417280ac812302446c98d9f0916367c66486e71b2d028e056868d0eba1cdc25c4091801a02446e18f9d001230bc06f85bd0b8e070c228813105190246006905f0b2a0e6c04882d3014637546a5829d073d028e05182d39b0a122c3858d888147122c14e82d28123331c82f8fbd0c46188417d8091070a0d6c66c80d7078e028a1c2c35b1b95028e31084fb1f2a028c1ad8dd51a96157c0c687ed1f3607ba0e1c3e32045028e30c8d051972122c77e4091808a3c7c1548dd2801b003465580a3194a120464f86230c420bf464a9013194a326c0e18091070a0e92048c07d01aa059c02b80ad0d1a1d7437286870eee1b241768f750da207ec0488c9d0293020c7754091801230240ff82cd1882071c06d8fb9158100360a480a31b26404c68d809100190fde124859084c305e426e409187ca355466480d502ca346c11580570012308c03c86171b2e0fdc34387770cfa35dc05e80b10b223ee47db8c55005601141d4809104c2338a006ccc902ca01e46aa80d500ae08ac6cf83d1015a1a343ae8737091600346cb42f980821232130c0830c463e940fa41498c42028c0a4859a8413002461e8c17181a157c84341498412092404181f9032a07d40fd80a3090205ac03c81491a4a357467c8ccf00ae076c17680d501d63d9a0a4c0a30412020c12481f9032a062400c8617029202c405f859104c23edc0048c15181a3eec7e9805705da41d2130c01900123edc60d41498c46020c12481f503f20654112801903f612040b58079001203ac0a483e50186036c2968c1a8293188431182fd090205ac03c8619097614b406d80c307c613ec7ee81491a5232f41308d30829301e40b5848102921a1c3bb86c905f2336468280d503b63dd2296c009182a30347dd8fd300ae14ae1768f66897718643108cc31ace122c27d8efd1ac1082630b8209017e02f42c880b102f2188431180a305fa0d5c7dc909a8413028c1048009185e357431186190c2e188417e8ccf05da12fc06d804109760e3630c8abb0c2e2b1c0048c2f0c42370c25a8abd071a) (ReplayFast.packedGroup 6 0x157c73d4dd38c261fc26e6c2c30a7717d429d4dcb840e37da6e2c1ad0a3d370e042808109413706331841a803b01fc00e8015010204340af48078aea201a6dfc2850d121dd430147b78ada1eda6dec5770a4d36e603f80150106007c0df82229b6b11c42154db38a3236be32e86d89acf0af46b34da984ea0a123cfc79f035606c43d2479f8f3e06b43e14da5810a01fc1df4da18a0614626cfc45f09f9201e2b788069b370afc3df4d9788ae364e1fa841c9b1b02140408d8c9b2312bc2be4723883a0a1434487229b1b0ff42514d8980fe020c1114d858c9612ea6bdc64d1ac1302660482229aef16c432e85169ae7088c6b4c015003e06fa6b3c07f01064162244c0850102100c26884888f8b1eb42b787c48dbf1b7c3c747e18d121f826aec08501021f5620184a28d8700b403190550d851f3615f82fa8f7f01fc040815c8f0b007405b811d00fe02046ae8d6702561e143fa8d610c4e05723c2c07f0102057400e80b7023a359c3df87cd0bce09d407d8f350fb602e415f828505c21f5436986890dba1dd41498edf058a11543c24d6780fe02040ac4d618be212326aec07f010204b40ac4d5b857a09ac1804cc39986106a6aac5d30c061dac3a2860b0b4e14623fcc5f108de194424647e18eea18123c2c7e10f0a1fe2122c245033607526a8c23f1eb1353602680a09a97189431081a38342068c2e847a7861a1e9a6a3c52f06b9351662f86b69a8701f41e8868e9a8308dc0b78fe49a7b0e8c1da8e049a7717a431a4d37808a01b23c4c7890ed134d677386048633101422483190ba134c6281851c9a5b174c81b8ede9807300c1ac4d2985621232692c3e3097d07361e481cd06b9348e01683a901150e2624583889a3f013c0864d1b848209c2688c67f01151c6e01e871a9a1b020c12380c29a131a5408140f981f23d2a682c50b0bfa174266cc3db19b1340604f816099fb09041744cf9838e39b2677c5010a31338e328862a99bf0ff47a24cdb87fa10aa666c5db1999336618a836899a71aa43ab4ccf813e08921aac5ad0a390d2e1a5801b06a93336326862a999301341dd830f0699331e13a86890505330e331860c997f12d425384f2997b0ff42164c2b8ad630aa2d5c71d0e8a145c2d5841a99730fec22f842c99670ff42174cb18ca613f2657c275058a0a4a653c5b10cc2159a652c3fb0859328e1a184a4993f194c3154c998e5a32563b68604892712d42494c8d8cc61dcc3014c858bc6180a63ec24705cd31ee3b5860298ef19543154c73821610ba636c5090a0e00a2634c455083a03ec0b04c6387fa127262fc403093d31561329026983f12a460f4c518b1e030a622d03f05e1310622f84f8987b17dc25d4c398272056a619c60f0b3e180a617c19503e530ae03e807b1845309e81b86029847140c2b34c1f87ea125260dc2472039305e00b81b8982b313435b830f0785304602781be981b19fc37e435f86be07360e68064981317740df4c0780660d7c601c1cd00c52ffe2678bfd880612725fdc5f70a4d2fe606f8bf7808e3bfa5fac2ed02ce08025ebc403098212725b8c11d087604f25b5c0cd00720ed40464b4580f2015c11b816b1ef9242e01880649207193c31548b7898e13d2409c07b04663be23fec3fb08551fb62c684be8ccb062c835866503911e9e1b683688f170f2c347478782ee030a3c2c5f70c92131c25d4783805a0ed40318781a0aa022a3bfc0630efb19ec32183ee8ef305e408e47778b3218aa3b7c5970c551d9e0978f8d002e01aa3b2c0431f151d8e253857c8ec3090c138475f879a41ca34bc17b0e9106ce0c681eb0d2e06ca3aec46107f63d123adc4ef07d11d6618283588ea70b0411147518a520da2350c181011619fc350474f854a0a842e84749849e3c1a3a3c6950d011d061da808a86f30de4038473f804e06fa39cc4ef03011cde013834e8e4f1a3c348867306561c9a398c4ef00ce1ca633c862f03011c9e0328721800e0d6238cc0d70e311c6e20c81028e3313bc3478f988e131c24170428f851e1572386d00b00c91bce06886f28e170b8c17085f70e13093c25f47078bee12fa382c1770d9d1c0e186836d06a11bfe38783e88df73c3c28e46f98e52123a37ac30d06a10c4e18983110ba11bce1e683ea8de319242fb84c7097d1bbe36e86d28d2f1a5c35f46e98c1a19ac27846e78bfe0a9a1c3c077070d1b9602b8f7681d30f3c074466980b219a229ec3150a791b8606983e88db70f2c6a846c980b2403a080c0e502011b1e03b90568d8b184477246c380ee36ba35ec0091de91ae602781b88d6318447a846378c2218da357c0b31ec11aae30c8f0a80cb0154032406180aa0182031c05500c5019e02a80668ad3184c2b445678c26159a2b2c6130ac9158e309856289271854249448f8c2a123a28dc5d50a3514762ea851c8393015c0e4408d80ee02320f5c07b03d5051e03c8146811301dc044438b80fa0e2a1acc05906b10d7e02c835e86bb01641ae41cf80ae073a0e5c05703950e2603e8388811701dc045408f80ee023a143c5d9050d0a162ec82848513176414444218bae108220fc5d7083d10762eb841c8507176414141ef80f607ba302c5d30c0918ce3088632892b185424a44918c2a1242304c5d30c11106e2eb841a8c6b184431a451f8baa147a28bc5d50a2d14662ea85188d53)) (q (ReplayFast.packedGroup 6 0x309a469c31507b60e62468c8d111ae234c2bc8d3a952b2a541628bb6a1470fd485150dd8c26140c2b590db9e1e14627cbc2751f2d3c5e30985030ad63c5a639c61718e5436677a8602a1af041401450d596e6116c43d4c738bee17421a2c34518e5434e3ab86a91df943462e985d514a930f63238c3ca19f191482c506f858a41ba866c023004a07e406086b6a0db02f405f906ca197091c864c17305cd431e3aa9078a18b177404f82c11f3218ac82dc59920b5430e07d8284a1830cec7cc50bf81fa0a12481c5db120542f607e8606984715ac6114c6988aa31a430450bb857633a231ac5eb058a18d285cc31b0d6d31a63b5871d18d142de32584bea16b17ec2a150a38c2614142f29071214542ce2f88450a1630f7c124906d83f2009c35b478fa0da1e3a857c45516e94156301876b0daa1c7482a441d8b5e1072854c31f0949429e7cb8608a0bb184482e50a58b861142851c76b0c0932562f18c950ead427e3b586089f63182c2be876b1e563ec4302509d87be426e11886b6a1333a5c71a84e91d353bd67d2876a99330fd477a85e31931425e20385d0a1271144848c11108f5423e1618fbca11716ac3b55089896a3ef2843c45308a1421600d81bea107194c27d50818b6618aa83fc3652035108622a8420a0fb09a41124ce38bb6338a3c4c7890c0541e628285698af215a2334c52f01b219a283bcc8d08350cf619e83c2a0eb1a24142506f988a3b7a707ce091c1e18c4706506d8eda40ba835cf2b050928e62e985d71471419e1358538a0c30d1c1e1505d8c161dac817505b8a4a0892653c5d5194d41662f784baa0af2c1c2bc8b0ca06340c427284ef19ad329e309856b194d415620e904d8b5e0a12653c503194d40fe308903d8bc6309a81bd0370c1140d62f185e713d940c666a84e91b9d409e1598d7c9fff115450e470d81a61c327a8c45b1ea12dc60bc8b70902705ac409473181a61cc27d0c0d320253d860648fe68dcb034c3724f0b82ea3d826a0c0571a81196e067865a839b034c0e640e981a603a23a4c07f0e91023601b808c8ab3015c2ac4d978952365a6adc5df1e15351e1eb8d468e8303343a048b78c9222da249c4a709251e0e06687829a6308cc82546db81ae1b6a364c2350d91040609081008d8f00b436346c58ba61b1265ac1751ffd32ae32a8d5a995315ac6984c9d82ee3e82357c2c50c6d121e06f84868d570374357400980121aaa64dc0790c3201f46558f1b195201ec64e905f193641ec65a85c50b7a409a810c64b20413fe629b8ff88f6f15d43db45f58c8e17d23fcc2af0ff13cb63228f2ca05b14bc002502b88c21ff2814c3e50492030a813c52f0a861fa2812c47109e9408e2388cdaa0430b5c7b2501f835a15cc6774c49847e0762601c023002e06fa005cc490002002c601501d8326075a5fac00b06b1072e090802f17e9001600281ca839f0f940bd863b09b9063e0c781cea03717dc20184d108a140562688c5e8e93036c3a4501389de0fba808c18b046e0722807c525032a06f2803c3fd093d0e1e06683cd070d400e28680289e7f178c79f45398caa166a298c53907c5066e0cd8530a00305cc14d8ffd01ea306c0998f4b08063d842fb84509fff0f7424c84dc9ffb03d47c64ffb8582327a7fcc5bf0b6e17142e5819f047e07527fbc3b5007203341e483050eb21bf47f0861f0e260c9c22b83e89feb0c141e48b6b0d023fce7f083589fe3011c1bd806c9ef7037c7bd4fef8ae2145a789c5e50a023c4c3024fed8ae23ba27f5c5010c0a1dac3a290710c36145a7f4c4a907ea106a7ecc4a907ea3f6279fcf3f0c653f9e01a86a08cd3062c3344fe381f632e27edc1b909493f6638e841a9faf191c3154e8f9d9a3b042af8e8e9fab05a40c04fd1997a0d322acc07b031e15627e7c0350192022a008c035019200427e6c5cb085d3f2e1fd842e811b081c0464fc98ee218227e3c68b05dd3f161608f9e9f83062c0e44fbf8c0a3d04142466583ba19927dec789205d19a60ed86689f731f846d44f559eaa0d5a7dbc4a91b253ec62d282848e531ca48354fad8c0615843b44fab8a0615ac28c4fa58daa0a227cfc5dd0c553e7678986089f37178c3194f99813e0f0a7cbc76b1f2b1b541414747836215cc28f435f8caa3bba008c08b0e8e040a002c011000a0d7a7c5c2c51d5d3e261d083529b8b15cc6e24f878ce63e8c1ac4c0d981a022a603c305180d3e0e6d7828284b741a412d4f818ca235827bfc2c50c6e0bbc3c9c68b0f2534061608d009efb077c0ee8e54981318a46044f7b86fa01ca372c6790e020d6400380628cd308ac37241cb8cd2072a7bbc5cb0b9e0692386c3e90e1a1c4a7bac04101b601b21bcc04706f13dc6788836887c70f8c1b447ed8c8e1fb27b7c30f072d3dae05880b309a20ba27b2c5f90a4d3d862688f4a8463101418d85d0839f08c40e74f5387222ffa7a8c17d188a18227a6cf1f0ba13d1e1608f2782ba3c8e0b080ef1e953c7e1ef831b07313c66324845f116d3c5e2d886610ac53c4e3b587450a2d17d62c385f5097d3c2e1fd8f078bfe1742781c6571e253c0602180709dff16b41434efd8a06145a391c5a30b4a1c8a6c2c5f905ae361277dc5631ef218ca77cc5ff08a13bd625384b5091d3bb6160809f04413bae2b981ad04ae0842772c74d0cee078a6eace691ce6) (ReplayFast.packedGroup 6 0xc6418e5103a206253a8d4d1a9042114b6265852ca3a3192427d51cf896a13ca8e6c65505f9472e07d842c9e630ccc79851c98caa3ca4180496b92d626f28aed15d0a31471e2fd85d12007142c80151c18ae647028e2c6430d4d1a362ea868ca23b140c2b5911c8f13178c3c451c39f92146248dc4ad1235457e2f185730362457a8e0c5d5036215f428ec6a91e560a2414180fb0b5a14742174ee78ad63b9a8dfc453194927162308ca492d727141fa85d312b63eb44b551bd8d321baa8ddc5730ad6276a8dcd04f07d11a360d88c328cfb1a3433e51b78c8e149a7e4c65d1f913d963238f64a1a7434c2b24da19b4218227d6c5e71f5926e62b9856b13713b9e3018da19dce368237cc6f90e852f465e88bbe9227244c2558926a36b02740b050bf84ea42fa885c1b1221522c60d788b0a36712b42538bb6a363118c652510ba216256a20ec45701fa15f4786871f0839147618f851ca35f12b489e51ad821211dc21651ab8af2263a2b2c5030ac91236156848c9e1f184c78751a98d0e1d328d3c4ad094e28c240cc1ad10313e0e0d88f831b41469625390fe8a67071c29949ab8256056a4d4c9a9135543762ea90dca33300640119198a347056c0ae91a18092043287ec577096643f28cfc5d3207d43fe0be90ff0c1d46761ee8c4ca2e345c464a519b87020c7c1de5199821a056a8cbc2571efd288625784ad14414656308861317e5464e1ee8398a32312bc82e5117827e056a6cbc0fd1b2d1afe13a8f0c8ab706342ad86bf20953b3e8ba903e991b116488b4bb1896612ea5d3c27505252e564d3905c972305f41794b89972a2e225c5c5e71715257e4af85750ada259a4afca930ade257a5c5cc8d1fd11cf639e86029347268c2ba856d1371268e5c8856f1345255e5d38ecf12ad2e265c584af094e2e225c5cb8b09562ec27eccfd922e945a63099168986730cc34482830b5216946135175a2ea15b42b789a4934f46442b6856f134d46465d0857513912dde5bb887ea0ef16bc2d29076a31f179c2f28a9aa31b3c6c2285061813a41825bbc45716ed0a4613a85e70521462e12b82ee9fff28547ff8a12967f12a459f51898ade34ea8c3c09719920f9c0614421895a1082559c5e30bce17945594fdb804e006c2838fda94bb297425a8a42a30b31348c1c3dd07be43f2768c6150c26290a767c5751455392625784a7144539167228ed109de3922722c4e709ca3912723ce471d9e13a47694e7d9c8e3b4c73e8de702d21ca2786c5d91e193e1616184ba97b318543098bd898671dd4619410382063e140c051818bba3f5a8bfc343061e0e628bed17d0ada15bc4d7517d93ba15d45d7517b88b63cd4440517988b63cd443e4bad975a15b42b789ac975b276c2ba8baca2ef04240b05175938215d45cc50c387e616bc861517383560a0a5d1c3fb174545c6817905d0ed23b848b7c47f2245430e861842ea2db06640dc4495827e12528b5c1af117145a6308861517b5459e0d590f0a2cb179c69d51218c2a44824eacf1313a9458e187839ca1fb191487e4bcf87f62f3a654cca90b3e16a46df51618bca45228afd02f1f2b3ba43b585ad1f2945762d28f829deb3bd4304515b88a6456607d8ca49b5f36bc6775157895e129c5cb50b3836206bc4594bcf88c642ca5d1c46308552e6e5cd84ab094e2e8a5cdcbcf095e2e6a8aac5fd0a1a17428a9c1b1035e22ea8a8ca25095628f28a5c5cb0b82452a8a7c5d3206d453632a84fa9953174c6544b2fa29a2cbc2558b3ea29b129c2578b2c916306c4458514b83a2150a8a4c5d3184d444622987fca2033b9c301506b835a231a4e6c9cd035624ca654cd3b0afa16948354793835624b2275d1011951138e2b5911088eb11d421644e1858a138c27584e105e21e4c31b44e3858a3b7c837876909c63b8431b514797c612bc5d5514580a6013c21749cf8bb2273a5c7cbb309562e3a8a1cbb709562e4a8a0c56d0ad62e3289fcc4d073a0f7c83390e8a27b26c425389b2a2771764305513983624432336c66d0c093de62b78f78a26f15b47bc51358aee094c2cd5133863e44c62b58d351df93de66638f79224544be2b9860a9b8337043a5512d838e381a454c1b1035e22a2787cf0f1df944ae25484b1144544a61c08c98973b12a42588b9ca24f1aa43764c95992a331a892c5e51a75448e2bc85e90c6544861fa8cc29f5b09d47d6511f864616aa88ec1ad1dd1446e0d38ee8a23312a42568a3c972b12a425884ad17292f4625484ad17a1445e07e8722a22b027c634511388aa2a8a888c56f1319443e7c18ceea21b06ac48f510b835e22f2884c5010bca3ba2883c2750bda15824aac56b0ade25524f4c5e513d1441622a8a4aa20706b446451019b5e0a2287fc68b2089330e2eb8cc29f2f3e5c76f50fd8bde12fa87cd0e921f143ee2f28604a1f343ac1cc50f78aee166a81dc5d3207543d622a8d3aa1e706c4878c275050543be0d88288935315ac4d450e9804e006c87450eb818202d48754cc78a0a15e42b14ba78ade15b44a649cf998e183a4d5c9cf0ae615c44d549cf939e15d45d349a98ade15b44d450ed8b82127a875c27121c143a618d830f1fb5439e25285510699439622a8722a0ab15b42b58b308e471c8c82a50e38ada15ac5cf50e187be166a86fc1af19dd41362b88f12883f413420f4d3b8bb2))) (q (q (ReplayFast.packedGroup 6 0x27767c58abb130d25ae8b489df13ba2764282896a8e53397c7068e3f1bc63abc49e81ca82db0464159811108f6352c7138ec902da1ca26f3c0b3016a1642005c5250a42001402681f5016609240508ca30b36189c32981f501821e9c29285dd03ea091c1248227018202f40fb819b0015199615d82b3023e0a2c33286311cc6379c74f8e4701a239f2332ce671d4637ac7408ed901b21992005c0231e9e388c5fe8f4b1cc2468c08f89ab16ee03a4896857f0016139470a893d11653986856815a9c47003426e8403089a068a6a5ccdf15c52d164e584b5138524f649e8b44800b14940024cf98bfe0d3418691fd08a131f613e802898670b144734be9849a07525f2cf4900192d361f281c3017a16424a1c151241a04f23c8cb6916f22e145c38b61143e175c256856d186513c631985e9162d0e9e3c8866b1dc212bc27883a716ce175c3bd493197d229420f8c5a30835001604f82c1009a01fc2ee800519920c3c8bf839d07ba18641fe849f0c5605440a6842d0052166410e8441034500161608f4f0bba00140f88909993e208615d80a68eef0ff42518151197907c60f8800505823d3c2ee82bb07cf029c3bb41f1858208745a68337000a0134410807f0a420f9c0f89213005210a44a143e7858208742cd83e71c451cc67608ecd07a624221f3c62103f2068412280951e9e01fc6ad83fb05c60ae46a58441194a0544498844f01d20f9c5bb80c30afe058c1e58c7d1cf639846f28e9d1c82076c0938730926312cc22480e91d762af47158ec315522f9467c89309d773aec7618ac50f1e45e42bc8b269d8738ac7624ebb9d5613bc71b4e2383f218840d08d5b07f60b8c15c8d4b0882388c732cb0d22f62e1a711cddd158d2dde73c8ebb1cca3b325a6c005009a027c41082c11e9e17741a68027169208745a681f9193e091c0064b4d809a027c1a68027058208742cd81f90c4202f40608247009a027c1a68311061a3c8423d809f05822b6443e815103862d2e77c811c90fb11ec0ad8f4b057612742598b4b1ffe2b8c2ec878f10fa16142578de8969737743384ae396ee2d9a43ec78f10fa41742bc856d15c503a67618ebf1cee3ab475c8de11d96389c11c852f02d603a2002c2c1000a08747a785dd16931664056862a96532d248ee8ebd16512d267158f7f15112cd65a585791691283e3348ad6800b013404f8005018207e40138f350699001679a80048cd33cfc2c28de9095e19a2002c245042e013404f882105820c7c7a785dd069a3c84013830d062207e405e8227048e003464f8ad9000a12742268e23062519c63088ebd16ae283c5a68b53166a176489184af0ada19c275ecf3f1cff2b0c2bc8ac09c5740bc7de8769058a3b84538912314dd388e08a827e9bd3415c584478d895a12bc56d46698c22178c8a485850ada2b522c2c58515c9073658d8579162d00167a584dd039a47743348115056600143c64669a3ba47fc6f48c391cfd073608f81cd022a0acc0058e230c6238aa005c57f079601e40b686691cf63af46f28e9d00ae0344005457f9d8e18c475540058c620f6472c8ea71d2639b40028dde839b045415981cd1d9a15fc4844e7f9cf23aec732c52f039937a676d8e651d423b5c76a8e7f1bd20f4c002c52f03b6001290ac4ad095e2e4a002c0d1000947ce3188ea71d563a4c7368ddf1c6e035c117852f03b6001263ec6310cd201e471146698c6239647538eab1d2619a4736494381ea056a49ec1e103b6376a495c14b02b5208616091f30bba0fdc05f83df18fa00340e946079286249449e892b11ae208407e85e50c0d482e9058632a4273b7401481050859484622a8acea41f0aec906c115056547c69038b868e533a647058e771c7a3b2472e8de11d86048406a84e90e5129165278a45096a47c2905c63514d6482625a8a68a40f429c50f5205822611ea901cec51d5938d604f83be8f1b1e3471a51fd822a11ea8eecb2916421154591512d970e2bdc22a8b788f1b3e2c84c878d15ea1c748fe50998c6a29ca7c5d1dd19093a5e38e8e5596063fa457b4e35a3fe2d0c710cab9157732143b5871d1fd22aea6eecead1d320bb471e4b459cd63df46ee4b3d9cd6388471a8e971bba3954749909902d629fe06b872892133e2c5a2487785662d4c53f8a0f12122cf443b80fd22593a6e02c800a9c5301440864b459bc63abc73c8e291d36397c0688f7d03162d12762c2c514e5073672f8de31cf23aec76280311efa07325a1cb43096a2d32900cabb09562ada8ffc78f165147768ee876b0e3a299c7f48a68a3fb3fa458051fb81e203cc2e851f9880a0c728fbc2ad054d47d613a8a6a94eb43c453a51f38b2a08725f4d0a717d147c650f878f143947be49881c717c93266302876b0daa43c45358a6914ea326453351ed957a2aec55c8c99158d47ae06180951e8d47a6205849ea3cf39ac4fe88c1038e27823c7c78f1f35479635d869ea3bb0b143585143858202541348220973b2e748a14ed18bc61754898841520b90e3e1df8c15071e3c2266fc99908b220a243ecb6508b221f219cccdf0671290e3bc845094573b4452191dd14550ce619c8f4507fe0ef478484f6a3c728bc2558a46a3c3079c1c08566a3bf140c2b151dd8956309a8edc2c505dd3c4e18f8f12a3b311e465851d7898e17d28eac46b116d474e2338cb08633) (ReplayFast.packedGroup 6 0x2a0c22a8a88883747f477c41cb9d3a3ac46f281cb1c8100162a2800487b317f41d385d08773287c7cb8a8a8623178c3018f3f0ed212cc7708bfd2415090e0178062821f2da45c28b8116f2287c25686130ade44945c34005800a07ec026831f1e9e01fc2ee85210a4a0c4412980dd0b2a1664050827107760d0c19a80bd018208f411f8241015a18ac0aa8157021e420c27e84b31576114c159846b17ae10cc21c85d104e6090c66188771efe3b144f58a9f10ae03f47044243963e2acc301876b0daa1c741dc82830356181a087c36903861284026831f1e9e01fc1ec859d0486043c57189c31361090e8fe841b0566090c72c459d809a3d3c03f8be9021e47f423d841b0566330c08f8eab1cb2377c71b8e6d02d213a453f410f81d20acc15d8297021e0fc220dc31f23fa2eca1ecd12d17a2106c2ce85a307b22f341fa8bdc87b345a43048c270ed615bc38e8bcb1fd22f6a188c3110ca60f6466490e122fd0f6600281fb0622194c2cd85770a4a14840268f4f00fe17740b68be502ae420c27e84b307ca114c3528f3f07b2379c2c880a1049a093c19a8abb056624f45bb8c3311c90f6600281fb21060f9402683d88d4b00140fd83110ca6166c02685dd21060f945f285250a423d3c03f86a51bce1644050824d066a2aec159893d11f51a9600281fb009a17740b6908307ca055c1ecc07f03ee09240138cb9069a025c26480c2877328ec7f48a4686231494290800503f60c7c7a7808706220e04664830f0776353405980b5162a275c15981d9127a23ec487902f0ed61a9447588f10aea12bc1dc43118a4a00140fd8f4f06220b8c15983d90686353405981d9127a23ec5b88b77186623625b8c00507b20d0c18881fb1a9a02c40fb80231e6a04721ecc31105660b8c2928005063e0f645b88b7717672ecc67ccec515892ece5f48cc3096618c45fe8bb2998738ac75e4b779d1239640fe8e9296e32c7c159831f1e9e2ddc3ea8bfd02a205345b84b77956618143b5912d1d2d0f6618882b30a4a001418f8f4f048a24f447c81fb03ee009c01182b31e9e091449e88fb17d20f643ea8bfd02a22dc21ecc2e3176615dc0fa80bd01820da426e8b770c620f648f98e5897673e2c710493d927a37647be8e4e86230c4403f804d000a07ec1a18d4d0a420cdc5a2800d03390c4600283110a4a47f45d94c898356078a5d9cbb318fb2b5c5f4d21115952ece0fd819b053a17a243ecbb50af22eca20dd16917a2106c5f9887d1799106e2e9860908361daa5e8d1b317a1106e38e841b0c1615bc5e54311862201fc02680050a4214940fd8b4501420cd45f485dd03f63dcc55d4be98c423d242cd4b45816602c41734311809a0c4419a89c380fe17fc08a82bb074e0a9a43ec56f19850c4600291fd0a4a07ec2ee8d4d1bce166c313804d069a003418885ff06250c460fd8d4d009a0d3401380b303e60c440588f21052e17a489681151c5221f22f4ce991cba07f474644f185061b4c77081cd09e1090e500800b835623e2002cf4f000a013400580dd01420eec138823f015a08f412180c1017a0cd41a18253063e01fc2ee85210a4a1664315815502ae270c84184fd1576114c2598bd7130217a44c98f7f12d12aee1d381a513bb00a44edc5ff212d270e1dd81c30942013418f8f4f00fe2d1401481a504f60acc4c08abb027a114c2f489db1396270c25a8e8e8bd325ac81789dd0eea17a43188fc6968b0464159898102222aee23d8d4b15752cf62e990a293bf266c22a8998801700140058cc90776353405a917e93af013403f819c92d71ddc79f43a784f631f20b6c59317ca18aa005c16d0b36189c329800a833b046479e8d5a801705b4002800b0a4a14847a785dd0a220e9c65183350b3618840ce8b3d13ae2ff408a82e3056625ac8ee912d133e277c715496b957625aa4ebcf4f1286275a59ec2bb1a963a346f08e991cba3afc7658235006207842af81b295771ddc76549d7809a3d3c55d82bb02b6352c08689d723f617fc1714abb822a12cc17182b302f2070c06083e103b203a48ee912d1c563b0c4ed8eb11d52157c744419d887606723bbc97b0af225f20cec43f08f6013403f9205230e0444014819d022a0b8a0cec251033a109e22084350ba1108e7498ddf1d4e036474d43a782da001400585250a42013403f8d4d016602c405a859b0f4e18841d3833708461ddc90984dd00463d2c0ad8427157607640ce8d5a957742940d249d79bba25b2211c3a71a9a02c4214842302b610ec24e8f6c874f353405980b105ce02d40268f4f069a3c84013831103aa0e9c24e8f4b234639844eb912d19f20acc5bb89df8afe13944bb49d7a41a03a21d3cf4f0966070c1d384531286352a1d3c981074e19a44ed857913ad17a68d58990874f184479f89db135a275c27889cb175a14142f483a71df505b6002800b0a4a148402685dd0b26379c0508ca3066a05b4394cc89210505b61f185770e52030405f83e505ce0034315815502ae12840b689de93630acc09e416d85ce0c7c0b681d90bfe067c1f98981136204546a549b192fe178c79f86030ed61c744bb91af096a106c4d849df87c615dc5f4816c8e530f8c2bb8591017a0934127800d0c5605540ab81c3094205b6026831f1e9e01fc0b680291eee06942e1827b08a20acc08e8453023e2cf4394896b168a)) (q (ReplayFast.packedGroup 6 0x127424f8093009233641cc8f1f0296030413882e703aa072c50740a59bba0aec332811f014a0b1c7318e471cf9072e22891fd08f60acc08f893d0afe383c18b81ca821f043c4c04261880618ac0cc8155089a317a074c619092e11340cc402b81d200ac4ee81cd000a151413083110dde0e041de46efa3da1e42188c261009606e40118097034e0c4221ecbe915c50c461de86b7018202fc1ef827105ce3d2c2cd862723460c447ff81150dde43c4141843d15111bbe36986890dba1dd48178a8907c717ac657431182b60454159812d1bb9098602581b90326008c04b81a722d22f448968993077a0e0435b80c1017e0f7c1388f4b0b36189c8d1811504c22acc58f42618566098464c8b1e84c328b48f340e98056012c4ee81cd0a8a3d3c05080b3016202d406e8b451bce0da42cd86271eb2069c0dc80231e96056c8cc81b301f62e248b480e91ffe176414486890eea183c8178bac81d30e7408a82b3025a03a20d9d12d147900ae55a802b000a129404e850913ba15142df85cb077a336485c8f0921263c42015c0050a8a07344ee84a5148e16fc2e58f4f062214440028545039a27742528509148e172c1f1859b0c4e00ac5a280a1009206cc864815a805716fc2e586ef06d200ac229826108a100ae0d981d50dde12dc01541b3816602f40d946ef816a02fc0d9c0a1002e01247a5815a805707dc128839d0b960da401585bf0b9601fc84980290126030a015cb891e9e02c4050802b02e206ca25bc4b3141d0f8e5c483e28623094c06e859504e23fe405e80c1048213741b4908701820da41ce840708f647f4099811f165215fc18b8eb106223b1218bc3cb0c6238dc7528e6d1d4e377c06b84b683670c5c0d987310dde47f415941b38c62483c7548e89127a2ddc72c855f046a06ca1f1c57707c629141f28316948b15dc2c880bd09ba0c5e8b48317175a29142ec877b1dc2106c84c431788360c5a523c005094a14244ee81cd0a8a16fc8968a3d00fe027401485cb077a33647849092947b2f448b4917d229e2c7a516c8d704ae256a4eec1cd000a3f6a4ebce2b096612741c0895f0d8a39146f449c3998612cc24e83811cfe40bc3b5875512da2b0456189b18a0a15bc2b1499587260ef24afc2c512be29c464a8a6e93272d644ca8b5b16aa15bc8b0490f9c562b8a3c8c99316862d5c7bc8b528ddf392c76982ed1d410c5e2f1902f1dc6482a0e6c0050a8a1774160809f039a0c5c3298c9f0b8a1864252839d043605b42cd4407817a03041b48fde862f0c5c28481cd0136027c03f84070b3b17840144407862e148c04f81cd062e0e7428485bf0b960b042a28f4f0bba101c5a4821c880f026c03f81f9017a030401484dd06d2424a18bc005094a06d40d381cd0136027c2a285dd062e47748968407080a167430c84030ba2113c2ff84b31c55167620384051ffe47747a7807f073a1bbc2ce440580fe1012377c0a7001a0a6c159459da05e1dac36a90f10506277421ed1f5241238aa203cfff00fe09cc14186890eea40bc202cae3022200a218bc005094a086410d81b5039a026c04a809f0582151403f85dd080a167418b836907c63dc406080bf07c2166c20382e70c4217444ed843d05662b647568ec90c623b2a2cec6190c56164c2ce45e18816053422791930945167630c84030ba2113c2ff84cf0d490c5e10d82190136027c1ce807f15b22ad418b840700510c5e03f831700520464278c2e305663b148488eac862f3d3c03f8669096613c42de831689e317442ff82e30566407418886311bbe3a247498ea91cda157c0ef890c880b001425281b5034e073404d809f0a8a09cc20288d306d20f845fe859c889f127424f8399029a3c42202c27323e201fc56b85c30b9e19a42598317a12600a20e6c2c11e9e17740e68c9f014e194c15d813309f907362788507000a12942a285dd039a01fc160809f012a086410d8fff062e0c54202816d0b36188422785d0862f10140d3831d062e18641ca862b0ba2164c4874317870247748968453189a0f742288ef90bc2326454490f10dde32ba0e6c4f10a0e0014252821b034e027c16085450bba073418a831702da166c31085d10f22112424e479193621e4455a85ff087a0b8c1599202936318243b48ee115b22ad433485e10bfe10f417182b3241618c475641cd8bba00142a28507094a069c10c821b09e20254160807f039a1864204862b0ba20c742c98395121f17fc35248579c9a3a8c17686c48d4b0b8c80e82510186134e26984238296127a0e6c09f05823d3c3528405004a009c18e8381189a030405f83c507be43840ea82e71e96468c310811f0ba2108c3c88ab50bfe0acc76281cd1d61108e2d286090ed23b8442b8ab5084619a225bc52f180d108e2ff82b31932482c2bf91e70c0e08bc3188423096e28f242bc5a50bfe326450146a5813e1672278c507000a12940d38025004e027c16085450bba173c2e4827304fe327c3528cd910ae13c42298ef9093204548d144f199b2027c20d83810966243c8f884f114b6296489b8a2c921f19a48f8485799b231341ee841a8d4b0b042e48c9f04e6173c04f831d0d4a112c24e46a58b3a44b47ff82830d121dd48178ad68b3b47c42ce81cd214e19a46f4860794ba12d42bc8a408b3b2b5c21cc439214e27e221ccf3f214e12d44fb44339502) (q (ReplayFast.packedGroup 6 0xefa178c4a7095a21f20acc39f17fa02940028159078505b60b681fd040e37f20b6cdf303fe394a0acc0a5073e0e442a28cd921d20e044848dc30c32097424b8159000a17741a385210a4a00a40b6890f0c121dac3aa82e319860acc3a082c50c6229c44d88a6e82db05b4313859b0aee0fdc2c886b1049a0e1c1d381a482db18641d0816d121e25ac304876b0daa0b8c15988fb0afe0bc41c3c2c512b90bc64b586090eea1a2c17886b105de38047538169045e00dc02c8386873f0294002839f077d0e161c28976873f056400290e90d6e02fc87086271e4d097605284970a8a001412e839f17fa12cc75e439f892e151475e84b30a8a33640028497014a0974201841b126225b447381ab13dd09762a286ef07020efa087c35b001a097417f40a58a8a029408741b391d612c447640a5814a06cc2a28876814b125c0d9854502b20014874876121c2189c052917d1406058407d8ef5195248544e640a5a3260f7c06080bf05ce0e7c33486cb12120e0405281a702c203ec4c9895f0c6247f442b49938d620a943bb40a5818212942848f1103aa0584021810708f60292365c6cb0699250e1e1831f1ca924c64f78f9714c11cc60a5873091f7251c878895c8d9701440b046b9815e02e413846ab8bba16643158619162a313419a83c282b31514498800502b20efa102c6b9054d056624b86a521d22c5435b808507021aac3658931047a094c00285dd0c120f0c830876b0a42149436a820502b2243c6244159962a1adc0428943196a056447d85dd01e2276c4314943921223ee01481a504f6218e501898111f606ac53a42058c121dd434582ef23b6243c66182b312ba29bc53886311c063a441028c948d97218c30c86cb1261218e4318931892e1a943b085450366043c43bc66909662ff2365c863092e00142ee85450b2a0efc1e1906121d214845638cd9010a1b2c43b890f874e2342484c14d23d108f611e81f491a3100c783487799860acc624857f19ce38e47208e310a5e2c9a431c4970d4a001433283be8f2318ac824815c8387070c2504761a1d20e62352c0c10d490e7e1cf8403093a234c20d439f8806270a0d9cb8903650c5e11e81f285a7174c896839f172906ce2a281b301d20b4c56b86690c620c5a3a0ce931c02081c72c473181c2030a394c0bd1f211b2e5a28d1a8d73045415d46ab9bce1d82352c0b504e1199687486b68c0f00e43a044978caa0afc00285dd092e18ac303826b1f4e0bf2303c2bf02ba05840cb86b8862f0c5c5ca459382e203d408e455982e63d2a278c1711e9512de0118c16892f195415f80050bba18ac2e284a5088305740b08081032e03bc7c98051001a10e61878028862f3cfc25a917520b90b4e07482d301d20c5c56b439f88aa268c82e435785360bf218bcfbd096a3b3a172c019004e439a169c317161507360ee820081c709ac112400990c611544304005800a195415f8f4f0bba038c31585c50c3200242528ca3009a44fc00681cd05fe0afc17a835b04ba08741238f8e839b32ac35580a08013001432a85dd057e038c3158f4f014e002416985c702a2149421740098caa177415f862b20c60d5c03d8619059a00341198381227e12141cf83a1013e01641e490e9001205bc172907281c7001407181cc880b091c0fc43858eee25d425a878e862f269c81f41cd8caa0afc7a785dd0c56171405382ff094a332400682f506b60734169c25502b509767b98f54839b33240068c93032e3c8404f81f71ea9038e29280050caa0afc7a785dd01c6054431580a7039a03b468f41cd857e26aa071c0051e9e418c0258655057e0bac2ee862b0c320e14053835705a600f40e681b903f6027c135913f06b600341cd82291f6a0c1c196815b1f76324c12e80e30ab21b2a0e6c2bf02b6065e01380230c323d2c64980bf00572c540064005800a00ac7a785dd032e04240ab8908832f001465c802a800b00ac0028545062e069c02581cd0b9e09cc0cb842f085606e407d815108a6027c20291f10856114c21780fb15ae1824334876b0daa0a1c2e984390c0e45445268a250ada40fa202c453093e12cc507893115d212bc903919514be2fcc2b68f0c862f01fc130c4a504a3172c2838509085e042c86b41cd800a00ac2ee85231e9e0fec79a842b0576029c22085d082db164c2ca816d0c56438458a41cb88a613f2015c02b0ca61ca2074c5d91471024e2e985850aea40fc25884ab15d500ae01580930806114c4ee80050a8a3d3c07484a50b7e14240e581cd0946250c21e41cd99b2464c22841cb813a2fa420240e98a8a07340158093080644b48ee84530c3227747a785dd009606e483181990bfe0b8c15980e90c56164c2cc81cb014202d41cc89d70946250c57141cb8bfe100c03f80971ea61a92074c40308a605540ab849f027a12cc4874093805618644ee81cd000a15142ee8093009606e40e58097077a0e44074859904c103a602581b920c603a420182508623093c2c842a5a05e3bd43b487751dc21a2c8c588d084a3064c30c807f0332127c0aa814b0c56030c2c98251054a1a920e5c04b0372028405a8399080618640cc844d0939024e0028545039a00ac4ee807f094a172c284810f01260274014814d093e12cc0e581191c5613c20e5c4b301da046408881d71d7a21da049c10f0b7e172c7a784b7089e) (ReplayFast.packedGroup 6 0x2cb42588b3685cb12a489042d39002116c3cc42c99f5219d2163c76b1fb2268a05ec17b05cd024e24e84a317fe05d40614005800a02f443b85450125072e1fe84011e95024e002849701260b0405e82c70592072c0da81b7034e17743df8edd085e10ac08281091e0200a4053862b0b3208840f3845301f610fc1698b871dea287a169c507063a0e0456b8c851dea1dac50d90c714310b268bb82ba858f024c16080bd000a0cdc2ee852520b608943158bf90c320e7405640bd8a8a024c1608497000a02f415d82c70d961774112826d00e60f9a163c0bd01260b0400282c702c205740778d1e817b02f456b41ef9aba167205ec0bd000a0f0c05e852501260b0424b80050bba08940e5826d068e01bc90683e6817f02fc626800c817b024c00282c1058e06d40db81a7092e17742918525059208840fc80bd03de194c3c841ef858208840fc8249048e030405e808303ce07bc310920d022a0b4c20182e50faa12740a6827f063200a2172cbe907720e04304876b0eaa27c485382750b5a29c42b48a6e85a72acc5f486090ed23b8462684dd15b20e7c55a8669241615fc3188d3d0b090b2616085dd090216645a486ab017e1e42163c1cb0446020c11285dd0a42166417290170c5509de28482e483df08840fc82490b35072e1118225094a099428481f8814b088c112826503f1024e2a280a50ca6072c04941b3895212ac59540a5814a024c56b845317d2054e1a187fc814b024c0528e65225902960498453014a054c66d8c7c82a72b5c05284970126114c5f48d8d197a0cdc1a4810902a6318c25981b308a6142490941b388a632f408482bb0bba36343c78fbd05e20b0c75d8ec31669054e1a4833707fa363430c91930a42127c0ce8592814b024c22981530ffa02920a9c09303660e1405286230c4e024c0a985210126114c1fd8f35194a04141a48337092e024c229852503de09dc2cd83f70b2202e4203824d2426170c0d242778e521ae40ce811c83df02fc352859b0a622d345a5415388a6054c65241b381260014052815d06920cdc04084532426008c27840a597120b4c338897e812715140528653092e001404983bf21d63054260908281270294049885722fa194c24b90f9163e2f5c2e981b323c640da0d9cae916322c0c255912482070ff42518153085d024e24b80a50ca643e4049897f17ae2c0457384ab070d024e24b80a50ca643e4049840d09be06cc5eb81ef190a1dd4345877120661dac36a86990bc6174c3bb86ef04ae462c822903f0592040c4f984ab13ed040e0d590d9050608440f28279019200d4090810283df174c2279201207d06ce4b584b318c6174c4be897512e225ec2b69170812702943298497012643e45eb40938366125c05284df15ae03a44b781ef0bc6180c3ba868b0ee240cc3b58699012627c43bb86ef1e7e1ac40d58257208a40fc0b790d903ca084409083b71ec107be22788e7207d06ce56b80a5092e194c87c8bd709be178c2e981b312ae40fc515912b171e45c451841b38bc6180c3ba868b0ee240cc3b587550d32174c13b887d10c618740d9809304ae06ac822918b042207940f790d9214e059c06481210b5a3f9c1d7856284ef178c301876b0e3a25cc7f4897483df187481787750d161dc4819876b0daa1a642f190d9050606cc13b8257208a462c10881e5041a059c16380c903de04848f2818090c740fc2ba89f30aea32143b586d515b6218c83b828290fb21f4473cab909622ada43ecc850ed61b5481f85751656281c47f907722e505b626084f8814b05b400280a5078621f458f40a582da029458f834310fb45f442b85d315d240dc2578b0c90af184c58e47418c2a2c0a0b6c54502d91bbe2ba856f15c90a9625384af15b905b6052800510ee1844052849702da0a944bf8bad158a2c2c33883fd085e042447c8a0115ce21a42ec84af21fd19c65cd83878c222c6c5008ae7160217641c186ee870b43a41ce42a582da02941c28d8d07fa10bc07d810502160e1c33882a518c612cc79f85d30c221d02152c5dd070243a40148509094a0bc40d3895f054919c60b680a5092e0e141fe842f021604146c686190ce243a401489c30a120672338cc63096619c21c3c16d014a125c1c283fd085e042c08280fb1b1a17744b584b318c643a40148509094a0bc40d389c3070e264a0b6cad7014a05b41c28c63096619a23a0c5851bd215d4257903c870b1d041c247778ba623dc47a88ef0ade45c23a0c6690ba61d044d38b0915f245c4583474190ae12d456e444f8aea15bc599416d892e02941a48337000a02148bf839d23260304352861907fa113c0fa90e10a1214943138ab50e8205b421481608e831d043bb86b090ef0d0c1e1486393e606ac47548578ba615d48c8477b821605823a0c387074e356c1c346ef963615bc3bd8659198e2c5a052c0a515ad1b2e29283c288733a0c6e58e50873f3a9475a86311d6d097690a8bbf09622e920acc0850871029600285dd0c121dac36a871d014a056412e839f07820cd41a385211aba0bc4431439f8c121dac36a871d014a056412e8005073e218a178c619121d05b60b68e871bfe080c72b425d800a250a0acc0a50a8a001412e815909663cfc4b58e2b1bd20bc41df839f810a43a430c85dd07864184290890e85e33cfc2e982f1207e15bc5798aff2252)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x114c31284fd08a6049407d8481027a1c9408f820102fd131625985db149e18a431284cf09a2098c528908f05f9103e60584ef186105fe20c87850bb60acc07d85dd0c52177c0b089dd1a02025404d817f005e3094607873f06a508062ed81870bbe3ffc09280fb08a6120409e82b305d61c9420c811f0c522a7c017820102c10a0622584e6840317742ef8d010136112c1b083530401061e392841908a6049407d8481027a047c2ee86290bb6177c07f8a5f05661e1414082eb02c2277426285b7030e340404a809b02fe112c100830d06a508062ee8cf11b5a332c612821b037e05a46ab81930402077c68e417f88a617742d986290c4a16e4228817f19e2332c6128da320c6086c0df80cf1a7e0bf46ab819304521a5c68e840f1b6105fe17585dd0c52177c1a98027037e05fc17a90010439061e2ee85df0376303c65b8cf1019e013467d870309de33cc0c3862f0d4916de22989dd02e203d431481610f0a176c09e82b30b6618942dc85b705fa1e4c4ed84511e52133c7a549db8896276a3c9c5b30b72098c7a584cf093a0f6c22845b7834e05c413a85db0566114c2d986290c4a16e417a85b708a2276c10e87931a4a306a4edc5dd09ce17aa3c9c629073e343410e45eba1661e4c4e345b785ea0b0c0d3817101ea1e142db85bb0c52176c2ef84b308963c2c800821d05d232740598227049e06944ed804d1a9a00a419785eb2259276e6658d1d1b6230946d180cf03ba276a262c0f50c4a13e426284c10ab1297e08a812485030a0439244c58c4a18a42ed82b305fa044c3c284f9098a3ca20bfcc0f196e05fc67642818bb60a0422a8a72949b16b4141428188a6189427e8280881f077c4ed4281881e10642ee85db0bbe10cc5518aa9050215345524725824a1c9408a85df14cd1c962ef89f50e4a297a44ac4ef196d1c9613a8453024a03ec240828b0bb604f415985e70c0a1dac3b486d50dba0a4c16190f110c6121e24385dd0bbe225445744878bba177c89c4481824a120420c8ac706f604bc6b74481824a2b8c526848115820494277812f1af112060928ae3090204bc67444818902177402281bf032a06ec24387248903177402281bf032a06ec3148f4f09020882392c125023e0dec0978d6f1af235c427783c908ba1d647d1872495c704bc66244878c520dd42438f4f04412b1e07d86291e9e058244ac1af136904960928894958317742ef8bb9123a06bc5194125824a048c07d862915820582561c2bb19892b061048c0a912b22542ed8868912b20e444a85df10c1225642e8895149a103c20c82810a9a2262526c45314b9225622980fb0bba18a42ef888f081e105c22a8897116e227c817876b0e56293425984c1112a445c2484a4d8c4a13d22b4c57314990a0628085e50c0a15a43b582810e8a146a273c4532062334427384ef1b912aee1dd8352956f033442b83a918192a7e1b68c24951314046bb4a7f86da35ba2b1c0d30ac529d62b58f0e87cf179c1f34a6f89b21fb252fc5db0bbe2bd252ec62509f922465dd845b1121226622a845911311f5601e87d48a6717b42994a5b8bbe3bca52cc1ad1f5529360d888fa8b5716ac63d473780321cda523c1af11f5136e2fb84db0975060e2748182948b064c6084a3d8bbe28e630c862a863312d47cd404180820c62516c947035e229a515c02b061e003250dc45517151be625483f50a060c8c7f783830df1283e07780f3093d2776314815a93b70f5c81649d782ce035c34849cd849207e24e5c64b05b212ea45dc93911aa06c445d49c3835606b452a4945928a279c0d58964928b06bc0d68944934700c44d149b38062018a4d8c2bf02b9269e1ee84991edd268e0f08060932700b4031496d870212724b5c6571b3d255e00b89568383014c01483370381257e03d80791bd9255e012834e8c831904342464f8c9e13f239cc0d70e71010e021810c92872f7c5e0845517d524c61879192921f015c14a424d849a076247dc8fb0b42457247dcf950c09096e068825b00c923ae2ec8fac91cf0f1c1f541c180a6070243ec653204920ce2ea8d550b42167c86d46338bca15e4319431b8b96127c251831b232520b61ee8396905721f441684551055115e4dd89cb08ae20ca43ec45b08b226ca43bcedd08551ae6281865d0cc21ae428c4863857a09ac8e646df9e12463231bc4d117f917ae2f586df0c6d165e02a908c842b41ec85882150b72127a10ac597049207d410a862a83af067c0eb42c9805e039406781470592018a42bc3cf06160d62400c4e702d2196a3eac3050f331064193477785ae0ada0bfc16702fd1d261618bb08e53034403246ef895e15c48a446e5895a4392365c4af0c1511d6084847482ff033c0bf900d00c51ae62b281a703ce0872355cfcd09491a961e486e48ce3027c1e046698ad6477a2b2c56b0ac9167630b91808b2315ac77e40cb82f61d22046c0cb011912fe32284be8b0b184442b457f8bb243422b4c5d51fd5158e01980628a47011479c45098baa44ba131c26904c6030a263c649098e13ea278c4ab0af912fe2f784bf049e416224bc04300d9101e028834c8803133427d43e7988a18121dcc58d18a10ede1c8849c85b30b6c16c80c2875f42bc5b2439f812a41f21c3c04700e10e1603f808507810c76040808509450c6606d80a085e339248a841b38366) (ReplayFast.packedGroup 6 0xeae1d183ab0dd12d56400900d0d850e261e8838896a714fc1e48f86969b0574024815a8a2f15f42d38516969719342a94b498ae215b45f84b43857a28f259ac5f7236d2cb622a9148965701140384b29a3521462593c7450daa3bfc28c4b1d8ae215ac5cc4b1986463fba44cc5a71dd12246160815a91170f0c1df830f0d6d221644c88909107220c442845511151f3632b87cc95c70ff42f18cbd085e114c18f840e958f119465246d78dae459a561c31f1f312aee0148edd153f0ccc2174a5f8b9a16fc153427186be09c24eec84710d60b1442d49af857e0bf23c5c0d70f15268e0268158897b13a425e477d806614fa393c0550e4d0f4e272877d0a7d051e1e981468a630c3429848e782d2350a415c64307ad1a460b48690901b09ec8a591548d93077c39446c787d20e8477b84b988fa12e2361c0cf024e018a35dc0d113450e2e1e3830707151a761e487130d273f843ac469187961a4a2afc167045a1a3a2a0c07b04663f9229fc0d300c90f5e06c83ee86bb0f5c1ae453186da14c2294c2c1012a0582245c6470772166a109c6130425115e2b98571135d0fae22c845b17710e5e55f82c514d90d2e2a0824c84cb33e458f42239056115a10bc64709b5084e30a8afe83d7297c6be400383d609ac00189d7022a29520f5c26d04d605140f58217025e31fc135826d028a07ac10b812f0425085e2ed82bb153e084e0808d7c83d718a4098820902c103d61e49012800709ac2ed920f0426000c07a85df04d6331406781eb23422a7c09081011afa35e44d9867b0c861b6c21d8d8283d7331406780030426085c69c818d00aa047c2ca8d791b0e0f340f58673136507ae11a807b03f61aec34781eb02c605a42af89dd1b060f746ba421384d6088c62982130266099461f810118c909960958212844709941a580d30c52000c01885db04d607ec08f82bb042602243408fe1201601940ee8d130b2a088c29f8d870a5235c41e6835c8697176c135834b023e0aec6bc434b83f61b1c63042c980a60d4a132c1fb0d8d084e2ed82bb18a5073e2ed90ba828f0c1c1d188e70abe1c4467a838a800709941358003019e031c65b90411885000e16480f50bba177c132826b03f6000c67d8da719a24104109805315c631844068f890d85000e16480f504d607ec0018147039e332c58c8c56839f084c40685dd0bb6177c13581fb00a60d4c1d081cf18862b0c36141cf8bba014c0df8193042603d41358ae30bba177c4068353074218a42ed826b03f605743638c4f1896073c389900918a6165438182b318d6316414586c8839f1b6c1f58c67078a05d44ee4147988e2c743634003859217742ef821b19e20134001830f1575000e164821b19e2085c670807b04d632dc58e805501ea17742ef85b919ee0f1c1cb8063000600bc63a8e2902a2027c64b84a310260d2c0b28ced23b22b1c34e8691028e08d42458d07039e340a563c3c70c863e841bb8cfe872f0f1c2ee85df0cf6190c7d083eb19fe0e841bb834a8593099413581fb063e00cc5638397043633ec58e8063201619ec38982c911ce33da164c26b04362c7467d80f50c861b6c68183dd05923e6462642c988fa12641648c96963b176c58e42c982ca177c03182c90cf231d43178049021a1ce40968cfe872f07ec1358265158e00cc18f80f50c520f0c5938c61188e084c571880d00c619ec32186db18ce2ca41f288e718ba0e5c24c815c91cf0e8c4734b2998d60f348c983eb07463172593c0f504d607ec01985db163233ec5b586812016018c58ec11f21752c663638ae38bbe047c0908d1f153d2b1e01985db196e33448208c4316d61a0480580631587047c56149dd8bba18a41368c5518b601fc6b940f581da03d44ee4ac18bb6409a54fc5db057631fa3bfc0d30efd297e0808c7e94ab176c1598c1c949f18bc7ea49dba09e0faa111c2451aa2088a4ebc5db05763072406c02700363022402c3bf061e0d42401c9e512c606c455147e1858a298a3c9c8c311522412039c0df00e5005600a801f037e070a3c2c47119611cfe1a183848e4b1c9440284a710051c9625584af1019070e03f80830ea502ee238842c816f0cfc81540858c3202ec05b80850102070a383c5d51e2d02e605c80b71b360b822dbc42906a1139e19589d684ff009c012827e899f0afc2ce44c586863f3465144818b2244c43a685a520e9103e880859086c31874523428d8c2e0a32140c61915fd0646268870683170c8c2c8418788ce22da0bfc57111f504f606980d11abd04960c581910505044e225837e8223179c3f090f08203114c31284fd024a0454229812501f612043c285db027a0acc392818702fe133c2ef8fff083217743148101153e0a040b089dd1a02026c466817103c20d8c1b0826306a6355a080c453024a03ec24087850bb604f41598725030e05fc26785b30b72040422a811308a2131443181cf20cd040622985db030e120409280fb0f0a04f4159872502fe133c52788d5081e044408981e1020213bc1358cc08203176c1598cd11abe04043c98cac899f17742ed84cf08aa295446a81ad12b1133e2ee8201919a29240d6895282ff061c3928419024a114c240811f0bba176c2ef811502fe06ec6078cb719e200bc0678a5d1ffe0db40318cf319f619cc33d84ef07923e8c3218a4f14920d74826875a82ff)) (q (ReplayFast.packedGroup 6 0x1a243b58edf133e43cc50e4b258d0634b45be44f38c2e0b943238a5b09e62a1637c8ad089e7185c172864714b6047c2798c9507f6260c22d8ace93071a0c4cf91c1143913ce172857f150a185c3238a5b0d0617dc1fd898309e647048a78a1c93071a0c4c191c1140913ce34184f313352a163238683164a2a145b985f909e515963a186590ac9325686a8b7c81730b5c05c82d896cf2d9c4624777935e1ddc1804c7b863e10c262fcda9187f03ec6804b7f863e2db686188ea89e7182c2794b67836222aa55dc34515752b2e50a84af14212a266d089fe8e9f3cd4172473185823522296cf1905c911ce23984fc899b192c26682fd04de192c29641ff94de07fa296cf29077214b22dbc2c31669106e341864085cb106c544861708360b942f787ed0c8e16dc666840309a2064480a84bf192a055408a8c3f0b2a1cc22dbc6170bb6191c20184d1032218dc8678c951e3e1d3a20dc41b15960b943238617057e3bc4315831d0b661fb4268863703fe17d41c98cd9012e3d0c80d85b702c1106e17284c30c8e100c2fb84d10c6e108c2fa8cd908352b2e56582e5057e100c268848914de18dc6c289090846234c80d811d026647225b1c5710ad62d7a565c64705ca2b2c20185f709a218dc21188d30837106c3744acb85ca130e26191d095130afc30b8ce294eb2b4c2c381908b4712c4191848f0b42168c6e08fee93332e5463d468d88b232ba2ebc2bf199914560d380e285cb2b2c17285db0c8e175c30b8ef30d062b44566896f0a9612a42b98ad30afa1aa480f88e885cf2b4456b896f0ae60b9c4f842e58d1a2d8c5b382e5133215a450944958a2a429a172c2e5048f191c30b8ef30b66000c5d88eed03f306540fc89cd048e149a0afc2c1013e19c40af838109291be62b9856b13391a361728ad1159a2b5c25486f912de15cc53a8be90d1929d656882e50df225bc2b98acd09521c1c346c68d13e11be656684a907ea1be456782c122291be632386f88e0f114c45b46f9813e13ec2668f4685cb2b2456582e50bae2b4437c8a7516d91be6191857109621be4544854b16fd0b961728ac885a30b4411042e595a22b5c5668acb064612c42b88ad507060b9465687068df30c8c1c186f921fa317a65ac455229d29d619184b114e932b62bb8cac995f2e5484f4cad8de22fa2544c683151132762f2903a993313448674c9780ba23a264ac5ef0c8a108c37446838c262b520c6c333085500de01b8203031a02243418d30864f0c141934c9384ea03ec7df4c858cae0afc1804c7d8caa296a63bc1db1825124625684b5092131be7d786730d9131ae1e4835898cf15b481d44f18c2a13c2247c571091d31962f38fb888ef10a471442df8be611da10bc2df042d07fe0ff82d91669318622a894e98bf16442f5ccd30cd108062f5820098bb0b0410e41938c4a18a41804045808a317403780b31eb2064c63746ff89d21bfa62ec045032615440df4c5b8c321744205c40b081200a262cc3cd07dd012e02581be91cf0f7c1cc4083810640a237fc3c701ae239c37f4c578bbe18aa628c9c311f1313e8858c4b91ae26560d681af12b50cbe1978994975301ec1148fe491cb2384472845511bd2ca62b98257035a2ca24d6c9ad175215d44e849ad8ae615c44d64befa37627442b78bee988b175453a44d98bee0c3426c83688fc3174c7d847498fc22b6239dc4ff215113ce39d86eb02fa3cdc3a484f2988715ac523470380a61494381416d88be05b256dcadb08aa2b7a61fcf75070e0f0a18dc31b094930ce26890150bee12ec0b986e8846708dc1198e68872f0e5c58944d989b234925f5c16517d52e562b88b9496ab00cc5aa40f581ae03d200bc023002d0e7e15f839e867311c419c438b87460e2a5a1c6551685309e1e487589327031c4c941e984d607a2537c5f714dd257e03b895e982f05c47b6473181021cc260ac56b1da1024e20180928bc319346944017802e1782220c623088130362b78f8291a3186446840e3857a038a604c4df235d301e2b590d297fb09ec8aa4bf3809e3ce25f5c0c90301199e026830f07760d3a124c249185d18360858105200516ae12581d8891f12bc19184550b550eae2e9845507ea183417286670756123a5f2cc7904492f76845860897b7134480d8bd191a6318a246c4d1202a3ff4867447788ee12325e6c46d20fd2f2e2c39020978306544e647ed89aa1fb25dfc26b18f2038a51ec2bf0caa28f25ddc2c119991c2615f87089767407c893904497630b0466741a583a206925d2c65709f912461fa8d93092203ec88b4b958962447a5c7c3650bf60fec2284b8b8ba641725c3c65309f12e162ef8c9e96f315ac2b989908f1305a40b387888baf17542eb8b6296ef154400245b780a216da5b8c0ed148519062f3903a8a3306bc28c45b180720c9c320808a8a3317642d8860f0cba1a2428c4b6b8ae606c43a286d50a33293428c4b5b895a43d220ec4ad0bb210725acc2ad08de3582173ca4711d1093e7948655135d02f61f2824f0c7605ec17380bd057e05845ac8b5b0102472479485df01de0ba4154804301c12d6e127817b0c760b9c05e82bf02c23e4c63b40bd849e18ec05e4b598c7605ec127869701020b9e4d882e68873048c39c41ff85b2085c1dc4087810e07fc21c4b5794220c8c509470985520bea374c7090975) (ReplayFast.packedGroup 6 0x144e1008865164a2bba241c61318be33848b2856d228242fc443440f95b22ee201fc3f913f60fe402e85e70c061dd434587690dba1dac36a86131b5203ec65c803f0afe317c20791650ada438c4438bab058a3cda22fc379014d103e1f1914687f3179c301876b0e8a3eac2b5805d0eea1a2c3b48ee10c26117c009840f229e0fe4256852d0402262c32988c114ea2652207c45f0026179c301876b0eaa103c4fa899913e5117e2f386030ed61d142c8831f00ba1b5430987cd0a2640ac01f857f142a20ec0be906f143d004e2f386030ed61d147d585910eaa15ac3b486dd0daa184c69d90f30aba004a02ec5e70c061dac3a286d5120a180415c805d09062cec47e8b310ada117a47ec3fb05821d7404f834500e2029c52d859917c9117e30082b900ba179c301876b0e8a1b5448282c108be2d1c5068613188101762f386030ed61d1436a89050eaa15ac2818fab0b22069c18f867100ba23fc23388fc91ff2b046c08ffa80bb164418f85030ad6179c47e902b11fe01745058a07091e282247fc901133223fa47ec5030ad623f402e8a04920b2524482898d22ce28324a4cfab115322a43c981ad129135565c285c7014e10bc6da8f009a97134c3674803895a200a22fcb8508be36026a4c56f130b15b44c24cfd802e2dfe269811c967f452444c8b3e9317179c2ae86131132061c4fc489f94ae42fc44f46c1941643cc4c5455d8ad63b7c3b486130bce09d42088d3a8907179c301876b0daa21cc85f8a0c87f3184c32085e70c061da436e876b0eaa1b543a285911f5627d48798012807f179c30187750d161dac36a83f913f6184c2f38da901f632e4432803f231225e201fcb0519fa3cdc01f839687f3179c301876b0e8a184c2b5859116fe190418f87cd13f2129c2708a0313ee00fe3238c32802700fc61585030c26179c13a8da9035223ac487830901ce004c2ae86c107f2120c3348c23046a412a207c56b081d34fe4f18a990ad2258269ec2b116d1103e7738503081e34e60d3831f0ce12db625786408a273e5c18f851316d9168e22a85a298b3036462c455f8b3e157a25ec3cb09791d6e06b875a8307035c0c14017804a005a54fc3ff153d34c631180a498d312b463443ab894e0eaa28bc5d50a2d2cb602a8f62913312b459643d381a60f4a2afc61b1131021e129808681ab03542af478b82d21e2a25ec1690979277e2ec91068eb70f243ad418382d2060a4cfc9df133d19c639891e10ce12dfe304876b0daa1d14309850316fe1642590cb2108b221b2696c2131712453a2b0c725229d10462e98503226210442b04d2986ce150a692cbc5095a2f8a68dca99095a2a8a67ecb05094e2bea67ccaf915d6129c5764cf788ce2e920afc31f02bd2d360848890949702c45a64a37949612b451b4a29945212c451b4cf3919a1154464485190a2115422d884c93cb279422a89e299e305dc25d4aab8bce17945554ce7857e29bc0ff80b12391338657784b115c12a5e5a384ad16751ba626886e893d3179c4f444cd8c761332428c85108b22a5a5f3cbc908aa2f9a5bcd105146d225e552845515350fae1f5889696bf3cd4512c5fb06ca11841fd8b7113890d7e2ee835e9443288451984b11449259e4b38a8f09622a5a4b3c4af095a2a32174c0b3016202d4174824e92cb2d7c4b2856b12cd2d7e2b785731559138e5bc84e3169d2d460278028933b3c64002459d8b3a00124c7cb510ade263a4cbcb5f132e15b44ce4b5f8ade15d45af4c41895e4592264c4c91881336e58284af15c130262f3827501fa11646df413982720bea4dfc61312f9163e604913d095226fa16ec2dd0b1e3d92668ccc712db12cc4b644dd82f61372667c56d13fd332e6f08e0b024238f2661c46502a533063008004995f194c2394cad87e6472a44bc89708aa223a64bc33124251bbe2f186110ddd32562b886ca991b009c00d81bc969b0afc0a58b4d014226c2269c40309a5321615f8160977f22c44654b8f857a2efa5c6c461171d2dee2ef861907fa17425b1c2dd01851d4e104875296bb2d745b18b7a96fb172c306842c80970874025822095f312a42568af892ab25544ff4b739e02029a5aecb630ada2d7239ec459107512d62f184a7096a1cf255dc10915752d2e6c283e5204111e623c8ba4964b12b46464ad9895e12b45c64ac99afe34ea542c6110c262fc2540c613161d0b5616a80c294eb18d489a91da943b14b456b487b863e1f3622f87fc8e9f32143e68cfd02f64532296c52d15a22b54281856b0bc621ea35cc56b0d711d262298ba48a5b0ac456c44f3959e12bc564448d8cae26ba20dca8108b22122172c74915690ac63a782b085bf068c0fb42b18836191c17282b105be13cc2468b4a89e7106c172864705620b7c2968ad109e62ad437c85d50d062b3c474896f159a469442e42b185ca106c5a583fb235a0ac24c1c647105121ee64b89f09053177c777441b88361d3e32382e50bbe185c777441b88362b5a2bfc6170c8e296a20dc74f083513ce32382e50c2e296a20dc41b0c8e0b9430b84f314b620a2279c83b0ad221ea20dc52d08360b945688ad70c8e185c52d896f0c3a191c4f88acf0362129c8848a751599106e296864705ca185c52d8a8509e6185c172864714b6047c2bf8c9507f6106c4c1457f8c2e0b943238a5b0afe1a0c592860f0c16))) (q (q (ReplayFast.packedGroup 6 0x39c0d48853109a21244288453030e21640eb8b8b0c0215bc2b6882508e2212a0ebc4a9109e130427b41a98076002401f80e7109a21244288187182a2162073c0090076184c01f845301ce054c425856d08a6054c4258ca5106e03ec3f084ab1a96213a073c009007600fc229885307f6329421581a9106d00ee01f845b08b20024300803b01ce214420d81d7051e15bc2b6896108e22a32147c18715422e2c147854915350a3e81787691dc21dac3aa8579198e448c362838108fe2f5c54a41d7801200fc428818715422a642b58b8b1532278c1b088de81cf002407380b714c5039e01f84530012116c0738ca501f61f3418f8f1914da44c424085e313d906a607d831f0901039e5518a830ad628948158f13154900ee53b8a7914f6061c5af902b15660c7c19f913114f900260eb81a901ce179c01f828f0c0a1da43ba8ee10d16002401d829110ba061c4ee918b10350a4666f8187106a18d42bc8549106100ee01f80e70352075c00485e70c0a1dac3a2861300760a442b78641082a1644432429199be20bc0c38c15106900ee01f81a903ae223c01d883c851f216c0ebc1a903ae00fc22c845b15da179c30287690dba116419c41d7807e11640d480e70bce261c302876b0daa0a5450441a983520f8c01f41a9807e180422d81a903ae02dc56741a98bce06a430287691dc21dac36a8745051e1f3478c8cb9063e03ec2c88da9142e295c51286350af2294a147c2b5007d06a601f845b01ce179c302876b0352179c302876b0daa1d143e68cb9063e03ec2c88da9141906a636a86c1168d00ee2f386050ed61b546d481110ed21b7413a890f0075039e2f3803f08a60a4430287691dc20b941f1851301ce20f445b873d108a18d42bc854d1085039e01f82e507c6144c2f386050ed21b743b586d5058209d48788da918be243c01d80e70bba0a34430885f10d6105c2b68b8a81cf184c4478887082e15b4320403b807618143b587550c26174c2818c2b226206a483880e706120a3c38d45138a2619b641e8455107d144e2f386050ed61b5430986011b52317c441856d0c82105c257888c87c7179c302876b0e8a114c1f183fb107610ac19f831f0b2221021f1c5e70c0a1dac36a84530a250b962f382910c0a1da436e803f08b20b9419c83e287cf2e7432043e388b61164576433993ea116422983e3116e2bda172c03f0bce0a44302876b0daa0b042ef83390cda0a3405b82e507ce048c6d489f08cdb116c22980b7142a144e8ac8da8867300fc30082b50672287215ac45b0bce18143b586d50e8a114c1fd8ca5085603ec18f8da90b222922148c601056a00fc148851310de2c8422a8871030e0b8c4ee8d6b1ada3fea289c5e710da02dc815913310e50a4601f8459157200fc22d86010a260a4416083390b39144e3008a1d0672144a2f4c27513dd0ce619c85df0afe3fec43e82e30c3246740064513807e116c55e4291816e2c8a01fc03f14e200fc1488866898b0fd450d873b11d50a4614885e70c061dac36a803f13fe117e47b916712f90a4601f89ff0c02144c2f386030ed61b5426290bf007e180415c829117860fcc49142918bce180c3b586d518be0b043b486dd0afe117c2f4829107e60b145f845e9928224bc49b86ef122d13162f386030ed61b5401f8907098a26448b389fe898b00fc30084c50a262d3a262c03f120e179c301876b0daa27fc1f9c1af21e100fe01f884707e600fc26245bf8ade2572262ca6111b2278430487750d161dc4819895d04ae41140d581e502423bd2238c2c108e10fce300851307e511c6860859c87e7180415c803f08e227841f98a6c88e318243b587550e8a184c2e988e30ad6140c8e18591034e0c7c305867111ba12bc5ca88db11c2237c23888fe87e7140c2b581af23850a462f390f10cda076c1484295a2ce2402149c87b0b2101ce7ba8f0102c100fe300803f00e6092e2a884c70009075e2a8899c80e700fc30082b9113e01cc0d384b7022220e40eb8d1f0aa211ec5958cca83af17743008551000a185c1fd85f7033245140dc4073898a227c01f8601057215140eb8551000a11ec72e829300e639dc62481d904963772149c601057211ec01f85450bce180c3ba868b0ed21b743b586d50c2623d4460850513be09d46d483f305260a521f9c3f30c2e17742528eb30b7e104c2db82df0bd222ba149c64709b23ae42978ecb0b2a05242f488aa83af00fc2a886010b3a189c2a282b903ae397414980731cee0e1e624824d0b350a4e2f386030ed61b543b4861311ea230428289df195a36a20ebc03f0aa218042ce86230c4e00142a284c50bba179c30187750d160ae41fd85f703ae0a4c2db893d1e020e1c21745b784a616542db82ee852717dc2f386030ed21b74460827508763e1414944c58bce180c3b586d5098a069c87889ee898b179c301876b0daa00fc30082b90a8a13142a8800508f6397440e80731cee0764126824b16692076480881d217e230a262c89f007e23f42628ca30216041439f8c6c91fb184c6a4914f19fa2cba44fc03f0abb1804289407383ba076c6f080731d31144e16084838aa2167222fcb851aaa117c6c043f986ce155a02ecf9902b238d201fc3f913f600fc1fc805d0bce180c3ba868b0ed23b843b586d50c0243c424185130ca629d42ae889f178915768eb81870aad) (ReplayFast.packedGroup 6 0x271a357c2c31ec918d66368c5a8c4f3274442461b95ce0e0c580450f803e008428745eb8c2e3f5a105d1bd041515962b28faa8b4f169c48945178a2e453a2f4c1ad21b9145e28b903a8b7f2ab454e8aa70b462a4a2d3c4a7095e24422aec5d50df50c6e18d84a5010231b226bc1491ee6149a211c4d70845156e018853e89c3179444e445788ae138228cc5a10729145e2f285e7112d144e2568b0489f32af42568ab889c712c457644e1975615d44e944c58b2610ec803440b9b86102c24f433f8c820cfa260c8070f6e1ed21cac5d521b5024e26983950125120e5598604859f059479982ce886f10dc5e8447f9e36290c01286de88d73f4c1964395872a030a1a8c05106a10186115806088bf032464842039c9e37d41018e6880c303440ef825f20d2018220dc5eb1f5506160678184882f030480244158d6a0792207c63719b2406a1f3c6191f3d0676636819c87c70d240858cb287a71d143aa8591233619a21c7c38f170d0a56682900307b1004e30e8cc712da448a004c013001229c20d4c3cb07a5002600481b307c60a540d4801307ce299c2568a6a87cf004c0048343021232cc53484a714d50f8e14a861d002600241f183e71e6a346c4f28d3f100623ea1f3c3e3052a187400980091e6a346c69f85031006470a1f1c2950c3a06a400980090c020f8c79a8d1b13ca291c47243e39e6a18243b587550e8a187468d850323860c2669c8590852b0f8c14a81a90026184c30083e70612258c2b7914f207610cc2f28549112d0f9e14a83e30026184c30083e7081e453c81d843308aa15248c7440f802616fa1f3c2c106720f8e14a80130c2618041f1833f13ca15ac28c88e487c70a540d480130c26174c304876b0c1615ac4b289e7153230fc39141a9802600241f381a90c26004c14a840f07c615b4009903b0bca151444b440f8026184c8a7856d14c906a6009800903520f9e79a896687c72a3422a8a8e867f444c54c41a9802606a430986010ba60a542be876d0c0a453c2f284330a9a225a0d4c56b0ada2a42009c013035227fc2f386050ed61b5422f428d8c0a1dac3b687450a2d06a600985e70c0a1dac36a81a918be27fa0d4c01315ca06a400982c10c020a3419f8414851b00240d4801305820f8c2ee828d1e6a2bcc25885850c810f8e0d4800900263cd48ea85e70c0a1dac3a28af3096219042d38b19150906a60098ae500262c2420b861b081e0024009860113fe04440d383e703520f8c57f44178026002479a841b177a12c420784170aa20eba20dc0091e6a004c2578af308aa105e2f38013001218044ff91650d0611b41598ac8881f004c57280091e6a004c2f386050ed61d143b6840f17c22ef42b883230962145a207c013081e10562b88b0e881f002479a8013081e1154579440f895e002400985e707ce123c5408d3b13fd0f9e79a8af283531154262415f9f6e3fa407d815e80270f9c00480130bce184c30081b3090615440d48627000a30cc2a2840f15f240ec2b78976881f179c30988990ade251c13a897b167a25d20d4c3e7001206a40098cc30366179c57686130c02120c2a88627000a30cc207903b0ade25ca207c4a715d50f9e0d480130613180423842919e9e376a009c309002615ac073c56f12f1004e00481b31e6a179c30986410522226458285e701ce004c01f4291801206cc79a829115da13842538af70c8e30cc57543098352179c302876b0daa317c4fd856b0c0a1dac3aa874505cb140c8988d391f550a4600481a905ca330c14886010aa206cc241800523ba189c2a28c330bd2184c2f38309167e15bc4c78b3d13110c26309898716722cdc2b784a70c810b9614884e30c26179c0048f35036618142f4903b0ed22a5c2088ab885231804148847103510a460d480090bce3cd40d982910c0a1dac1728b4716822cec1fa803a85cb1d14561859085230b046dc85e709a63d4c62a8bb1034e18143b587450daa3eac8788a0c836711ac65841a98522194c0d4800908d6184c2f386011e6a474c8ea84f9000a12cc26089a9036618143b48ee10d5e0f9a0d9cf35036506a618482e50522002414a86530bce18143b48ee10eda11ac8e988b709f212cc26086af081e06a45b0440f8ba62edc8a084f117250cfe2ee828d23a60012172c2e506130b04300859d23a60a42172c291052a002482a81b38c2611ac32984f9098206cc32042918522002479a82e515da06a456d42e595b6184c2b68b6c8523002479a82910c020b94184833f1a5a0f8e26985510b3a001431385f70dd10cfe2b789708613184c2b681a90c8212bc57642e593520c2417242918aba0a4219cc60109050a460048f3505ca0a44184c1a90c26179c32088991442004c5cf41a98c2606a2172c613228219045108013081d0ad631b88d32035070e0e190a0852b3cd400440e78c2615ac0739130852315ac147c56d15c108d66158669184608d42ad41d79b1a1c920d4c56d096219020c3c94f095a254a073c415207500fe4fa84ad13f100ee160809f18d1002601f80090076215422c845b150e2a74553875d0f9a289454980b7063e2ac48268aac8077002401f84530bce039c43a86050ed23b8401d889308aa226c45b88a10d5e12cc27b40e7807e116c22c800908a600ec6588bbc807700fc00485e708a60fec2168c9313fd002601f80090076)) (q (ReplayFast.packedGroup 6 0x5d429c83dd077913060139084889f1cdc4ab89a284ab09547fe815a83f3144432a844f003a11e46b4826b135e0b6c0fc863920cd07e61358655091607e48a1444f8caa1804288844f003a11e4601826b168626bc2ac8cab169a0ada227c655098209ac00e89af034e0b0c270844f0a22178c817876b0ed21d1436e8fab13fe2e9c2df44e1898209ac32a89af003a144415f8db920722e3c04a90670d2e4532227c44f070513062888478891f15a44b9447983760072239c573128d0f761ee8f28888f27a48eb9034846b0e0411a44018ae20c8c146c5d3051a16842cf8d7687ff467c62588328757333c513438394a228ec2d18a2e858f467c88588328127192420040218042024a15ec6171305069628681a4831b0ffc0c642b581ae1a4212ec58d049d06460b080ef0ab1062e2fb90b6803b062c0c882d710c6005c0c58191169640842bb8bcb0c960b5c3848447003a097415a8217049d0ad64d482b5148e1e8a15ac7ad13fe1e7c1c1425d8426005c4d48b0522ae453c81d845b09c1007615f8a4b049e363400e41918316192c0c8826b1ace0e7c4d782db0915064622380170316064415e82b50426161c6cd89a90c02339c15b8f35171209744f4903a857b062c0c88017088e26a42c38a81155611e415acd9b0b1a0afc325860114963ca418082b702660ad20c8c447002e062c0c884731b3618042fb8ce7216e0adc2598f35058e09761d5825d114e303415e43ab9352291a163c213135227fc1638b890bd2232c46688c70756232223ccb0522ae40ea239c0170c02062c22381910426366c4d48ce7056e3cd45c4833f867e453a0c8c18b0c960642235d0ed216d111e0c586f11b360afc266914c8707106c4f9838313ed0b1e4a9894d0b46253a12ec27511b107c67948538831707c400b844703160974163846b1232310c5d7446b969216145238933128212bc3f0914f188a03ec22bc45318f50b1e5d58a85228e2d2440e425d8316111c0f8844f088e062c12e801717562a145f18bc5169232d20c5c2c70315113e574844f124a168c499444f8ae2291a1f1c4b107c5111e0c5826b0caa218c16190f70d890f8e2b8913a83e307c40c5801714ae235c517844714a2168c51d8f350caa09ac0f480e314b6417c10483e2888f07c400b8a57145e111c422868d12d628ea223c65714ae15c42398a3b064612c43a48bdc87c711ac1ad42bd925e245c2d1892285270a4c4ff41f1831607c44ff902f0ee20af432a826b21ee1ae2163cd9b10c6420c1cf869720cd07c600b89fa8317005c29a818b03e2115c2b48a47117907c600b85350316115c46b8a2f132a07c452884af0abe146481d41f1831614d44b581f10ad226020f8c8d71476256c51783230b463714528874b0cc61d24258832303e226620c5c53503160b1c8af8971002e111c8af844f07c622ca227c017135240bc3b58745035e2c9c28f80fb063e3f2a223c9a922be111c3c288aa888f40bc3b581af1fc62c9a163c18b0a6a0b1c23c8573205e1dac30885d3089e111a23cc535031611e43c288c488f30b1c227d02f0ed61d1452c89fe858f40bc3b686110ba625342b882c71b22254a163c7851295062e817876b0c2214d400b818b22be113c16385b6889f457c227857112e1062e23c818b205e1dac3a28573035a139c80f86110a1215345144479a05e1dac3a285e3129a253c451857113321304247845908f2208a29ac0171626005c30885e312f215d44fd903b19b6005c29a902f0ed61b543b68657002e174c355891509e205b449446ab83563f8c14445358aea33845c5448f891e0c8c100851e83170b1c308902f0ed61d1429a85b722be2324463818b13fd16de45688a3115e12c489d4535922a247c25886fa89cf1d145b58b570a3d1306191851f035e252a227ca471716253c258894c888f1b2c466440f917a24ec2b488d687c712bc37d434989ce0d6219cc34904020ce422a8cf30dd2457c45743498a3e33bc5bc8be7205e1dac8af8b27083226da19cc201035a06bc630431ba38a1b6a169c06901c10b1e39186ee846309fc1184277857e28e2128c2c107cd005e2a285511982185c3238fc5100e33042fc883d04ee005c10982c7094a1aac12880fb03ae130441b42c7900e330413b883d0c2e0c6c16382d310190b1e1a48337198220f440382c7074e185c392431b9e6a09da163c4c1088d005e00b8d8d07c631b418d8b7b066e0e9a13bc83d0672330440382dd0bba180413b883f087a11ec20782c7094a075415d85cb0b9a141c52f861714de14d477c863b089d0b1e300843d063e0b1a207c601107a20fc23d840f1981113e32386091a5a1dd4227868b0b6e166a41fc115100d0b1e30482c71a5920f62638802906f1f8481d85e51431113e2278985132120d615f82a90601203608c856186920cdc0ce44479b1a374c2b041a584f606920a4c5fd03ee052416f844710191b2e36588c690633cd441d4825856e029a40ec7e122b6453a403c00906730afc19c435f8c320d7a401c60116ed145e4ff86130a2d1ede06f82248f6b17fc2e8829b00191cf63298a388e772da422c88808e4b14846ad47238ae215cc456457595c215d44bc46fb8bc61844817903b0ed61bbc284857111591bbe45a857512291ba65e48bc5124a407c4de46c1916612b445746278c4e453a35ac9c90ad6) (q (ReplayFast.packedGroup 6 0x121d6c5f323ed06de16a8aee836b06d40db8634872f1e342718ade87132ec45e08eec868b176c326834507122eec30c8cf8871328e42c7434585820ce64b984ad12ed0cce30e8cd10c650bee3a6868905e345cc14482790023095c3458677231641140f2812102ce00442568f6085b70b6c26d42e9874e1b9a167c2cf05ed0b562a78470858f099411e8396853f153c1584285805e1dfa111c499105907be18383ad071219f404541db839a0fac2b48222834b069445d41bda07206e20d2c1a51386454c4ac41a59272270c4e841638a9e2dda0a4c605205e17945c0413b836e06d40144139987a13448ce40ef8456076c7e040bb81da0c4c5f940ad82c20574077804281370bec3c98a0d03562632038c9b5221a28d202ec23d0bfa3cd4015404b80a6013405240378a86166482f804a8057017428880ad0056007402984c10a9a0d3a015c0370056180415d81390582177c7fd85c7014e026c05d8070827300ac01b91bf015a0c7c2bf805d0272186402e80370afe02b418f802b237e04e411e860105760b042ef85110c560fec6528bfd086e074c2cc804b05d2417c2e690b4827318243b587450b221dcc33582f1051a15c458e8b33174222245d7817d239d02b60158fca806f144402e89a9005600dc09c8511015a184c09d84af095608041f88ae30986313a09dc28d08ae453a09cc13920d6253209cc569148e22b2056c9ff148e0eda01bc05d0a2226a4015854d006e0c7c28f865d0ee202b447d83390c1102b60158cb8806f10c4229810e8057017428881090056188c16082bf02ae26a405680372222043e47d8a88806f177c11e8601057615340a48f010a220bec19e87cd040205f47a88df11bae38cc0638036805700ac056c51100ba10a418f80fb0a9a2d7414680ad19622b2a056ca4709022432015c7fd0f7e1534085823d021200ac300851100ba109405682bb021e04142ef829504e62ff4014860d08a603ec694829f0a7616145ae8609229e1dac3a286d5050a2b2c4ff88c51ff6111c7d5410f8a9a2dca056c01d20ce06ea015c5df047a042c082842500ba1444300858b0b1202b408482bb0b0e16242c5810b0bbe00ac013850b021e10ec230836723f23c0462680a708161dbc0a880e0821f16242c5810b0a16009c1b381ef189a47e2015c4250f7e042c2ef860d07b2411c01540ad803a35a40dd813909822e3c015809505a901762ef805d0c320ff451e8d8d068a002405683d907263cc2056c05d1b1a28f400483fd068a0464801405d80ba172c27f8da516fa1834217831f1a02114c05685731f3902b62298fc90b22146c8b589fe80bb0fec1a285111b4a08f40d2816300ba13542a6800d1c6a04ec0de80ad021d01766d283fb068a144411e81a502c6114c2ef85d107b209cc13e8333153e01741e180fb02ae327c2f586090ed61d1436a828513fe25547d582c707e2129c10044d5868a13542a68f3500e20a7405344d59e3614440d28da50a86153485885890b2a1adc7768025153e323455d8f0105fe07462238b66834b177c0138bfd03a2069435b8f1b099b16242a141a5801a38d47b981bb03490bc617883610b4d0cee19d800489970b8c006436586ca17ec5b844a3878e0e8c3704347818e3444356406b9ce20f5473c404580d601147ab82a6866b0cd41a383a6820f0b04657809f020e20141e144918baa3252223c1af035a252a207c3ff123a12a449343ff894e246a1eec1af21b9061e2888201095a061c0d683dc830f1b040d7818687e32efc45881ad12a10f760d888c8876f27fc0d888b8867b0cf440b81af1045099e23082670683042c1a0842e867b06c440c43399062116c50a42c7858e0ffa197ca51095a28ea17dc511115107be01081ee8137026c3bd42e9880a417c1534267992e21da11ec093001107e630085110aad027604e833c8193032435041f19a3e05820c6d119234e28ca0b1c18d242502e626a83b6812702e404981f90c021d7479a82bf02c6366c32a82e918ae01b44124163821646d205cc2bd0127024c32581f9057e18040f88301056e058c11e82670172025c095816084cf3d4c60b423d857e192c4d5830083e3024c0b1826f14de02e20b1c0930c960afc17e80bd0b2a149a09cc4c117e5024e0fc8139012505361bb8f988273027c4d8826b10c6306c77640938126195479240bd8b7a4202049c0930a221534296409383f219540498d9b057e1804288826703e20bec13b80bd1afa11b42ab40bd8caa09dc15f8107023e06ec6cd82e905d608f44d78c49029a058c4958765027202f20f8c51103e215cc35a8455137108f632a841705ea0c442cd414d837619546cd89af049e08f4624814c85f72acc301876b0e8a0ce419782fa829b05342ab43399f5627fc2b4897c865f144410081af08e6469c28b42fb8e561c742c28511081e23bc47684a909221424459414d8caa3bc41c884a304ee0cbc0a685bb07e1099e1748655057e0adc17d8301082e099c3c341f18a222acc69a8338820f041c8da41cd8cda116422d8a3282eb13a410040bd99fe34ac66a8c3500620732049cd9b03f20afc658908308a602f404981750c121dac3a28b6b145a3eac4be40938126132c26681f0817b027c43180bd20cd05d60fc8cb108a6111c301876b0e8a420c6cd82bf0c0227fc3a783d30b220adc61c8577063e) (ReplayFast.packedGroup 6 0x38c4150844b1ce21a94317873902ca385c7b580f8811b38c4736808d1bb6037c0238189011e02a621d8e76811f02346ed80df1cd60bb41168167000237d403b80631cea02c405784ef011e047c0918e0708961b3c73883a700b20c0c1a4408f80ee117c3fd82d30f2d02360b380011bea39d4016843b1cee13bc01fc6c30cf218bc32d40019cea031406d80dd1bb639ac71882ed02ce10ec73b808d000200fa046c4ef024e3c1436140639cea023404c8df500c639bc0478d131a2e0f341e483c71cf639c4739844308920eec7a6408f811e39dc0548ddb1c62049c73a84ef0efe018c73780a91bb602340578d131a2e00bc0188e071c9e113422280ba807f015406a803e80c7023c73b80a91bb602646fa8e31024e02342258062813338c40548ddb005a023c73b808d1cea13bc36181270cea19e433f862f17d6385c1068e6f039a0e841d48098841b02a46ed808f1cee00b4361867503db19fc3038e74815302a4738844b011902a606d8df5011e39dc0468e75015239bc0f683a1075224c473941ed9cea0f24718808f1cee1d6c38987111fc219fc39081e581b637d40e6c0c5011502a671880db1bea39d41da869d0eb5028e70b8099934e39ca047c43b0119018e06d8ddb1ce2031401980630ce639d47d18c26811b023473a8e7909d238c2046ce79014639c404c8df51c6201dc02c8e75056a02a473a83cb039a376c06f8e6b045239a40f287130e223f8433f808d10ae39ca046ce75018a02cc0f6808d1c9e30bc0fd808e83db0e841da88e7061e39ba0e6c1691cea0f2c06280b5039a1c4c39a83e907420ea41da8e731cde12e47b741cd805a39d47f0900b13261b0c08f81211cee381c0768c27032b11dc73740a99cf638c402c8e7501521b6c389870f032a1ccc2c084bc832b3f841ae40a99c6201dc15a8e748133028c73880591cf239d406e8e6b1c620264739807d015239ec11782b4815339cc1858e3101ba39ac06d8ddb00b239d473c8577032a02a47374195879600cc25183a30e1a1c4c38886ff03c21bdc67a8229065215941c540a99ce60c2c718816901ba39ac02c8e75079603140548e691fe62ea2054c04d1ce6037406d8e750152065410c900e832b376c49e855b1c9d02a61858e7507963e1a04cc0dd1cd639d41e580c5013219cc33d8fa30c8602a41f48c5906060e844738e7a813339d41e580c501320fba054ce7507960d6204cce3100b239d41e587130e1e3f8404c8bf50f15026606e8e6b016a08bc1148e7b1cd202641cc80271399026606e8e6b045239a41178e7b01b6376c04c8e74814739d473c83cb014607347398315015237d406d80dd1bb639ac117822903ca39ec734871311ce402c04cc09907760924737893d0ef902a673c8e75079602a4342864303c902a673c80a3039a39cc18a80af0152376c06f8e6b1c6208bc1148e7b1cd2239c1d08f1b011a3f3c7278e07141e06545a840a9839a39cc0548e75079603140f686730cf61ccc32186c683db083471841cd9cea0f2c0f687130e22402c37b8cf50cfe073473580dd01be37d47188ddb041b00b4361820c839b39d411782291cf60bc46fa860703990bc606d8ddb1cf639d42988e6f00660e8c3be830707160ca40f0856483db39d406283e9075237d406e83d71cd5028e73a8e790796028c6fa80db03ca376c7188e75018a07b4093820d887e39da0f6c0550e261c3c805878b0002018a0f2ce75018a0fba051c0a31c6107362988e6e814739e40b480771cea0f2c06281e50d1e028c387847d07d20e841d481cc83cb01546ed83750ffe10fc27b41db889639c20e6cef71ce506de2988e70831b126460b4187887639e2087ce311bb604843678e06807f1c3c7d0401180220a2c0ed800919f20fac3268c33007d0046008803f807e2ddc0e681b7021e061c2568af6830f2c34087c10f07d6178c88e818c807f152c2a78187039a0e5c08783a103b613e401f8339031a140480f82fb1651063e893901e8023063c008854f07d500460f2803f072e0e840ed810f0c3a061c0c6850119de1d343448283051213e40e6827900222ca20f2c03f031a0ce40878b6b0dd6076c08784f9039a37348c5418f839a00fc1cb83a103b6043c27c81ab0c3a095c127860521f616948b986d9206607b464481e5041a08440c7802d068d093e12b81ab0c3a1dac3ba86990daa0bc410841db868a180467c82bf021e07ec127831d06be195451c81bb030e33a42a682a903b611ec67f4187821e07ec0c38201095a01c218ec655068a024c67c8619057e3e7c0c6424f839a0d7c67c8345057e195405e8ef1063a102c207824f1a4a0d84197424f85ae093a207c34501260632205c6551de233e41af8345205e1dac3b487551dc2102c4ff8333146d102e30e8a4703190d7e1af8cf887ff3b9480f4345857e33e430c8ce307d5093e3f68423049d0ce657884ad160d073647884ad11d906de57984ad161106362898aee821f0e5c1a283eb08160ce40db809f05aa0b0411e8db9031a043c0d38bb107221874207418d8c3a07340c68a4707fd073616082d51b72027c0e681a717620e461df839109a631520e6c61d11f604540e6440b868a102c1f5440f831a291c207440b867206dc30e803f148e23c2087c61d021d06de0db82d5160906de25681b687d72bd42568b0a87b30b7406143b78a92))))) (q (q (q (ReplayFast.packedGroup 6 0x39bc2c1830d06de1d42024c00f0002032c0bd8d0d1ba9011e7a78df4801f003c21d8e311cea035c0108e7902d213a40c0869f008e39bc0078fa3184e01aa007c0471cde38c40038e071cee003c70b80e500421c6c34a8086808f002c0458df4801f003c0c68e78806b1bdc389875a801f39d473b802109ca38c40b480d706360602005ce75019a001c70380350042002c73b80471cde106430380490d02003c68440479cea001c7038035008e39cc1d483c700b5011e040830d001639dc73a80071c0e00d401080891cf213941e5805b0efe0e846ed8ef7008e0dbc7e84089889602060058e771cea001c70380351ce20f2402d83a91ce60c3c71883c9000e381c01a805b075239cc1d080cd004213bc07a87150c5e06045f581691c2e088c73c400b9cea001c7038035001610fc7388081011239ba040c3c9076a016a005ce75000e381c01a80211bb61e0c737800b07520204739408b8116001c6528007011e01341dd830f0aa20d4a045c0010776353416083771992113c231859c81030ddc21f8e750102376c045846506f1020621d8e791c6213a4040408f994a3322045ccc91bea0c3c73880071c0e0004023806d069a0e840988e771c623f3c827875a811304c41bc4087800e381c34d814080c70e841d4834d009a37d201cc563212a128a003c0391bea001c0ab8d131a2e327a01cc00709be00e473780631bb638c473a8081818e00844c980870cf2293c73c40638002051201cc039076a39d201cc0390042000400581451bb5002e4c980c70f01001e73a800b1cee023c00081451bb639d471880631cf2001c7378087010237d2043c0d7004200b44c986750cf219fc317808b1a462fac1d080a28103376c0318e79001639dc73a802102a2385c0b287390c5e112c3528e7080c7002c73b8e75000205146ed8e3106362002003c00b1cee00040038e791c6205145aa8dda800f0c7c005800700020514089400b800e11b473a8001011200840318e6f0ac619e43178e3101ae1e0c6fa81511c2e05940c084e9030d001e000800b0132376c04080071cde008473a80870f0637d204cc137092d021e68b81571999020600580812155002e0058d7b1439002e0408d7b1cee3ffc07d80811af639dc68a800b010e267c2b783af1705021e6bd806f85821672005c43d00221afc08a8432800f001c0768081215a11bc7144007801639c473b806f1bb6021c1d08e751c620f243ad87131fc2402c1ac80070d85021e0058e7101020084203830f1ce6021c42b8df50e0205443178e311c2e0594046c7391ce901be028800100dd002e005808100a21bd429080f301e2014437a830d069a344c68b91fb18e617c419d400b8102014437a830d069a0004086812d00de0b5438185311cf602347278e770002344c68b827101821e9c2a3899f1ffe2fa4005408d9bb6393c1d080211cd61aec33d86430de639d2040c021011a02040848878810339d4040808f1ced02360408e771cea1034010800107f60234738847520563fc46ed86a50c7a1174047c4ef1c6102361b6902a8103118404040899f86376a040ce750102118c23280888103119473a84291cde10340108001092e376c01980810ac502262148e6f08a603ec01083b1076620ec654887e810f0c2c1e78f871325020633a861f064e01ae21f8e7080430084718406381da11da02dc0cd13b6022a024c3b50b6100860108ddb023e000473a804900023fc4737843f06fa3c747bd8e711eea393c7358df5040e3fd2024ce77024605147034021824e39dc21f81271cee10ec01081211c0e03b408f8d131a2e10d4213805b1bea01fc02491c718da46842308bcf0aad016e0358e7101da11dc737875903da1bf2010c1271cee10ec73c81690242381c07680cf00aa047c0008d131a2e173c2e1805b1bea01dc0168087054209ec73684771cde10fc738806b011a018c70b8081182e00840448bf31cea080c7fa40639cf205a40678062811b089c3498fe480c704fc031408980ee07cc4e681fb1cf6022411d9064810f016c6fa81271cee10ec73c81690242381c07680cf023e1c142c9843f1ce201ac031c1951c2e39b401680771cf201540f787591ce63f842a08fe51cd208b411d8e6b042a39ea02dc05b024e39dc21d8e7902d2048470380ed019e0154031817702e2385c21f806b1ce201e4736804900fe344c68b8157010e0684014830306b23f847f2822d047639ac3b78e7a810f39c473488130a82003c7f94063809201fc21d811f021e0a8413d82e9087e39b40a883031ce201ac70b807906b23f842a08fe51cd208ec4e68e7a800302646fa80dd1cd6000473c8e311cea13a41e5806310561a9a031c0991bea037473580db000239e471881691cea13a403180c50162060c0c082ed023e39b4150810e80d30ed48dc8606800339d40348e6f0002021c6ed85630ce63e8c61381da810f076c0348e6f01b637d401c8e75076a309c37e867f03c9000608f80691cde018c73a844b1ce20f2407b843b0ef239dc1508ff71cda00046fa40699cea01a41e683c9036e39ea034c0a9011a01a46ed808f024e38c2034c4531cea38c427780db1bea037c735804700c6170c2e78e75015e344c68b82a101ee112c5218e7100d204a47038035156e39cc18781590a460684043821f1eba22dc4cd408f811a018c73a80b11bb6) (ReplayFast.packedGroup 6 0x1d4c053408987f6006c1a0902b066227140828029009611843ae85ff0bbe029477c811b06c6234c04481a318aa3172052c01b0eba40ac49883fb06820cc44e281050052012c2308039006e17fc2ef811b0112068c2ff820520a23172044c0bf001a2d140a2404b8bbe012c2ff801b006e0fec00a806d1ab6143c04481a303d1012e00d84610bfe0fec216842b020a0e7c0a280be802b006c230875d006e0fec2ef8b8d023200542e28619085a46743da800d016e3d5c0a2401580360fec2ef8bfd011201b400a401b803600e414582c107f6012c21780a501de08945fc882081df0a2c0528f75104102960fd82eb04d60874112905f1eea0cb417f835b01de08ac7e98fbb04b1012e160804b043a0b042cc8c568097029401b8d5b0a6e0fec2ef8bfd007210142ff804b054d029603680518072155a00dc2c11b1201b401b85ff07f6177c08c80a50852014400d80bf06260d3c01481a30e6102fe30c80b7061e1b7a05bc0a71f1a0032052c2c10216006c01c80b7014a09ac15d40a58232042c1fd842b087e10ec160801b016e3e3414e8d8900da00e401b81fb044a05440528c9b071a0e941968fdd059a0d6c17b82cf07aa08dc7dd8fd30a5502962ef80a4816f04641608d8900da00e401b83fb0bbe029c052c2950aad01b605b82c10b3a00e65d18037177618842e286190aa600e404f844080730fec2ef91630f6900de01b80390f9a005c0b14037807201b4815803680db00e45d1403780da177c2e485ff058209ec2e6803680db0b043df827b04fa0fec01c842f02160fe4014404b90c60aea01cc5c90582333401c827b04fa012c03f80290b921584198830d0b9a17fc16085df006f296c2ab81d3006d012e13d82c1014a149413d82c1014a06fc01cc27b0582012a00dcf750f6e01b200bc01b017e149400b401b8a9e00e40918119003629bc05f8131022a04b2098c5f90bba04e43b08c4d054206d2096c0390aa202fc2a286170c6e2b5c109812d0276265c09880110c4d04c61fd842f02160672096c50723f1048e05f80178aa2005c2a78ad68037191c2a2855114de0da4013801b09b2141c25281b90582185c7cf40bf8072039404b803901ca29bc2ee8f430a420cd4468888a80731fc424487df017e048c2a2854f0e7e00446e98551025a2fa43f587db224a18242b7876b00721eca096c73f0022374c30b8fff229e43143e241238a9e1fd205fcdd30a9e151405f87eb0fea1fc43eb85e518cd044e3078689051223e40d5897e821f31fc640862a82133c0405681091e8902b610480ac821308247d981cb02b903e632885db0bae09dc7788f811e7616f415f82af08fe095400640f79806347a07ac3fb16e103ce307855d0d122932078cfab13fd0376063855510b9031e06e80c710ca030c00240dd818e154443240db987e107a063c0c70ad6219a063c869018e20e2061c8691072036c43280c301b90396537821707b103762b4817f104e091c42f40db8aa2217206ac50107e606bc6d940cf84ae06b41ff40cd831e462a065c4690c9d031e523881a818b153c56840c3835e206a05fc1d7002102ee18a83db162a14f2057c5b50c4618840cb81bd04361e440b98619208606fc16a80be8153184c20840a38582070a050c65108d213f204cc06b15a1023e2b582e4811b00c463780ee811747bc55440398e3a1cac01c408987f6099a040cacf01021554585408181021534567408193f22b3c04089770ad2022a040cb070bca27e456780890aa2020458240898c0a1dac36a874513f22b3c14185ad0112022e2a88b048113146c7f6831f1f322b7a043cceb0bad020e0d7825716d61052040c1af11e101ae2a7824a80c7186c58d405b8a0e1292026c5ff040901264a288bf114a06c44714047989e24ec4e981ab14ad003e19e800e80830104056403fa26227fa01ec1c7000100e61fa815e806b0b5c43140218bb21b5a007c82f108206ac40f400b8c963bc421180b9070a3ca47a1848a80030004718400787ca18ec1884001804200d40b48e7501ae13a40c086a3007e00d473a800b1bea00e47378001008e0e8402680a1007a12cc0078e73000e0c340318c63182e2242023c0351cea13a406b800f1ce60f440b4802107da47140c0403f9ce2003c739830b1fc231ac73a4039807a002c6fa80351cea13a40078e73004200e4148403d806a39d427480d7001e39cc1e880071c0e00840238e71007e39bc01e8307074600e41f48ddb0e260dcc37b87991ced00fe0238e71006a39d42748169000e381c1b5836f1cee00fc6ed4047806a39d40b4800f1ce6008418580471cde0ddc73b8c6b0e0218bc39c4047801e39cc18580351cea13a406b83d107460fa43898fe118d500fe017803e806b39e40078e73006a0f3c0ed40359cf2012473d8001006a39b4023806b00b608cc0bc808280d739e402c81da80b700d473681871cee059c0078e7300fa1a3c34f80210119012601a8e6d0476061c73b8e79089639c402c8e7502ce003c739807d00421c62023c0d71ce900d60c38e77000e381c0108e7509de00d41428dda806b002c6fa81871cee39d427780d71cf2003c73980071c0e012473880471cde0e8c01a805a808f0dec023405b87461f52023c00b008d0126000807f0d2e39ec0bd800f1ce60f8402480c31a1a089c1208e691cd6316438b81470c7e)) (q (ReplayFast.packedGroup 6 0x9c7b3402b805601f428882b100f601fc50f89ff205e178c3b5803f063e0744044805d16ad02263aa85030ad619c203dc02b011201ec28882b102921dac50f8a1313fe2864346857907a62842044c511056205243b58745052601fe015807b835e23a2015c511056201ec015876b029101f60fc81a7005717f408f8511056201ec3b5902f0c1200ac39d407b8e8a3eac56a407980d6155a03bc0f90bc101b6581806d00ee0ac42aa8b0080ef154414f8b6e80eb366c0ff406d80da2b3403a855115f501d64fb8add0ad225d42a68afd0afe41341918aea80db01b44fb8afb0ad2091c4ba406d8aa22b32028c0b3016a47aa025c29d069500e65ef892d038e2a8a01ac26b0712419a013c04b004e00d417580090fde30ac3ab876d0d5240bc304859108a60c7c3fe80510072202c22c81150f35014603e807b0022329a025c0510096058c40740518096009c02887570eda40bc30288110bca01d2028c04b00a21fa43f2802700c718041db405180fa01ec28290790ace20442b7856d0f760b54404404b8fca009c01a82eb0012011603580168073009c3838608806b009c0228051006a01dc0314035804e00d402287d3012600e4817804b102900d602880270fa601b402287d3004e40bc03b803500961f2203bc027008a40bc02887d31022012e5e5804a806b06bc0d88027008a40bc3e987ab006a1e72028c04500a2009a03ac5450fd101b6049804500c71f3c2f38605004d01462a2804ba1f61fa2022c7d3008a1dac3aa87e518561fba022c5dd0ed61cac03c807d008a1954035808100a200d402587f680a31ef434c807700f61ec43d081ab041e15bc3f74045808a1774395807900fa1fdc32a806b0102012e24982770fb9011636a80450f621ef43e591670f410116325872b00f201f415e82510fb2307c3ee40399f56334c61540278fe600e406587d3008a17cc013807500c601f403d80810f62012c16180511d16066c71d82a705da068418b8e9480a301dc03d82ad01ba1ef43d0817d04ae06ac1059044809701e403e80511c4a0ab40258e1280a301f403d805120a6432c74282570f41014603e8ea9055a390c025c17d01b90116013807500f201f403b84cb05c61f4c3fb87cb058a38b403f8e04804f018c01384b300961ec403a80448097018c3e987b10102012c375864d0f42095c5c88b590f29012e03b86990f423bac0364027804e0144025807f82aa3332028c02700a2022403a807700f601fc6fc80a505c501fe050807f0f95028616287d280ff020403f807700f61f4c06e817d1bdd022603a87f680a3009c03185db1ed2014424d85f105bd009e031808903ea07dc06080271a89022603c807b1c3e01e403d8e11010213a470e407580c6176c30b85ef0c8a02248c180a100ea433c26b80b70462351205bc07900f60a6c70c407580ea3cb40508063011202dc2f786170bb6326405d909d04fe3c2205dcc991e5a17bc30b85db00f601e470c8297213901d60508063011202dc4af91830bde185c2ed807502f613448c2909b1e12025c5b1827e816f19142f784d6814319142f7806309ae0224050818d00ee01ec86784bf02e60b84052c07f1ffa37da044c0630c8a17bc03c807d00f6022426b8e1a8113018c04480a18c8a185c2ed81550c55022632285ef00fa01dc03d84d71bf501fe03b807b055a37da036c54f0fc9018e0258bba80a341b48668f4a80973ccc64d40458fa61f2c3fb91970f4100e601c80a10fe500e601c80810fe61fe43ee804501f2118c3ec404580f201f403d8c1f0e5e198402282bf19c627fc30b8c2b0f921f0483c85470fd1011603e8079183e1cb438f8d970f2900e63f982bf0ca2176c51c4037804a0042014c2bf0c960f9a009c0290ad2280c2f186050ed23b843b587550ae6184481d915f006e0204253805d13ee27f41fe801313fd00de00880290ae615a45c58a02805315a404080370c121dac3ba87450eaa1a2c01c8011094e00a411e89ff01e2164418f80450702308c33481fd0aee1abc17740458bbe17ac08189f6805300a44f740398ae600dc8a7861313fd00de040845b1072115479a89f48053024c040856913fe184c01486090ed6142415e80108053116c08a8838804b0b0400d80250b3a2872012cf350afe006c00a83fb0bbe118c2f891b101f22dc45dd85c905c602ec006401f88ca131200dc01f003631f200fd02b0aaa3cd400a82b90eba007c012857f22c60b8c13280631d5100962308cbd1e6a00540828b7e803f0054004401b9e6a118400a86170eba18648159163001a105c2de83fb085a0d943d380f4802b0fec01b80151e6a006c3ae846120560cc400f8619073a003402985ff023202fc14d8044803701b4028801b003f177c2ff801507f606640369145037d006e79a8015003600a400a8f3507f601b459580a7003e291414c8a2b085d007e00a8f3507f6006c036801f004a2cac01385c50bfe0b042a18595139a3044110842f0cce02da00fc01f005317142ff80b51a6e029c14e84cc803f2c5408c8b2b016d006e1fd8367003610fc215401b87f600548a2806d069e10fc1fd8f350bfe0b042168119021202fa00acf3500da00dc2ff83fb0bbe005400f857f0035007e00f807f0a1e34c42e8401b802a006c815833107f60d044e28105009600e42ff85df00520224122819f0576) (ReplayFast.packedGroup 6 0x2c3fa81fe8033176c01c85dd000606ec00c8049018e06946078cdd19d2015417a8cb719da049c11b8cff0876340c0528cfa8093000c00c85dd037611e41d08049181e337467d8ce900aa165406982f51a0e32dc6768239011501260018019007201242ee85df008e017c0388487220501c600185dd0072003c00c845900e2000c2ee800f08b20a2c00c85db0236020c65d8d2b0aae10ec2338d2702ea34ba041c0030bba003c22c847905d60774041878f0d6205bc11b86e32021020e0ee803104723f043598faf065619cc2ee85db0aae36947948d470a7e0d8c6db40718bba000c23c83a10105017e00185dd0072003c23c83a10032177c038845900be020e6098c1d00ae0bd42ca8c0b184230c461d80d70f1208dc013405f8006177401c800f0bbe01c422c85e308f20e8400c805501060bd408d808700be07742ca8d19197634cc693823b0117059c01340878bba000c23c87a5119e3ca485e8f531251020e2ee85b30b760a9c0008d7d058610fc0ee86c51ae214bc49a40498bb617740dd85df056e30746748001034a012400781dd0126247c60488ce807317742ed85570bba000c04181bb022a366c13781ff0032176c23691d90072069466e8cfb19fe225404540398b2a47642ee80030376047c2ef8093010e02cc01c8099040100e62ee8cdd196e13bc01c40b38bba06ec2ef8d2719f600e404cc45500e1021e2ee81bb1b8e35f467f8d2b186a374406983cd05ea01240ee8047006208e405982cb1b31020e08a80190006094c2ee85db0bbe06ec1598a550aae00046bc8ce908da0694024803103ba026c560807503523dfc02340198032354411f81d90006177c04180750b2a177414e82a3087633a46c38d6b1b0618c40234083800617742ed81a500470a746744019847e07640ea801900460a742ef81eb022a043201bc09f0c3205341c7402b805600dc569402b8a9600aa01bc02b0a9e2b44474803713e20f7456a406d857e20a403982fe806f021c0418099006e01b4254802516d100de0158619006e0b044814099853e00aa041c0830562011404c40838132021c4d08a1f0516020a04cc0870056026414f8a8a810f27c4043861d0056153c568896f11d2437c3a18ee10cb200ac30e8bbb0c322b54566916f198d021e04c89f1010700ac2a78ad111d2407c3a68689035a07ec14481bb14c6020c55a82ab010d020e80f874d0d1245cc139802b019a020c5d980cf058604840e283ad10b90266474802b018a187406a89f080572b5c06480990a2200ac11e40c981ba2b440648ad715a200a400240dd95ae174c341823d00c61db407080ef0afa1be42b58b75047a27fc031876b0e3a1b5404f82c101ca2d9437280dd18d103be28882e700222b5c072c0150479038656b823d00c61dac28885d30d062d74279860a81bb104c06d407f82ce01fa015cad1005606cc42e40cb9e3201d2064c045000902e611e8011067d01d6014804500e9028e540860a80eb028c1608db905ba0b0403a40a38ba6131c00880630ed6011404a860b014625e405ac56b12f9028e2638013012f15bc5874095937e004c540407581ca29bc10b826d012a0b4405140298012002e267864b05b600a423c800b00ea0afc33780971e4500a643180b9005202d41dc9066817b0afc0c889b081730afc6dc402984c60b6404a80e1057e192c1808601005204d40b04029857e192c3bb400b89a217dc05c800b1b0a192c25d90b7017a370c01440bd87be2ffa014c09300520b6404a852901f629b42f382750c0a1dac36a8515050d02e60058d85012600a432587c3017a3c542dc85b3017212ec85b82d904d20e2205ecd85012600a44f385e71502130c0408a27095e0eac44c9149146a114c5ed400b898600a46c280931502002c4d48403093a366c065814b0bea2aac0c58f1f07be097404083990c72226413f8b7b15320044320400b9b0a00a420180b9057e366c325800b12aa259405e8c65139603ec04b8160801736140498029080612741c980b912120afc6cd8a810986192c30b8829017a00444e58097190a002c81d8351019238a2065c64b093e11ac25085c108120f7c25d83990cde0b62064cbcd155501be031848280b727ac0e388d4809f15442a7806e804315fc00b401f8c2a1d8a00bc01f14de1d8431b84cf00d6005c004801f0a9e2eb45cd8bd9009e1f443dc87c700421ea2027c04f01920cdc02d40c98bee0fec03580170a8a15440278a6f06d203240658f3516e1032e214826081930fec216806b002e133c2fb864708ca10ec06484bb022e1c2a064c43b19e20472027c3fb0bee185c2ee8199096e013c0e0842e803f185c3238c57068601ac00b8a6f1f96054c00f866502ae0f02027c04f0c2e45b2061c0630ed6174c3058b8b0e8103063ae847880c7018c30484531961018e06080c30c0a179481780c90182018c06140c98aa22e02061c0c3002a18142f2902f019215344ec801317d9032656880131341030e30486050bca40bc300912d0a9a2f9a060c0c10102004400b86090c0a1794817860108aa34f42a6894316f224841ee8bc681831824300808108b63cd406140bf891e27d205dc61d05e60bbc10881670191009e013875e816f009c39340b3804e2cb2052c0270569028601385968113009c6a0407f804e41ca03ec0271fc901ee01386d0807f))) (q (q (ReplayFast.packedGroup 6 0x17aa01cc0031ff500d60018ef28067000c781402f800618aa016c01f0101008e2bf8978800f00c45808007160601d40108afb000e2c0458180750afe00840168f19004500b60038b01160601d42bf856912e9001e580802d00122c040198039160225d401a802f15f6020416a82a5000d00d601c8b010bc6018c3b587550e8a25d40478611004a00d201cc03912ea2c04019c03322be27da019c62d006500e6012800305023fec027803915f6004458080630ed61c7436a85e30c2227dc0408aeb01b62d6c22a803b0b5e125201cc04f1602018c3b5861115f600d64fb8add07c62baa016cb01007200b401a803900821404580800b1606178c00e8b1d223501060218b010072024c031876b0e8a002c5818611008200740d38fab17aa2e6402e83e3176901060208b010072024c031876b0eaa1d140058b030bc6023c57f404380822c0401c809300c61dac3aa874500162c0c2f18a4100ba09ac32a8a31106a20e43468a23011e27fa020cb01007200b6049800b1606018c3b587450a220fc47d5802d01e100e6580800b00672ddc57d40318aaa00aa017c06b15f500b64e0915f17a5008e4a88013147d001e5c5856d134a013c5cb4003800e177c0018629015a04bc0014007800e00ac00185df06fa008c0f580ed0085008e001837b1ade0df46be8d790c5218942ef8cc509de2bb420c8129021d001e0018a5d06fa00aa001c06f0066000c015854d000d000e01680230b76176c001804d00a9000e001802d1aa6008c68c822b1842034404185dd0bbe0bac12f86cd20161b244858067005e33b408f80f7190500b631480030c4a0bf401c803309a200c401680230096000c2dd85db009a2954159813d1af2353c65080011ae235d41e3822d02d6022a01cc5b3004616ec2ed8039040a000c314862505f900e631480030c4a0bf40344031870200cc00186250b360f942bb80230bba18a42ed85df00ea1adc26090b10082087449c893f034a106a016c033031a00ac01c802d0bba177c023802300820c7c01681e70056153401980030c4a177c2cd857707ca00c403a83f6808f130483183bf059100c62ee85db127e301c49c402d806600ac02580230a9a000c0378577000e00b460c8c29182630b4610805904560f3c01880531862309403083a300fe302a018c0330966000c3148c0f043a011a016c0710c5200ac2a6803300de001c2bb84b30006014c10e802d008e3392016c02d00be01f2016c02f005a00c4623815118e9017e11580030c520874011804100560ddc09e854d006612cc31285db0bbe01943398faf09fa011c47c8cff00be33ca03ec02300823464685822d19ba00c40fe825a80a718a400185dd0bbe014c26081bb010e31e2038c02b0073012c01c837e80df000c312859a80d317742ed82c6804700ac01984b3000618a4312859b0a9a02442bb8387048a087401180478bba176c2ef81a500ea011a02ac2b31ad5011e3c780468097112c0194039887600ce0198c1d006600e461a843f185201646188c37079601842ed8133009630946138fe1056e0a6c14e807d1841012e01c8033186a04cc31285db0bbe0ddc03740338072000c312859b027a01a403880030bb600ac02a837106da358c6e78d7d1b560f2c15b804b00660a6c69580891b31015601580030b6616e4228837700aa35c46b78d4f060a00cc5a981e103be33a4048800080ab000c2ed82b705360a7402a8da31aae36b46c58d1d079208b40b7808b83be02da02ac003006601546dd8d591b1e34841e5808982de08b40ef80a080ab00cc02a80030792309c1828fe116a6020c03e8d6503be34ba041c0031a32077c6a9407d800605bc044807d045a343a038c003027a176c6e38dc91af210fc6db83d500560ddc15b8da705360a743ac8d951a4e3f84044406f89f611ea034c03900d2371c236802a80d3000c08a813d007200ac2368ac10326373c1e5811f025640c464583ef212a090a030c00300d100e60018061007201a609e80d9183101860308101190d018607685df00d238a40304069825635e2030c0030bba18a42ed85df1a3e46846bc8cfb0786089415d801d034900e62ef8039186e0f2c272806f0e2a18bc0388101180a03b40308e29234230940348c0080c3000c09581928073020c03084e500de1c4c38a900b0c5e00e408f85631366264c121808b011a04ac638408d82d20612045c5dd0bbe35bc6748c5303761304043c09f059100e60158453000616cc2ef85b908a2021c6a781eb14fe03b468f8033007233a2043c0030c4a18a42ed82bb06ae0ada030c0030c4a114c2cd85b30bb6177c2dc8d6500c2360c22882b70202012c1458119191e34bc68f808d1a050186015854d010e360c08f80031aca189409582a9191e0e1c01780611a5d021e2ed920d1b05020e00185db05d6020c6b28d8305660a6c66b82ed1b39020e312845309ea13940404071983a275c0958c0b180a05a421c406f89ca0f2c1f7405f80ea04440e4806f1e820492020c04100be303c0ef8cdc80bf078463b40418006306467281dd1a1d00e60f087288033044452b40038006003e2a6802a8007003c06f80030bba18a42ed85df17f2155c1be814503d604bc17c83c30081003e01c80190bb6000c2ee81bb039e275c15d800f01363314093817d1afa0804024c43b210500662ed826f0032) (ReplayFast.packedGroup 6 0x6ec0364035a3620054011402d80922e9200ec5d501e5003e02b80028017009402140078c32001a004c00116ed001600280018062003c26380470002007402280030a0200242068011001600f4029400b800200740054009806a000400e80450006003c01f8573001200b201fc01d00020114021800f008e000400e8045007a131c00180350a020e540048010806b000400e8045001e011c01f8027006a00f600185a90066008c026910e806b000400e8045001e011c26380030a02010c1ca84af010100763238617006900060188000802709d40104001801e191c000824d0b562fea000c001048e0152000c00f008e007402880130001007600b80190bee003c023805b003a00f4009c0130565016e00780470a0a008400780470c8e17b48b386d90da6197c36e8f2f058636f42994055804e015402cc5510055015600180550032015e0d7803280ab000c2b8800f008e36bc019800300320fcc010405380860e52006c655001a00d2001c00316210146001805a809b000c628404b8006044a023c003162d010e00181a48083000c8ca403f800626b201dc00304c900de0018ac48067000c500402d800626ea014c003163d009e0018ae68047000c4bf4021800629ca00fc00315e9007600189688033000c47c401780062c6a009c2bf0075002e001804517dd00263ae85568007002c0b180130ba60024031876d002e001c001801f09e22b82001c0130fce000c00b80210012001c00c801d008600e43008f99006e2fdc0838820803b018c3b680130ba600b4278801c8033004c00b80070012000c3298021006625e401681bb08f227ec02581ab15de1d74657806c802f002403180030042186401c8017057e00641d0801d8ed6004c2e9802d0046028a00cc0130006186401c800900c61dac32985d31352028c0b68ce0802f01040014009800600ac67b8008800700ac00b80130006020400c875d013e340407183c301f6002418f80630ed61c742108aee8033000c00985d3003a0024031876b00322c3c570856d014500660098cda8007020400580170042000c031876b0582004c2e98019000e021400d80110146009c04f809d072231e2013c013003f0a3c587401980c61dcc33587691dc21dc4819876b034e129c00985d30146006422a802515dd00660098019063232fc84484b5008e059c06b8b0f0fc615b4013401980262c4a001c1a70582004c004865504d6000c00382fd00320b0c01f40178026174c00b8011003e0024031876b005a028a00fc0170022004c00586550006007c01680c2803f004c0058a85005a02e200bc0170056030400440178026174c031876d0102005c51e8007005a007a00bc0630ed6004c0058017074200a4016c0e7161d00a63b5801300162a1401085d30c16008e009804d12f1005e0098a850ba626a466d860a8017002c0658080801701d42bf80210026005c0058097002e01d40098022801701d401683a10052018c3b580130ba6028c011802900c6002c009804d93f6004c1278abe805b137c01480630ed6004c2e989a919b6028a00bc01700e9008600988f3005a18040108b76805b01d44014013805a0094009402d805a00aa021c0b100a100b68e98075002200b40218b8b009a291c49284011231013603a8382808715ac2b88ae5005b004c6808013005a08f4031876b0eaa03ec7d281a70e62079c04f83bf0702308c0d788f6805b08f4031876b0eaa1d1400989ff01e215ac2818308802700b405a8043005a004c2c2823d00c61da402a87550e8a174c305898112fa1ebc4a389730bc616447d583e301520c7c190832512e209e411a83bc805b01545b5874513fe296446040138c020174026875d005a01e4009402d80ba01543a2802d016a21ec02c402d8086017411e80630ed23b843b680550ba602d4029802d000d014e1fe85850eaa174c305898112fa0ccc4bd404d80aa015c02a8745047a017428889a900a601642e980630eda01344b84053808601540098b6b00a5010e11e807500c61db402a87450ba6010c3ae84c700262b3c4be856b0b22007c18f8007007632cc0ab83c280b316444ea4043847a018c3b6805500b214444d485d300ae13c4021405992e22dac4f940578a22004c04a8081092225c202ac76b00c608f2029c0530f0a00aa029c47313e6014c51d832309620a32029cb8b096202fa026c31f09e200ac81180068097103403a847d0952030a01fd0890101006600c8aae801b00cc15f86210c2e1864003800d04d62ec410e803f106a0bf4180841718361374626815b026a1af201fc00d057e09ac1128209001a0afc135821d20be18840fd82eb06b6029c196805704563f4c16782fd1f7615ec075803e801b0afc0298621001a047c30c861700660afc175883505fa105c7ad80bd09ba027c10c8c4d00960bdc167835b065a0e941cd8fbb2032015c6a180aa8097003415f862105fa20d41808f5f0ecd0036006814f0c32188415f82fd041202f2006c0a7057e0bac02582cd001a0154026802a80ab0afc029c21b015e0572026c381090a016430c81fb06b608b47dd804d189a46741e2814300f5013630c875d013e3bb486681f080970afc12a403399ee06cc15f8073006609ac12a848c8067029c019402f8caa00ba023c22f0472078a021c4c3000d000e00182768083000c39e403b8006)) (q (ReplayFast.packedGroup 4 0x2ddc0dd4007800e000c006801a800f000c67582bf005d000e019800f000e0044005800100120104011802b003206ac00e85510005003e00380110016002400080410032013c001800f0039001e00f803300d6000c00580010012005436c865d0052001c3a38022802b00dc0358003001600040048029000e008c0d8802105061d341aa400780d618440018039002e001c28184a9002a1572010c6870d1601ac308800309be06c4877801d01fa03fc25880bb04ae0062005c01f0066008456180270646002a010c009004200ac8e9808080430004020841d018e12b400d89cf022a008200dc059008500560d780188017013c00140098012000c2b58016800b009400281bb1e6a00540058655003632e426486ce803700c400a82b70062002c00680050036010c7178005006200340218003002e437427680808017005401882b9000a000401d82e30016396200dcf350062005415b8e5b004a00c40218005803600c4002401b8aa200c400d80430062000c23083fb205610b418f80fb007a005a018c463002a17c403b83fb2359005600a854f002a00142a88015806200d400a80fb005640ac18f80170006010c01ec4eb006500d665c80812362000c01a857307f6271456380c7002a00f401981b10a3a1bb401b817d208a006201ec6550086) (q (ReplayFast.packedGroup 1 0xc15480130002010400880e9001a00242be8f2b00360a0a007c0330002000c00680410016004407480090095002e0168002800f0004001800d000e) (ReplayFast.packedGroup 0 0x158555000a007c019800f01fa031c019800b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32194 : (runProg 6 (evenMask 217) (s32194,get4 s32194 0) p32194).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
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
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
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
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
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
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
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
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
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
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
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
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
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
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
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
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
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
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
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
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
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
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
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
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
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
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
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
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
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
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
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
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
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
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h36 h64 h75 h78 h80 h84 h90 h93 h104 h107 h110 h116 h117 h118 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s32194 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4488 u36 36),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1080,(R (R (R Z5338 u29 29) u90 90) u93 93),Z1080,Z1080⟩,⟨(R u121 Z2119 121),Z5954,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3071,(R Z6992 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4848 u36 36),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1296,(R Z5444 u36 36),Z1296,Z1296⟩,⟨Z2299,(R Z6132 u28 28),Z2299,Z2299⟩,⟨Z3375,Z7629,Z3375,Z3375⟩⟩,⟨⟨(R Z461 u14 14),(R Z5117 u84 84),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1658 u80 80),(R (R Z5564 u29 29) u93 93),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u57 Z2509 57),Z6388,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3647⟩,⟨⟨(R Z780 u14 14),(R (R Z5234 u29 29) u93 93),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1871,(R Z5701 u36 36),Z1871,Z1871⟩,⟨Z2843,(R Z6556 u28 28),Z2843,Z2843⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4767 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1126 u118 118),(R Z5363 u90 90),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2162,Z5994,Z2162,Z2162⟩,⟨(R u126 Z3195 126),(R Z7343 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z296,(R Z4900 u117 117),Z296,Z296⟩,⟨(R u75 Z1379 75),Z5472,(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨(R Z2345 u110 110),(R Z6254 u28 28),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3470,Z7727,Z3470,Z3470⟩⟩,⟨⟨Z557,(R Z5152 u84 84),Z557,Z557⟩,⟨Z1720,(R Z5588 u36 36),Z1720,Z1720⟩,⟨(R u116 Z2589 116),Z6422,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3713⟩,⟨⟨(R u65 Z854 65),(R Z5257 u36 36),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1924,(R Z5734 u117 117),Z1924,Z1924⟩,⟨(R u57 Z2939 57),Z6600,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z4135 u29 29) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4793 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1163 71),(R Z5392 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 (R u75 Z2225 75) 107),Z6040,(R u107 (R u75 Z2225 75) 107),(R u107 (R u75 Z2225 75) 107)⟩,⟨Z3260,(R (R Z7452 u28 28) u80 80),Z3260,Z3260⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R (R Z5074 u29 29) u84 84) u90 90) u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R Z5516 u29 29) u93 93),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u107 Z2428 107),(R Z6306 u80 80),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3524,(R Z7756 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R Z5189 u84 84) u117 117),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1753,Z5626,Z1753,Z1753⟩,⟨Z2658,Z6464,Z2658,Z2658⟩,Z3763⟩,⟨⟨(R Z915 u90 90),(R Z5288 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5774,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u121 Z2956 121),(R Z6656 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨Z162,(R (R Z4816 u29 29) u93 93),Z162,Z162⟩,⟨(R Z1208 u56 56),(R (R Z5418 u29 29) u93 93),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R u107 Z2270 107),(R Z6082 u104 104),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3322,(R Z7530 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z5095 u84 84),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R Z1600 u93 93),(R (R Z5536 u29 29) u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2455,Z6354,Z2455,Z2455⟩,Z3608⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),Z5212,(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨(R u107 Z1793 107),(R Z5662 u36 36),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2738,(R Z6516 u104 104),Z2738,Z2738⟩,Z3830⟩,⟨⟨Z982,(R (R (R Z5313 u29 29) u90 90) u93 93),Z982,Z982⟩,⟨(R u71 Z2021 71),(R Z5839 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3018,(R Z6844 u28 28),Z3018,Z3018⟩,(R (R Z4396 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4551,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1089,(R Z5342 u90 90),Z1089,Z1089⟩,⟨(R u121 Z2126 121),Z5968,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7128 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4855 u117 117),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5452 u36 36),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2308,(R Z6152 u104 104),Z2308,Z2308⟩,⟨Z3384,(R Z7643 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z479 78),(R Z5125 u84 84),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u1 Z1668 1),(R (R (R Z5568 u29 29) u93 93) u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2542 121),Z6400,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3663⟩,⟨⟨Z811,Z5239,Z811,Z811⟩,⟨Z1893,Z5709,Z1893,Z1893⟩,⟨(R u120 Z2857 120),(R Z6568 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z3880⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4772 u36 36),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u7 Z1132 7),(R Z5368 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2177,Z6002,Z2177,Z2177⟩,⟨(R u126 Z3206 126),(R Z7359 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z5060 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1426,Z5492,Z1426,Z1426⟩,⟨(R u62 Z2354 62),Z6268,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3491,(R Z7735 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u75 Z574 75),(R Z5166 u84 84),(R u75 Z574 75),(R u75 Z574 75)⟩,⟨(R Z1735 u36 36),(R Z5596 u36 36),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2613,(R Z6432 u104 104),Z2613,Z2613⟩,Z3733⟩,⟨⟨Z873,Z5262,Z873,Z873⟩,⟨Z1928,Z5741,Z1928,Z1928⟩,⟨(R u57 Z2944 57),(R Z6612 u104 104),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4801 u36 36),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1171 71),(R Z5397 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2232 107),Z6048,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3293 126),(R Z7458 u80 80),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z5078 u84 84) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1563,(R (R (R Z5521 u29 29) u36 36) u93 93),Z1563,Z1563⟩,⟨(R u107 Z2434 107),(R Z6316 u80 80),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3545,(R Z7763 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u78 Z626 78),(R Z5195 u90 90),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1758,Z5633,Z1758,Z1758⟩,⟨(R u116 Z2695 116),Z6480,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3780⟩,⟨⟨Z938,(R Z5294 u117 117),Z938,Z938⟩,⟨(R u7 Z1984 7),Z5782,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2960 121),(R Z6678 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4311 u90 90)⟩⟩,⟨⟨⟨Z185,(R (R Z4824 u29 29) u93 93),Z185,Z185⟩,⟨Z1222,(R (R Z5423 u29 29) u93 93),Z1222,Z1222⟩,⟨(R u107 Z2274 107),Z6092,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3326,(R Z7568 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R (R Z5103 u29 29) u36 36) u84 84) u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1605 u93 93),(R (R Z5541 u29 29) u93 93),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2463,(R Z6362 u28 28),Z2463,Z2463⟩,Z3613⟩,⟨⟨(R u7 Z714 7),Z5220,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1814 u67 67),(R Z5671 u36 36),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2745,Z6532,Z2745,Z2745⟩,Z3858⟩,⟨⟨(R Z1044 u29 29),(R Z5322 u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z2052 u36 36),Z5852,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z3029 57),Z6878,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4403 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4691,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1102 u30 30),(R (R Z5352 u36 36) u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2141,Z5976,Z2141,Z2141⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7295 u80 80),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z273 u14 14),Z4863,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R Z1363 u28 28),Z5458,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2318,Z6160,Z2318,Z2318⟩,⟨Z3390,(R Z7651 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u107 (R u75 Z523 75) 107),(R Z5140 u84 84),(R u107 (R u75 Z523 75) 107),(R u107 (R u75 Z523 75) 107)⟩,⟨(R u65 Z1694 65),(R (R Z5575 u29 29) u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2560,Z6408,Z2560,Z2560⟩,Z3690⟩,⟨⟨(R u1 Z825 1),(R Z5243 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1899,(R Z5713 u117 117),Z1899,Z1899⟩,⟨(R Z2877 u117 117),Z6576,(R Z2877 u117 117),(R Z2877 u117 117)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4779,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1141 7),(R Z5374 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2188 u110 110),(R Z6010 u104 104),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3231,(R (R Z7413 u28 28) u80 80),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z320 71),(R Z5065 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5499 u117 117),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u62 Z2365 62),Z6280,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3505,(R Z7740 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u75 Z581 75),(R Z5176 u84 84),(R u75 Z581 75),(R u75 Z581 75)⟩,⟨Z1740,Z5602,Z1740,Z1740⟩,⟨(R Z2634 u52 52),Z6440,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3739⟩,⟨⟨Z882,Z5269,Z882,Z882⟩,⟨Z1935,Z5761,Z1935,Z1935⟩,⟨(R u57 Z2948 57),Z6626,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4199 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4806,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1177,(R Z5402 u90 90),Z1177,Z1177⟩,⟨(R u107 Z2236 107),Z6056,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 Z3303 126),(R Z7502 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5083 u84 84) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1578,(R (R (R Z5526 u29 29) u36 36) u93 93),Z1578,Z1578⟩,⟨(R u107 Z2439 107),(R (R Z6330 u80 80) u104 104),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3550,(R Z7788 u104 104),Z3550,Z3550⟩⟩,⟨⟨(R u78 Z683 78),(R Z5200 u90 90),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1762,(R Z5643 u117 117),Z1762,Z1762⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6496 u28 28),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3789⟩,⟨⟨Z958,Z5301,Z958,Z958⟩,⟨(R u7 Z1992 7),Z5822,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2964 121),Z6698,(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4364⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),Z4831,(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨(R Z1229 u84 84),(R (R (R Z5427 u29 29) u93 93) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2279,(R Z6110 u80 80),Z2279,Z2279⟩,⟨Z3341,(R Z7590 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5108 u29 29) u84 84) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5546 u29 29) u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2475 u64 64),Z6370,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3620⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R (R Z5224 u29 29) u93 93),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R u116 Z1852 116),(R Z5686 u36 36),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u62 Z2789 62),(R Z6542 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3862⟩,⟨⟨Z1050,(R (R (R (R Z5328 u29 29) u36 36) u90 90) u93 93),Z1050,Z1050⟩,⟨(R (R Z2056 u36 36) u56 56),(R Z5859 u117 117),(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z6936 u28 28) u80 80),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R (R (R Z4408 u29 29) u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4752 u84 84) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1108,(R (R Z5358 u36 36) u90 90),Z1108,Z1108⟩,⟨Z2151,Z5986,Z2151,Z2151⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7333 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z289,Z4884,Z289,Z289⟩,⟨Z1372,Z5467,Z1372,Z1372⟩,⟨Z2336,Z6240,Z2336,Z2336⟩,⟨Z3443,(R Z7693 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u107 (R u75 Z535 75) 107),(R Z5147 u84 84),(R u107 (R u75 Z535 75) 107),(R u107 (R u75 Z535 75) 107)⟩,⟨(R u65 Z1701 65),(R (R Z5580 u29 29) u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2582 u52 52),Z6414,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3696⟩,⟨⟨(R u65 Z847 65),(R Z5248 u36 36),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1920 u117 117),(R Z5728 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u120 (R u116 Z2922 116) 120),Z6586,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,(R Z4004 u36 36)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4785 u29 29) u90 90) u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1148 7),(R Z5380 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2221 107),Z6020,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3255,(R (R Z7446 u28 28) u80 80),Z3255,Z3255⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z5069 u84 84) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1445 u84 84),(R (R Z5511 u29 29) u93 93),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R Z2423 u43 43),(R Z6296 u80 80),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3515,(R Z7750 u28 28),Z3515,Z3515⟩⟩,⟨⟨Z588,(R Z5181 u84 84),Z588,Z588⟩,⟨Z1749,Z5610,Z1749,Z1749⟩,⟨(R u116 Z2645 116),(R Z6454 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3756⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5273 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1949,Z5768,Z1949,Z1949⟩,⟨(R u121 Z2952 121),(R Z6636 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4248⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4812,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1203,(R Z5410 u90 90),Z1203,Z1203⟩,⟨Z2258,Z6074,Z2258,Z2258⟩,⟨Z3317,(R Z7522 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5088 u29 29) u84 84) u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1588,(R (R (R Z5531 u29 29) u36 36) u93 93),Z1588,Z1588⟩,⟨(R u107 Z2444 107),(R Z6340 u80 80),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3568,(R Z7845 u104 104),Z3568,Z3568⟩⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),(R Z5206 u90 90),(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨(R (R Z1787 u36 36) u43 43),(R Z5649 u117 117),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨Z2723,Z6506,Z2723,Z2723⟩,Z3806⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z5306,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u7 Z1997 7),(R Z5833 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6796 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R Z4383 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4842 u36 36),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1245 57),Z5433,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2286,Z6120,Z2286,Z2286⟩,⟨Z3355,(R Z7594 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5113 u29 29) u84 84) u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1654,(R (R Z5559 u29 29) u93 93),Z1654,Z1654⟩,⟨(R (R Z2503 u80 80) u110 110),Z6380,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,Z3641⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R (R Z5229 u29 29) u93 93),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨Z1859,(R Z5692 u36 36),Z1859,Z1859⟩,⟨Z2836,(R (R Z6550 u28 28) u104 104),Z2836,Z2836⟩,Z3868⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R (R (R Z5333 u29 29) u90 90) u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z2105 u43 43),Z5926,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u121 Z3057 121),Z6973,(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R (R Z4420 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4524,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1082,(R (R (R Z5339 u29 29) u90 90) u93 93),Z1082,Z1082⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5956,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7000 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4849,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5447 u36 36),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2300,Z6134,Z2300,Z2300⟩,⟨Z3378,(R Z7633 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R Z462 u14 14),(R Z5119 u84 84),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1659,(R (R Z5565 u29 29) u93 93),Z1659,Z1659⟩,⟨(R u57 Z2512 57),Z6390,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3649⟩,⟨⟨(R Z782 u14 14),(R Z5235 u36 36),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1879,(R (R Z5703 u36 36) u117 117),Z1879,Z1879⟩,⟨(R Z2848 u56 56),(R Z6558 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4768 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1127 u118 118),(R Z5365 u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2164,Z5996,Z2164,Z2164⟩,⟨(R u126 Z3199 126),(R Z7353 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z5057 u84 84) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u75 Z1384 75),Z5488,(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R Z2346 u110 110),(R Z6256 u28 28),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3471,Z7729,Z3471,Z3471⟩⟩,⟨⟨Z559,(R (R Z5153 u84 84) u117 117),Z559,Z559⟩,⟨Z1729,(R Z5591 u36 36),Z1729,Z1729⟩,⟨(R u116 Z2590 116),Z6424,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3715⟩,⟨⟨(R u65 Z856 65),Z5258,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1925,Z5736,Z1925,Z1925⟩,⟨(R u57 Z2940 57),Z6602,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R (R Z4136 u29 29) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4794 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1165 71),(R (R Z5393 u90 90) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2226 107),(R Z6042 u80 80),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3261,(R Z7455 u80 80),Z3261,Z3261⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z5075 u84 84) u90 90),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1553,(R (R (R Z5517 u29 29) u93 93) u117 117),Z1553,Z1553⟩,⟨Z2430,(R Z6308 u80 80),Z2430,Z2430⟩,⟨Z3528,(R (R Z7759 u28 28) u104 104),Z3528,Z3528⟩⟩,⟨⟨(R Z621 u14 14),(R Z5192 u84 84),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1755,Z5630,Z1755,Z1755⟩,⟨Z2665,Z6468,Z2665,Z2665⟩,Z3775⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5290,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),(R Z5775 u117 117),(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,⟨(R u121 Z2957 121),Z6664,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4292 u90 90)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4819 u29 29) u93 93),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1210,(R (R (R Z5419 u29 29) u36 36) u93 93),Z1210,Z1210⟩,⟨(R u107 Z2271 107),(R Z6084 u104 104),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3323,Z7535,Z3323,Z3323⟩⟩,⟨⟨Z387,(R Z5096 u84 84),Z387,Z387⟩,⟨(R Z1601 u93 93),(R (R Z5537 u29 29) u93 93),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2458,Z6356,Z2458,Z2458⟩,Z3609⟩,⟨⟨Z705,Z5215,Z705,Z705⟩,⟨(R u107 Z1796 107),(R Z5666 u36 36),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2740,Z6518,Z2740,Z2740⟩,Z3833⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5317 u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u71 Z2022 71),Z5842,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3019 57),(R Z6845 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4397 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4587,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1097 u30 30),(R Z5345 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 Z2128 121),(R Z5970 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u116 Z3117 116),(R Z7133 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R Z269 u14 14),Z4857,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1341,(R Z5453 u36 36),Z1341,Z1341⟩,⟨Z2310,Z6154,Z2310,Z2310⟩,⟨Z3385,(R Z7646 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u78 Z484 78),(R (R Z5130 u36 36) u84 84),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u1 Z1672 1),(R (R Z5570 u29 29) u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2547 121),Z6402,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3665⟩,⟨⟨(R u1 Z814 1),Z5240,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1894,Z5710,Z1894,Z1894⟩,⟨(R u120 Z2858 120),Z6570,(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z3881⟩⟩,⟨⟨⟨Z35,Z4774,Z35,Z35⟩,⟨(R u7 Z1135 7),(R (R Z5369 u90 90) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2183 u110 110),Z6004,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u126 (R (R Z3210 u110 110) u118 118) 126),(R Z7361 u28 28),(R u126 (R (R Z3210 u110 110) u118 118) 126),(R u126 (R (R Z3210 u110 110) u118 118) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z5061 u36 36) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1427,Z5494,Z1427,Z1427⟩,⟨(R u62 Z2356 62),Z6272,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3498,(R (R Z7736 u28 28) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u75 Z575 75),(R Z5171 u84 84),(R u75 Z575 75),(R u75 Z575 75)⟩,⟨(R Z1736 u36 36),Z5598,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2626,Z6434,Z2626,Z2626⟩,Z3735⟩,⟨⟨Z875,(R Z5264 u117 117),Z875,Z875⟩,⟨Z1930,Z5742,Z1930,Z1930⟩,⟨(R u57 Z2945 57),Z6614,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4187 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4802,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1172 71),(R Z5398 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 (R u75 Z2233 75) 107),Z6050,(R u107 (R u75 Z2233 75) 107),(R u107 (R u75 Z2233 75) 107)⟩,⟨(R u126 Z3294 126),(R Z7483 u80 80),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5080 u84 84) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1572,(R (R (R Z5522 u29 29) u36 36) u93 93),Z1572,Z1572⟩,⟨Z2435,(R Z6318 u80 80),Z2435,Z2435⟩,⟨Z3546,(R Z7765 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z5196 u36 36) u90 90),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1759,(R Z5634 u117 117),Z1759,Z1759⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6484,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3782⟩,⟨⟨Z940,Z5296,Z940,Z940⟩,⟨(R u7 Z1986 7),(R Z5785 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2961 121),(R Z6680 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4315 u29 29) u93 93)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R (R Z4825 u29 29) u93 93),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R u120 Z1223 120),(R (R Z5424 u29 29) u93 93),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u107 Z2275 107),Z6098,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3328,(R Z7578 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z5104 u29 29) u84 84) u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1606,(R (R Z5543 u29 29) u93 93),Z1606,Z1606⟩,⟨Z2467,(R Z6364 u28 28),Z2467,Z2467⟩,Z3615⟩,⟨⟨(R u7 Z719 7),Z5221,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1846,(R Z5681 u36 36),Z1846,Z1846⟩,⟨(R u62 Z2777 62),(R Z6534 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3859⟩,⟨⟨Z1046,(R Z5325 u90 90),Z1046,Z1046⟩,⟨(R (R Z2053 u36 36) u56 56),Z5855,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨(R u57 Z3031 57),Z6880,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4404 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4707,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1103,(R (R Z5353 u36 36) u90 90),Z1103,Z1103⟩,⟨Z2145,Z5978,Z2145,Z2145⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7301 u80 80),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u78 Z284 78),(R Z4864 u117 117),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R (R Z1364 u11 11) u28 28),(R Z5460 u117 117),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨Z2319,Z6168,Z2319,Z2319⟩,⟨Z3413,(R Z7688 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u107 (R u75 Z526 75) 107),(R Z5141 u84 84),(R u107 (R u75 Z526 75) 107),(R u107 (R u75 Z526 75) 107)⟩,⟨(R u65 Z1695 65),(R (R Z5576 u29 29) u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2570,(R Z6410 u28 28),Z2570,Z2570⟩,Z3691⟩,⟨⟨(R u65 Z840 65),Z5245,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1902,Z5716,Z1902,Z1902⟩,⟨(R u120 (R u116 Z2909 116) 120),Z6580,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4782,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1143 7),(R Z5375 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2216 107),(R Z6012 u104 104),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R Z3232 u64 64),(R (R Z7424 u28 28) u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z5066 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5502,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2401,Z6284,Z2401,Z2401⟩,⟨Z3506,(R Z7744 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u75 Z582 75),(R Z5177 u84 84),(R u75 Z582 75),(R u75 Z582 75)⟩,⟨Z1743,(R Z5604 u117 117),Z1743,Z1743⟩,⟨(R Z2635 u52 52),Z6446,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3750⟩,⟨⟨Z887,Z5270,Z887,Z887⟩,⟨Z1936,Z5763,Z1936,Z1936⟩,⟨(R u121 Z2949 121),Z6628,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4200 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4807,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1182,(R Z5403 u90 90),Z1182,Z1182⟩,⟨Z2242,(R Z6062 u28 28),Z2242,Z2242⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7508,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1579 u29 29),(R (R (R Z5527 u29 29) u36 36) u93 93),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u107 Z2440 107),(R (R Z6332 u80 80) u104 104),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3563,Z7791,Z3563,Z3563⟩⟩,⟨⟨(R u78 Z684 78),(R Z5201 u90 90),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1763,Z5645,Z1763,Z1763⟩,⟨(R u116 Z2706 116),Z6498,(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3801⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5302,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u7 Z1993 7),(R Z5824 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6700,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4371 u29 29) u93 93)⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),Z4832,(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨Z1235,(R (R Z5429 u29 29) u93 93),Z1235,Z1235⟩,⟨Z2281,(R Z6112 u80 80),Z2281,Z2281⟩,⟨Z3351,(R Z7591 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5109 u29 29) u84 84) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5547 u29 29) u93 93) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2477 u64 64),Z6374,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3632⟩,⟨⟨(R u71 Z745 71),(R (R Z5225 u29 29) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1853,(R Z5687 u36 36),Z1853,Z1853⟩,⟨(R u62 Z2790 62),(R Z6544 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3863⟩,⟨⟨(R Z1072 u117 117),(R (R (R Z5329 u29 29) u90 90) u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2083,(R Z5871 u117 117),Z2083,Z2083⟩,⟨(R u121 Z3048 121),Z6955,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4415 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4754 u29 29) u84 84) u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1114,(R (R (R Z5359 u36 36) u90 90) u117 117),Z1114,Z1114⟩,⟨Z2157,Z5988,Z2157,Z2157⟩,⟨(R u62 Z3181 62),Z7337,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4885 u117 117),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u75 Z1373 75),Z5468,(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨Z2339,Z6244,Z2339,Z2339⟩,⟨Z3445,(R Z7694 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u107 (R u75 Z538 75) 107),(R Z5149 u84 84),(R u107 (R u75 Z538 75) 107),(R u107 (R u75 Z538 75) 107)⟩,⟨(R u65 Z1704 65),(R (R (R Z5582 u29 29) u93 93) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2584 u52 52),Z6416,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3703⟩,⟨⟨(R u65 Z849 65),(R Z5251 u36 36),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1921 u117 117),Z5730,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),Z6588,(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩,Z4047⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4787 u36 36) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1149 7),(R Z5381 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 (R u75 Z2222 75) 107),Z6026,(R u107 (R u75 Z2222 75) 107),(R u107 (R u75 Z2222 75) 107)⟩,⟨Z3257,(R (R Z7447 u28 28) u80 80),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z326 71),(R Z5071 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5513 u29 29) u93 93),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2425,(R Z6298 u80 80),Z2425,Z2425⟩,⟨Z3517,(R Z7751 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z592,(R Z5182 u84 84),Z592,Z592⟩,⟨Z1750,Z5611,Z1750,Z1750⟩,⟨(R u116 Z2646 116),(R Z6456 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3759⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5275,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1957,Z5769,Z1957,Z1957⟩,⟨(R u121 Z2953 121),Z6642,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4251⟩⟩,⟨⟨⟨Z141,(R (R Z4813 u29 29) u93 93),Z141,Z141⟩,⟨(R Z1205 u56 56),(R (R Z5413 u90 90) u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2261,Z6076,Z2261,Z2261⟩,⟨Z3318,(R (R Z7526 u28 28) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5090 u36 36) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1589,(R (R Z5532 u29 29) u93 93),Z1589,Z1589⟩,⟨(R u107 Z2446 107),(R Z6348 u80 80),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3570,Z7850,Z3570,Z3570⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),(R Z5207 u90 90),(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨(R Z1788 u36 36),Z5652,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2729,Z6508,Z2729,Z2729⟩,Z3820⟩,⟨⟨Z971,(R Z5308 u117 117),Z971,Z971⟩,⟨(R u71 Z2016 71),(R Z5834 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6808 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4384 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4843 u36 36),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1276 121),Z5436,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2294,Z6124,Z2294,Z2294⟩,⟨Z3359,(R Z7596 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z440,(R (R (R Z5114 u29 29) u84 84) u93 93),Z440,Z440⟩,⟨(R Z1655 u80 80),(R (R Z5560 u29 29) u93 93),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u110 110),(R Z6382 u104 104),(R (R (R Z2504 u80 80) u104 104) u110 110),(R (R (R Z2504 u80 80) u104 104) u110 110)⟩,Z3642⟩,⟨⟨(R u71 Z751 71),(R (R Z5230 u29 29) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u116 Z1860 116),(R (R Z5694 u36 36) u117 117),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2837,(R (R Z6552 u28 28) u104 104),Z2837,Z2837⟩,Z3873⟩,⟨⟨Z1076,(R (R (R Z5334 u29 29) u90 90) u93 93),Z1076,Z1076⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5930,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6976,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R Z4421 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4528,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1086,(R (R Z5340 u36 36) u90 90),Z1086,Z1086⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5958,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7003,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4852,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5448 u36 36),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2304,Z6136,Z2304,Z2304⟩,⟨Z3380,Z7637,Z3380,Z3380⟩⟩,⟨⟨(R u78 Z473 78),(R Z5121 u84 84),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u1 Z1663 1),(R (R Z5566 u29 29) u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2518 57),Z6392,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3651⟩,⟨⟨Z783,Z5236,Z783,Z783⟩,⟨Z1885,(R (R Z5704 u36 36) u117 117),Z1885,Z1885⟩,⟨(R Z2850 u56 56),(R Z6560 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4769,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1128 u118 118),(R Z5366 u90 90),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2166,Z5998,Z2166,Z2166⟩,⟨(R u126 Z3200 126),(R Z7356 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z5058 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u75 Z1386 75),Z5489,(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨Z2347,Z6260,Z2347,Z2347⟩,⟨Z3472,(R Z7733 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z561,(R Z5156 u84 84),Z561,Z561⟩,⟨Z1732,(R Z5592 u36 36),Z1732,Z1732⟩,⟨(R u116 Z2602 116),Z6428,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3725⟩,⟨⟨Z859,Z5260,Z859,Z859⟩,⟨Z1926,Z5737,Z1926,Z1926⟩,⟨(R u57 Z2941 57),Z6604,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4168 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4798 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1167 71),(R Z5395 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 (R u75 Z2228 75) 107),(R Z6044 u80 80),(R u107 (R u75 Z2228 75) 107),(R u107 (R u75 Z2228 75) 107)⟩,⟨(R u126 Z3291 126),(R (R Z7456 u80 80) u104 104),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z334,(R (R (R Z5076 u36 36) u84 84) u90 90),Z334,Z334⟩,⟨Z1560,(R (R Z5519 u29 29) u93 93),Z1560,Z1560⟩,⟨(R u107 Z2432 107),(R (R Z6310 u28 28) u80 80),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3531,(R (R Z7760 u28 28) u104 104),Z3531,Z3531⟩⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R Z5193 u90 90),(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨Z1756,Z5631,Z1756,Z1756⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6472,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3776⟩,⟨⟨Z917,Z5291,Z917,Z917⟩,⟨Z1977,Z5778,Z1977,Z1977⟩,⟨(R u121 Z2958 121),Z6672,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4300 u90 90) u117 117)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4820 u29 29) u93 93),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u120 Z1212 120),(R (R Z5420 u29 29) u93 93),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u107 Z2272 107),Z6086,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3324,Z7561,Z3324,Z3324⟩⟩,⟨⟨(R u1 Z392 1),(R Z5100 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1602 u93 93),(R (R (R Z5538 u29 29) u93 93) u117 117),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2459,Z6358,Z2459,Z2459⟩,Z3610⟩,⟨⟨(R u7 Z707 7),Z5216,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u107 Z1799 107),(R (R Z5668 u36 36) u117 117),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2741,Z6522,Z2741,Z2741⟩,Z3835⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z5320 u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u71 Z2023 71),Z5845,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3020 57),(R Z6847 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4399 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4624,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1098 u30 30),(R Z5346 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2136,(R Z5972 u80 80),Z2136,Z2136⟩,⟨Z3120,(R Z7134 u28 28),Z3120,Z3120⟩⟩,⟨⟨Z270,Z4861,Z270,Z270⟩,⟨Z1352,Z5454,Z1352,Z1352⟩,⟨Z2313,Z6156,Z2313,Z2313⟩,⟨Z3386,(R Z7648 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R Z490 u90 90),(R (R (R Z5134 u36 36) u84 84) u117 117),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u65 Z1689 65),(R (R Z5571 u29 29) u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2548 121),Z6404,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3672⟩,⟨⟨(R u1 Z817 1),Z5241,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1897,Z5711,Z1897,Z1897⟩,⟨(R u120 Z2859 120),Z6572,(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4777,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1137 7),(R Z5371 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2185 u110 110),Z6006,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3211,Z7364,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z317 7),(R Z5062 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1430,(R Z5495 u117 117),Z1430,Z1430⟩,⟨(R u62 Z2360 62),(R Z6274 u104 104),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3500,(R Z7737 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u75 Z576 75),(R Z5172 u84 84),(R u75 Z576 75),(R u75 Z576 75)⟩,⟨(R Z1738 u36 36),Z5600,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2631,Z6436,Z2631,Z2631⟩,Z3737⟩,⟨⟨Z877,Z5266,Z877,Z877⟩,⟨Z1931,(R Z5748 u117 117),Z1931,Z1931⟩,⟨(R u57 Z2946 57),Z6618,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4192 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4803,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1174 71),(R (R Z5399 u90 90) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 (R u75 Z2234 75) 107),Z6052,(R u107 (R u75 Z2234 75) 107),(R u107 (R u75 Z2234 75) 107)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7485 u80 80),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z5081 u84 84) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1574 u29 29),(R (R (R Z5524 u29 29) u36 36) u93 93),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2437,(R Z6324 u80 80),Z2437,Z2437⟩,⟨Z3547,(R Z7767 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u78 Z632 78),(R Z5197 u90 90),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1760,Z5636,Z1760,Z1760⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6492,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3783⟩,⟨⟨Z942,Z5297,Z942,Z942⟩,⟨(R u7 Z1987 7),Z5788,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2962 121),(R Z6688 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4316 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z4826 u36 36),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u120 Z1224 120),(R (R Z5425 u29 29) u93 93),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u107 Z2277 107),Z6100,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3333,(R Z7588 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R (R (R Z5105 u29 29) u84 84) u93 93),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨Z1614,(R (R Z5544 u29 29) u93 93),Z1614,Z1614⟩,⟨Z2469,Z6366,Z2469,Z2469⟩,Z3616⟩,⟨⟨(R u7 Z720 7),(R (R Z5222 u29 29) u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u116 Z1847 116),(R (R Z5683 u36 36) u117 117),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u62 Z2780 62),(R Z6536 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3860⟩,⟨⟨(R Z1047 u29 29),(R Z5326 u90 90),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R Z2054 u56 56),Z5856,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z3033 57),Z6920,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R (R Z4405 u29 29) u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4719 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1104,(R (R Z5356 u36 36) u90 90),Z1104,Z1104⟩,⟨Z2147,Z5980,Z2147,Z2147⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7310 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u78 Z287 78),Z4877,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R (R Z1365 u11 11) u28 28),Z5465,(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨Z2320,(R Z6236 u80 80),Z2320,Z2320⟩,⟨Z3415,(R Z7691 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u107 (R u75 Z529 75) 107),(R Z5142 u84 84),(R u107 (R u75 Z529 75) 107),(R u107 (R u75 Z529 75) 107)⟩,⟨(R u65 Z1698 65),(R (R (R Z5577 u29 29) u93 93) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2579,(R Z6411 u28 28),Z2579,Z2579⟩,Z3692⟩,⟨⟨(R u65 Z843 65),Z5246,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1908,Z5725,Z1908,Z1908⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6582 u104 104),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,(R (R Z3995 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4783,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1145 7),(R Z5376 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 (R u75 Z2219 75) 107),Z6014,(R u107 (R u75 Z2219 75) 107),(R u107 (R u75 Z2219 75) 107)⟩,⟨(R Z3233 u64 64),(R (R Z7434 u28 28) u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z5067 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1443 u90 90),(R (R (R Z5509 u29 29) u36 36) u93 93),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2404,Z6292,Z2404,Z2404⟩,⟨Z3509,(R Z7745 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z586,(R Z5178 u84 84),Z586,Z586⟩,⟨Z1744,Z5606,Z1744,Z1744⟩,⟨(R u116 Z2642 116),Z6448,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3753⟩,⟨⟨Z897,Z5271,Z897,Z897⟩,⟨Z1937,(R Z5764 u117 117),Z1937,Z1937⟩,⟨(R u121 Z2950 121),Z6632,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4212⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4809 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1183,(R Z5406 u90 90),Z1183,Z1183⟩,⟨Z2254,Z6068,Z2254,Z2254⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7512 u28 28),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z5086 u84 84) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1585,(R (R (R (R Z5528 u29 29) u36 36) u93 93) u117 117),Z1585,Z1585⟩,⟨Z2441,(R Z6334 u80 80),Z2441,Z2441⟩,⟨Z3564,Z7827,Z3564,Z3564⟩⟩,⟨⟨(R u78 Z686 78),(R Z5202 u90 90),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1764,Z5646,Z1764,Z1764⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6500,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3803⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5303 u117 117),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u7 Z1995 7),(R Z5828 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6708,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4372 u29 29) u93 93)⟩⟩,⟨⟨⟨Z194,(R Z4834 u117 117),Z194,Z194⟩,⟨(R u57 Z1239 57),(R (R Z5430 u29 29) u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2283,Z6114,Z2283,Z2283⟩,⟨Z3352,(R (R Z7592 u28 28) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R (R (R Z5110 u29 29) u84 84) u93 93),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨Z1637,(R (R Z5549 u29 29) u93 93),Z1637,Z1637⟩,⟨(R (R Z2501 u104 104) u110 110),Z6376,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,Z3633⟩,⟨⟨(R u71 Z746 71),(R (R Z5227 u29 29) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u116 Z1854 116),(R (R Z5689 u36 36) u117 117),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u62 Z2792 62),(R Z6546 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3864⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z5330 u29 29) u90 90) u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u57 Z2089 57),Z5890,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3055 121),(R Z6961 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R Z4416 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4755 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1124 u118 118),(R (R Z5361 u36 36) u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2159,(R Z5990 u28 28),Z2159,Z2159⟩,⟨(R u62 Z3191 62),(R Z7338 u104 104),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u78 Z291 78),Z4889,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u75 Z1375 75),(R Z5469 u117 117),(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨(R Z2342 u110 110),Z6248,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3449,(R Z7696 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u75 (R Z540 u67 67) 75),(R Z5150 u84 84),(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨Z1706,(R (R (R Z5583 u29 29) u93 93) u117 117),Z1706,Z1706⟩,⟨Z2585,Z6418,Z2585,Z2585⟩,Z3708⟩,⟨⟨(R u65 Z851 65),(R (R Z5254 u36 36) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1922 u117 117),Z5731,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2936 57),Z6590,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4789 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1158 71),(R Z5390 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2223 107),Z6028,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3258,(R (R Z7449 u28 28) u80 80),Z3258,Z3258⟩⟩,⟨⟨(R u71 Z330 71),(R Z5072 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u126 Z1541 126),(R (R Z5514 u29 29) u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2426 u43 43),(R Z6300 u80 80),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3519,(R Z7753 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R Z598 u80 80),(R Z5186 u84 84),(R Z598 u80 80),(R Z598 u80 80)⟩,⟨Z1751,Z5615,Z1751,Z1751⟩,⟨(R u116 Z2647 116),Z6460,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3760⟩,⟨⟨(R Z913 u84 84),Z5276,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),(R Z5770 u117 117),(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,⟨(R u121 Z2954 121),Z6644,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R (R Z4259 u29 29) u90 90) u93 93)⟩⟩,⟨⟨⟨Z155,(R (R (R Z4814 u29 29) u36 36) u93 93),Z155,Z155⟩,⟨(R Z1206 u56 56),(R (R Z5414 u90 90) u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2264 u36 36) u43 43),Z6078,(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,⟨Z3319,(R Z7527 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z363 71),(R Z5091 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1597,(R (R Z5534 u29 29) u93 93),Z1597,Z1597⟩,⟨Z2451,Z6350,Z2451,Z2451⟩,Z3572⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),(R (R Z5208 u29 29) u93 93),(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨(R (R Z1790 u36 36) u43 43),(R Z5657 u36 36),(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨Z2732,Z6512,Z2732,Z2732⟩,Z3823⟩,⟨⟨Z973,(R Z5309 u117 117),Z973,Z973⟩,⟨(R u71 Z2018 71),Z5837,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6829 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4391 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4845 u36 36) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1277 121),Z5437,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2295,Z6128,Z2295,Z2295⟩,⟨Z3372,Z7601,Z3372,Z3372⟩⟩,⟨⟨Z456,(R (R Z5115 u36 36) u84 84),Z456,Z456⟩,⟨(R Z1656 u80 80),(R (R Z5561 u29 29) u93 93),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u110 110),(R Z6384 u104 104),(R (R (R Z2506 u80 80) u104 104) u110 110),(R (R (R Z2506 u80 80) u104 104) u110 110)⟩,Z3644⟩,⟨⟨Z777,(R (R (R Z5231 u29 29) u93 93) u117 117),Z777,Z777⟩,⟨(R u116 Z1864 116),(R Z5696 u36 36),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2839,(R Z6554 u28 28),Z2839,Z2839⟩,Z3874⟩,⟨⟨Z1077,(R (R (R Z5335 u29 29) u90 90) u93 93),Z1077,Z1077⟩,⟨(R u121 Z2115 121),Z5942,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3059 121),Z6978,(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4467⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4540 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1088,(R Z5341 u90 90),Z1088,Z1088⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5960,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7097 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z247,Z4853,Z247,Z247⟩,⟨(R Z1312 u28 28),(R (R Z5450 u36 36) u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2306,(R Z6150 u104 104),Z2306,Z2306⟩,⟨Z3382,Z7639,Z3382,Z3382⟩⟩,⟨⟨(R u78 Z477 78),(R (R Z5123 u84 84) u117 117),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u1 Z1666 1),(R (R Z5567 u29 29) u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2541 121),Z6398,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3661⟩,⟨⟨(R Z784 u14 14),Z5237,(R Z784 u14 14),(R Z784 u14 14)⟩,⟨Z1888,(R Z5707 u36 36),Z1888,Z1888⟩,⟨(R u120 Z2856 120),(R Z6566 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4770 u29 29) u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1129,(R Z5367 u90 90),Z1129,Z1129⟩,⟨Z2171,Z6000,Z2171,Z2171⟩,⟨(R u126 Z3203 126),(R Z7358 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z5059 u29 29) u84 84) u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1389,(R Z5490 u117 117),Z1389,Z1389⟩,⟨(R u62 Z2351 62),Z6264,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3475,(R Z7734 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z564,(R Z5165 u84 84),Z564,Z564⟩,⟨(R Z1734 u36 36),(R Z5593 u36 36),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2611 u118 118),(R Z6430 u104 104),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3729⟩,⟨⟨Z864,Z5261,Z864,Z864⟩,⟨Z1927,(R Z5739 u117 117),Z1927,Z1927⟩,⟨(R u57 Z2942 57),(R Z6610 u104 104),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4171 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4799 u29 29) u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1169 71),(R Z5396 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 (R u75 Z2230 75) 107),Z6046,(R u107 (R u75 Z2230 75) 107),(R u107 (R u75 Z2230 75) 107)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z7457 u80 80),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5077 u84 84) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1562,(R (R Z5520 u29 29) u93 93),Z1562,Z1562⟩,⟨(R u107 Z2433 107),(R (R Z6312 u28 28) u80 80),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3534,(R (R Z7762 u28 28) u104 104),Z3534,Z3534⟩⟩,⟨⟨(R Z625 u29 29),(R (R (R Z5194 u29 29) u90 90) u93 93),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1757,Z5632,Z1757,Z1757⟩,⟨(R u116 Z2694 116),(R Z6476 u104 104),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3778⟩,⟨⟨Z926,Z5292,Z926,Z926⟩,⟨(R u7 Z1981 7),(R Z5779 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2959 121),(R Z6674 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4308 u90 90)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R (R Z4822 u29 29) u93 93) u117 117),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u120 Z1217 120),(R (R Z5421 u29 29) u93 93),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u107 Z2273 107),Z6090,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3325,Z7563,Z3325,Z3325⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z5102 u29 29) u84 84) u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1603 u93 93),(R (R Z5540 u29 29) u93 93),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2461,Z6360,Z2461,Z2461⟩,Z3611⟩,⟨⟨(R u7 Z713 7),(R Z5218 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u107 Z1805 107),(R Z5670 u36 36),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2744,Z6524,Z2744,Z2744⟩,Z3854⟩,⟨⟨Z1023,(R Z5321 u90 90),Z1023,Z1023⟩,⟨(R Z2024 u104 104),Z5846,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z3022 57),Z6852,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4400 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4679 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1101 u30 30),(R Z5350 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2140,Z5974,Z2140,Z2140⟩,⟨Z3124,(R Z7136 u28 28),Z3124,Z3124⟩⟩,⟨⟨(R Z271 u14 14),Z4862,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1359,Z5457,Z1359,Z1359⟩,⟨Z2316,Z6158,Z2316,Z2316⟩,⟨Z3388,(R Z7649 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u75 Z522 75),(R (R Z5136 u36 36) u84 84),(R u75 Z522 75),(R u75 Z522 75)⟩,⟨(R u65 Z1692 65),(R (R (R Z5573 u29 29) u93 93) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2556 u117 117),Z6406,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3689⟩,⟨⟨(R u1 Z823 1),Z5242,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1898,Z5712,Z1898,Z1898⟩,⟨(R u120 Z2860 120),Z6574,(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4778,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1139 7),(R Z5372 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2187 u110 110),Z6008,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3230,(R (R Z7401 u28 28) u80 80),Z3230,Z3230⟩⟩,⟨⟨(R u71 Z318 71),(R Z5063 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1439,Z5498,Z1439,Z1439⟩,⟨(R u62 Z2362 62),(R Z6276 u104 104),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3501,(R Z7738 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u75 Z580 75),(R (R Z5174 u84 84) u117 117),(R u75 Z580 75),(R u75 Z580 75)⟩,⟨Z1739,Z5601,Z1739,Z1739⟩,⟨Z2632,Z6438,Z2632,Z2632⟩,Z3738⟩,⟨⟨Z879,Z5267,Z879,Z879⟩,⟨Z1933,(R Z5749 u117 117),Z1933,Z1933⟩,⟨(R u57 Z2947 57),Z6620,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4197 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4805,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1175 71),(R Z5401 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 (R u75 Z2235 75) 107),Z6054,(R u107 (R u75 Z2235 75) 107),(R u107 (R u75 Z2235 75) 107)⟩,⟨(R u126 Z3302 126),(R Z7491 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5082 u84 84) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1577 u29 29),(R (R (R Z5525 u29 29) u36 36) u93 93),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u107 Z2438 107),(R Z6328 u80 80),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3548,(R Z7787 u104 104),Z3548,Z3548⟩⟩,⟨⟨(R Z651 u93 93),(R Z5198 u90 90),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1761,(R Z5639 u117 117),Z1761,Z1761⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6494 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3786⟩,⟨⟨Z943,(R Z5299 u117 117),Z943,Z943⟩,⟨(R u7 Z1990 7),Z5821,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2963 121),Z6690,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4347⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4828,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u120 Z1228 120),(R (R Z5426 u29 29) u93 93),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u107 Z2278 107),Z6108,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3337,(R Z7589 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5107 u29 29) u84 84) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5545 u29 29) u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2472,Z6368,Z2472,Z2472⟩,Z3619⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5223 u29 29) u36 36) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1848,(R Z5685 u36 36),Z1848,Z1848⟩,⟨(R u62 Z2781 62),(R Z6538 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3861⟩,⟨⟨(R Z1049 u29 29),(R (R (R Z5327 u29 29) u90 90) u93 93),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R (R Z2055 u36 36) u56 56),(R Z5858 u117 117),(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R u121 Z3045 121),(R Z6934 u80 80),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R (R Z4407 u29 29) u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4751 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1105,(R (R Z5357 u36 36) u90 90),Z1105,Z1105⟩,⟨Z2149,Z5984,Z2149,Z2149⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7322 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u78 Z288 78),Z4883,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u75 Z1370 75),Z5466,(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨Z2332,Z6238,Z2332,Z2332⟩,⟨Z3417,(R (R Z7692 u28 28) u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u107 (R u75 Z532 75) 107),(R (R Z5144 u84 84) u117 117),(R u107 (R u75 Z532 75) 107),(R u107 (R u75 Z532 75) 107)⟩,⟨(R u65 Z1700 65),(R (R Z5579 u29 29) u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2581 u52 52),(R Z6412 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3694⟩,⟨⟨(R u65 Z845 65),(R Z5247 u36 36),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1919,Z5726,Z1919,Z1919⟩,⟨(R u120 Z2913 120),(R Z6584 u104 104),(R u120 Z2913 120),(R u120 Z2913 120)⟩,Z3997⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4784 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1146 7),(R Z5377 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2220 107),Z6018,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R Z3234 u64 64),(R (R Z7444 u28 28) u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z5068 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5510 u29 29) u93 93),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2417,(R Z6294 u80 80),Z2417,Z2417⟩,⟨Z3512,(R Z7747 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z587,(R (R Z5179 u84 84) u117 117),Z587,Z587⟩,⟨Z1746,Z5609,Z1746,Z1746⟩,⟨(R u116 Z2643 116),Z6452,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3754⟩,⟨⟨Z909,Z5272,Z909,Z909⟩,⟨Z1942,Z5767,Z1942,Z1942⟩,⟨(R u121 Z2951 121),(R Z6634 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4811,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1193,(R Z5407 u90 90),Z1193,Z1193⟩,⟨Z2255,Z6070,Z2255,Z2255⟩,⟨(R u126 Z3306 126),Z7518,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z5087 u84 84) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1586,(R (R (R Z5530 u29 29) u36 36) u93 93),Z1586,Z1586⟩,⟨Z2443,(R Z6338 u80 80),Z2443,Z2443⟩,⟨Z3566,Z7837,Z3566,Z3566⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z5204 u90 90) u117 117),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1765,(R Z5648 u117 117),Z1765,Z1765⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6502,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3805⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5305,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u7 Z1996 7),Z5831,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6783 u28 28) u80 80),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4380 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4836,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1244 57),(R Z5431 u36 36),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2284,Z6116,Z2284,Z2284⟩,⟨Z3353,(R Z7593 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R (R (R (R Z5111 u29 29) u84 84) u93 93) u117 117),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R Z1653 u80 80),(R (R Z5550 u29 29) u93 93),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R (R Z2502 u80 80) u104 104) u110 110),Z6378,(R (R (R Z2502 u80 80) u104 104) u110 110),(R (R (R Z2502 u80 80) u104 104) u110 110)⟩,Z3635⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R (R Z5228 u29 29) u93 93),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨(R u116 Z1858 116),(R Z5691 u36 36),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2825,(R Z6548 u28 28),Z2825,Z2825⟩,Z3866⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z5332 u29 29) u90 90) u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u57 Z2093 57),Z5910,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6972 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩,(R (R Z4419 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4762 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1125 u118 118),(R (R Z5362 u36 36) u90 90),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2161,(R Z5992 u28 28),Z2161,Z2161⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7340,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u78 Z293 78),Z4893,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1378,Z5471,Z1378,Z1378⟩,⟨(R Z2344 u110 110),Z6252,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3469,Z7701,Z3469,Z3469⟩⟩,⟨⟨Z546,(R Z5151 u84 84),Z546,Z546⟩,⟨Z1712,(R (R Z5586 u29 29) u93 93),Z1712,Z1712⟩,⟨(R Z2586 u52 52),Z6420,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3710⟩,⟨⟨(R u65 Z853 65),(R Z5256 u36 36),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1923 u117 117),Z5732,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2938 57),Z6592,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4792 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1161 71),(R Z5391 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 (R u75 Z2224 75) 107),Z6030,(R u107 (R u75 Z2224 75) 107),(R u107 (R u75 Z2224 75) 107)⟩,⟨Z3259,(R (R Z7450 u28 28) u80 80),Z3259,Z3259⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z5073 u84 84) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R (R Z5515 u29 29) u93 93),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R Z2427 u43 43),(R Z6304 u80 80),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3521,(R Z7755 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z599,(R (R Z5188 u84 84) u117 117),Z599,Z599⟩,⟨Z1752,Z5625,Z1752,Z1752⟩,⟨(R u116 Z2649 116),Z6462,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3762⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5285,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z5773,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,⟨(R u121 Z2955 121),Z6652,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R (R Z4260 u29 29) u90 90) u93 93)⟩⟩,⟨⟨⟨Z158,(R (R Z4815 u29 29) u93 93),Z158,Z158⟩,⟨(R Z1207 u56 56),(R Z5417 u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u107 Z2269 107),Z6080,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3321,(R Z7528 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z366 71),(R Z5092 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1598,(R (R Z5535 u29 29) u93 93),Z1598,Z1598⟩,⟨Z2454,Z6352,Z2454,Z2454⟩,Z3575⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5211,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R Z1791 u43 43),(R (R Z5659 u36 36) u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2735,(R Z6514 u104 104),Z2735,Z2735⟩,Z3824⟩,⟨⟨Z976,Z5312,Z976,Z976⟩,⟨(R u71 Z2019 71),Z5838,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6839 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4392 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4847 u36 36),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5441,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2297,(R Z6130 u28 28),Z2297,Z2297⟩,⟨Z3373,Z7627,Z3373,Z3373⟩⟩,⟨⟨Z460,(R Z5116 u84 84),Z460,Z460⟩,⟨(R Z1657 u80 80),(R (R (R Z5562 u29 29) u93 93) u117 117),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2507,Z6386,Z2507,Z2507⟩,Z3645⟩,⟨⟨(R Z779 u14 14),(R (R Z5233 u29 29) u93 93),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R Z1866 u104 104),(R (R Z5698 u36 36) u117 117),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2842,(R Z6555 u28 28),Z2842,Z2842⟩,Z3875⟩,⟨⟨Z1079,(R (R (R (R Z5336 u29 29) u90 90) u93 93) u117 117),Z1079,Z1079⟩,⟨(R u121 Z2117 121),Z5950,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6988,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R Z4485 u36 36)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32194 ok32194)
