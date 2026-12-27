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
private def s30337 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17046790270) (lf 57349) (lf 57349)) (node (lf 26941055131685) (lf 1144026463994478644) (lf 26941055131685) (lf 26941055131685)) (node (lf 46734814781461) (lf 1130496975293464602) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130745) (lf 999900282681540634) (lf 16712130745) (lf 16712130745))) (node (node (lf 81000834017446539126980612) (lf 9150566928849641881624) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 29140480991253) (lf 125357211287616) (lf 29140480991253) (lf 29140480991253)) (node (lf 104576584825608357357961242) (lf 1130534359494672422) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293453) (lf 7305766428382346068006) (lf 3293453) (lf 3293453))) (node (node (lf 10268876933) (lf 112157300195368) (lf 10268876933) (lf 10268876933)) (node (lf 1153027620096901296) (lf 1035933474525855808) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15504007331) (lf 1130534361507938372) (lf 15504007331) (lf 15504007331)) (node (lf 3457353) (lf 999903577189777470) (lf 3457353) (lf 3457353))) (node (node (lf 10625756950164884619280) (lf 9150449846254446313516) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 120410416455883) (lf 138002266234954) (lf 120410416455883) (lf 120410416455883)) (node (lf 17114718383) (lf 6272559594774731063308) (lf 17114718383) (lf 17114718383)) (lf 3375485))) (node (node (node (lf 1597587) (lf 1026904284635398168) (lf 1597587) (lf 1597587)) (node (lf 792728653582860428) (lf 1117015860944044084) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1098997070629994644) (lf 16443179040) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 2056381) (lf 130854232637472) (lf 2056381) (lf 2056381))) (node (node (lf 81605370723245044590002182) (lf 954857684640038952) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12416639143) (lf 126458065109076) (lf 12416639143) (lf 12416639143)) (node (lf 6241820749) (lf 1130534359763107882) (lf 6241820749) (lf 6241820749)) (node (lf 3277083) (lf 909828291610361904) (lf 3277083) (lf 3277083))) (node (node (lf 48929945329673) (lf 123152416636968) (lf 48929945329673) (lf 48929945329673)) (node (lf 15235375299) (lf 9150566957436944203852) (lf 15235375299) (lf 15235375299)) (node (lf 65428391780391) (lf 138003205521488) (lf 65428391780391) (lf 65428391780391)) (lf 3490133)) (node (node (lf 8338730055520019054755) (lf 8412697176895033917484) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 51132458639373) (lf 138001058430984) (lf 51132458639373) (lf 51132458639373)) (node (lf 811059) (lf 828753600296828940) (lf 811059) (lf 811059)) (lf 1008889888743620632))) (node (node (node (lf 13221568645) (lf 1143997876691959832) (lf 13221568645) (lf 13221568645)) (node (lf 11879702695) (lf 12214681654) (lf 11879702695) (lf 11879702695)) (node (lf 1777753) (lf 101166076616740) (lf 1777753) (lf 1777753)) (node (lf 9445881521099733975230) (lf 792723699739787300) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 5435957261) (lf 126450682724392) (lf 5435957261) (lf 5435957261)) (node (lf 1564735) (lf 15301689444) (lf 1564735) (lf 1564735)) (node (lf 14967070879) (lf 134703463465030) (lf 14967070879) (lf 14967070879)) (node (lf 3244331) (lf 882809992917844030) (lf 3244331) (lf 3244331))) (node (node (lf 1270031589404983306) (lf 1008900880973856812) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 1026937276964839618) (lf 9371927890719907987540) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16711999717) (lf 972852292208558088) (lf 16711999717) (lf 16711999717)) (lf 3391845)) (node (node (lf 125355869642884) (lf 1144008871808679980) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449731147) (lf 666609718919331852) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 7010501419716539875348) (lf 1859763) (lf 1859763)) (lf 918828891312324652))) (node (node (node (lf 9664798852) (lf 136349643374616) (lf 9664798852) (lf 9664798852)) (node (lf 11215908654132681310224) (lf 8412697182392592056374) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 16711884953) (lf 1130534359360454692) (lf 16711884953) (lf 16711884953)) (node (lf 3252619) (lf 7969885242734605287460) (lf 3252619) (lf 3252619))) (node (node (lf 5570256915) (lf 14630469672) (lf 5570256915) (lf 5570256915)) (node (lf 1144019871287656622) (lf 8265096213702441074752) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 12986944728738600517664) (lf 1130512370872401982) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3522869) (lf 1071965575314260038) (lf 3522869) (lf 3522869))) (node (node (lf 12617678988) (lf 112161729380396) (lf 12617678988) (lf 12617678988)) (node (lf 5436399625) (lf 9372063002007264231514) (lf 5436399625) (lf 5436399625)) (node (lf 7315742797) (lf 999900281473581064) (lf 7315742797) (lf 7315742797)) (lf 3309935)) (node (node (lf 26940786647049) (lf 868404) (lf 26940786647049) (lf 26940786647049)) (node (lf 6107603027) (lf 137998105182220) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 972862187813208090) (lf 7986798647) (lf 7986798647)) (lf 13691347020)))) (node (node (node (node (lf 286739) (lf 112159515033676) (lf 286739) (lf 286739)) (node (lf 59926403964941) (lf 1035944469373550644) (lf 59926403964941) (lf 59926403964941)) (node (lf 102762974726248130400632900) (lf 1130511268944838682) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16711884985) (lf 972867685371379744) (lf 16711884985) (lf 16711884985))) (node (node (lf 13758505101) (lf 9150593950447406153752) (lf 13758505101) (lf 13758505101)) (node (lf 1387172460461588500) (lf 139650862661696) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 122610245001371) (lf 855777395943653418) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244303) (lf 8781623047872106397734) (lf 3244303) (lf 3244303))) (node (node (lf 12282175635) (lf 1008922871206674472) (lf 12282175635) (lf 12282175635)) (node (lf 5570601027) (lf 1144019866924957760) (lf 5570601027) (lf 5570601027)) (node (lf 13134604257418382426180) (lf 138001997496390) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3342667) (lf 909834882237677636) (lf 3342667) (lf 3342667))) (node (node (lf 2617548835) (lf 8265060173910305767468) (lf 2617548835) (lf 2617548835)) (node (lf 927853687049044106) (lf 1103463281693196296) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 17248936113) (lf 7231790286609372577804) (lf 17248936113) (lf 17248936113)) (lf 3473789))) (node (node (node (lf 872488965) (lf 94568200896536) (lf 872488965) (lf 872488965)) (node (lf 1433647) (lf 1117019159478976564) (lf 1433647) (lf 1433647)) (node (lf 16577716441) (lf 138001997414432) (lf 16577716441) (lf 16577716441)) (node (lf 140754267570364) (lf 999903577189629984) (lf 140754267570364) (lf 140754267570364))) (node (node (lf 1695889) (lf 1035922479140667432) (lf 1695889) (lf 1695889)) (node (lf 106115288719513) (lf 123159932829786) (lf 106115288719513) (lf 106115288719513)) (node (lf 105785658228184424664121374) (lf 1130511270421233712) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277089) (lf 1071957878195994672) (lf 3277089) (lf 3277089))) (node (node (lf 10268876937) (lf 125351439925288) (lf 10268876937) (lf 10268876937)) (node (lf 5704884293) (lf 9150593979034708475980) (lf 5704884293) (lf 5704884293)) (node (lf 13208400238163494748198) (lf 130850138996816) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3473755)) (node (node (lf 55528357437477) (lf 9371927868729675431980) (lf 55528357437477) (lf 55528357437477)) (node (lf 112713566560397) (lf 1103490769484300296) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056437) (lf 7969759128750899150860) (lf 2056437) (lf 2056437)) (lf 9328558120))) (node (node (node (lf 11074183301) (lf 8043600154838469885976) (lf 11074183301) (lf 11074183301)) (node (lf 12819226795) (lf 9150449851752004452406) (lf 12819226795) (lf 12819226795)) (node (lf 8120901717) (lf 1103489671851704356) (lf 8120901717) (lf 8120901717)) (node (lf 2105599) (lf 891813892295540772) (lf 2105599) (lf 2105599))) (node (node (lf 3288604689) (lf 12214255656) (lf 3288604689) (lf 3288604689)) (node (lf 69823216672815) (lf 136354877866086) (lf 69823216672815) (lf 69823216672815)) (node (lf 17114587295) (lf 16443179088) (lf 17114587295) (lf 17114587295)) (node (lf 3457325) (lf 972881985465417790) (lf 3457325) (lf 3457325))) (node (node (lf 10671579283) (lf 1116987273641361452) (lf 10671579283) (lf 10671579283)) (node (lf 8412670172895966150788) (lf 9371954912317672259668) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61030211084363) (lf 7305649318299359805448) (lf 61030211084363) (lf 61030211084363)) (lf 3539301)) (node (node (lf 88859811084653856798556166) (lf 1008906378532012084) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893198023) (lf 1103472078054785036) (lf 13893198023) (lf 13893198023)) (node (lf 958565) (lf 855785094202769428) (lf 958565) (lf 958565)) (lf 1138740))) (node (node (node (lf 1138699) (lf 9150449835259330035736) (lf 1138699) (lf 1138699)) (node (lf 106114751766673) (lf 8486511180285328752694) (lf 106114751766673) (lf 106114751766673)) (node (lf 136904298930329) (lf 134702523793446) (lf 136904298930329) (lf 136904298930329)) (node (lf 3318163) (lf 828755801064947750) (lf 3318163) (lf 3318163))) (node (node (lf 14161191059) (lf 868392) (lf 14161191059) (lf 14161191059)) (node (lf 1144019320927797406) (lf 8265123235300205346880) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 140752589668568) (lf 1130525565012131902) (lf 140752589668568) (lf 140752589668568)) (node (lf 3473719) (lf 118759604551760) (lf 3473719) (lf 3473719))) (node (node (lf 6375612447) (lf 125355869110316) (lf 6375612447) (lf 6375612447)) (node (lf 5973254153) (lf 1117015860944126048) (lf 5973254153) (lf 5973254153)) (node (lf 7315497005) (lf 7305793433487435923464) (lf 7315497005) (lf 7315497005)) (lf 3391859)) (node (node (lf 1400875) (lf 954868679756480564) (lf 1400875) (lf 1400875)) (node (lf 14698586323) (lf 1130488178797658132) (lf 14698586323) (lf 14698586323)) (node (lf 17114783975) (lf 828755800259641370) (lf 17114783975) (lf 17114783975)) (lf 14630871130)))) (node (node (node (node (lf 1138821) (lf 1117015862219309152) (lf 1138821) (lf 1138821)) (node (lf 11068532859376786292772) (lf 1026940568519524404) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 102762974726248130400518164) (lf 1130522264061280282) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1007723) (lf 101166881308704) (lf 1007723) (lf 1007723))) (node (node (lf 13758734477) (lf 9371981900930087698456) (lf 13758734477) (lf 13758734477)) (node (lf 1396149973036711974) (lf 125358016593996) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 1126021967331803290) (lf 1130512369530224682) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3195157) (lf 855785095679164458) (lf 3195157) (lf 3195157))) (node (node (lf 1499289) (lf 1008926169741606952) (lf 1499289) (lf 1499289)) (node (lf 13356277955) (lf 8412670172889455689804) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076771388835266596) (lf 1130525565549002822) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178833) (lf 972886377069412422) (lf 3178833) (lf 3178833))) (node (node (lf 11476967587) (lf 9371864818334892130348) (lf 11476967587) (lf 11476967587)) (node (lf 1679437) (lf 137997836353544) (lf 1679437) (lf 1679437)) (node (lf 1007735) (lf 7969660049559096819724) (lf 1007735) (lf 1007735)) (lf 3383707))) (node (node (node (lf 1409392645) (lf 8412490000317058220056) (lf 1409392645) (lf 1409392645)) (node (lf 7449485359) (lf 1144050653250650164) (lf 7449485359) (lf 7449485359)) (node (lf 2023641) (lf 134704670638112) (lf 2023641) (lf 2023641)) (node (lf 14093884496544902529118) (lf 999917870841004064) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1433759) (lf 100059182432296) (lf 1433759) (lf 1433759)) (node (lf 105565532897432) (lf 136354072559706) (lf 105565532897432) (lf 105565532897432)) (node (lf 140202833862875) (lf 134701986218032) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227943) (lf 7969849220534656024624) (lf 3227943) (lf 3227943))) (node (node (lf 14563877001) (lf 139646433312808) (lf 14563877001) (lf 14563877001)) (node (lf 55531042021381) (lf 9371972922318135263308) (lf 55531042021381) (lf 55531042021381)) (node (lf 16577847527) (lf 1130534363252768862) (lf 16577847527) (lf 16577847527)) (lf 3318163)) (node (node (lf 88255274378863047984037892) (lf 9371954890327439704108) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13758922892) (lf 137997836746760) (lf 13758922892) (lf 13758922892)) (node (lf 2056439) (lf 891813890684928012) (lf 2056439) (lf 2056439)) (lf 126450682626055))) (node (node (node (lf 73735) (lf 105563317338136) (lf 73735) (lf 73735)) (node (lf 16040583343) (lf 918834386655871030) (lf 16040583343) (lf 16040583343)) (node (lf 6510288921) (lf 134701180911652) (lf 6510288921) (lf 6510288921)) (node (lf 17249018081) (lf 7231979450987862016036) (lf 17249018081) (lf 17249018081))) (node (node (lf 11879456909) (lf 1008906378532012072) (lf 11879456909) (lf 11879456909)) (node (lf 11732696719070564040734) (lf 139654620758136) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 53332690051105) (lf 138003206307928) (lf 53332690051105) (lf 53332690051105)) (node (lf 3244337) (lf 107764488208452) (lf 3244337) (lf 3244337))) (node (node (lf 10403094669) (lf 7822239236948668891180) (lf 10403094669) (lf 10403094669)) (node (lf 12027736546106338197510) (lf 1144030862041235540) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61030076801067) (lf 828759097586614280) (lf 61030076801067) (lf 61030076801067)) (lf 3457383)) (node (node (lf 127005875364007) (lf 1144014369366392884) (lf 127005875364007) (lf 127005875364007)) (node (lf 16040714439) (lf 1130496974353940492) (lf 16040714439) (lf 16040714439)) (node (lf 2007269) (lf 972878684514615316) (lf 2007269) (lf 2007269)) (lf 136348770959412))) (node (node (node (lf 614411) (lf 8412634115505134338072) (lf 614411) (lf 614411)) (node (lf 864788446912544912) (lf 1026920777712959542) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52233044189211) (lf 1130511269750145062) (lf 52233044189211) (lf 52233044189211)) (node (lf 3383707) (lf 882806693175001126) (lf 3383707) (lf 3383707))) (node (node (lf 1220629) (lf 954868679756480552) (lf 1220629) (lf 1220629)) (node (lf 175926223028256) (lf 9371927879724791709760) (lf 175926223028256) (lf 175926223028256)) (node (lf 6913040483) (lf 1130512371275055172) (lf 6913040483) (lf 6913040483)) (node (lf 3350935) (lf 1071975470918910040) (lf 3350935) (lf 3350935))) (node (node (lf 1302683) (lf 139649520484396) (lf 1302683) (lf 1302683)) (node (lf 1663051) (lf 1144039658134257764) (lf 1663051) (lf 1663051)) (node (lf 69826438291535) (lf 7969885227341442498568) (lf 69826438291535) (lf 69826438291535)) (lf 3408249)) (node (node (lf 10994736874783047434250) (lf 1116998268757737524) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1728707) (lf 134700107169812) (lf 1728707) (lf 1728707)) (node (lf 16577781943) (lf 828759098794573850) (lf 16577781943) (lf 16577781943)) (lf 15435874315)))) (node (node (node (node (lf 1204363) (lf 83566373699608) (lf 1204363) (lf 1204363)) (node (lf 97318390292621) (lf 1144034160575987764) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311307415701) (lf 137999715434528) (lf 119311307415701) (lf 119311307415701)) (node (lf 1007725) (lf 111063023042592) (lf 1007725) (lf 1007725))) (node (node (lf 385041) (lf 819749693805658152) (lf 385041) (lf 385041)) (node (lf 1396180759832092710) (lf 139651667968076) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 6241869909) (lf 138000118448170) (lf 6241869909) (lf 6241869909)) (node (lf 3490073) (lf 999900283755282474) (lf 3490073) (lf 3490073))) (node (node (lf 100066162573458) (lf 1117012562409111592) (lf 100066162573458) (lf 100066162573458)) (node (lf 13624729795) (lf 9371900864724097204300) (lf 13624729795) (lf 13624729795)) (node (lf 15369543845) (lf 1130525565817438282) (lf 15369543845) (lf 15369543845)) (lf 3375445)) (node (node (lf 12013854883) (lf 954857686116761644) (lf 12013854883) (lf 12013854883)) (node (lf 59928551710789) (lf 1130496974085505032) (lf 59928551710789) (lf 59928551710789)) (node (lf 1007715) (lf 765688905285763084) (lf 1007715) (lf 1007715)) (lf 3506559))) (node (node (node (lf 4630814725) (lf 918817891967991832) (lf 4630814725) (lf 4630814725)) (node (lf 4228243495) (lf 119858981978166) (lf 4228243495) (lf 4228243495)) (node (lf 1827015) (lf 1103473179177041956) (lf 1827015) (lf 1827015)) (node (lf 140204310388927) (lf 828755800930730020) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1187857) (lf 116553870114856) (lf 1187857) (lf 1187857)) (node (lf 136352328261784) (lf 15033253984) (lf 136352328261784) (lf 136352328261784)) (node (lf 140202833862863) (lf 1130534360165761072) (lf 140202833862863) (lf 140202833862863)) (node (lf 3457321) (lf 7969885249331675054128) (lf 3457321) (lf 3457321))) (node (node (lf 119309428007061) (lf 864785690750517292) (lf 119309428007061) (lf 119309428007061)) (node (lf 125908377247941) (lf 8265123246295321624660) (lf 125908377247941) (lf 125908377247941)) (node (lf 15503777959) (lf 828747002958528520) (lf 15503777959) (lf 15503777959)) (lf 3490145)) (node (node (lf 125355869642914) (lf 1035922479409578028) (lf 125355869642914) (lf 125355869642914)) (node (lf 6376005711) (lf 1130525561388253192) (lf 6376005711) (lf 6376005711)) (node (lf 2056419) (lf 7305766414088694906892) (lf 2056419) (lf 2056419)) (lf 94567328546860))) (node (node (node (lf 2751668233) (lf 123155503644696) (lf 2751668233) (lf 2751668233)) (node (lf 35737416605737) (lf 8486457137089800208438) (lf 35737416605737) (lf 35737416605737)) (node (lf 16711885013) (lf 972867687720615972) (lf 16711885013) (lf 16711885013)) (node (lf 17248821441) (lf 7305793448880598712356) (lf 17248821441) (lf 17248821441))) (node (node (lf 1812111379) (lf 1116992771199516712) (lf 1812111379) (lf 1812111379)) (node (lf 140200686117023) (lf 8412634137495366893632) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332555800609) (lf 130854232744046) (lf 53332555800609) (lf 53332555800609)) (node (lf 3391797) (lf 909835988728627270) (lf 3391797) (lf 3391797))) (node (node (lf 10335977612) (lf 819749697295401004) (lf 10335977612) (lf 10335977612)) (node (lf 5436399685) (lf 9371954915616207143002) (lf 5436399685) (lf 5436399685)) (node (lf 109412288176133265261609002) (lf 891813890416492552) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3441003)) (node (node (lf 126456052433063) (lf 14630469684) (lf 126456052433063) (lf 126456052433063)) (node (lf 6510223437) (lf 1103490769752735756) (lf 6510223437) (lf 6510223437)) (node (lf 8121147495) (lf 7305766418486741418004) (lf 8121147495) (lf 8121147495)) (lf 1026920777309929483))) (node (node (node (lf 1663115) (lf 8265096191712208519192) (lf 1663115) (lf 1663115)) (node (lf 3557187603) (lf 112163071557696) (lf 3557187603) (lf 3557187603)) (node (lf 52232909905947) (lf 91267720151078) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260681) (lf 972878685722574886) (lf 3260681) (lf 3260681))) (node (node (lf 10182981044251920580612) (lf 1116998268757737512) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 869299194305118384) (lf 9150593972437638709312) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15504023779) (lf 1103500669115629636) (lf 15504023779) (lf 15504023779)) (node (lf 3522881) (lf 7969876249829001691198) (lf 3522881) (lf 3522881))) (node (node (lf 1826975) (lf 8265006130714777223212) (lf 1826975) (lf 1826975)) (node (lf 99739700883462732043010058) (lf 137999716098084) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17114718439) (lf 5682263784414951669772) (lf 17114718439) (lf 17114718439)) (lf 3506553)) (node (node (lf 95669055742090) (lf 1008918473160097844) (lf 95669055742090) (lf 95669055742090)) (node (lf 1744981) (lf 738675009538785306) (lf 1744981) (lf 1744981)) (node (lf 206716307161204) (lf 891813891624452122) (lf 206716307161204) (lf 206716307161204)) (lf 1138794))))) (node (node (node (node (node (lf 548869) (lf 1144019866924613643) (lf 548869) (lf 548869)) (node (lf 26941055131661) (lf 981901273039798324) (lf 26941055131661) (lf 26941055131661)) (node (lf 51133264076869) (lf 1130500273828397082) (lf 51133264076869) (lf 51133264076869)) (node (lf 17249018073) (lf 1071957876719599642) (lf 17249018073) (lf 17249018073))) (node (node (lf 9887797121270329483268) (lf 8412724187497681911832) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1387172460461703204) (lf 126456722931776) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 104576584825608357357895706) (lf 1130500274902138922) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326221) (lf 855775194034716710) (lf 3326221) (lf 3326221))) (node (node (lf 14295441557) (lf 1117004865827602472) (lf 14295441557) (lf 14295441557)) (node (lf 1597507) (lf 9150620994035402981440) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 1130514570432561222) (lf 1876069) (lf 1876069)) (node (lf 3162443) (lf 8191327250706466537534) (lf 3162443) (lf 3162443))) (node (node (lf 10625756967207516225552) (lf 9371810775139363586092) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 120410282221763) (lf 138003608412254) (lf 120410282221763) (lf 120410282221763)) (node (lf 1144045712428351662) (lf 6493920523659648335884) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3391869))) (node (node (node (lf 1597603) (lf 1116976278524985368) (lf 1597603) (lf 1597603)) (node (lf 846773498580123788) (lf 1144037459110920244) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14967054547) (lf 16845832224) (lf 14967054547) (lf 14967054547)) (node (lf 2105589) (lf 909831583300042784) (lf 2105589) (lf 2105589))) (node (node (lf 1187979) (lf 981879282806915112) (lf 1187979) (lf 1187979)) (node (lf 12819292327) (lf 14227947604) (lf 12819292327) (lf 12819292327)) (node (lf 1826911) (lf 134702523875376) (lf 1826911) (lf 1826911)) (node (lf 3178785) (lf 101166881570864) (lf 3178785) (lf 3178785))) (node (node (lf 48930482233353) (lf 1117015860944044072) (lf 48930482233353) (lf 48930482233353)) (node (lf 8338874188302428700867) (lf 9371927886321861476428) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029808136231) (lf 134705073340496) (lf 61029808136231) (lf 61029808136231)) (lf 3539285)) (node (node (lf 1351717) (lf 8486484153190006341676) (lf 1351717) (lf 1351717)) (node (lf 100344827939109294114947140) (lf 1130507969201946632) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 679987) (lf 828755799320117260) (lf 679987) (lf 679987)) (lf 1143997876691730443))) (node (node (node (lf 10000375941) (lf 100065759117336) (lf 10000375941) (lf 10000375941)) (node (lf 12819243183) (lf 136351656640566) (lf 12819243183) (lf 12819243183)) (node (lf 6510288981) (lf 138001058660388) (lf 6510288981) (lf 6510288981)) (node (lf 9445881521099197104318) (lf 7969786163542802956324) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 2214731785) (lf 7113965608) (lf 2214731785) (lf 2214731785)) (node (lf 69823350956087) (lf 136354743648356) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202699612367) (lf 138001998348358) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260715) (lf 891817192172601406) (lf 3260715) (lf 3260715))) (node (node (lf 10404368998033136959498) (lf 1026915279751774252) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 954875284410613892) (lf 8412724220483030745172) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2040039) (lf 6493992579054663139336) (lf 2040039) (lf 2040039)) (lf 3424613)) (node (node (lf 1368103) (lf 9372062976718496792620) (lf 1368103) (lf 1368103)) (node (lf 6375989319) (lf 1130484879725854732) (lf 6375989319) (lf 6375989319)) (node (lf 1728691) (lf 828753600833699860) (lf 1728691) (lf 1728691)) (lf 94567328989228))) (node (node (node (lf 10201669764) (lf 139648178307096) (lf 10201669764) (lf 10201669764)) (node (lf 106114751783085) (lf 9150566945342316298294) (lf 106114751783085) (lf 106114751783085)) (node (lf 136904298930389) (lf 1130496976098770982) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260675) (lf 972867685371740196) (lf 3260675) (lf 3260675))) (node (node (lf 1220755) (lf 15033172008) (lf 1220755) (lf 1220755)) (node (lf 1144019871287656606) (lf 8412670166292385923136) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 12986944727638820388896) (lf 1130514569895690302) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3359031) (lf 111063023091786) (lf 3359031) (lf 3359031))) (node (node (lf 1302559) (lf 116559775957036) (lf 1302559) (lf 1302559)) (node (lf 5973270537) (lf 1026943867457142880) (lf 5973270537) (lf 5973270537)) (node (lf 7315742765) (lf 1071957875511640072) (lf 7315742765) (lf 7315742765)) (lf 3342703)) (node (node (lf 1333091880732508196) (lf 16643981364) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 6107586627) (lf 1130525561656688652) (lf 6107586627) (lf 6107586627)) (node (lf 17114800375) (lf 828752501724708890) (lf 17114800375) (lf 17114800375)) (lf 14227767307)))) (node (node (node (node (lf 548883) (lf 1117004867103031372) (lf 548883) (lf 548883)) (node (lf 26941055082509) (lf 1117009263874179124) (lf 26941055082509) (lf 26941055082509)) (node (lf 102762974726248130400632852) (lf 1130512368456482842) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9445854497302812229816) (lf 101166210138144) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 112711552868493) (lf 8486529178191163850776) (lf 112711552868493) (lf 112711552868493)) (node (lf 1499191) (lf 116561923440716) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 1130507971483648042) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260687) (lf 828759099868315690) (lf 3260687) (lf 3260687))) (node (node (lf 1253523) (lf 1026937269984591912) (lf 1253523) (lf 1253523)) (node (lf 5033746499) (lf 9372062987713613070400) (lf 5033746499) (lf 5033746499)) (node (lf 13134604257418382426148) (lf 1103500669249847366) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3391821) (lf 972885277557784644) (lf 3391821) (lf 3391821))) (node (node (lf 2885984291) (lf 8412634126500250615852) (lf 2885984291) (lf 2885984291)) (node (lf 981897982156300426) (lf 1130484879457419272) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2105521) (lf 7305577262904345001996) (lf 2105521) (lf 2105521)) (lf 3506557))) (node (node (node (lf 1409359877) (lf 7084324427007554584600) (lf 1409359877) (lf 1409359877)) (node (lf 3288719403) (lf 1144040757645852724) (lf 3288719403) (lf 3288719403)) (node (lf 1827033) (lf 138002265882656) (lf 1827033) (lf 1827033)) (node (lf 2089087) (lf 108857020432416) (lf 2089087) (lf 2089087))) (node (node (lf 1302667) (lf 94565113888808) (lf 1302667) (lf 1302667)) (node (lf 136902151184567) (lf 125358956118106) (lf 136902151184567) (lf 136902151184567)) (node (lf 12913288357932668928030) (lf 1103490772168654896) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3227941) (lf 7231979457584931782704) (lf 3227941) (lf 3227941))) (node (node (lf 12416393365) (lf 1117018059967332392) (lf 12416393365) (lf 12416393365)) (node (lf 6778626117) (lf 9371954907919625748556) (lf 6778626117) (lf 6778626117)) (node (lf 16040911075) (lf 138004682096720) (lf 16040911075) (lf 16040911075)) (lf 3490139)) (node (node (lf 55528894308389) (lf 8412724198492798189612) (lf 55528894308389) (lf 55528894308389)) (node (lf 13758972100) (lf 1130512367248523272) (lf 13758972100) (lf 13758972100)) (node (lf 2007267) (lf 828759097855049740) (lf 2007267) (lf 2007267)) (lf 327691))) (node (node (node (lf 13221666949) (lf 8412535036313332006936) (lf 13221666949) (lf 13221666949)) (node (lf 16040452267) (lf 7822338321638029361206) (lf 16040452267) (lf 16040452267)) (node (lf 5973385241) (lf 1103490771363348516) (lf 5973385241) (lf 5973385241)) (node (lf 17249067233) (lf 101166076264484) (lf 17249067233) (lf 17249067233))) (node (node (lf 5436088337) (lf 918834384642424872) (lf 5436088337) (lf 5436088337)) (node (lf 69823216672799) (lf 139653412798566) (lf 69823216672799) (lf 69823216672799)) (node (lf 9371954918371161129118) (lf 12349038672) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3522861) (lf 999903583229689918) (lf 3522861) (lf 3522861))) (node (node (lf 14698143899) (lf 1144008871808237612) (lf 14698143899) (lf 14698143899)) (node (lf 1026937276964839556) (lf 1026937270387376212) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 61030211084331) (lf 738665111048454152) (lf 61030211084331) (lf 61030211084331)) (lf 3359079)) (node (node (lf 88859811120685952419553286) (lf 1026920777309929524) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14966972619) (lf 1130493675819008012) (lf 14966972619) (lf 14966972619)) (node (lf 958549) (lf 882806691967041556) (lf 958549) (lf 958549)) (lf 125351036878859))) (node (node (node (lf 106507) (lf 9371810764144247308312) (lf 106507) (lf 106507)) (node (lf 12953460909) (lf 1008906379203444790) (lf 12953460909) (lf 12953460909)) (node (lf 1117015867454554264) (lf 138001058676774) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3449251) (lf 828759099599880230) (lf 3449251) (lf 3449251))) (node (node (lf 1269907) (lf 16643981352) (lf 1269907) (lf 1269907)) (node (lf 1581121) (lf 8412697187890150195264) (lf 1581121) (lf 1581121)) (node (lf 17181712606) (lf 1071961173174108222) (lf 17181712606) (lf 17181712606)) (node (lf 3522871) (lf 122058139484240) (lf 3522871) (lf 3522871))) (node (node (lf 4228112411) (lf 126455380754476) (lf 4228112411) (lf 4228112411)) (node (lf 5973352457) (lf 1144037459111002208) (lf 5973352457) (lf 5973352457)) (node (lf 1957999) (lf 882780299124572168) (lf 1957999) (lf 1957999)) (lf 3506547)) (node (node (lf 10994466657705893576714) (lf 981890277923356724) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14295916739) (lf 137998641659924) (lf 14295916739) (lf 14295916739)) (node (lf 2089207) (lf 7453250302382673575962) (lf 2089207) (lf 2089207)) (lf 15033524320)))) (node (node (node (node (lf 1204357) (lf 1144039658134208523) (lf 1204357) (lf 1204357)) (node (lf 11068532857727317475340) (lf 1035947767908483124) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 119311307530437) (lf 1130525562596212762) (lf 119311307530437) (lf 119311307530437)) (node (lf 1007707) (lf 855780690384781344) (lf 1007707) (lf 1007707))) (node (node (lf 7527046280383705464964) (lf 1143997876692402200) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11437512784544503578662) (lf 126457528238156) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1126020317460381850) (lf 1130514568553513002) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3227925) (lf 909828291207708714) (lf 3227925) (lf 3227925))) (node (node (lf 1302675) (lf 1026940568519524392) (lf 1302675) (lf 1302675)) (node (lf 13624713411) (lf 8486457149184428113996) (lf 13624713411) (lf 13624713411)) (node (lf 13134604257418382180388) (lf 1130534361642156102) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3260753) (lf 8191327255104513048646) (lf 3260753) (lf 3260753))) (node (node (lf 12013838499) (lf 8043735273822407524396) (lf 12013838499) (lf 12013838499)) (node (lf 44535388921925) (lf 1103472077786349576) (lf 44535388921925) (lf 44535388921925)) (node (lf 974947) (lf 8191020978444014092300) (lf 974947) (lf 974947)) (lf 3408255))) (node (node (node (lf 2483134469) (lf 8486276976612030644248) (lf 2483134469) (lf 2483134469)) (node (lf 3154468903) (lf 105565330604086) (lf 3154468903) (lf 3154468903)) (node (lf 14967005383) (lf 134705073340448) (lf 14967005383) (lf 14967005383)) (node (lf 14093884496544902529086) (lf 1071975465952673824) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1695903) (lf 426024) (lf 1695903) (lf 1695903)) (node (lf 136352328261814) (lf 139652607492186) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101321423) (lf 138000521101360) (lf 15101321423) (lf 15101321423)) (node (lf 3309863) (lf 882802289357127728) (lf 3309863) (lf 3309863))) (node (node (lf 14564139161) (lf 1144050653250650152) (lf 14564139161) (lf 14564139161)) (node (lf 117111747289283) (lf 1117004865827848268) (lf 117111747289283) (lf 117111747289283)) (node (lf 16040911047) (lf 5460866824533992112136) (lf 16040911047) (lf 16040911047)) (lf 3375457)) (node (node (lf 125905692565667) (lf 1026915280154820652) (lf 125905692565667) (lf 125905692565667)) (node (lf 1695823) (lf 1103500665089097736) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 101164465651724) (lf 2023651) (lf 2023651)) (lf 126450682626059))) (node (node (node (lf 319495) (lf 112160387203096) (lf 319495) (lf 319495)) (node (lf 8781505959783715651750) (lf 9150503894947532996662) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526963769369) (lf 90168208523300) (lf 66526963769369) (lf 66526963769369)) (node (lf 17249018049) (lf 7305766427282834440228) (lf 17249018049) (lf 17249018049))) (node (node (lf 11879456905) (lf 1026920777309929512) (lf 11879456905) (lf 11879456905)) (node (lf 106115691372703) (lf 7822338327135587500096) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690018385) (lf 134705074077790) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260721) (lf 972885284000301124) (lf 3260721) (lf 3260721))) (node (node (lf 12684845205) (lf 8043600165833586163756) (lf 12684845205) (lf 12684845205)) (node (lf 15503777987) (lf 9372062998708729348180) (lf 15503777987) (lf 15503777987)) (node (lf 61030076604459) (lf 792708306576998408) (lf 61030076604459) (lf 61030076604459)) (lf 3539303)) (node (node (lf 100067236438178) (lf 12885426228) (lf 100067236438178) (lf 100067236438178)) (node (lf 16040845519) (lf 134702523580428) (lf 16040845519) (lf 16040845519)) (node (lf 2007253) (lf 999900282278887444) (lf 2007253) (lf 2007253)) (lf 139646432870411))) (node (node (node (lf 1155211) (lf 8486421091800106762264) (lf 1155211) (lf 1155211)) (node (lf 1466419) (lf 9371972910223507357750) (lf 1466419) (lf 1466419)) (node (lf 51133398278219) (lf 1130512369261789222) (lf 51133398278219) (lf 51133398278219)) (node (lf 3178761) (lf 891813892429758502) (lf 3178761) (lf 3178761))) (node (node (lf 46732801122323) (lf 1026926274868150312) (lf 46732801122323) (lf 46732801122323)) (node (lf 175926222913568) (lf 8412724209487914467392) (lf 175926222913568) (lf 175926222913568)) (node (lf 7181475939) (lf 1103492972534120516) (lf 7181475939) (lf 7181475939)) (node (lf 3375425) (lf 1071978769453793374) (lf 3375425) (lf 3375425))) (node (node (lf 12819095707) (lf 7527136367765052981292) (lf 12819095707) (lf 12819095707)) (node (lf 58829979623499) (lf 1144040757645885542) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438291503) (lf 972852292208951304) (lf 69826438291503) (lf 69826438291503)) (lf 3424633)) (node (node (lf 96218878664867) (lf 1144019866924613684) (lf 96218878664867) (lf 96218878664867)) (node (lf 1728659) (lf 137998642053140) (lf 1728659) (lf 1728659)) (node (lf 2023607) (lf 7305703371390492999706) (lf 2023607) (lf 2023607)) (lf 15436177510)))) (node (node (node (node (lf 1335435) (lf 10200875032) (lf 1335435) (lf 1335435)) (node (lf 95119232770189) (lf 1026943867054456884) (lf 95119232770189) (lf 95119232770189)) (node (lf 1098997070630109380) (lf 137999849668640) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 893021) (lf 12348686368) (lf 893021) (lf 893021))) (node (node (lf 647185) (lf 11543085096) (lf 647185) (lf 647185)) (node (lf 12416639155) (lf 119860995244116) (lf 12416639155) (lf 12416639155)) (node (lf 6241869901) (lf 972870986255499306) (lf 6241869901) (lf 6241869901)) (node (lf 3522841) (lf 1071957877793341482) (lf 3522841) (lf 3522841))) (node (node (lf 1253401) (lf 1144034160575987752) (lf 1253401) (lf 1253401)) (node (lf 14161600707) (lf 8265123241897275113548) (lf 14161600707) (lf 14161600707)) (node (lf 1099004218327990436) (lf 1130534361910591562) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3391829)) (node (node (lf 15235080355) (lf 9150539918246993887276) (lf 15235080355) (lf 15235080355)) (node (lf 42336231399437) (lf 1103478674856214536) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007699) (lf 101164465258508) (lf 1007699) (lf 1007699)) (lf 3539327))) (node (node (node (lf 9463472261) (lf 954846689523826712) (lf 9463472261) (lf 9463472261)) (node (lf 7449468967) (lf 123157516910646) (lf 7449468967) (lf 7449468967)) (node (lf 2023647) (lf 1130496975964553252) (lf 2023647) (lf 2023647)) (node (lf 140203773386943) (lf 7969759141945038684196) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1140957193) (lf 119852807651368) (lf 1140957193) (lf 1140957193)) (node (lf 12953559213) (lf 136354475212896) (lf 12953559213) (lf 12953559213)) (node (lf 140202833862815) (lf 134702926594110) (lf 140202833862815) (lf 140202833862815)) (node (lf 3522857) (lf 7969903263730184568880) (lf 3522857) (lf 3522857))) (node (node (lf 119309428007049) (lf 918828887084269612) (lf 119309428007049) (lf 119309428007049)) (node (lf 117111747289221) (lf 8486484175180238897236) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407143297191) (lf 101164196823048) (lf 131407143297191) (lf 131407143297191)) (lf 3514795)) (node (node (lf 1026915284114751620) (lf 9150620983040286703660) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449747535) (lf 1130534357481406472) (lf 7449747535) (lf 7449747535)) (node (lf 2056403) (lf 7453340366678639755276) (lf 2056403) (lf 2056403)) (lf 11543085063))) (node (node (node (lf 79790579942186610048679940) (lf 125354526933016) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 91880723694654925561987088) (lf 954863183674900534) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14564368537) (lf 1103503965503078436) (lf 14564368537) (lf 14564368537)) (node (lf 3187075) (lf 882795692287361060) (lf 3187075) (lf 3187075))) (node (node (lf 3422724115) (lf 12885426216) (lf 3422724115) (lf 3422724115)) (node (lf 140200551833775) (lf 918839884214009920) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332555735073) (lf 138004682702958) (lf 53332555735073) (lf 53332555735073)) (node (lf 3424565) (lf 108863999836230) (lf 3424565) (lf 3424565))) (node (node (lf 12617728148) (lf 9150404810258172526636) (lf 12617728148) (lf 12617728148)) (node (lf 5973270597) (lf 9150621008329054142554) (lf 5973270597) (lf 5973270597)) (node (lf 109412288167125515646877738) (lf 909828288926007304) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3457387)) (node (node (lf 26940786663461) (lf 15033172020) (lf 26940786663461) (lf 26940786663461)) (node (lf 6510223377) (lf 1130512367516958732) (lf 6510223377) (lf 6510223377)) (node (lf 8121147447) (lf 855765298430066708) (lf 8121147447) (lf 8121147447)) (lf 1116992772475125814))) (node (node (node (lf 1155085) (lf 8412670144302153367576) (lf 1155085) (lf 1155085)) (node (lf 12282388643) (lf 116561118134336) (lf 12282388643) (lf 12282388643)) (node (lf 52232909840411) (lf 137999850012710) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178765) (lf 999900283486847014) (lf 3178765) (lf 3178765))) (node (node (lf 10182981059645284720644) (lf 981896874993221672) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1153027620231151800) (lf 9371954901322555981888) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15369789635) (lf 1103503967650562116) (lf 15369789635) (lf 15369789635)) (node (lf 3547567) (lf 891817185193279550) (lf 3547567) (lf 3547567))) (node (node (lf 14966841503) (lf 8412580083304722071596) (lf 14966841503) (lf 14966841503)) (node (lf 99740291179273090748661770) (lf 138000521404464) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911055) (lf 666609712812425228) (lf 16040911055) (lf 16040911055)) (lf 3539321)) (node (node (lf 94569476931722) (lf 1026932871938015284) (lf 94569476931722) (lf 94569476931722)) (node (lf 48933972369429) (lf 1130493676758532122) (lf 48933972369429) (lf 48933972369429)) (node (lf 1693419988264583256) (lf 909828290133966874) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 16643981323))))) (node (node (node (node (node (lf 286727) (lf 981896878281670732) (lf 286727) (lf 286727)) (node (lf 59926672416811) (lf 1008922871206674484) (lf 59926672416811) (lf 59926672416811)) (node (lf 51133264076821) (lf 138001058578458) (lf 51133264076821) (lf 51133264076821)) (node (lf 17249018041) (lf 7453340374375221149722) (lf 17249018041) (lf 17249018041))) (node (node (lf 9731940485) (lf 8486511163792654336024) (lf 9731940485) (lf 9731940485)) (node (lf 1387172460461703188) (lf 12885770304) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 104576584816600607743361050) (lf 101166479269930) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162383) (lf 7969849215037097885734) (lf 3162383) (lf 3162383))) (node (node (lf 14295408773) (lf 1144026463994478632) (lf 14295408773) (lf 14295408773)) (node (lf 4765294659) (lf 9371981922920320254016) (lf 4765294659) (lf 4765294659)) (node (lf 55531981545509) (lf 134703462613062) (lf 55531981545509) (lf 55531981545509)) (node (lf 3195211) (lf 891820483728162884) (lf 3195211) (lf 3195211))) (node (node (lf 87046201075363972919787536) (lf 7822338316140471222316) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 120410416439491) (lf 138004682154094) (lf 120410416439491) (lf 120410416439491)) (node (lf 2105583) (lf 828743704692031500) (lf 2105583) (lf 2105583)) (lf 3416479))) (node (node (node (lf 873787397950750852) (lf 1143997876691861528) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 846771849111306380) (lf 1117018059967332404) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1777875) (lf 138001460477984) (lf 1777875) (lf 1777875)) (node (lf 2105533) (lf 104458973855776) (lf 2105533) (lf 2105533))) (node (node (lf 1302673) (lf 1008900880973791272) (lf 1302673) (lf 1302673)) (node (lf 16577454263) (lf 136353669906516) (lf 16577454263) (lf 16577454263)) (node (lf 69825498701915) (lf 1130507971886301232) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211553) (lf 972878686393663536) (lf 3211553) (lf 3211553))) (node (node (lf 1261056276323049492) (lf 1144037459110920232) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 1613893) (lf 8412724216084984234060) (lf 1613893) (lf 1613893)) (node (lf 13208400242012121219142) (lf 138003608223824) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3391835)) (node (node (lf 55528894275619) (lf 981879283881033772) (lf 55528894275619) (lf 55528894275619)) (node (lf 100344827939107644646129676) (lf 1103489669972656136) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 111830139851395718072385586) (lf 7010528436916257636364) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 94560953106443))) (node (node (node (lf 11074117765) (lf 7527091320773662916632) (lf 11074117765) (lf 11074117765)) (node (lf 16040468655) (lf 139650191573046) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769429) (lf 855774097408770084) (lf 66526963769429) (lf 66526963769429)) (node (lf 9408965512754617893054) (lf 855785095276511268) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 3288473609) (lf 136347495333928) (lf 3288473609) (lf 3288473609)) (node (lf 69823350956079) (lf 139653278580836) (lf 69823350956079) (lf 69823350956079)) (node (lf 140202699612319) (lf 138002266783818) (lf 140202699612319) (lf 140202699612319)) (node (lf 3309867) (lf 909831590682116158) (lf 3309867) (lf 3309867))) (node (node (lf 1270064574955216906) (lf 1035922479140732972) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 1026932878448541828) (lf 1008922871877861460) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2040037) (lf 828752500516749320) (lf 2040037) (lf 2040037)) (lf 3457381)) (node (node (lf 56628540153895) (lf 12214255668) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449731143) (lf 1130488178260787212) (lf 7449731143) (lf 7449731143)) (node (lf 9224480056518695862450) (lf 7010510426915794632724) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1116987274916986924))) (node (node (node (lf 10201727113) (lf 8412580072309605793816) (lf 10201727113) (lf 10201727113)) (node (lf 11879702701) (lf 9371927874227233570870) (lf 11879702701) (lf 11879702701)) (node (lf 123709622493337) (lf 1103478676869480486) (lf 123709622493337) (lf 123709622493337)) (node (lf 3285391) (lf 8781623046772594769956) (lf 3285391) (lf 3285391))) (node (node (lf 10403094675) (lf 15301640232) (lf 10403094675) (lf 10403094675)) (node (lf 1144019871287591070) (lf 9150539929242110165056) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 140752589668568) (lf 104461859684414) (lf 140752589668568) (lf 140752589668568)) (node (lf 3408183) (lf 972888582535184458) (lf 3408183) (lf 3408183))) (node (node (lf 2214846491) (lf 119858310889516) (lf 2214846491) (lf 2214846491)) (node (lf 5973352517) (lf 9371972933313251541088) (lf 5973352517) (lf 5973352517)) (node (lf 7315693645) (lf 855758701360300040) (lf 7315693645) (lf 7315693645)) (lf 3482023)) (node (node (lf 1333088032240467976) (lf 17046683700) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 12470404363979179180050) (lf 1103512759985618956) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 2040055) (lf 828753601236353050) (lf 2040055) (lf 2040055)) (lf 14228217940)))) (node (node (node (node (lf 548899) (lf 1144030862041055243) (lf 548899) (lf 548899)) (node (lf 59926672416805) (lf 1144030862041055284) (lf 59926672416805) (lf 59926672416805)) (node (lf 102762974708232082422267924) (lf 1130514567479771162) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056315) (lf 101166478606368) (lf 2056315) (lf 2056315))) (node (node (lf 11610988677) (lf 9371972893730832941080) (lf 11610988677) (lf 11610988677)) (node (lf 34638307680295) (lf 119860458373196) (lf 34638307680295) (lf 34638307680295)) (node (lf 1126021967331868874) (lf 1103489672254357546) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3293455) (lf 7453277332776530870314) (lf 3293455) (lf 3293455))) (node (node (lf 12282224793) (lf 116555346772008) (lf 12282224793) (lf 12282224793)) (node (lf 5570617411) (lf 8043735291414593568844) (lf 5570617411) (lf 5570617411)) (node (lf 13134568224772871192612) (lf 1130522267014070342) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3457357) (lf 8191327254005001420868) (lf 3457357) (lf 3457357))) (node (node (lf 2886000675) (lf 918828889097732140) (lf 2886000675) (lf 2886000675)) (node (lf 981896882577490058) (lf 1130488177992351752) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 17181819056) (lf 7453151215494289850380) (lf 17181819056) (lf 17181819056)) (lf 3539325))) (node (node (node (lf 2483101701) (lf 7822194189957278826520) (lf 2483101701) (lf 2483101701)) (node (lf 3288719399) (lf 136347495776308) (lf 3288719399) (lf 3288719399)) (node (lf 16577667271) (lf 16442327072) (lf 16577667271) (lf 16577667271)) (node (lf 69826975096895) (lf 972886377069330464) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1433739) (lf 1116987273641295912) (lf 1433739) (lf 1433739)) (node (lf 136901614297241) (lf 126458467762266) (lf 136901614297241) (lf 136901614297241)) (node (lf 12913288357382577569822) (lf 1130512369932877872) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3162407) (lf 7305766433879904206896) (lf 3162407) (lf 3162407))) (node (node (lf 14563877013) (lf 1144039658134208552) (lf 14563877013) (lf 14563877013)) (node (lf 6778691653) (lf 1026932872340865100) (lf 6778691653) (lf 6778691653)) (node (lf 15504007367) (lf 1103503968992739416) (lf 15504007367) (lf 15504007367)) (lf 3162463)) (node (node (lf 55528894341157) (lf 1008900881645305900) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758972044) (lf 1130514566271811592) (lf 13758972044) (lf 13758972044)) (node (lf 2007251) (lf 7969786150348663422988) (lf 2007251) (lf 2007251)) (lf 1138728))) (node (node (node (lf 13221798021) (lf 819738702179123224) (lf 13221798021) (lf 13221798021)) (node (lf 12819226791) (lf 8265060179407863906358) (lf 12819226791) (lf 12819226791)) (node (lf 66526426865689) (lf 1130512369127571492) (lf 66526426865689) (lf 66526426865689)) (node (lf 17249067201) (lf 972878685588357156) (lf 17249067201) (lf 17249067201))) (node (node (lf 5436219409) (lf 954863182198259752) (lf 5436219409) (lf 5436219409)) (node (lf 11732417495893667069982) (lf 16643981418) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1843297) (lf 16845832272) (lf 1843297) (lf 1843297)) (node (lf 3178801) (lf 1071961177267748926) (lf 3178801) (lf 3178801))) (node (node (lf 14698111123) (lf 100067101294636) (lf 14698111123) (lf 14698111123)) (node (lf 1630279) (lf 9150611997831264501844) (lf 1630279) (lf 1630279)) (node (lf 59930565173323) (lf 7969732104954111623176) (lf 59930565173323) (lf 59930565173323)) (lf 3408231)) (node (node (lf 88859811120685952352403462) (lf 1035927976698888244) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040714443) (lf 1103473177566429196) (lf 16040714443) (lf 16040714443)) (node (lf 958517) (lf 891813891221798932) (lf 958517) (lf 958517)) (lf 125353654517812))) (node (node (node (lf 221195) (lf 7822338305145354944536) (lf 221195) (lf 221195)) (node (lf 11879686289) (lf 9150593966940080570422) (lf 11879686289) (lf 11879686289)) (node (lf 1794139) (lf 1130507971215212582) (lf 1794139) (lf 1794139)) (node (lf 3514795) (lf 7969786164642314584102) (lf 3514795) (lf 3514795))) (node (node (lf 1466515) (lf 17046683688) (lf 1466515) (lf 1466515)) (node (lf 35738356162593) (lf 8486484164185122619456) (lf 35738356162593) (lf 35738356162593)) (node (lf 17181712600) (lf 1130534361105285182) (lf 17181712600) (lf 17181712600)) (node (lf 3211583) (lf 130854232637520) (lf 3211583) (lf 3211583))) (node (node (lf 6375596059) (lf 11543593004) (lf 6375596059) (lf 6375596059)) (node (lf 1477229061658427460) (lf 9372063005305799114848) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 69826438324327) (lf 7969876220142187741192) (lf 69826438324327) (lf 69826438324327)) (lf 3252619)) (node (node (lf 90068884478223274941366282) (lf 1026926274868150324) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916691) (lf 1130496974890811412) (lf 14295916691) (lf 14295916691)) (node (lf 17114783927) (lf 765696604417376282) (lf 17114783927) (lf 17114783927)) (lf 15301640203)))) (node (node (node (node (lf 1335429) (lf 139646433312779) (lf 1335429) (lf 1335429)) (node (lf 11068532859376786243596) (lf 119853881704500) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 119311307530389) (lf 1130534358689366042) (lf 119311307530389) (lf 119311307530389)) (node (lf 2089211) (lf 104465953177632) (lf 2089211) (lf 2089211))) (node (node (lf 139271) (lf 9372062965723380514840) (lf 139271) (lf 139271)) (node (lf 1396180759832092722) (lf 13691076684) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 9224371956382669815962) (lf 134701583564842) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277077) (lf 101166478917674) (lf 3277077) (lf 3277077))) (node (node (lf 1499283) (lf 1035947767908483112) (lf 1499283) (lf 1499283)) (node (lf 14161584323) (lf 954875278302806092) (lf 14161584323) (lf 14161584323)) (node (lf 15369789637) (lf 134703731048522) (lf 15369789637) (lf 15369789637)) (node (lf 3342673) (lf 999917870841004112) (lf 3342673) (lf 3342673))) (node (node (lf 15235063971) (lf 8265096202707324796972) (lf 15235063971) (lf 15235063971)) (node (lf 51132727140427) (lf 1130493675550572552) (lf 51132727140427) (lf 51132727140427)) (node (lf 974931) (lf 8781316788803793485836) (lf 974931) (lf 974931)) (lf 3441023))) (node (node (node (lf 2483200005) (lf 819738698689445912) (lf 2483200005) (lf 2483200005)) (node (lf 4228243499) (lf 112162400469046) (lf 4228243499) (lf 4228243499)) (node (lf 1728711) (lf 138003608223776) (lf 1728711) (lf 1728711)) (node (lf 14093884496544902398014) (lf 828753601907441700) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1695919) (lf 105557411659816) (lf 1695919) (lf 1695919)) (node (lf 136351858475160) (lf 125359358771296) (lf 136351858475160) (lf 136351858475160)) (node (lf 17114603743) (lf 1103500667773452336) (lf 17114603743) (lf 17114603743)) (node (lf 3408169) (lf 7453376415266868084784) (lf 3408169) (lf 3408169))) (node (node (lf 101715094446217) (lf 819749693805723692) (lf 101715094446217) (lf 101715094446217)) (node (lf 125907840311491) (lf 1144026463994724428) (lf 125907840311491) (lf 125907840311491)) (node (lf 16040911015) (lf 828739306377019400) (lf 16040911015) (lf 16040911015)) (lf 3408225)) (node (node (lf 125905692565637) (lf 9150611975841031946284) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436465227) (lf 1130522262853320712) (lf 5436465227) (lf 5436465227)) (node (lf 2023635) (lf 1071957875780075532) (lf 2023635) (lf 2023635)) (lf 136348770959400))) (node (node (node (lf 581639) (lf 116558433779736) (lf 581639) (lf 581639)) (node (lf 1450033) (lf 8265096208204882935862) (lf 1450033) (lf 1450033)) (node (lf 8120901657) (lf 137999715794980) (lf 8120901657) (lf 8120901657)) (node (lf 2105569) (lf 855774094523088932) (lf 2105569) (lf 2105569))) (node (node (lf 96766755176584) (lf 1035927976698888232) (lf 96766755176584) (lf 96766755176584)) (node (lf 140200686117047) (lf 8043699256020504772672) (lf 140200686117047) (lf 140200686117047)) (node (lf 53332690018337) (lf 138003608961118) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309873) (lf 999906881764573252) (lf 3309873) (lf 3309873))) (node (node (lf 12684845197) (lf 8264961094718503436332) (lf 12684845197) (lf 12684845197)) (node (lf 15503843527) (lf 1008926170412744794) (lf 15503843527) (lf 15503843527)) (node (lf 58830516477995) (lf 855785093397463048) (lf 58830516477995) (lf 58830516477995)) (lf 3359083)) (node (node (lf 126455515504802) (lf 13690830900) (lf 126455515504802) (lf 126455515504802)) (node (lf 1071978770998051014) (lf 1130507969470382092) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2023543) (lf 1071957876316946452) (lf 2023543) (lf 2023543)) (lf 12214255627))) (node (node (node (lf 1269899) (lf 918817893981454360) (lf 1269899) (lf 1269899)) (node (lf 3691421747) (lf 1035927976967716918) (lf 3691421747) (lf 3691421747)) (node (lf 51133398212635) (lf 1130514568285077542) (lf 51133398212635) (lf 51133398212635)) (node (lf 3211529) (lf 909828290939273254) (lf 3211529) (lf 3211529))) (node (node (lf 46732801155093) (lf 1035933474257109032) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115691421873) (lf 8486511185782886891584) (lf 106115691421873) (lf 106115691421873)) (node (lf 6778806339) (lf 134703328395332) (lf 6778806339) (lf 6778806339)) (node (lf 3408193) (lf 7305793463174249873470) (lf 3408193) (lf 3408193))) (node (node (lf 14966579355) (lf 7822284272944942678060) (lf 14966579355) (lf 14966579355)) (node (lf 58829979639883) (lf 1144050653250650218) (lf 58829979639883) (lf 58829979639883)) (node (lf 13503516619794991923246) (lf 8191327221019652587528) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3449251)) (node (node (lf 783720904639398026) (lf 954875276826345524) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14698569923) (lf 1130534358286712852) (lf 14698569923) (lf 14698569923)) (node (lf 2039929) (lf 7969786158045244817434) (lf 2039929) (lf 2039929)) (lf 868359)))) (node (node (node (node (lf 1597579) (lf 864774695634141208) (lf 1597579) (lf 1597579)) (node (lf 97318390243469) (lf 1035951066443415604) (lf 97318390243469) (lf 97318390243469)) (node (lf 1098997070630109332) (lf 138000118136864) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1711434936395595868) (lf 118759604551712) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 385055) (lf 864785690750451752) (lf 385055) (lf 385055)) (node (lf 105015777091751) (lf 123159530176596) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510321749) (lf 1130522265135022122) (lf 6510321749) (lf 6510321749)) (node (lf 3162395) (lf 7969849217236121141290) (lf 3162395) (lf 3162395))) (node (node (lf 18143619751945) (lf 1026943867054456872) (lf 18143619751945) (lf 18143619751945)) (node (lf 15235342531) (lf 8412697194487219961932) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 134704670638160) (lf 1892455) (lf 1892455)) (lf 3424597)) (node (node (lf 12013887651) (lf 9371900847131911159852) (lf 12013887651) (lf 12013887651)) (node (lf 51132458688525) (lf 1130500272620437512) (lf 51132458688525) (lf 51132458688525)) (node (lf 1007667) (lf 828752500785184780) (lf 1007667) (lf 1007667)) (lf 10200743947))) (node (node (node (lf 10000343173) (lf 1008889885857579032) (lf 10000343173) (lf 10000343173)) (node (lf 7449600047) (lf 125356540198966) (lf 7449600047) (lf 7449600047)) (node (lf 2023623) (lf 1130500274499485732) (lf 2023623) (lf 2023623)) (node (lf 9445881521099734106334) (lf 828759099465662500) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 2214731789) (lf 123151745187880) (lf 2214731789) (lf 2214731789)) (node (lf 1581245) (lf 139653010145376) (lf 1581245) (lf 1581245)) (node (lf 14967070927) (lf 138001461477438) (lf 14967070927) (lf 14967070927)) (node (lf 3162411) (lf 8191327243009885143088) (lf 3162411) (lf 3162411))) (node (node (lf 972878684850651272) (lf 954857684640104492) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 125907840311429) (lf 981901274113589332) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076870067985174806694) (lf 891787497707929608) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539297)) (node (node (lf 125355399856260) (lf 9371981911925203976236) (lf 125355399856260) (lf 125355399856260)) (node (lf 5302214727) (lf 666609718516678668) (lf 5302214727) (lf 5302214727)) (node (lf 2056371) (lf 855760900383555596) (lf 2056371) (lf 2056371)) (lf 11543085067))) (node (node (node (lf 83572548509828) (lf 126454038577176) (lf 83572548509828) (lf 83572548509828)) (node (lf 11215841098488869093392) (lf 9150539923744552026166) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16711950553) (lf 1130525563267301412) (lf 16711950553) (lf 16711950553)) (node (lf 3195139) (lf 7969876235535350530084) (lf 3195139) (lf 3195139))) (node (node (lf 5570207763) (lf 13690830888) (lf 5570207763) (lf 5570207763)) (node (lf 140200551833759) (lf 9150503900445091135552) (lf 140200551833759) (lf 140200551833759)) (node (lf 53332287299617) (lf 1130511271360757822) (lf 53332287299617) (lf 53332287299617)) (node (lf 3473717) (lf 972886383511928902) (lf 3473717) (lf 3473717))) (node (node (lf 12617728140) (lf 9371765739143089799212) (lf 12617728140) (lf 12617728140)) (node (lf 4765294601) (lf 1117012562409242714) (lf 4765294601) (lf 4765294601)) (node (lf 109412288176132714901618730) (lf 101164197216264) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3211631)) (node (node (lf 22542605918217) (lf 15301640244) (lf 22542605918217) (lf 22542605918217)) (node (lf 12396644407632502292496) (lf 1130514566540247052) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8523800679) (lf 765696601867157530) (lf 8523800679) (lf 8523800679)) (lf 12885426187))) (node (node (node (lf 9887652990688889487364) (lf 954846691000483864) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12282388627) (lf 119859653066816) (lf 12282388627) (lf 12282388627)) (node (lf 50033349713947) (lf 1103500667102363686) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195149) (lf 1071957877524906022) (lf 3195149) (lf 3195149))) (node (node (lf 10268876947) (lf 1008918473160097832) (lf 10268876947) (lf 10268876947)) (node (lf 1153027620231151792) (lf 1026926275271098432) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15369789603) (lf 1130525565414785092) (lf 15369789603) (lf 15369789603)) (node (lf 3227975) (lf 7969885257028256448574) (lf 3227975) (lf 3227975))) (node (node (lf 53330676293657) (lf 8486367059599694495788) (lf 53330676293657) (lf 53330676293657)) (node (lf 99740291233317385855918090) (lf 138001863581764) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16040911023) (lf 6051198665889813790732) (lf 16040911023) (lf 16040911023)) (lf 3187075)) (node (node (lf 95668988559498) (lf 112157300195380) (lf 95668988559498) (lf 95668988559498)) (node (lf 51132995625029) (lf 1130494776270176282) (lf 51132995625029) (lf 51132995625029)) (node (lf 206716307144792) (lf 101165405175834) (lf 206716307144792) (lf 206716307144792)) (lf 16644137080))))) (node (node (node (node (node (lf 286731) (lf 1008918476045942860) (lf 286731) (lf 286731)) (node (lf 24741897609229) (lf 1026937269984591924) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933972254741) (lf 1130507970409906202) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303956054201) (lf 101166075904032) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 11611021453) (lf 1008889886529028120) (lf 11611021453) (lf 11611021453)) (node (lf 11363716796102272647188) (lf 136352327729216) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610245066955) (lf 138001058709546) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211535) (lf 972868784883367974) (lf 3211535) (lf 3211535))) (node (node (lf 954846693886673028) (lf 981901273039798312) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 5033730115) (lf 1116998268758081600) (lf 5033730115) (lf 5033730115)) (node (lf 59930162274341) (lf 108859906195526) (lf 59930162274341) (lf 59930162274341)) (node (lf 3293515) (lf 7969885260326791331908) (lf 3293515) (lf 3293515))) (node (node (lf 1335331) (lf 8043699245025388494892) (lf 1335331) (lf 1335331)) (node (lf 8043708269824413548682) (lf 1130480481410842632) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1958065) (lf 7010429357724455305228) (lf 1958065) (lf 1958065)) (lf 3441021))) (node (node (node (lf 1089541) (lf 774702702281457688) (lf 1089541) (lf 1089541)) (node (lf 846773498580074636) (lf 1144039658134208564) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14967054535) (lf 134703328296992) (lf 14967054535) (lf 14967054535)) (node (lf 2007229) (lf 972881979022753824) (lf 2007229) (lf 2007229))) (node (node (lf 1433745) (lf 1026915279751708712) (lf 1433745) (lf 1433745)) (node (lf 9076653869361651925158) (lf 139652204838996) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12913153249393756454942) (lf 1103489672657010736) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244321) (lf 999900284157935664) (lf 3244321) (lf 3244321))) (node (node (lf 10330573015638421438472) (lf 1035953265466703912) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 55531042021443) (lf 1008918473831350348) (lf 55531042021443) (lf 55531042021443)) (node (lf 13208400242012121219110) (lf 134706147213392) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3440987)) (node (node (lf 29140078370853) (lf 9150566939844758159404) (lf 29140078370853) (lf 29140078370853)) (node (lf 100344827939109294114897932) (lf 1130511267736879112) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2023669) (lf 7453250294686092181516) (lf 2023669) (lf 2023669)) (lf 94567328481320))) (node (node (node (lf 13221601413) (lf 7822239225953552613400) (lf 13221601413) (lf 13221601413)) (node (lf 11745452199) (lf 8043645207327418089526) (lf 11745452199) (lf 11745452199)) (node (lf 53332287332377) (lf 1130507971080994852) (lf 53332287332377) (lf 53332287332377)) (node (lf 17249067257) (lf 882806693040783396) (lf 17249067257) (lf 17249067257))) (node (node (lf 5435957257) (lf 139646432870440) (lf 5435957257) (lf 5435957257)) (node (lf 69823350956063) (lf 15435907174) (lf 69823350956063) (lf 69823350956063)) (node (lf 17114587343) (lf 12348989520) (lf 17114587343) (lf 17114587343)) (node (lf 3391789) (lf 104465953325118) (lf 3391789) (lf 3391789))) (node (node (lf 10404368998033136959498) (lf 94565113954348) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1026937276495052932) (lf 9150593983432754987092) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16644882660) (lf 7231862342004387381256) (lf 16644882660) (lf 16644882660)) (lf 3506533)) (node (node (lf 88858040197222780681601030) (lf 954863182198259764) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449862223) (lf 137998104789004) (lf 7449862223) (lf 7449862223)) (node (lf 991349) (lf 7010555462912068419604) (lf 991349) (lf 991349)) (lf 425995))) (node (node (node (lf 83572548509828) (lf 864774698452910104) (lf 83572548509828) (lf 83572548509828)) (node (lf 12953460911) (lf 8412724203990356328502) (lf 12953460911) (lf 12953460911)) (node (lf 136903762026649) (lf 1130500274633703462) (lf 136903762026649) (lf 136903762026649)) (node (lf 3293443) (lf 6494019617145101828134) (lf 3293443) (lf 3293443))) (node (node (lf 12013707411) (lf 15435874344) (lf 12013707411) (lf 12013707411)) (node (lf 9371810785588483047582) (lf 9371900858127027437632) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101313240) (lf 138001460625470) (lf 15101313240) (lf 15101313240)) (node (lf 3424567) (lf 999910180299456586) (lf 3424567) (lf 3424567))) (node (node (lf 4228128799) (lf 123156845821996) (lf 4228128799) (lf 4228128799)) (node (lf 5436383241) (lf 9150621011627589025888) (lf 5436383241) (lf 5436383241)) (node (lf 7315693613) (lf 7969849198544423469064) (lf 7315693613) (lf 7315693613)) (lf 3359091)) (node (node (lf 1333091880732491784) (lf 918839882200645684) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1745107) (lf 1130534357749841932) (lf 1745107) (lf 1745107)) (node (lf 16712130743) (lf 6494019610548032061466) (lf 16712130743) (lf 16712130743)) (lf 14630469643)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008926172627337306) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068262641749675245580) (lf 1008926169741606964) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 102762974726246480931749908) (lf 137999044706330) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1040507) (lf 972870983906312224) (lf 1040507) (lf 1040507))) (node (node (lf 13758472325) (lf 9150620972045170425880) (lf 13758472325) (lf 13758472325)) (node (lf 65425170161703) (lf 123158993305676) (lf 65425170161703) (lf 65425170161703)) (node (lf 1126021967331868826) (lf 1130511270018580522) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3326223) (lf 7969786166841337839658) (lf 3326223) (lf 3326223))) (node (node (lf 1302681) (lf 1144030862041055272) (lf 1302681) (lf 1302681)) (node (lf 6644359235) (lf 8265096220299510841420) (lf 6644359235) (lf 6644359235)) (node (lf 13134604253569890156580) (lf 1103503967784779846) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3490125) (lf 8781623064364780814404) (lf 3490125) (lf 3490125))) (node (node (lf 11208532131) (lf 9150503889449974857772) (lf 11208532131) (lf 11208532131)) (node (lf 981897982089117834) (lf 134699301470216) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 958547) (lf 666609716033650700) (lf 958547) (lf 958547)) (lf 3359103))) (node (node (node (lf 4630585349) (lf 8043555118842196099096) (lf 4630585349) (lf 4630585349)) (node (lf 4228259887) (lf 139646433312820) (lf 4228259887) (lf 4228259887)) (node (lf 1777863) (lf 16844980256) (lf 1777863) (lf 1777863)) (node (lf 69826438225983) (lf 118753162035232) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1695883) (lf 1144008871808172072) (lf 1695883) (lf 1695883)) (node (lf 136902151184537) (lf 14630600794) (lf 136902151184537) (lf 136902151184537)) (node (lf 15101321435) (lf 1130514568956166192) (lf 15101321435) (lf 15101321435)) (node (lf 3211559) (lf 855780691592855600) (lf 3211559) (lf 3211559))) (node (node (lf 12416393353) (lf 1144040757645852712) (lf 12416393353) (lf 12416393353)) (node (lf 55531042086981) (lf 9150611993433217990732) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007335) (lf 1130534362850115672) (lf 15504007335) (lf 15504007335)) (lf 3277151)) (node (node (lf 55528894275589) (lf 9150593961442522431532) (lf 55528894275589) (lf 55528894275589)) (node (lf 112713499443340) (lf 134699301863432) (lf 112713499443340) (lf 112713499443340)) (node (lf 2007219) (lf 855785093665898508) (lf 2007219) (lf 2007219)) (lf 125353654517800))) (node (node (node (lf 7231862348606289805445) (lf 9150404799263056248856) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16040452263) (lf 8412634131997808754742) (lf 16040452263) (lf 16040452263)) (node (lf 8120967257) (lf 1130514568150859812) (lf 8120967257) (lf 8120967257)) (node (lf 2105593) (lf 999900283352629284) (lf 2105593) (lf 2105593))) (node (node (lf 9731940489) (lf 981884780365135912) (lf 9731940489) (lf 9731940489)) (node (lf 11732696719620923834398) (lf 17046683754) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 53332690051161) (lf 134704671424600) (lf 53332690051161) (lf 53332690051161)) (node (lf 3211569) (lf 891820490707484740) (lf 3211569) (lf 3211569))) (node (node (lf 981871590588432522) (lf 7527091331768779194412) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 6912794691) (lf 9371972926716181774420) (lf 6912794691) (lf 6912794691)) (node (lf 59930564976683) (lf 828753600028393480) (lf 59930564976683) (lf 59930564976683)) (lf 3424615)) (node (node (lf 127005875298467) (lf 1116992771199516724) (lf 127005875298467) (lf 127005875298467)) (node (lf 14966972615) (lf 1130494775330652172) (lf 14966972615) (lf 14966972615)) (node (lf 2040053) (lf 101165002522644) (lf 2040053) (lf 2040053)) (lf 9329000500))) (node (node (node (lf 352267) (lf 8265060162915189489688) (lf 352267) (lf 352267)) (node (lf 12953460881) (lf 8486529194683838267446) (lf 12953460881) (lf 12953460881)) (node (lf 52233044189259) (lf 1103489671985922086) (lf 52233044189259) (lf 52233044189259)) (node (lf 3547567) (lf 855785095410728998) (lf 3547567) (lf 3547567))) (node (node (lf 1728659) (lf 918839882200645672) (lf 1728659) (lf 1728659)) (node (lf 175926223028272) (lf 9150566950839874437184) (lf 175926223028272) (lf 175926223028272)) (node (lf 1859683) (lf 1103490773510832196) (lf 1859683) (lf 1859683)) (node (lf 3277119) (lf 999917876880851032) (lf 3277119) (lf 3277119))) (node (node (lf 6375858207) (lf 136350985551916) (lf 6375858207) (lf 6375858207)) (node (lf 1477229061658411016) (lf 9371981942711529554020) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 61030076833871) (lf 891787498379329544) (lf 61030076833871) (lf 61030076833871)) (lf 3375481)) (node (node (lf 10994736874783114616842) (lf 1035933474257109044) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1794259) (lf 134702523645972) (lf 1794259) (lf 1794259)) (node (lf 2023655) (lf 8191120065332397817882) (lf 2023655) (lf 2023655)) (lf 15301959780)))) (node (node (node (node (lf 1597573) (lf 774702701744554008) (lf 1597573) (lf 1597573)) (node (lf 97318390292645) (lf 1117012562409111604) (lf 97318390292645) (lf 97318390292645)) (node (lf 117112149942421) (lf 134701180551200) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056411) (lf 108863999754272) (lf 2056411) (lf 2056411))) (node (node (lf 253969) (lf 94561490010152) (lf 253969) (lf 253969)) (node (lf 1396180759362289702) (lf 136353133035596) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 6510321755) (lf 93466743406634) (lf 6510321755) (lf 6510321755)) (node (lf 3408153) (lf 972878685991010346) (lf 3408153) (lf 3408153))) (node (node (lf 1499295) (lf 119853881704488) (lf 1499295) (lf 1499295)) (node (lf 15235326147) (lf 9150539935839179931724) (lf 15235326147) (lf 15235326147)) (node (lf 15369789605) (lf 138002265931850) (lf 15369789605) (lf 15369789605)) (node (lf 3277139) (lf 1071975465952673872) (lf 3277139) (lf 3277139))) (node (node (lf 11476983971) (lf 8412670155297269645356) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921869) (lf 1130494775062216712) (lf 44535388921869) (lf 44535388921869)) (node (lf 974899) (lf 6272586616372495335436) (lf 974899) (lf 974899)) (lf 3473791))) (node (node (node (lf 4630683653) (lf 10200973336) (lf 4630683653) (lf 4630683653)) (node (lf 7449468971) (lf 116560447045686) (lf 7449468971) (lf 7449468971)) (node (lf 16577716423) (lf 138004682096672) (lf 16577716423) (lf 16577716423)) (node (lf 140204310388959) (lf 7969741127546529169444) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 927837191354318986) (lf 112155286732840) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1116998273120780440) (lf 126458870415456) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15101321375) (lf 1130525564072607792) (lf 15101321375) (lf 15101321375)) (node (lf 3424553) (lf 891809488611885104) (lf 3424553) (lf 3424553))) (node (node (lf 119307280490633) (lf 11543150636) (lf 119307280490633) (lf 119307280490633)) (node (lf 125908377182403) (lf 9372062994310682837068) (lf 125908377182403) (lf 125908377182403)) (node (lf 16577781959) (lf 828743704423596040) (lf 16577781959) (lf 16577781959)) (lf 3440993)) (node (node (lf 94569074278532) (lf 9371972904725949218860) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436465223) (lf 1103503963624030216) (lf 5436465223) (lf 5436465223)) (node (lf 2023603) (lf 7231979437793722482700) (lf 2023603) (lf 2023603)) (lf 139646432772107))) (node (node (node (lf 1122313) (lf 119856968712216) (lf 1122313) (lf 1122313)) (node (lf 35737416622125) (lf 8412670160794827784246) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101272277) (lf 1103500666968145956) (lf 15101272277) (lf 15101272277)) (node (lf 2105537) (lf 7969849213937586257956) (lf 2105537) (lf 2105537))) (node (node (lf 1204243) (lf 100062672109608) (lf 1204243) (lf 1204243)) (node (lf 140200686117039) (lf 8265060184905422045248) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332689952801) (lf 134706147819630) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375413) (lf 1071964475802632260) (lf 3375413) (lf 3375413))) (node (node (lf 12684796045) (lf 8412535047308448284716) (lf 12684796045) (lf 12684796045)) (node (lf 126457663250626) (lf 9150593986731289870426) (lf 126457663250626) (lf 126457663250626)) (node (lf 109412288176133265261609034) (lf 882806691161735176) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3391851)) (node (node (lf 126456052375714) (lf 14227767348) (lf 126456052375714) (lf 126456052375714)) (node (lf 5436465229) (lf 1103489670241091596) (lf 5436465229) (lf 5436465229)) (node (lf 8523817079) (lf 7231979442191768993812) (lf 8523817079) (lf 8523817079)) (lf 12214951990))) (node (node (node (lf 1400971) (lf 9150503878454858579992) (lf 1400971) (lf 1400971)) (node (lf 3557187619) (lf 9371981917422762115126) (lf 3557187619) (lf 3557187619)) (node (lf 52232909905995) (lf 134701315129382) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227913) (lf 101166210482214) (lf 3227913) (lf 3227913))) (node (node (lf 46732801122309) (lf 105560230330408) (lf 46732801122309) (lf 46732801122309)) (node (lf 106115691389105) (lf 1008911876761583680) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181492323) (lf 138001863278660) (lf 7181492323) (lf 7181492323)) (node (lf 3440961) (lf 882809985938522174) (lf 3440961) (lf 3440961))) (node (node (lf 1564831) (lf 8043645201829859950636) (lf 1564831) (lf 1564831)) (node (lf 58829979607107) (lf 137999045009434) (lf 58829979607107) (lf 58829979607107)) (node (lf 13503584176538181550126) (lf 8781623031379431981064) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3473785)) (node (node (lf 783720904639398026) (lf 981896874993221684) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14698569875) (lf 137999044313114) (lf 14698569875) (lf 14698569875)) (node (lf 1693419988264583256) (lf 855785094605422618) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 868363)))) (node (node (node (node (lf 1335443) (lf 981868287690604568) (lf 1335443) (lf 1335443)) (node (lf 846773498580123812) (lf 123152416636980) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1098995421161226388) (lf 138000520839200) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2105595) (lf 122058139484192) (lf 2105595) (lf 2105595))) (node (node (lf 647215) (lf 918828887084204072) (lf 647215) (lf 647215)) (node (lf 12819308727) (lf 125358553464916) (lf 12819308727) (lf 12819308727)) (node (lf 6510321741) (lf 1130525563669954602) (lf 6510321741) (lf 6510321741)) (node (lf 3195163) (lf 855785096081817648) (lf 3195163) (lf 3195163))) (node (node (lf 48930482233365) (lf 1035951066443415592) (lf 48930482233365) (lf 48930482233365)) (node (lf 14161633475) (lf 981896876067078220) (lf 14161633475) (lf 14161633475)) (node (lf 61029808365607) (lf 118755510911056) (lf 61029808365607) (lf 61029808365607)) (lf 3473749)) (node (node (lf 15235113123) (lf 8265123224305089069100) (lf 15235113123) (lf 15235113123)) (node (lf 44535388872717) (lf 134702523547656) (lf 44535388872717) (lf 44535388872717)) (node (lf 811091) (lf 7969732107153134878732) (lf 811091) (lf 811091)) (lf 10201686040))) (node (node (node (lf 11074084997) (lf 1026904284635496472) (lf 11074084997) (lf 11074084997)) (node (lf 11879702699) (lf 126456051843126) (lf 11879702699) (lf 11879702699)) (node (lf 1108007568621060294) (lf 134702523777060) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 9445881521099734106302) (lf 7305703376888051138596) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 3288473613) (lf 125351036878888) (lf 3288473613) (lf 3288473613)) (node (lf 1548461) (lf 126459138850916) (lf 1548461) (lf 1548461)) (node (lf 17114587355) (lf 134703329247300) (lf 17114587355) (lf 17114587355)) (node (lf 3195179) (lf 8781623053369664536624) (lf 3195179) (lf 3195179))) (node (node (lf 1269787) (lf 981879282806980652) (lf 1269787) (lf 1269787)) (node (lf 125908377182341) (lf 9150566961834990714964) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892581) (lf 74772159660040) (lf 1892581) (lf 1892581)) (lf 3375461)) (node (node (lf 1026915284114751620) (lf 1116987273641803820) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989323) (lf 1103463281961631756) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 7969849200743446724620) (lf 1859795) (lf 1859795)) (lf 11543863340))) (node (node (node (lf 83572548509828) (lf 10201415704) (lf 83572548509828) (lf 83572548509828)) (node (lf 11215908654132681342992) (lf 8265123229802647207990) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101272217) (lf 1103512761596231716) (lf 15101272217) (lf 15101272217)) (node (lf 3227907) (lf 891802891542118436) (lf 3227907) (lf 3227907))) (node (node (lf 3422773267) (lf 14227767336) (lf 3422773267) (lf 3422773267)) (node (lf 864796144030826654) (lf 8043735284817523802176) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 12986944728738600517712) (lf 1103490773108179006) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3506485) (lf 999907981276201030) (lf 3506485) (lf 3506485))) (node (node (lf 103364428988556) (lf 105564659515436) (lf 103364428988556) (lf 103364428988556)) (node (lf 5973352519) (lf 1144034160576118874) (lf 5973352519) (lf 5973352519)) (node (lf 7315742821) (lf 972878683709308936) (lf 7315742821) (lf 7315742821)) (lf 3285391)) (node (node (lf 26940786663433) (lf 15435874356) (lf 26940786663433) (lf 26940786663433)) (node (lf 1728595) (lf 134699570298892) (lf 1728595) (lf 1728595)) (node (lf 8523800631) (lf 909811792090497050) (lf 8523800631) (lf 8523800631)) (lf 12886040640))) (node (node (node (lf 9887797105876965343236) (lf 9150539907251877609496) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 100067571941522) (lf 123158187999296) (lf 100067571941522) (lf 100067571941522)) (node (lf 104576584825608357357961290) (lf 1130525563401519142) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3244301) (lf 7231979452087373643814) (lf 3244301) (lf 3244301))) (node (node (lf 14295408787) (lf 1026932871938015272) (lf 14295408787) (lf 14295408787)) (node (lf 1153027620231119024) (lf 9371972915721065496640) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15504007363) (lf 1103512763743715396) (lf 15504007363) (lf 15504007363)) (node (lf 3293511) (lf 972881979022901310) (lf 3293511) (lf 3293511))) (node (node (lf 10625612834976808763408) (lf 864785693569187884) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 99740291233317385788735498) (lf 138001997799494) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17114718415) (lf 6124985642184786214924) (lf 17114718415) (lf 17114718415)) (lf 3219847)) (node (node (lf 1417261) (lf 1117004865827602484) (lf 1417261) (lf 1417261)) (node (lf 51132995624981) (lf 765696607303057434) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130777) (lf 972878684917268506) (lf 16712130777) (lf 16712130777)) (lf 17046683659))))))
set_option maxRecDepth 524288 in
private def p30337 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d47dc500b9eb23442804cc0b1eb23032803c03d00b940163b686888dab0284346825f0cd319a436a500380da01bc6005001819a03145d84fff807601827d9c05b01423ecc3394ffd849a0a740e94ffb82ee3fea350c75f0d413fee310824d0c3e185417282e9053a0c027f9c2a305d13fbe310861f0c2a02947d14b858c2a23b42b688e685c7185445588af0ada22a20e0c621170a3fbc03982e3038209347f9821f1ff3065c0fe4ff383823ec466d4fdf8a3a0d427d8c61505ee0a7417041c185c631847f78fb1190207040ee8bbb19b63f3e01d8cb9825e01720e0c1c119713f1e14582eb1fed096e7aa825a99730b8c6308c810312014c7f780731f622e1430a8fc71972090c10c8ca100de08cc7e68fcf05d20a2c0e386b10eda1a2405b83b301413f3e5c28fef04323284119806f00a618540bd8d311f42028434486610d623eec1458fce9f9b3f3461b4fcf9f9e0b827e3c2e318c232040c48fef00e62e140ff862104aa087c12481fd003e2f9c60a806d1fbe3f1c7ea4fdf84923fbc0398fb107663e8405b817b1a613f5611680530c2a02847db868905d6198417086b10516071a171c17705c519967ea86ac85c730dc171866517763fe40978fde8ccb3fbc5c2821b19423fcc1268c81043a32e4115861505c60b8417586649ff33fbc0228fb100b93fde12d8f55038d3fd63be86ac9fe73fbc5c2821d0c42187c30a82e51fb60c027f7c6211fde3fc60b9815c9fdf2e147f582430c2a3f3c1724fed8efe1a7a7f5c6210446089c03b82491f7d3ec65c286210c2a028c05280a705ca09a47d882231fd3089c7dfc19103f93ec65c280a50c2a029c172826919720bac7d780a9014607fc310861f0c2e022c067838b1a5630dc1808bbb1a363efc14e805100e2320411681df1f613f9e0508fe58d3e3f8e3bf8686970b2e1466d4fcb9f961a327f0c17f01423ecc3514fdf8c42187c30a82e105d2090c1804fdd814a09c25c2cb851fb705dc30a8bf5853e0ba25f3c1731f2d2e165c28fc11942188430a80a7016208a41268243190232e4100820318c22f9c022829f05c20bac61b8665177601740db8135003e3e5c0ad46658cca046c08e8bf50da7038c08c466583be03247df817f0d52199436982609fb304d402e4fd78c42056a7eac77d0ce53f4e35286918efe1a425c2cfd519b60bdc65c817711362e1430a81b918c2076c6408fd3053a0ba27eac1770c2a0b947e9c89b170a09341218c811972076c0dc8c609fa31e443b34fcf85ee336a7e0c0771f813f360658d2a9e8701e47a14fcb838e3f2633486b29f8f032461b4fc58f261d5e3c287569f871acc05086690d193ee630b8fb89f8309240fc41c19f7e30da0dcc1b9002a07027dfc1630c2e059460a8fbd80ea3ee27ddc18d038d3ee6075814e9f6f096c7dac0a10d9a3ece3be86849f63185c066825b0d9a196c34280a1076a0edc6974fa18c2e0f0c1df8d2f9a263d6468d4b859a5e0b8c7d78b850c2a18341608fb1049a090c6408cb91f4222b479188ae9f43077c5dd8fa100c13ec6171861502ee0ba27d7c6151f5b029405382e89f5709347d4c18f03a534be30a82e305c215047d480151f42075c5dd8c8119b6182415782f71a5e32e461b812303be205a7d4c61505c60b847d58cdb0c120abc17b8d2f036e32e461b818f1f52018c64081df17753eae30a82e118c2336c30482af05ee34bc65c8c371f5207840318bba9f53205c031812317753e9e0c781d49f4b188430f861500c6018409d80a5014e034c7d1c30105c93e862dc85a9007e010428d4f9f808201827cec5d71f1618ca7cdc023036d3e6606780608ce31e3c33887818f0218727cbc6171f2b01d40a74f238bae3c8a171c29f19b50b8617180b105c13e4e30a82510b0602cc17246eb8c9215e431f466f8cde1baa7b2c5d308b2182a0cdc19903361712336c2bd1ec917ee20587210bf619b43bc4f8b8f1e19c47c54f9181120ec27c7c5d71ef53e363b886d98f0a1b62335c7730cd61bdc1774f8b8ede17da7c4c27b00493e1e2f385cf0ca60aac3054f859e8a00927c1c045037518d62ef86349f0305f417846f38de61b8e3c886e29eff137c38d87850e693df62e983e708b6040c20e4f7b8c1e18d236dc6db05e23de633586f69eef1e3c3c886d69eeb0a147a3c61d1e8e1b6a7b9c35306453dc613a81c505251c763ba871c9edf18542f1863e8d3319b434c4f6d8cd61b9c14a4f6b8eea1b6a7b4c26f04ce02da7b3c19f049607da7b2c08902b93d8e2dc85ab1e5907d612481f49ec3091c0fb473789be1dcc3ba87369ebf177c16182929ebb004c01083429eb7034c02e438786320e1a7acc07907920c641c74f5784ba3d56356877d0d993d4e30a864d1ea30aec3144f4f879214b61ab852d0a6e17127a6c0af00493d2e2e485131e9318743a18f478eea1e1a7a2c193032a17127a1c3cb071d3d061e980b69e7f0ed41ee472d8efa1cb279ec5cf0bc6182a79dc615159d3ce60698060870f01e41e483869e6f2eb423d8bb89e6b187417787830f0a1bd2799c5bb0b5a3cc615f86289e5f16ec2d68f2d857a18a2795c7910f013ca612581f89e4f171c2fc850b1e4b1dc43a0c7850e813c8e2fc86331e431dbc78fc7910f1d3c762e3844f0bf93c6e2e385db0bf50fb61f583ed00493c662e385fb0b2e0a0a2fbc5c70bed) (ReplayFast.packedGroup 6 0x42f60638c2e9f873f0c0e450bb86fe050e005814283973d540e5508d84760144062908ca17308b405980b10c2a160c28e81c91eab3d5413050b783fa307285ac78521671da42d250b1831a07fc0f550938c2e185484982c3156542be30b8a7ca15b01440ee802d00b542ae0ff90a8a09f02c40558187031a413a854c02900f9429e28e8582979f01f45e750a5846a08ac65250a3816602c430a83bd0782344469890a18a76160a84fc5531a31427611e8ca0a1370bb413050998122089284bc0b3016218541715095878e3e82802d0050395424e30b8a38a12330ac7ac8c28a11f1d7c377508d8142422e342877d0d9a0982844c1ff04e1412e8258a848d8b1cc43624c3d987a320c7dfc0771f7d416e14f905aa0ef064483b5087837206f4842c1910445420e071902ea10301cc10c81f8a0ff40ac050507d808a086c0c881b6a0f71a1c0504fe581423f940a0507980ee419283bc077042e07ea353c6a702fd41d613582229ffb063c7fe507382e6090c172507180de07aa82cc5c720b141be7cb80e502c141b612c82f2a0d318847bcc049008a058235bcf790d6d3f5e3108227044a08fc0fe4be99f1e16a60a488e90b52300c5f48b8d03be30141508bfc97d341a47eb904117d141a608881488b533f5c5f485a9007a034c82ec12900b916a65c685a9209a16a47eb8be920ba217c02c88e88b5305242d4906d20de046c83485bd0b620a9c30482b8a0df3f5c5f4812d10bd16a62d4906d8c2a090c835c17705c916a67eb8be9029223a42d485bd0b6216ec6039069054e2ff40ee823901c604ac5fd8049020e106c28c81b9037a07fc10e8217030e2f146009003017600a40f6807d0d031b143988680a0d305241508c04a0cf1dcc37b4fd781e23f5a832c197048e07f2831c7310ccd418612081d2a0bf17e4803c61d0ee21e143c14ff98dba1ae63b286b89fb300ec0b04f3b814a401a0a4c14920962a1416086171e762abc7c78fd901c6417408c81791ff2304a82ec6210c3e04ac17d4ff9894a2ae430f84ea8bf7171c1f0844d093217ea7d4c2411f51052682989e111d21fe40a48fd99f1e3f5a0a4c6210d5a301482d8c031fb22fec0d381db02922ff410f824d1ff13f66356905b18063ebc7d5804917fa077c7ec8b8ca0b7185417b82e0a0b3175c2fc4fe19fc2319a82bc53903b11c963c287248ee71dd43b950558d1a0282829cf8f180d41467c78c048e371e1438d504f83fa322a825d04b1e75413617b8c04a0970b0c52050499f760b0c1304fb980ea3ee2823c17305d13ee60fd81f9003e02c47cb4f8f82e23ee23c7c7910f1e3e3a822cc010aa630327d1cfa304aa405a7d1c14904aa188430a861f04a205dc7d14f379e6e2e3281fc22b045a318a0a4c25502923f841288fda8d5b03945f342e38a6a160a0a4c62105c609440a486ad026a40fc0b9815aa07f185481f5043855a0b82356c1490d5a018a0a4c149002640bc17182510c2a410a0a4c2e304a218540a4904382ee40fe17482a905c905260a4902f82ee410a5fac6150b060ecc36a414985c609448008bf51f82185481f80b30b06147400c80210c2e02cc1c7801f045a070c0298149200606dc5f588a311563ed41ba902ea07f008400c801f05c609448008bf5045a070c0298fc10c2e185417282eb036e2fac45188ab0f4a3edc1d983750b060e3c28e902fa05e324a5fac2e304a218540b18bf485c715bc171903f02c63ee281fd025207d410e14f8118a07f04bc14f8faf00b90b8e4b681c11f8215bc81f855302c6070c2dc85b11f72410c0b68165186a2e4421c81df05c5410e0e186170b7216c45c68c0d03be3d64171c53d05c540fe0b18c1d02ca3ee4600456f84aa15ba7f1c0a11fc61afa35ec77d0d79405e30f858ca027033c02e4fcf807e018a7ccc03b1f3115be0e0856f1fc1198630b8c931eb2324232dc0530462028434486610d621a1432d86cd1f9d3f5603b824903f207f40ff81871fa93f3e30a8fbb05160b841758260987740147dd4bed8eda1ac25f5c1db03be2e525e3c20b040630ea356c621002600ec5f3815c8adf18540bb829f05c23ebc17482eb049215bc06480bf20023f3c5e3456f9f72400c310856f183a1ab408d812f02562e645f6817f20261a9e35386778eda19da2b7cfb90c4215bc356d045023115be08d812f025615bc32d86730d4605fc5c8901317d515be02982310c2a1a1435680a107820f1481c81df202e15bc2b88930a073185c5d68f591755404e02981df20713f860e082311ff6185481f9043202605dc7dc829f17fa0b8460d82eb02ca411c08c811b025e2e5c0288fe0a08f3ee4310904581c6056a809c06900da01bc5fe8c6302e6404a821c0c91835410601e8062a07f185c1e083c518ea3d64639503d81660ba281dc6171eb2342281cc02b00b540de63a85231a0519f63bf867c9f6b3ed412e503585163eea795c5a50c3a3cac3b350339a1210e46924fd18b4a3f4439f50318efe1afa802d0050d6140be63a8bad202e03147ab502d82ca028403f902b8d0a1df433d50298c424094813c05f0252056a812c621007600f40af502387820f1468150218cc2407e34480a0a03b1db437e501b899610fa80cc05300aa31ca80bc18d03914056291830b06a1404e7cb82492023007c0fe500f995e3d64656500d8aa60c2c23d837e9f73)) (q (ReplayFast.packedGroup 6 0xf341c74d0180a218546818d1718ea313c1e880c7077208e40ee85830a3a3f0a643c47b0c2e2fcc03c83cd071e008c1b08c99049607f25f9c3611a2d200e1bb8d08859f42fc4018f8f016602c430b8bf3059e302c7ac837721950b3e0bc880320f20b3c68080b101662fcc84f81c1046e425c7d88c86859f200c5f990a3059e3e3c83c900302c6014405086870efe1a7c8018163028912a6345875f0e5e322c60e8c9f194218bc25484d719311a3e34780a0859f05e4167509fa13e08d411b8ce106ee33b284fd079191632441bb909ca01b427480642cf90062fcc85190791a423e3c801816300a2185c0bb9091046a0284343877f0d3e1afc6808141001207ac0f881ff059e34446988f59213d0b3e7c7880320f2400c0b1805101421a2c3af86ef17e6425c05280b108f634bc31790d3059d428e05980b10c2e42f484a8d11214642e285ec3771a220ee46844d2f8c2e34ba848c61719c233a47ac847b19c53486330847b193d2fce5f98d20a01b322c11b8cec97e72fcc85e8d011f1e200c83c900302c601440bb9091191633b411b80a10d0e1dfc38290d5201a338a86acbf3016602ac30b838f219f0d741898cdc97e72fcc690cd011f1e02cc05586172196433c1c74bf3a1b63e3c4019079200642f40b180511a024274050868b0ebe1bbc343877f0d7e1a7c84b80a50162187c1ae8141001207ac0ff836306c2348467b90d502f2150c27590dd01b22fca86ec419025a11aa86dc80321b341e486bc361193143560ec827105160bac16650d385d609c2865c80320f23e3c864cbe9208a30521bfc55306fd427611a909ca18b18840ae50bd9a020f141e181791a6142867d88cd486ef1854850400b846a002c006814706ee07c285ccf591a3142de0f880090281425e30f8d010b19408e8118d13077a346a805c203201542460bc8ce8a11b1a14050500b85da257a680d0971005311e852822f1915306e0508fb50d0a1df4366909b1916080462348038c42187c0bc81771a02306c6368c7f10060bf463382ed09d631ec7d0c4d714fd200e2c388029a0302c44018179015601447d08d01186a030c8468587196e0bb485c8187031a07f464f4d019a0202cc05886151006160c28e8f8f02c602ac0288617211a402c5fb80c32012422c0fe8023030e0e3c7e180711819422e8018c01031a3f0a804c617077e0f0c804500ba11a340405980b10c2a200c2c1851d02c6014430b806d2016422c85e8fc3077e0f0c848508b816202ac0c3818d216d402e061806d211a3e84680880302c601442c390c520160284176908aa18b02cc05886150b0602ac1df83c321760bb485c8187031a07f433050bb8a6632b2846c1df2015413e2c38c02a01702cc30a80b11006160c2c38533195a0d846594fa19a0202cc05886151006160c28e817702f2058c0289053184a413c674806d01863e847e181df0b0e32927d0c617077e0f0c6718f5919c1340605881771f1e18847d08239045a08cc6458d0119493e8605881771f1e18846368235045e318c6338d01a1020572401c17710063206640823b047a31b2640cc81047233b2401d0bf02f2200c6988f8f182a01b40b180511f420284343877f0d3e02cc0558617028a11ec68d8f59071e344c1898af186ba3402401d0bf02f2185c4018c7f15e20f041e28cfda0163462578caf1193e06347c78c1300da058c05980ab00a2185c05086870efe1afc0f885531a323d6461ec38f1a220c4c1ae8cfc95e33e3c609806d02c602cc05880ab00a2185c0fe8023030e06441c78c5d1a3207741e08fc30a3a148c1ab8d10900742fc0bb86210c2e185430f90c905fa42ec40190c5187a306c6368c7518ce18bc5784c3d8162432c84681df03ba30f2865c61f0c4205dc17e80b10156185c30a81870312413c0fe8c3d0c5e30746498af185da11ec578508d878e058c028806d01421a243b686b10d0a1df4366861f0c4205dc17e81c70516434c31790cb211a30ac23d9092a1a702c40558c8b194a07e4868c1ff04b9432e317908d05da432c849508d80da0f1c30b861515e24234865c47b195d200e30f862102ee0bf41e38f8f02c618545fe8c0717ee300c31781df05da200c84650bb82ee43241e38f8f02c601bc85d8bfd180e2fdc60181df05da4232864c3c7217e3e3c05980ab0c2e43245f48bfd219641147ac838f1816433e18990cd86ba3022865cf8f02c602cc05880ab00a207f484090770046061c5e28bfb00d607747e1851d0a460d5c60550c9878e42fc0b1805100da028485d90c50d161d7c39786850efa19ec0bb80b10156432c31790c908f6324c0fc908103fe42a45ee50cb80da02c40558c8b03f242040ff90a917a943260b184aca18b02cc05880ab0c2e0dc41c78023062607f4647835d0cc142ee1e390bf02c6014403680a10d161d7c37786870efe1c1434f81770c2e16e42d890bb1eb214f430b8177078e058c028806d01421a1c3bf869f0e0a1a2c3af86ef21763d648628c2f06c230a2862c1790c3e13ac30b8177078e058c028806d01421a1c3bf869f0e0a1a2c3af86ef21763d6430a90c50c5e2b2c55e84d72076431e2918c7aa18b339c1b08ce0a17701b41e381630a96338c23d85532175152e30b860d0c2a18bc55982d1159e11ec23c84710aa2152c63a8b8121870a3c1468f2aa183154c55750bf8186) (ReplayFast.packedGroup 6 0x1dfc34f86bf041a41e464f84718aa642da106c08b030634c41e0806d02d6014411e80a10d0e1dfc35f8c7f041a327c2a9818d03e108360c18c7f011634c41e0806d02d6014411e80a108ea11f42388cb703be083223cc52306a1083603b823d01421a243b686b1170618347da81ff03f6061c0c88fc3038e3174290851f051a0834795447180ee1a143be867b030601b411f908103f242ac5f14183a17e11e404584710aa215dc0c18ffb18a9060e045909508f211c42a88577195201b40b682370306339c7d88ccc8307090402880a10d0a1df435186171eb2060a2bbc16d00da15dc12090168aef42fc11a909500a2028434687310ec21a2c3af86ef19da18bc168828b0aee14740ec455188e2022c61e8c870aa203140638ce7048632ca2a8c08b08e211e461e8c87195201e430b80b5071e0c4c1148f59212a05b40368be10486154460d852319892f865f09090990f01e430b80b5071e0c4c11485b11eb216e429e909502da01b40288615190e0284063903b1a5618bc8638aca990f08a42d885b90a7a05b430a868b0ebe1bbc578862f05a22b2c64388ed038a31ea61ed0bf187933167f08c6a8aa332a46708c730aa232b261ec08b212a01b40b68479187a32a411b805101421a243b686b10c2e11c47ac8cc500da05b411b805121460282861cce105ca0bdc6614cc5998a3422851c6850efa1a8c0c1c2cf06c2060c26b8c28998b08dc16780510c2a31ec673818d0a460ba414581cc8307185467082e505d6060c6144c3d811616c430b84711eb216e429e847902da01b430a823519da18bc5658c3d018e331261ec62f212a0144050868b0ebe1bbc61e82d0a0af03441d84c3d8c5e18542d886171eb216e429e8acb187a148c690c36118f530f630a8c3d18e533b630b8f591a2633761b08d2a987b07144764479859e185461e847920f2322c2a5c24d1fe511e661e847100f2185c23c854b016a09241c790cf21212f861ae8cdc8a9711e40458c3d195211c4167861517c2152c640823104760b9463382f718d5152e30b807903fa008c1c6839103f207fc7ac909502da01b4028861f01421a143be867b0a95331663d85231a1132a60e08cec987b30f423c823f0116405a578caf11a2530f65f08c3d20f243646904be1818a02ec0638c99196642045f04c3d81160b04640861708e23d6403c909502da01b4028861f01421a143be867b08f207e40fe81ff00460e341c8854b8b1a42042a5865b805202022a5cbe106c22f6a23cd0d71a4111c6045847b1a3642540b6806d00a2345c063847104520284345875f0dde11e4649854b19c609341218c75195e15460ef865a8a97187c2a582410b19152e23d854b1a3511e630f823f0b1911c623d8d17018e022c68d847108f242540b6806d059e014430a8c3d1952324c11b80a10d0e1a24345877f0eda1d7c35f86b10dde15445c08ff319c52e0668d862f1a2e185430f84eb1856135c55e4551846e0b3c30a8c750aa2338c17482e50516415a2a8cc75031a08dc5c0816d00da183431781eb03e20b442b18551218532a6028807720ca07f463a8023030e064411d8c4f03ba3f0c28e8357206d30f623d8d17018e022c68d909502da01b416780510c2a0f541a68c3d192608dc05086890d161db43af86b10dde32a484882e905ca0a2c82b8c75053a331282bc0511f76077c66282f7195d32a623d8d1b046e05b431782d10516415c2a5c16d046e152a61ec0af011611ec68d909502da01b4167805120ca07f463a801f030e064411d8c4f0142077401686850d121df43b686730d62016c0e3811b05160462045c617011632a403c8f59079a30f2654c08b1a3211d423e8b8300da01443068d25018e0ed46548229048a093c128824b196e31fc6748c9f03be06340b580a10d0e1a243bf876d0d7e1ac47da81f11f7608142aa90c29953022c6928ca9214542f60b28c349eab077c7aa50a38c2a160c04583610a663442810c0b704da021c1134ca9811632a46924f559eaa3eea805c2f719a932a604583d106c2344260dc0510786408402886b106ba31c4654818d03be0722045c08b04a2306c62ad09106c2339a60dc08b049e091411480b5015a11c423c847b02da01b430b8c1b18aa3d641c78313190e33dc6844c8786c20d9c6784c5580a218345c08d17195e31d406383b9031a077c0508fc30d0a1a1c344877d0efe1db436686bf0d6209740f881c70ac613dc8614c1b8116092c23d8c868117306c16786170c2a31548058583217a01e47ac838b071e008c00b8313016e0ec404580d10a7e06ec851909f86c233de1ae8cf6a017306c23d83cd213d315623d816d00da315484b8d0199320d843304c55859e18546718d1719260b9406383b900ee41940fc8c7504d632bc0ef8fd497bb2f74111900a98370b040b6806d059e014430b86151a0207a411a90bd00f23d641e6838b071e02dc2c18023002e0c4c05c83b10116034429a853f037631546848c73185232b41dc81df183531560b6806d00a20f0c1b08c5518f630bc65981dd183542f623d86151a2e42f42c183610a66340a85ec47b1a2e0f441b08d029a0311ec0b6806d1a02425c643cc870cc13406649807720ca07f45f9818703223402851d091189a32b47d1c2011f45427e6718251213d3f2e7e580a0a13f3f6c662509780ee092c0fe80230c2e))) (q (q (ReplayFast.packedGroup 6 0x1441e983d10a420d846708c9116ab08d40a2c0a10d0e1dfc34f81448a4305ac0b68ce8830b187c26b84eb0c2e2aa2001c2cf000606142908587038242541e290328a430ecc1db8d0119f906160c28003059e18541218c4c830b0b3c1b0818502ca33c46438c28830b0d8400185870382090c167861505ca0bdc6358243059e185417282f7030a321c661418596aa0b3c30a824305d20a2c17282eb0c3e13ac0c2852096ab0b3c30a824305ca0bdc611418580da014411d80a10d0a1df4351808b0c2e185426b8b5916aa06142b68059200a0282678c16d217931fe1198fba8007000c673800301163ec463f858719e210e46844cf1878a34aa63fc6170b0e425469883c5078242e479f4bdb824606021c5c06d00a2050e05086870efe1a7c04581448007000c0a1836119d9000e00183b707760ed42c38d2e8007050c16786170c2a187c00184cb18fe0e2a563c077047e02da1c5c36108562b1a1bec0790715000e0a183cf07a63204001836118e5000e036816b00a20284343877f0e0a1afc342877d0cf60f2c1e780b5015e022c1b086611a0633c41be83790aa6000c5ed4143811601b4028861706c233f47d88ce919c205b47ac8ce30b0e320465480a10d0e1dfc34f870502863f8267ec61707720ed467e4fb18b0e3204036816b00a23ec280ac23f00ee07e4805c26d016d0e561ca8f2a9fc30dfc1bc8c8b072e08345ea4fb181421a1c3bf869f02d6022c03681449e7f185c30a8d111a2634863178ab297b7324410681f917b607fc0404cf1847202a4057806d07220e4c1cb8cf117b608340238c912162024a686c61f09d6022c30b8d31186f30dc0c1c4d71551050e045806d0285022e04582cf0306340630b86150996187c67bc42b09d9072e16780510c2a094417282e90b060bac145851d0a6642ec63981df039533b621c8ce099bb18540b28ff3184932de30b8c7180f20e3a0c1c08b0c3e0f4c2c682cf0c2a02d40c1808b079e430c04583d30c3e16341678615016a060c1b08ce7189b0b9417b8ccc987b15b45494183a17e060a238c69f0d7e11c2171c61507760b8c6974c2f80f2185c1e5838f062633da60dc0790c2e2f3e1c783130716090482b80b68307060c03c861701160f2c1c783131eb2427c215903b158f0dac68641838116060c5638bcf17e50dde1278376979f022c0c18ac707820dd45e7858717c12f3e21c82c10c42187c6568c2905fa0c0e1768a848307060c11a816b011601b402880a10d0e1dfc34f86bf06062f3c2388bf2979f0c0c045866117c22f8c5e78bf38872340a5f1c61505c52f3e30b808b0c2a0b3c33084cb099a060c11a806d02d6014405086870efe1afc342877d0e22128c676818d03e20dcc79f90329797014428e8fc303be42ea578c4cd1e7d19861e783d31a250c0e0c1823500da05ac02880a10d0e1dfc35f869f06062fcc238c23502d601b423843038116185433083031a360f4c17143038606093c66e46618cc2060c11a806d02d6014405086850efa1b341b08c7b1966077c84d8c2e8607060c11a806d02d6014405086890eda1bf4343877f0d7e1a7c045800b06c20c0a330c6610b0e346a330c183046a01b40b5805101421a243b686fd0d0e1dfc35f869f0116002c1b08303048a34aa181c0510c2a0c0c1a8851d0b0634aa181c3d31a55060e0b5808b00da060c1b883030cc2425c5788d2f077640ea578c3c5076e34aa330c3710cc20edc64c43038c2e0f2c03c838f06260c0c0118f59058201445e59065212e07f4640823f01421a243b686fd15e22f3c6268c72979f01441a8835d0a4631c25e5c3711a01060e04581831836022c5e5907921b231525e5cbe3047a05ac0458c3d17962f3c045816b00da32dc676c43918e532de11e8051014210e46264c75a1a207ea626c0770d121db435886850efa1b34339823d059e014465681df18ea07fc0fd801f030e06440e38c4d051642b408d811898eb08f412e4bcf847a01b40b5805101421a243b686b10dfa0d345e78c75206e32bc0ef81c9001a0d425e7c06d1a4211e6185805101421a243b686fd08f12f2e03b806d00a2028404582cf047e41dc10681f903fa07fc0c38bcb179e321e30b86150c3e0f3c2658c7f884e13b25e7c6850efa19ec0368c4d17b600b403e4bcb80da014405086850efa19ec5e5802d179e014429181dd1f852f2e342877d0cf601b48548bca987b08f4036816b00a20284344876d0dfa324c6318c3d18ab10e46484c3d80a240525f1c08b03062f8a60dc43920452f8e66e8be18872344a0c1c61507a6060c171c24f05c5060e2c3868d030610e45c1cac71a060ed46844ac7877a0edc68b468d845e08e463341838b0e0f4c0b5806d00a2185405086890eda1bf43588183087232442a8824b214d15de30a824b0a66160a2a8c05118e632446568077049607f40ef81870391060e30a83d300a22fcc18583510a3a0d842c1824b1931022e0c1808b0c2e3d6468883611a49022e0c1808b018e349228fc523158d083611f90808117022c0c18d311a320f041068ce90a3e327c2a9855118fe42847fd45518306148465b81df11d1148616786150486402c172451f80da0b3c028861500ee41941248c7f03fa0ba411d818703220a2c62e81dd038e1acc398868d217a0282106c08b030634c41e0806d00a205ac11e80a10d0e) (ReplayFast.packedGroup 6 0x2740178003059e014430a8bfd1806077c0a180771f8209240fe81ff05ca0ba40c38fc68287000c0578097013a00bc16786150286051460040af805e42fc05782cf0c2a152a057cf8f0716072c30b8f59005e000c02885b90b622ff46058c0303be08b405781c10a7a0f14291908b0f663f521c5c02f059e18542a590bf07163e3c01782cf0c2a08a4172800317fa08b48268c0287173e3c0e58003180630345fe838b076a303a1c5c1df00063034038802f059e014430a80a11faa1a240a18c010eda0944358903505d1072e0178003059e185412182e505ee4142017c003005e414a0a7c3d317c503861d983bd06ee3382017c617005e3d64001838b1f1e302a057c6171eb2000c16783cd196e00841898f9718120d74605402f829e11dc0e5814f015e32047c78003182a050c6018c0d18162ff403883c1005e10e4070402f818a014405086850d161df43af86730d9a1cbc0ef80c500ee000c21c8c130c5e00bc00f8c74805f01dc001805108f242b402d8bfb004e00bc0c880250622302223cc0030872304c21784ab08a230420e5c14f039611de83c8f8f0285072e0a780af19023e3c1a69023000630546068bfd0396059c5fb41cb80e2000c60180c508f1053e0a78be30716053c0578f8f0d1a000c6068c0b17fa10e40018c0b0aee30040c68be90a9e15540388c0303be03145bb80510c2e183430a80e1182640247e180a103961a243b686b11f7617841468ab308ee11bc795438b9f1e000c1b08c0e84c342946238c82829f3e3c00183d1181e0d8460540af8006414c2c382cf0c2e02bc0a79079048209840a18079179d053e0578003059e185c1c5850d00f23d641c78c0b0042053a286c587015e3e3c167901502850e2e0578003059e185c1c58079071e00841898f9721990e2e2c38c811f1e0d34811800300a230545fe8c0d0286148c185907706a22fec37f818903ba1cc435981c884c3188430b82608287000c86440af815e000c1c540af8b0e000c1b080af01c2050c83c909d0a19050e0018361015e03842c38c810a1902be05a80af00062fa41678661190e0f2c0a185531a0514367c780c7076602d4057800317d2014430b8c0b182a3d648228c0d20ee08340fc807117f62f140ff80a1005a0e5c8158080872b32842918c6287173e3c60742e38472318a130c075029e039405b80d102c1050e00182cf0c2e302c6489011029d03860b78f8f1825000e85f800280130bb453e40038006002430b80e11a123d6468b83bf206503860018009077a0f0c68b8c2f1a49037e84990ae81170bb4857400b8766425c2bb8b828007000c04580df01c2050c7fd800b0c2e2382102c05103be200a0a1c0e100120b3c30a825105d2050c1518c7a8287037c0a1822b059e1854070814584a20ba414582e505d601447aa414381c2094406f8009059e1854174828b05ca0bac0288c9900ee41947e081fd18f607fc0c381df045a3fda070c14500da014406f800301c241e462381428397014405086890eda1ac4342877d0d9a077c824414582d6059461240e181be0024045861701c231ea06fc009000632ca004c00300120ecc1db83b519fa0b8c06f8439076e022c30b8c7301c3077c47040df8c2e403a004c0030c3e00242c6400b83be3312004c361059e1854004825105d2002c5f1829d1851002e001800b01be072c81f822d0aee31ca06fc2cf0c2a0944174828b00da01441e983d118e634440ef822d02da3f540508c3b1921002e65683d10aee0ddc0e5838b190500261b08003011601b402886170c1a18545bd800920f22f8c62383d3079a0f442908b7f1a0634446708c9101421a1c5578ab30efe153c2aa862d0d3e1afc382800b028e0de407080df072900261b0800902d633b4290400986c22dec045806d00a20024636822d028900261b08b7b0ad6000c045806d00a2185c3068615045e0284343877f0d3e1afc1308aaf1566051c1b3800901c2037c0f582050402154455684f70bba14943a5874d0f221e1439f87690a1a16945558b790a322df22a8c533179631ca130c00300da01441b08b7b045e0284344876d0d6209842a88c910a660d9c1ab8311191d154630a824b0aee160c28e855084c3022c0368051015e02d41e983d10a4231cc670823903be028434286890efa1db436686b11f6a09840ff909303f20a2c7dd8c9096f715ac001808b00da014430b860d0c2a32946568b7b02d63d641e88577195e0ddc6418c670d1a06345578ab3179602842aa8aad0d0e17743bf85250d3e1d340a3878501c2037c8594803816a02bc0fe81f9030e07fc7fb438b8466319a001c2cf000641e4120838b07662f8460d8803212a022c1678c4d190e342260dcbe107660ef460d8d1697c30ecc1db83bb076a34bc1bb8c1b1a050e2e0018241059e2f841c54b558c2e1854690438b8006090416786151fe60e2c0019079011601440368ce716aa32625f0c16b19b90e2e0018241059e18547f9838b00060d846118be320f2022c1678617189a2f8460d8c55155e154c6438d02989b185c6888c9f1a623d648608d189847000c1b090790116185c2c38c230946022c30b86151a4234321c5c00304820b3c30a8ff3071530a61e88cc287170d841c5816b0a420f3c6704c23991633846548f592182338a1c5c00320f2308c806838a9847000c83c808b00da)) (q (ReplayFast.packedGroup 6 0x174c20f460b8b9e182a24ac617092916a600190388aef04ac8414555807e3ce22a8c003177114860018bb48a3f000c5d844a980062eb223cc003175511de0018ba688e3000c5ce43b580062e621bbc003172d0dd60018b948607000c5c842ff80062e2a17cc00317190b360018ba284c3192c314403b8076404a106c6a700b505060368140840b1d9436441eb8576087a0e5c5850c51070626583ef0925061617f862505f105fe3788708829f00fc7ad4145807a4172070c08b20b60022057c67b01431df434e409d80d602fc105803300f9026e00790630d65025e351817e8117000c5d040099f1e0022041c03d0c423f62017c1ab1e4d0026017907900123034864809d18160ef4185808320f2400c6038bf702ce02746058055180208d460180c901421a243b686fd05da093c045818f1fbe0752045cc03013a302c02a824f20f230048018bfb040214d45fa4083801200bc83c85872191019e29a81d480130024671802f20f2400c033901701c230940b28ca5019241e4130809d19c20154050868b0ebe1cbc6738be307a6025c67440098c3e188403382fd005e41e40018009175a30ac7cc851e801300bc033861f0c420bf4862820d20f2000c5ce8009029e0c0a033c067000608145d140678106019c0578003175a034c01785871a3641e4649816b201a400c68b814507760284045809a815f01545f9409b81a60904343868b0efe1d7c35f86ef03d60614844408ba0f2324c0018bad03160b8c62740678b0e00bc83c90030116019c057809b01a641e480682411f9a154c238877f0dda1d740c28575095214740ea801502220172057d079015e3072033c02f20f2400c04185870116034c0b5900d00ce07040e583cf00c214e40f7c01706ad072e81180a100aa1fd42a98d128383034c12086870d161dfc3af86bf0dde061413881ff03de07ac0c58061007e154c630418581a605ac17582cd0516050e030801520c1019e83c82411932019c648847701bf14e40ea406781a641e4033408b82d641e4806800317762e641e085530fea11c43bf868702860282041c08319c633a423d8ce9184a06146734083805e020c68c8b8100062eb406985b10b76027421f81310381020e01790790b0e11e404180df011634c464f82a10951022e04580df99aa11ec5aa8cda811711ec15080de8107148483c90030c42187c17d808306ea072c61a80cb076a022a1bac1cb1a49022e30f84eb213a022c0e58d31193e154c0c587f503073f8c0f8409d87a20dda045c61718ba306423d8182810700fc7ad82a91f5100be0178c0d013a301c3468c030c42187c17e8bf7202e301c5fe85a901060dd4045408380e203240b3805305da1b540ff8083180204a603b8f288107000c5c682031f322f12017c129013a338c80b8c6d010600ba2a7c24b0b0511f60bc84ca85c700fc030408387a6329461280c902ca31b4116805300062e8c0368ce705c61a143be867b1a0202c40528fff00c22f54013803f072e020c2a78bc6805f30940b2806d194a0324029822d19d20efc050868b0ebe1cbc23d802f19cd11d623e84751e55153e03b86211fd207e2094c61f013a04a42c6430380062eec5cc8b910aa60c0a2a5c2ed1f6d04a609480a502f2187c310809d05fa40a4004451f992632bc3108bdc871f1a2c05040098006185c5ce8b911e6e0022094c129041a4312171c3b5014203340658c1e841b033c814414181b20502094c6170c2a187c1c783d319ee132a04ec09d015602c40b18129180e30345fe807100a608e417190c9182a41dc10681f907822fec5e281ff0066147c16780bd17ed147e1cb8c0e85c709548274129813a0b8c094450d83420092254c5532095072e23d8b55039511e630f84eb0006185c30a8bbb1e6e2ee45d88b910c5e135c5ac438f8c3e13ac00186171e6e2ee45d88183172104a60018ba30c4232f40ad81351e7502760948003171a027403b823f03fa0e3c602412985c616c40018ba3013a01dc11f81fd003e083431085bd02510b8e0368587013a01dc11f81f903fe083483b816b08f2000c1718bac88f3027403b823f03fa11de00a8f3885c7000c5dd83c1172e014c171438f81a60e3a094c0d3071e0a9c08c812902bd0e56098843e871f005465c42e380062e5c5d88b95170e08e4019839701820b3e83f8080813b16e42d8809d0b0e43240b5852119c631b46458ca90872154c29e851f19c10706812805c813b02742c381c0839734c430f81ca83830704102c0d32051072e2758d2b0c2e2d5461b41c18006185c2dc85b1172e2eb45dd8553155e3cdc21c853d0a3e2eaa0a2cd17019630aa0a1c0031722032c5d8409d9926161c65083c118c6014c0018b9901a6300404e90030c4230740a180a1017a2f4401d9026828732841e08c6300a61a243b686fd028610e4648830b072a0d420a1cca10782327c23d84a8815f032c64c406786b20d7c6478c9d008204c4033409d813a08d41198c6c813b0b8c645409788f600be26b84a680071854167802f0a963e3c0a18079039602bc04b809d005e000c16786170c2a2ff460181451802092417282e903fa0bac1458023040a0e3a0a2c1cb0006300c5fe81df0c2e050c7ac802f17d216e42d88145038214f45c24145815e025c04e802f059e18540a241439f1e050a1c5c75f0d29050e0e580af012e) (ReplayFast.packedGroup 6 0x124a3efc2bd05f51f5e039807502b91f2600c80ab023201cc03a8d131a3204ac3e487fd1a2e18940ae47c980e601d40ae80190156046468c87c90fae176c13a80f11efa1f9405682bd050a0b7c3ef86d70dc21b8c3bd82951e360b0c22288009a3301cc03a81589a2f17943054d1380e601d409681589a230aec135830098c7318c2044d0d8b8e17dc3b88d098e821a342cc850a9a07179423086530c152de63bd85f890031fac5bc88009a03091c0cb81d499fb011c0494cf18c46187c0cfc19d033e1712676c31106ad33a65fb8c7099cf01c41df87008957134c255439f87260e7c6dd4ce38bba18ca670ced306ce3ba201fc03f00bd1e3e3c7876e99bb3c942fc431d87e210dc18e85c499b713cc2884cd586560dcc7844cc5a00e3c6a661c2b10c150a661e8862c85230a442cb8298997b01240834cb3848609c2657c67d00fd32b637e86948edb00dc3b64ca980ee092405b4ca5849a074a39cc7390ce902be057807c994313fc2f885c498ff0f2463f4c9f9ed61bda64ec09102c1326612182e899273c7c3184c91838a39ba647c4f10a15322e37e8798990f11a42744c838ca618a2640c3e9083531b62e78c6c98ff0c641ab4c7b8e0a1d6263ac091044d31ce143834b8b4214421a0c341002e0d2a636c64f0c51319e02383a906260d0a631c6ef0d293186252849709c131761f4841c98ab1dc460c4bcf8abe2f3a627c71b0e8214242cf8408989b0f9c22b841c988f0fa420f4c3b8caa13b261bc4a30c6130d613a82c3052930be34586eb0ab530ae1f3841c98530ce428d4c258caa18a2611c727183f1dcc2fc4c1d8e6a137a241c4a50905306e37787790bed30662eb85f6982709241724c118ee217da607c6570c5130263b9840b0b2a17da603c105083d301627e84fb0049300e222840b01e205825fdc3e909192fde1f7848e97eb09948054bc589322f125f9c581016d2fa683382f097c7115c2744be18272056a5eec61d0b2217da5eac4bf0c192f460c881f6979f01c40378bc69797401c2fb4bc789e6156a5e2c3e109092eee12490468dff17ac320400780a61bfc80e8fc9203e001c0e44bb9802606da5dac37d18e20c4c1d84bb1809206f25d6c4bd17570fbc2464ba78bd618f25d1c0d31f3d2e860958118973b0bb40b3820c97330fbc257848c972f0464215813c972b01b4029823902d63f2a5c8c4b509c92e3618e831b0b892e2e03782351fc9060e037823503052e1e3ae8342970b0f9c20d4b838afe18b25c0c3e108fd2dfe0c490ad0cca071a5bec65705f52dee1dc870096f317ac32584b50c192dde0bc811896ab162c31445898b1218a202ec12f205e004c02e4aad82ee090c17b829f05bd200e24b86888feb091413847b38c9a18f23c8c17b05bd1e360bd87848e9f062c0f6874f03611e2e15f82248d4b060403f867d0d491e263ae83468f0f128430e478584a23d02349c6930cfd1e0e01181bc8eff0a0c36c86f505dd1df626e8180814319cc05081408eeb19e434e81808edb101c07c47698ed20b7a1c5c38b0cc51dae17082df0bd61da6128862c8ecf17ac316476582ee1b4a3b1cf490a211d8618883468ebf1be4178475d862e0c542e2475b8c8e3cf23aac64b0bd612d431647518dc61b5a3a7c6ab0d811d2e34a86fd09bd1d1637686948e870f8419484088e771abc39cc67d00f90b3e03582ce8e63014c7e1472f817a40b2395c3191e9d1c86117909a86ff01c41bf47178c1e3c8a32dc06b0cb51c560018f368e1f01240db470d8c1e3e7231ac60f0c691c2e0538fee80b7014402d455d8c2215722adc6110ab5156630885588aaf18442ab44838c26120a23fc61308fd143e2e4850e8a23172428841c780a6071a040c06b010107b603781ec828f01b40a3407d80d601f21bdc07106f50d4602a8350839b014c0e641c980a607221bcc07106f101fe035807e850f173414342858b9a0a12144c5cd051110362e5840c8823172c208440f8b96103a205c5cb08150a0e2e6828283e301bc0f845f98b8e17e2318c60f0c61121630984848903184c24045fd8b8e17f2204c5cb081118ce30786328a27172428945098b921422285c5c90a151c263ba874e8dcf1dd437347058eea1d0a346c7850d191c0e3c2870a8d8f1e14363465f8eda197a355c76d0d551a4e3b686928e031df484646fb8efa1c0a37cc6fb0df11b8637d86e08d971bec36546bb8df61aea34dc6fb0d351bf639d87388de31cec39546ef8e761c82376c73b0e1d1bae3b2875a8dab1d943a846cd8eca1c32364c7650e011afe3b287448ccf1e4433346b38f221d52358c6f10ec51aa637887148d4f1cc43b043e58ebe0f9234fc75f0e5d1a763af86a88cbb1dfc32e461d8f1a187234ac78b0c391a363c1861c8d171e2430e46898f0e18722d2c76b0b49199e3b385a487cb1c5c1f2400f8cce003a331c663001d197e32f800e8cbb1974007420d81860144106468780a631fa0a0c16502811a162f28f648cc31854375464580ee3d9a321c0771ec107d603b81f4812701cc049438980f20e221c6c079071907f603b81fc83ef01dc0fb41f980ee07e20fdc07703f5190630a86448c7f1854321463d8c2a18fa316c6150c79183630a8640883b174c20e448f8c2e123a248c6170921124e30b8492891b185c246451b8ba2146a210c5d30841106e2e9841a883f)))) (q (q (q (ReplayFast.packedGroup 6 0x3dac85485f8a29b0f348a5d02d18e145262b68fe4a28f1b5c14151459d46384426b8ea6a28742743b84ff387c23fca611c3e11fe6175c611514187e6171289fc43f227b042c235513b989e1dc289ccb69094a2d7289bc441087d33866708d5ea26b005c0de51338caa13aa898c5a70c5144be13482269907173c641512d89ee15762b6855ca257148c066904ea253306c20451278dc20a12853d0a71e352fa65f48f1a9bab37246ea862f1ba544963b99058a2473dac14251218b8e172c505511f84d643ba88ec33d0761446e346877120b1446628c8226a22f104479e8288985f172461751158bc61832619cab70ada2af2618cc3109a613746194c2f8c22157c6175113881644462d18284985f13cc617510f8c1e44362eb8bcaa00f401c2fe4d2d8bae176c4e84c319862135c69650eb8c1e184451746a787821a9a813c453204d2e5e0bc8b96971705ac5c5418382d6060a867c3cd19d1425e06490cea06702f486d470782ea1c1a376c32b0dd92f6e0618bda89570ee425542d1846a0b423c2c0730f09020601980808cbb014c32e4f5589323d52806c16d206540162af90049a23174c8064b918c962e42241c4970905336e11a90708e430324390437f87820dfa38bc5c70e2d30560ba90ea981b195c6884c0b8abe336a600c2c30c69196e05d865a8e1703443854bfd80da185c0388c0d1eb2302c0378c0120f22ff484b8c150b7216c488651078c9a441a7e3c6511f8d1f0e2b487c28bd319242f44d03855e340a7b7c6471edd4436291853d0fe1442e307868aa21303c4144510785aa40d2882c1a90ace323a881c24103b144063a086b4a1ff007c00981bc8f6717ac3d950fd831e075a5cec11d00562e7287dc3d302f618ec265502b831a40aa87cc5eb07de12fc21f50f7897e2fda87ac71b08151ce601487388f0b033c3c241c7831208e40e350f3912a016449942cf87d2123a060c0c107760b3a878c50100493e2e2eb8f8aa1df195c2c650ed8a6640ea321c1970c851ce605d873900b543ae1e58489099543a6075902ea1cf0afc6124ba181c60a6c5d050e581a60192871c5650a1140462ec84f1202217e2824c5232091438624c83e10811437e3b890d389320f848694f8b9f1618c286dc0310d49413e0c4904ea1b303c462650d79f920722656ccad09c543560db851aa1a71c6c20450d18c9218a274ccef31dce154c74c50cf841601f2866c07b02b11976037818d0cb901fe01880bd00fd1a4e01880bd0d25432e2df841ea19311ac863c3e7083d02061058080a18b1ddc2fe50c38df20bba860c2bf212142fe34786a907b942f60c481c6a1771b841444d379a6e37341b08dce9f1b17e47c68284a1730dac76d50b7831a1cc2859c567035a0a24858cf6d0a252dfe0ee8b7e8f1f1e3c82c504f83b6413a857cb790f5d3e8e7d183b49e9f12647a750ab9c360d8470b50a98b2e0a12853c7710db21eba3bac775215942962fb86670edd428e279855f0a151cbe036872ea14313c4284509f9cc63a1e0ee8e86a13b1b64144509b80523eca84ac35d1da1424e24483a902b142462e88628a11b40442fe508b8bae18c21bcc09107610c2e1858378a1131dc4841c6d9050542060d685670a2541fe32b8f2c8d2701fc34980f8a0ef419c6ac507585863b2a7eac5671fa9419e1b083671d9d419607a84108eff09d43bf50639eda0a0a649c6531a2d1cce6498732a0bb0b0c31a905b85de415e37c879a993b0afc64e505383be077471e50518e6200341a8504f845a1cc2826c5bf0b860682825c189209308ec0e450478082018a822cf4d06ad40ee1e88356970719245c150398152029c31d8582a06f03640a350358bda18f2383c4bf1f291a9e1bd85750d4e1c1a819c47b028d40b61f883210b8940ae11981cca0530e045d6502782fa2fa42fe5025857e408e0ae901782c203947ca5015879a0c841c450138c96115c5c850118ee21d0428445e98af217a4316500f8ad20e8a806c3e7201717cc2e24fff8aca3ffa7a8c6591ea131ce1968c73081a167c2d185111eda0a12639c71f0e461afc3708c72a01316841435005865a400e27985089e8316542cb8f409e5317b416a8f289fff0cac2844ffb8b2e17e2376c4f10aca14241d186ed0e8d0e9e34586cd074d3fde2f9843e9fe7125c252847e9fdf0afc04882229fd3159c0d4825904293f9676b8d6306ba3b827f1cf6b05053f8630887f89e57178427b8f2a9fbf0b04330c5e90cc13f661058da29fab06a42894fcd8ca61a127e5c07900ea12427e3c45d1a2d3f0e2d28fbb8dde10227d8c0730032004403a810702bd20262b488089f530a14370877b0bed1f0e2b087c29f3b15ac31e401b80e6004403b801b037a08927cbc50b1edb1afc36e4d25857634923d7c27505091ea63d481a7035a1eba3d4c7a903521f327b3c07900e60eb27b2c4f30a153d8622b84ec981312742e384450d2a1a243778c089013158c4044f5b857a1f5a7aac4471e9f0f842054f3b80f201d479d4f4188163cfe1428f3d8dc21c8a79dc3e909253cde039807704493ca6326860c8a5714ac2e24f2388c23c263278d169a631a2c35f85089a5f0894695c011003606f268ccd190bf13496039807720e9348603c807507de12fc24a47cf8f72158c3e74d1b9eda1e525bcc6e116f13466337877a9a2701e403a880187de) (ReplayFast.packedGroup 6 0x11c0af4cad87b232b27cdc04d1f360d0a934c25920b9499e24f849d13e9499634687930c61498e307861116e949861e583889eab127c88d46c181ea3d5232fc18b0cbe1b04838525f930e443a8dcc44d23714976251860ca47b09d414a521d9312446a58dc17d05e52c3658d8b0ca1a70f841b986cd88860ca41ec840907461b3438f4c1b8bb6306a4a7c94f0ad215844ac494f94a2158c4a74c1b9836438259cc32921c11cde39b85f6936726cc2b48561133126ce58a85631309251e4d9923d128d2c3659c849f092e2c3259ccb0f09362ce25eed0d3130d26b6308921c934b2f7437082830b3a165c5e54987934a15842b18986931326b42b08563131126b659385691359496e2ce82829ff73fec1415259889621fa894c5a30b2e44a292bcf59087d4476047911ca4ab110c536525384ea176c1495251889e2b82515c5d91455493e12c82ee96af2d5c1f08b46a49b4934510844314154936227844914092ba62248a5491131264574487f9112110c43f51a7943e288c51091a71f15492e2b19184a493022463383d5016d491e2eb85db0bb229da86ac023002e13ec86a5245945e129450a524386fa49061e583cd20ad48fe3098611142948f62b489fc93ef127c24b89f69c5348f478084dd1c5148f626a84d31c49389e7138eff09ae3c0a91dce271e063a146b381690ee93dd62e68f74a2eb45d41be5239858218325aec6130c222d725eec77b17b948de19180249fa703e47e98180a46b17448685233867248c61898388a01f1d14807522fa45e15842b18990a45f27042b48b34a45b0f6480748819efa2202656c451195948ae91585610ac6263a915c9bf0ad22cca914c10302c126964d28569163d45a61ef85a322d1416e82d8632a44f069c141520587ce4812237d05922361dbc78f846f238948968b082c320b545a68b4841ea4473d140db5221827e121290fc1ab11554876307861316bd486e0d39198a433176c8c251c38c26470a808d01113714696189838ca0af191c8d24fa9a0ae16442ce8fa8a42f17648f65215a0b2484e79387710b42420a908c59720c5483e8a185fca41b1104905c0f1185548267b68c8e963b127c24b8b1ca40f06b40d588a4a40b116420d5203a406126c24b8b28a4072d5c24f8b20a403298c57782c316c147fe2f885010b8947f60d681ab1159283e4fc849b141d47ee02c8126a3df16fc2da91eea3f3171c80351f78cae13aa82bc5c720ad47d68fa8497093e2c8a530ca67092e29828facb2b09362d628f9c3d909bd2b5e8f98ad709362ba28f9c497093e2b528f8c1ad114547be0e7853ca3db171c5e551eb88822e128d9cf250bed46ae0d488b6a247012c1a249b19362069c4925057a30a1a242cb912298170c940788c0a923b069c48e4c0ba356302a5f4c55f236513667cb8288899f0b0c5f484d9099e0bc482b863497d30b0c78d8be90ede134478f8634a3d32d9424f8b30a3cf0134024841e96272cec24d8b12a3cb2d0424d8b18a3c715842af8b10a3c30df41c683cd223e463a4cac993092e26528dac5cd2369477e2e6868ca3bb06b479f466b8cd617e27e2c5631f89476e2b08fc4a3b315ac12a858c8eff0b0c3bf4cdd8abe33748014fc5965a3f148e251d78ace1a327ddcfbb0e8d47560e28dc2a3a706b40d5889c9e933d2480151d1893212844fb440b81ea102a8e7c37118454736221832d0811472e24c84a11645472638286f6983f307c59651c78bb246128e2c56d0bba18c28e1c3e118c5429613a90a4a3830cbc62751bf83523c9a8dec499093a283a58dc4990942127458d51bb893212745ac51b981ea3d028dbc44514cd46d60d69180a367158c4bd4f3f834e242a208cf3f082146c60d588aea35f09d42f086669287157c2b18942a35b17644e651ab9eda0a22656c17d195946a637c906c981318446044c638b96318a844d0891e3530262b18c08a34f288c2b68a1ca34b178c31651a1a31e46828d1c5d90bf146868c98388a33f15ac2c6505f8b8e417a8cec4452309466e0d6919984ea0a0a85dd0bb0c39465e0d682889317157c4c5518f8046005c8c75193816a02a48c94b2d89ee15b42ab49b38ac6158449d498d9366159c2b2898c936726cc2b48b2c9317158c2b0898aa32b16d4247519384e2461a8c8d1310a79463e190831321a946361a1851aa22715842af8ad89e833d04889518b8ac2157c5924c55989e31528c4cf4d0711461e1e6858ca223444420751858b9a2f2a8c1c31907920e2277eceff1dfa0d6477c48c39182231c461856d19c529965328f1b16c145461f09150a3031844279855f22ff3d24285508984ea42228bed1430bed45ee07f8024980f113c22a888286770cec60351798b8e172451251778c8e44525f4c2c317d145d60598118a2e7007c01081fd016a31c28acc0b1016645628b8c24922df05cc172516d8042005c083516b8ba2024415f83790c5244662c59118a2d303c4142516781ea0a128b2c0f50bf52f1e2af8bc69807111460185fca2c70ae461f51618bbe0b0c319515f864231c2601c7710e36300a8aec64d0c59456e2f7853ca2a3184427b85d9216a45428acc1fd004631c2892d1250f29444e2fb87710db21c6c8895157864a146a8aad0890bf9446e307911aa2a716dc21f51518ee217e260fc5d7183e1d628a7c7710bf942a634686890ee2)) (q (ReplayFast.packedGroup 6 0x124c5868a649dc3056c95f8f9490ff496443f8451168d2a4e89292c5223615b42b08a9296473ba476e83611abd299623592f71646128c7fb82b71dd23b9470e84d714c9086615f8219043e3e642e88d758b1603843144af795ee2b949738f1895ef4b6482e8a5295eb2bdc2b68af496d72be49754219808e024410c80b503fa008c7be834284333df410c4b59849241aa57cd0591f161de437e8c3d1866127c77084de94cb2dac595837316b108666808219008e024441282bf064a3e642e883431eba008c188831503fa02c41248009184a29946ba848d08763c543ae46718c1e4b9c58389f115f22c0c56e85cd238a127c2b08670a5cf3e2c971ca850ada2a0a96cd0590f1e1dbc1618f1f1482471451f4f15822209fa619cc3315713c4e24e849f15153b861ec8c3d987a2a526fbcacd0ada2b226bacf95099637dc5728d7502220acc9738e039dda18bc96c8ec29aeb2b946ba8be125d937de7898f1502220acc4998df70c5e380a499ceed077201b40b6893306be3b82776ceed0c5e3b1a78ac11125c60acc9884f1382220acc9764d759e2635d41b08f1494cb024453292bf891a128c95f43a78ac2172c1ec83a6a57f4bdc95f8abca627127424f8b18a57f2b442fe87790dfa2a645b6c49f23e529960888b0d25ee4bcc3b892bf14ca2cde5ba8b53166e2db4869c56121a54c46317930f9d863b1c96cc3611aa944ae317893300da37da499c62f1c8a3b0c7638e9f225639ba497c0eb02b5246e0f081db1a9d209615f92d90ba2153c05983cd182600240e545fb9266243c497891b118e209407a85d90bf54c362f983f304fa1712983d3070c614b5e1f6802501fe107278ccb0d25ae2be2391c7230dde1b843bc8f191e3a288a985c2b92613044415952cda5924bfa50bd2cd15791dd67528dd11cf238747778e4d1abe3ba408e80c909ae1dd2505ca21142e12945055307a2c228ec982c4a514714c0e5528329152d4c064eb832913a94bfe1948b52a5932a6419492caa1bf17f496490df25954bf6087846a96472c8c2fe8b6116a62cdc9388b6c96471dc43bc871b0dfa2c8c8708b1923e62d22591cb5923e62c8a97dd2ef1d914be604883aca5cf4b8c9735255822211aa928d25514b92b969288ae508862be2928c44924a14bde97b8b5308862db297bc449154d4b8e96392f50f262a9438d92e2a5eb458452152c7a58e3062979c71b25e32acc8708aa6a5af2bbc96b52e7a5ce2bbc8eaca7b20eb30643b8871b21c229f2708cec91d4a0bb470e486b90d603d45734d519cd6414c6a84df19cd637c47088ea31aa238f474f914502d63a9e0658774972b09fc3ae4a49a0ea2e52434c2b3160629244f888f915ca21a407a91d49c03012c0834b959ac23b2c73d8e011d4e393c062905303122e52977c2c314854bb66b08edf06c23baa975caa515622a5c9388aba95df2bbc2528af8a5cf2c3497352e994fa126c53c4a5394c6294c52e927114d94b9e89292d715f14b963738794a58f4b1c3b8871b146e438451c52e3a1c22ac2074c0e701d21712970c3f106454b7e13a8a3aa59b2a649668aa6a5bb46645224f779eee458296dc1c51ebd4b662c3821ea5af2b74577927115c94b568aa8b6c94174b5496b9125141627fc9388a16a5af2864500927114194b565108f8b14454b361ec92cc984717e43b886d9233228ec51c8a45184628da969ca7f14fa29ec6118a88a04b02dc0439024a5a30fdc24752cf9cd6277c45981c513894b3619484431e154496892908aa597455450652c9a2aa2862351c6bd0d454b1e161870ca3cb0afc04382690445472e8e591e489b306b426c482d8892115441652c58892115443e52bd865a3d2291fc281081d2dde5bb843e942b13cc7ff49fda47e285495e89fca587280424d8a188ab707a41b8855aa58313cc2ab52bfa48e17da95ec49b17950b9e12182e6a5770b0c17752b9896a17a295bc45f17210c7618e8322a5174a2c10a52b5a56a126424d8b16a56b2cfc2508b20a5670cac7ea463f897218fa958c64b09d54abe25284e0a55b195c17e52ab81e210727b9c3331ee526a632b8f69060126764d4899ca423484428550f189fe43c28dfc4f30abe46fa954d0c50a154a9e24e8906a42b175c2b381ad242914463828f6b05120a0c07885a10a22107a7b2c55f1ec94a962208c2a935326a41f085c7129642944ae52a38d8e1bd2950c6490c79431635f90c4a06b192481a4f259e4a17f2852c5db214926662b3855f13313d962fb8f259e4a3d9294fc0f1253146ee8dd8b4891fb23f424d8910a53b023c0b0516784ea459a8d8c1ad236147c60d591f0a537127424b8b40a533116461551b1a362252a94bd205064a4202605c459240a302c61550bb893a03d485d4511864a1442399c73309c14a5624e8994a52730047bbcf7723314a46081846708394a3e2b6897c8ab313cc2ac528d855a182a7a4c6111e914a2e3658748a513127424b8a02903306a440c5063835a1cf68318f648d371a6c39e5287838a149a942c12b02b54a0e7cb8282931b0c94902498b931626328c0c5c9230149ce00a801f24e54a060ad815d24ff010c083527d89ee3f0a93dc17d105d49e62e3910ea35305f48d4861ca4ef0fc42e2446f88de307a93ac371064a0eaa939c10702b549c619483d9088649be7bf90e0a4db1c9c38e90e0a4d7) (ReplayFast.packedGroup 6 0x145419b8ee50012104a18ac199062a146492a90c283c7069c0f150c3a186450686e90eb954a110c55d50dd8892113c54e50c383fe190c1508e64a0eb318c7c4c56315992cf659e856d16752d664d68f931f122dd45ac8b529f13171c2fe8f890ee13e4e94d91ba9f131c6c204868d0ac62d4218ac31500e6011c0cc85150a3207fc7728093066a3e242e881ff1f8235427c4c61f1f26163278ac1a713793b9605380a505c90c560238315066a3a2603985f302220ae449982a696b3158c6314a938be6044415c8b58862b066492a851903fe174467e8d770b1a1894023834300120c542f9875c862b07fc67e80470686008c05381f7062a02947ae829b1cca4bdc0888e01152539967528e4d04023a5a70fc2830dae37c678f8df71e29350e4f181a711d526f67208e3f06c2350a4d3c1ff245e171c2fe87710ef21bf40f989b1034e4c4c26f83d9120907ce87591a726261a320cccf9903e6011c0cc80d101260ea4138824101c208fc12280b501620cd419c8255064a01cc2e885150a32162c314815502ae269c89984ed1aa211042518b9912e226f44c0905d12b5354649981a119ef00944dfc5f32281269e1d481c10922011c1928f9900e637c401281a104f60acc4b88d51027a11044de89bf135e269c2528e98937b267482c89bd0ef633dc31790c29be30454159897102163546235882d1aa1378e2e39150833307cc0cc8c67075233f405492329377011c0398412933b20947c5493384f64b523bac585257e18a20ccc7750b1a189432a8198882704547c48d1083331dd40f989330a3214547cc85d10a06104c61483350b1a187c0cc8e1f13762eac08882e10566267457292f71be2378c96c499d9aa226724ddcf99225626ea727c29b0b89387e15c882d1d2e357c7528e4d1dca3bc411b802d03c2154c3a74d51904a3bc24ddc0471f3226ec15c815b105a041c6a880e90be60b824ddc111137537c64d78443133526ee25182e1056605e40e083cf16462b9497b92d924b226fc7668ec50aa63a420ccc42b033120964b5856d12d90666217846b008e01cc97e9249021600940cc811105c106661298199086210942e244138eea07cc49985190a2a011c0398cfd014e0294054858d19da187c4dd83370826209496b84cb003e3e540ad84171be207640cc8d109be3454c0d04d519c22257a209c9bb19fa029420c841302b610ac2468fbc937733f405380a505ca02a40238f9906863d7418a89bb091a3e5494090dd1aa24bdc98a82b325da378e77684d312cd35469848b2293773e6425181c10f321104895882c8f3325c43cc8af9137e15b44dd4cf7a51e25fa3cccf8b131e3c543cc89ae8eeb07cc49985190a2a011c2e885851aee024c61483350eea270667b91328eeb40ec2b589c1016a02cc1e982e5001218a40aa815709221dd46a84dd3856604f23bac2e5064a1dd40ec85f303360f7c4b88dd3022220b26e9c96f0bae3e2c2fb87710e36259c94a84a50812264a6a8d03b0ad64b143ba49c382120aca4e0d03b0ad6160c058824f04a20024314815502ae07042488775808e0c947cc80730eea009482681a10b6e09ec21f82b30232110408d8df11ba626746a889bda58e41d44ba499d935a270c4e089bd09ee26726e9ce4f1ba6387c6b08ecb12362e723bac1150566042c235882d1bfe3bbc0b687749aef029c05485829267146428a81f3008e07e4053824b012630a42c686250caa07e405a8ced0a3217440fc8249049602d405881fb0c8624ca6b3c2b90566046c1458d770c5e395c6b38eb11c4e031491d4d779cca3afc6bb8e891e2e03345bf4933803e3e6498b8bab1f2a4374940928525da2c8c97b8eed1266134c6f1891b1149437686e815aa62f002426583ef0876067a416c82d10fd35464d784a5134d246e48d8d5083e714640f953158be60d0c1889255087d4b5613e8024a5970b0c46d52c5849e075295fcf93001147ce1e981c10162160a895c151261204f278ac6310bba2b22779c5611e8d1e663cc86fd16d933c696a8a228e472a6498983a725961c8c10c8c918b2a10221d3cb7524c60e9c5a942198bee1de437e91f283e7024415f804700e617440f98c67062648cc1c683cb0c2e0fa4247862902a2053420e80250b16087c218819e83e70afc7cc85d1043207cc532cc25125f0ae4045482587d2124c0a88c5c83e707cc10c82bf1f32174415c83d581162d520f9c2bf043e299419b8219008e2094039851507aa07cc96b8025083224ba1eac2bf043e16341ea8f1494933b9c77983c114910f5630f81fd033a34040438f9900e634441f382e1056e33c42188c2b02a2324421e8b2307aa4bb405b8eed02c60ee4895836b1ac532462518437164643cc53f92d924b229b45b38c91124543ce8799259089e2a1a92cd2d925dd43ce76384dd1c293c5678a81fc96b32d641534f158c3e06747cc8d1107ce0b8415b8cf1086210ec78a843d056e4bb455e844f09aa43cc69d4f159c222a22532c219008e024441282bf1f3217441a180231aea087c53281fd184a09240044a65808e02441a18023057e087c2c681fd0c3e02c405a8249008e02441a1831506223d74192846b01220afc5328a9302a20704770cff702312a4e235815b1f2a0ae424684a31dc2493443f85cd224a2a4c61e849f18653b86708867094cb024415f8ee102a2))) (q (q (ReplayFast.packedGroup 6 0x1b648cc828319ee0fce96f930525b10db6926807304e60a0c370877b20b20c8e43f810b00490706084851b043608740d9831b011a021c04882bf0a7e01cc2e881c106da0c8c1ab903b208a02d405983cf0b1a0fcc172861f0b8a26fc21682b3142e3b24777862f1de10db630b86290b0a0db22eac3f7029a0fc4930849286db185c1f785c507e217cc25e8a5c8647023404882bf161a0e34039836d11f20c8c1f98024864701cc3ba8323004a0454260c2e105664bbc89e8ec886473e640398af9094613042d88322898317142f982e105660c5477683a78c5e419c6aa436d80e6009489e8a168383042428d81b303460c6c04680910a7e01ec13981c1069a460c1ab83cf17560db20e0c1c1074d0fc6246848f071205347a641c18b7a01cc1f884bd09820e240e0814d00490fc62db85c3175644fc8c443a780f609cc58683a711f201cc1f8893305c20acc97793031d810fc62db85c315f2128c191d13f00490c6e15f8f990ba20c6c612808b0caa0ae409984ec86371c8c27d81090a3614fc2e8831b00e60afc048808704360874926832306320fc43ba858d0c3e10f42e2432387e2068c19185d50c2e0e1431485c50b0a2d422eac37115ca4bdc220837d079610fc7fb85d51846494421bd1990ea230d218dc72309f6042428d821d01220afc29f85d112060c6418d87750b1a187c2e28a29086e1232514cb0d16a628a447c85f3085a0b8415992fa96a72c342fe876f1e3e2d4c47c8af90baa17cc21682e105664c1c3178ec896a710b450b49038ba2042429f84fb0a36068c10d821d0e46021c15f80731206185c1fa86290b8a0c8c2c2838516a317cc52e4b379c663afc176871694bb0b8487e8253016e28b626089bb8296123a481c0911f32240c1f88b0d06460dc41be80b501660f348c382e50c3e17144dd8a2911f217cc15992ef1bee3b32514cb0d14332cdc5b049bb8b2e2c342fe876f1e3e26ec47c8af90be60acc70193069377165c2f98c2313c9240e1f8807b01222c341d388f91f320c8c1be80b50166461c17289bb0c3e0acc2e285d512064bbc491cd5520ce3b1a481cb0d00f60e9c47c85fd0ede3c7c48193068e4713ec084851b034600840118091057e14fc2e885c30b7a09cc13f8c25124631fc4dd872308823fdc2448111250127fe583914916051c8e63f809100f617ec1b884a314321c8c70f8a2d1452476c4ff472399e22a6497f87229433455457c8a2325921c8a4ddcc7f06fa0f2c2fd4923857e16f461282730b86024403d8323069a248c21c848c92470db497b924d05061b843bd905921d50db658683a712060db23afcdf720b22be43bd862f0ebd240e6fb915515f230cc427d245094a15b4509436d86da4c0c353c6a7109d23e653d8a7f14fa2a148698a7886db26b41b6884f16d2282c5b38b4716ae17342ee927c909f45544ed436d8d4e282c14186dd0d920db41ec8a968d4f3e2c8aa84a513b10e9e6788a99259a437c1d345fba4aa3fda2c7cea91d9a358c5ce8e20821314fc084450d8be224cc2e243a59e3a1dc436c92dd13c90c562eb85f71f161dbc2518f1f17564c1a0ccc5530d4d04260cc81ff008e0c947cc80730ba2145428c831504aa03442c5809304e20ea419c8335016202d411f824104860384314815502ae042489984ed0946354422082b308be2e6421184290b8a09cc1d2915310d2417497789cf14ba213c07a8dc8874b2b4492385f70ee21b6438d83a50506069c2fd410986ae07042488047064a3e64039858f0a1a23e4084887f1d12374a47cd25511f20acc6a18e448a1b011c7cc807321ba042492a846b11f20acc8a9811b1d8e39146aa8e151cde05a426b8ea682132c8c15982b90536042428648f9864a4954829458fa5ee3e4c5ac858f0b2a23e45a983e116c123e64d685fd17961dc42b1871b16a243845af48238b8e07fc9178acf148a2af4308931319890c5618a86551046319c8c39232904706640ff83150caa16342b585190a2a011c7cc80730ba21dd495f8157226613b425183d3088223e47c588231aee160c049824f04a20cd46a882b31236454496588d8904706640ff913307a6011c41148f9833207fc18a86550b1a011c2e8913307a64afc28c85151f3201cc47c8d770b06024c12783351aa20acc48d88ec91f306640ff80470ba21dd489983d302ae208e03981fb0496008c6268343011212dc05b43a5941a438450c43158a3214540cc81ff064a3e6403d831506e2319c18983a919fa029c0548cb713760acc0ec891b11da183c7be83a51046248c46288f9120617342b4849f19590e9682c87710e060e925cbc2591e2a278a1d2c8dd11c615a424f83a4862b14640cc81ff1f320c5417082b3172e0ce467e80a703b2246c47690c322a24b2c46450c383322e5c19c831503fe33f405281fb003e3df408c4b97862a0acc170851903320c948618b9722a2414e82991a7a5de2a1a829d0dd22a6128c3178bab20a5454e96c92e6a2a33a4472282011d3d2e5e56882b3064a3e648a88801175605440a68b96a2a3491c2fc877125ee4bca861c315056614640cc83251f32340448d88eb03fe07ec011801f05663e64680891b11da43748618801175605445cb50c385c2414c0fc80b1016a0d5c265931125d9414e96391d49237246c6a290531c690c5618a8073008e06640ff833919fa) (ReplayFast.packedGroup 6 0x110420f80f10d4e480c3af8b0713e22b742e68ef3050d1d7e4d6841b083e040c22080f113060c643af884f084e3a647738ed51dd60e4c599484fa40644e442784a502fa22023afc75f1c41213e51089c116511a9e2fe8af90ee21b6414385c70d4e213c5078a1f13f2158488749bd8882123c2518427137a08666788a99093e08649318a3116ea27062b08f748433127c8aa8a2b043126f657c89ff1307218455d817d0635248e03989038a36230e2df84fb09fa107c082917a90ff042404285d10a2e3e641f38f7d08360ae40458869886217123bac5850b0e1dd43149187196d208e042810902ae431a3ccc44f15d11d4678c8b0d24020b0c53684a514a51b6e36d82828e9f1104276408587e6021221dcdf10f010fce32a89c08647173489043158b8e30f42b4910f0942126c54d425382660ae20e0c24d03a9021618a808507de11045a981090a7e3e640e0851b0b6613f41298323092644ac4e1432398fe498421f4253811e437419141c18a7e070418a808507de4bdc57284410c2e2d4c7cc85d1008a06dc83e8f450be60b8415982530c5216142c583f3012602a41c48b51092644ac43f43f38be60fbc039808920522972129c3ef088205540ab848f027a128c5144085862a185c5a981c1021214fc2e88085008a06dc21d808907560e04129858b1205094e02281b720fa0fcc1f782528b1f09442c144c1a0b2483c3b7877b1e3e1be492788c2854b37d41768de084a7063c30b80731e8a123c0aa814b0c5202dc2c28253054a297221dc045036e024c054838907de185c7a2843b09190216084853f03820c545a980730ba2146c2df84fd0e9e02140478025029a123c251858f022a4b64260458f8946038c08a810b03ae4b9c43440858e9e16cc2df8f9910460fc4246848f010a010c63f8389202a052c05a827105ca07542c787988133384415c8d67023602641628e571c4e48ea2c7c43f24aa0acc48d8dd50ea2163a411c617094621ac930849302aa2d543ccc799104619c2435c3cf06ad208e7cc8af9172e23aa3a7c1fb0b6616fc03988230112023c01280d7029a124c2478c7f10d6161c138824308561d3c7748ec91de23a5c76e8dff1c3a0eec0658055171521ae49189f31612260c5738b0b15f6042c4358c08924716fc0a6848f0856045417082b31c21208e4b8892318fe0e241e58ad1087e4954411492392e2185c246849309460554314858b15a2248c2138a1692472a247cc89a7137a0964476490387de18a47a2815508762fda1f9c617090e10ec7a2431592060c545a981c1021214fc49183f313020dc41d54981a5a626021f9c923008a06dc00f808903460fca4e1d0dd10fd0fce1d58c71016a02cc1e6827105ca3e542c686252502270c92681111492466414183f324a1292636b86e10dc61dec82c92511417177c61a49c382b60444159812d1c21248e02281b7031e007c04481a3135a3e4c97b8aef07560dc463880b501660f341388f950b1a189494081111246491c56849238566248c6118ad092472d5c9674903862a01145a981c10a7e3e6404980a5015203446bb83570b1a18940d181b7003e3e540ad927308fa03c458689ad120649342e682890dc21dec30e90592455240e08882b3025a2c8a23ed2f716b10c5618a847d161a23e218ac31508fb042428d808f09fa2d4c29f847c8e9f270c15c447d8b6616fc1d58c7f22be3d0c89f8f4c862b042429f81c116a6146c5af85b30b7e3e6458683150a06042429f81c116a6146c27e8b5f0b6616fc481858d0c4a11f477280930086282c8b7815a88fb16cc2df8a4906ae1d3c220847d087d1d3e50581d51492248c3a74a0b814e02c45054a49815202cc505c0930026010c7ca815a8e9f07ec129838d0b7e0d5c3a785b30b7e01cc89f8025010a02da3a7cb0d1f320294049802702e21d3a491cb0d09462daa481cb0d14150c5612a80d10b0e09c405880b50486132c1ab9137016a0d5c1c6836d08d649540998af70ea23b3418a92ee8ea318bc491474f8ea21d3c524890316c34954159474f8c5e4c2c7628e91123645447228553046e1d3a505c56b20762d841e98a0a96c315ac2c180b10996282e89b8751935a1d449158a0b0b9a1e0478f85fb25e91d462fd875096bf042428d84fd16a6070429f85b325ee2d64039808f004a16fc1d58c7f1e8644fa5accf93135a48bc8fc8ad096af231c12c894a96a7070408490d496a34b64251848d06e2253c38b8e2918652c168a984a3091a0dc497190590ee21d5c4af8a83150a2c0e27b85630aad253e161894f1482307c51f4aef9612260c5858b050ac6485a514d2d910fd26064c08aef160e3f1458149039c623c0c1768ebc8ea3175c82c8f21260d1c8e26b872305da3bdc6b2835d1df51c8e6a98eb306ba3ada18dd0ab1a750706084853f0ba20afc048831b0382195461285b90c2e146c1c6821d0eea16321b6c0b1016a0d5c80d41c1838213f418d808d012201cc1b6842d8baa00921b6c1c10a2e024418d81c1071a13f42d985bf057e14fc7cc85d106da35d410f436d811a01cc0fe80b1016a00942658357227d0706084851b0366068c18d808d012214fc2e881c115ca4bdc1b68323085a185c1f785c507e217cc25192d8885b0db4191924d15ca3e64039838d0e4610b2191c07306451c8e0458009053e0aca216d0590ee2)) (q (ReplayFast.packedGroup 6 0x39c5a3849f162d039e24e84a11651013e04c870f231e28bc93080b501660f34172804f1f364c0c43f8b610fe9013e3878099064648ac1b886cd231e0e3401b8a2f016a49841e689f10b1a18940ae848b03f229948c1807901ce146c2d984fd004a1dd423583950202013a366c99b135e263c19483a281cf00dc3878a2f079a27c42c686250a2a039c0b043a387b2127436683a30b361d124dfc51907611fd63fa8ef892bf3a2c7ec8e3890ff3b0476a862f1dad039e28d804b01cd1b3e9898b4909422caa1dac07910fd039e367918c813300dc2e885fd0ee21b6438d809901ce0ed44af83af066a0cf428a8d13109e29224afc5fd0ee21b6438d809901ce0ed401b895f1491213e30b8a6c8eeb1dd47478dad040e390a1dac03714c5039e04c853f006e0ed407384a31f16267496c8c33109e0eb44afc079231e185c2e883b1223a1454536484f9f16171c427910f0ac62a8c55791cf0759213e24b849d1679039e4278bab013200dc07383b08eeb1dd4100820b1b511dd66cf82031c75039e04c884f070214fc63f918f06e229947e58617076a1c3c07380370ba20cf428a8519004a1dd453685fd0ee21d5c1709153056628a4161862f14822c0c51f47758eea18942c6856b0a9e160c386824f130224cc0d047758c2e0e443ba8a6d133a17f43b886d905c20acc4f98eed12be2606161894c92bf26742fe877b0df20bc438682ef1b5e3b0c0b4823100660154060484f813200dc42783ac8ebf1d7c4b3484f81ce00dc8c78c710166461c3129022876b0264387853f006e0ed44278bab09464b9a427c70f0a7e4b9c251853f18fe00dc3878099076a0fbc2fd89ff12be236c0d389d2876b14fc4c08371075907ce2388009076a0dd204cc53f08fa0264427922f12e2294c2fe87710b8e07ca4d8c8dd0942237a427c09908fa14fc57340998e1e11f429f80e7006e463c51791870c4a026491789e502c203c49078fa9262626c204cd261079a02d405982e5109e2be44df8a6506e202640d1816101e22ba44a7862f24aa2cda574c70d0982209204cc0b50a3613f47a681d502c200f4080846b013126fe4df834294c70ec419292f093ff274c8448a3293e724dc8cc894c937f012c0b04271814602b413849a78ba2162c3148617196e0df419a83b081cf14fc4d3803701ce0eb23facf0d0c5e3c3a104c9f3054d039e38789f1231e32dc638807906e21fd44ff89a714c6095401b85d10bfa0ec488e87710a2a146436c820901ce29b488140e7996e31c403c8aef182a056457485d101ce26fc5244aef94ca2ba601281a104f629264f2897111da069c96e42098bfa1dec37c82ef257629b48a982b3129a28fc520862f1b6a3a6c1048c1e93ff292430b89ff134d292652489a78e1e27c4517853f0b8e11f42fe877115ce25c49178bab094607ce0f989a7153226942508aa695cf2be4529c4a3175527fe524870f006e174429f8587075a0ec488e918f0a2a2e8c5448c7f00f227fc5298a6d92662972532c14d25a1298e11f81f894bb0fbc8054a53a2a60acc7768fa10635292638789f1006e22541d64a318c5241bc0ae4a2fa31e0e224f8c0b513e1213e42783ef091a460c2fd484f87de2c1223ecb0d08f91d0e11f81f68cbb171c97b884f243911f629f847d064619745158af90c5e1d0a515d22b154a4c0c8e18ab094533a7c6d7820b1c8924665ad8919167e2c845318329038a39fa510c25903cd287e0588fdc93ff3b9465949f382220ae23facd770fe927c60548270912b463c638470f8cae0af401b85d1112a18a4387826b1fd60bf2387c2bd02ba0584353870e8e871d0c90e49c182e226f60758118930f05cc7ca498382e23e52491c01f1771225632b82bd006e174431485b90a3622060ae816100ea1a9c07286ad0096002443fc31300491d0e7c584a5130e446a367c3130a35197619186cf06461d0c32e484f888a26cc88d47438f1e129492f470b802a008c8c646cf8e862aea32ec6cf156116a6135822685ff111442a4085968e0ca45944037810a195c15e8f990ba200dc31485b90c2e0bfc28d8c29008e478400485a906ea0af417b8471076a087c1248fda8b533034385809285ff021432b85d1057a00dc3148f9901160bfc32e85bb02a2146420f42ff8cae174415e86290c2e00241b891e10b52147c19c835908ed00de042803705fd208e12481fc8ebf20944b284a522491d0e4c4910e8d9f129497542ff8cae0af47cc85d10c5216e404583750a36319c00482f708e20bfc32ec57702b50ed67e08fa285ff319c0048be70d4e3d7404881fb1f4507b62a981ec806f14640428657057a3e642e8803702a218a404582ff01c632f217fc2bd250900de0428f99006d097e38d8aa715661d0c54c4037a0fa011432b82bd05d61744314861708ee022c1da82ff006e1d7c0db81ff012209ac8f08471001212a41158ffd060e0ddc0ad900117ce097c06b865d0d9d1d7e15e815b0d4f008c00f86171f2a2f9c0598109996e0022042c109010a3e642e886a70206055c53246a7821231340424109810a042429f8f9900e6174441189230346011483e887f0b8616f41398193083e106c31481b701e2054408180ff0882161404882b9004a26f44d686a723ea2a246788a99109e28c45ba88950b9a1d7a427c5c722aa28bc420875f8ac232b2353c9ad0836) (q (ReplayFast.packedGroup 6 0x1294042439f809e0afc01b83a5073e10ea214cd1308590e9628c804f057e00dc260431d857e1744113843b0b162204314425f84be00dc1d8825f0a320c721cfc04f006e155218ec04f057e1c3c01b85d1044e10ec136833d00c24c241ea40fd8caa30940b0815d1462185c07e898701660df4004425f809e00dc15f854f036606d40d1870f0ba2145c28c8555044607f4058825f0caa28c212fc2bf044607f41258249016a02c403b81e908de187c984811104be0fbc1cf8801091a053413f831d00490e7e1f790dd0712008413f85c5073e128c214865c873f43745fb839f074a2af21cfc3710bfa1dc43ab855722aa09d42d08a410aba28fa12fd24721ba17f43b78f1f0ee20df458684cb04be21fc47c8af9260e3bb4317839f1879197657c8a168aaf3054980887e8aab0afc2e885550b1635d44d380b31461153e21d84c1844a01dc11385d10a2a162c3858fd70c5111f627e870a88df088c0fe824b0b1910ee11282270a36099427e81fc874317cc93b439d844a089c13281fc84ef49b47f9404f8a7e09dc32a874f009d0db625184e8862b126424d8ad284ef09dc01b87f504ee013c875844121ba0b1e19c8b8484ef013c13b8ad1089e2af213bc04f088209dc1638c8122810b1e13b860f0e1e013c22082c724562a1c4b78abb21d619c462e42c784ee1c3c027844121ba3cec62e8337067e040c1638bfb09460c5422084fd25ad0c562208c5d02060ae42e88f3b224a1e3c42782c121e6496457a42c7867e0cdc1f48f3b0c2e498428a848f0826270213bc04f08820b1c5c28276858f013c163843b04ee1884312804f062a1454027844107ce3df461580ff067e0cdc387804f088214641ce83a10b1a153c2c180ad06da093c96b85b703410e8650f8271082604621cec0b313e2163487691f31dc10c56220815318550b1e027803704ee057419f833700ea110496b801f130509de586865d098225ba027c53f009e1954387803704ee0eb48c98bb5095e44ca13bc04f04ee1d7c91786550e1e46845688b990b8e0b1c9619006858f2a645658ab30936471a162c3e90926054c20f42778e1e013c32a91a104ee25bc5cc8ab1152e126c23e42778e1e013c32a91a104ee0fe426682c517320c5460c877b0df21ddc35c87710db21b1c2eb85c70d921b3412c924f20da443c163839d13aa126c4ec439d834e45f4141821503ce09e405e8031023a3f4a18ac5c707e24ba488742c5933a128c5fd85c712da25944b0896b0ac211ba13bc04f0caa1c3c13b91a1173109de13b870f009e13341ce8323058a155c2eb85f70ef61be43bb86b90ee21b1c18a93010d921b347c5870d034e0964836910f02de45f40f38215023a0e84819455787e220ac887427784ee0e7695a8a2a84ef013c387865523422e6426685d70b8e09dc4a3910f13fa4744589846f140509de2eb85f70ef61be43bb86b90ee21d5c36385c70d4620943a2861b13620c5412c81a720da493c10a81e704ee45f48aa8167017a04742d090db073a155a351c5d70bee1dc438d896321c22592162c9630652258213bc61b20b21dec37c87770d721dc436c86c70bae45f414189b104ee0964836924f042a079c1088167058a02f40f8811d0d4606023a2d10f0ad227542b48c190ee21b64545874522520a0a412c825105729ec2508a78904b30643b886d9221e15a456989e711de44a49134099895e13a2027c099006e013c1d8882515a1013e04c804f15a20ce4412d22f0ebe171c54c9007093e2af23afc611159d1c0e3098ab2813314fc04c436f86de2aa424d8a8e8d9b15a42b18a9486df125c24f8a8c8133013c01b87f50c1e013c387809906de25bc9158a87157613041f4841f0ce3040c47589e3152e21842e6849f23511306901847d8c1e2b344f18a97156217341b9847c8877463c1c6436f8132013c21d8f3b07d2107c07880ff020a0dbc33884c117f6128c7c585c70c1e1b32260c5d106e2463c01284fd0a36213c0d1894f098119c604c804f0e1e10ec1f4841f020a03fc79d86170ce2463c0128b0509fa104a338cbfb094619c21b7c099009e1c3c21d83e9083e041407f80f11e7617444ce84a317f6463c01284fd0a36213c0d18b0513022ba204cc60f009e0c941b7896f24561c0c55d89e3152e0f6441585cd093e0dc4346809917f51c0e3078acd15762a5c558837310550dbe027836f08762fec2518af88d9b30f46198569093e443221dc43b0ebd1b262e388e911ce23842b1846e88772be42e3843b13122ae4554846f156d10ee38184a515190fc62b4856315b50dbe3878c19009e0cfc19b8325006e0dc403c9233071a498405a89f10c2e0fa41f881f9230e13f428c862506de10ec3ba841902c110ee21d88250e190dbe3bb86c90ee21b341b7482b93c62a5c1ec85cd0ad2127c80747f586720ec23c0c1a711c51d164ea81a711b91c0e2e385691ea91b363818a7914fe127c91646b3820a058221dc981126634444c0436f92e622744bc83d906de01647be882a8133128c60e404f81322b44027809924c600dc29f843b075e0dc44b78323154a2aec24e847d959a158c3c086b3165a2b2221dc09924c60c944b78d4306462a9455d849d20ea168c21d828313c510ee3708f890c39013e04c804f15a10e563128160809f026429f804f08fa039c915832324c62eac251843a81cf) (ReplayFast.packedGroup 6 0x6b45334b05858628ea581c8b523a623ca407c0d3027601920dfc347004606fa403c01500460d1a402c339062902b60568807092e2012056c49b093e203a03bc07300ee1e2a055c0ad01563d6c16f4af988320d1a57bc1ab2286416257acc7f07592ba6011802104fd2b3e15e86c894370ce48658c2893671a8c66e87490b2e449a4d5d1b30d45247630d8a2884c3185413047c98c2e2aba3b3c4bf0ecd1e0e19786a28e0f1d04259d0830b42143a203c565109d031606380c519610d262ed8b7923310bde45e8a1b03522502090c4410c4613b4090418f809a1e0c1a341218b9e04842e9924c827b14a457c829082432b3c2038441024203c457b813d0236174431385cf0ba603dc58182b315ea0bac0b089b309660bdc3838c9d011a1f2421c818f06220d220c7c5d1189233ec6138ba5043a06f40b48ca7031e08340ef8c6e8f932c142e885d306811c1e2e885d303722e4c624804718a21d8425ec36118950bde22089b302e203ac31387c90b9e04f415985a70c4616b417b82fd0e0e247421f8f69097a3e5248ec43913551c1e2d385ad04c63e5425e848d079210fa17bc1a302e209d42e782b30882169c31386230b5a0bdc383843f1356087c48e8299177526ae2e88ae90f312476313839f1952087a3ccd207123a26aa383c2c101d6173c2e984a30e0e1e6497b4b05974a0d8c67744b381d6188c27484b3095e261a581c111024112ce31186270b9e0acc17e810f0f9213a42598f6895f716841414af58882188c27685cf0ba6013a567c121159e04442e98a36959f174c4eb8acf04ea110409080f115ee0a2c2e7813d0566176c2fc87710ede1b643718295058246644008afb0ba2174c57a88a095f717442e991dc95f319bc3a94af781e2189c7cc816095eb06ac4cb412195ea048408f80f10c4e058401d8b8e95eb2bd42e7886095eb11242e9885494a7159c5294aef9fa214220e4c22d03912ba62208c31185a135426e8d22951300745444ae78abe3d2256ac4c717052b4e2e885d30ec12b3e2e785d315492a4e31184ec951317442e9801100f20eb41a44a7986822e92536c5e1250d29967fc81e294c7174c79844878352428a18fc31f090e31c2529c1ad109d29266278c109457352c1b18e5e945306ac4274a258bd613243064a19865212842b28c54942f063c5d84a0f8ba6280e30b862893ff129484549fd806202f403e856900fd27de4b489f3926e06ac44d49bf82120c4c00446d1888a306a05fc20b017e3d5a12ec6d104b926ce313815a9363059c065868e935f092c0fe49a78c9a0e9c30648ad925623140d688ac933b069c0d48a249337266c4e581a712ad266e0d581a91269262615e815c930714bc2e2498184721c024bcc3710919253e32c8f60928f01340128337037d2466037806d1b2d23e601180211729194632884ec8efb032c3be42479c52389a083c197048e074a01ec03d020d22761e383bb09bd21fe029829690d3093c0ec484f909e164c908484fa42617e2415c5cd214906fe02681be904b172468685930b2245fa249c5d90ada18c2190c5bf091e124c19092608f2f1b543cb455989e61afc37585590a15200615d826b25591fd67a192568f4312fc5d544378bbe10da3ccc5df1a3618d23c7c19b03ad036606c8165028d1e1626a816917b51d7e16a82b48ea30b0492e474f893e15948f64745893e1a32391d16125ca3d7a2acc559034607a410f470f82360ad229dd0cb0a35071e29d92c48137062404d81c68e1b00c484b42d182d60b42385c091075d1b362af92c08ab3157c2ac46c98c2a48d2351c55f200519c60bd8784810302fc040465d8ca2321a237c64708dd18b6307875e8b0b17348bc455d8c223caa23ac61308e9155e2e491d68aab137c6458f7a8a9f1724684426384d2098c05b44b58c9612d427544c189361a22237c5e30c5a094488a443b897613aa216c57f17e50f561c0848c874f0b6416b80b6874b11242278b448743129431a439f810e44ba18ec0470096056218ac07300f20eba171c9f7141d097e18a8ad509422b7a0dac499238506ce22784550f4105367f6867481fb1dc45ee89b281cf05ec1724085891a124c5d68175016d013e3cc9250806f00dc04287f50a7e021402782bf0e1e00dc2e880e7087606d4171814d184a03f4031808a829b00dc387804f057e021407382e3087606cc0da81a30ba21f5c12f83ed083e106c07f81032082009404586290b161614111814d04333fc4609414d8ba213ec820808b074209cc220842f0856053482080f119e20c6c544872304310b8e91482b884bf013c01b82bf01ce10ec0d9870f056602143eb81b50ba20fb420f841b01fe040c820802504fe022c27d8868829b053477590671ac1053677683a71fc9039e02782bf010a00dc19b85d10a32446411386291746185c1c680e0810b14fc02782bf0e1e00dc04282b901ce26fc2e8822704da01941ea40e7810a013c15f80370a9e02c60b0815d01ca32f2042c037010a0ec402780370a320c72042c5d1006e013c15f80fd073e089c0da81a30446064403b825f0e1e07f405380b1016a092412585170a320b8c0428ad102220fbc15980e709460e94670815d084e30540a69236874b4934572929324a1039e981887e810b039c6808a1909960214549815d04fa3e52042c2e105661d4443f89191d96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x360c1208d7f00a603ac6bc800d00da019c5aa907b0cb61cec69940ed81d635e400380191b0608fc6c082411afe063400680b500ce035c01090311fda07c40a3855308da31c46c64019803235fc6c280ed01de007c150822903ad006600380a700260064085c1df16b100660068007016a03ac6bc806d00ce008400c8d93078e042c6c582331af6014c59f90550cd22b4c6c082490e42361a085cb3f0a46413c295401996aa014c59f800d000e03ac6bc806d00ce41543348fc90032361c3908d7a803309246c0818d20920f02006c0eb0cc9001e6bd816d1b2a2d540758d7902ca001c0068019167a042c05b80b903a635fc033801f15a60732003c0071b16042c01082338a3a0d5a003c16d1b2a003400c8b3d021602dc05c81d31afe03ac6bc806d00ce148c1e28d7b02ca001c82841cd83fa3602006c10b01de03b40108bc3177e00342968d8a801b00346c381d3046635fa0b6c02101d603b4077810b00322cf405b8bc3177e074c6bf84bd039a02e40068d8700a635e40368067051e18ec6c9816d071e1a7c146830f1b190a3e59e82e9053e3612146c16d08f6163c31584ac8217042c0c18d8a84672b1c146410b8466074c6bf810b16b636041d980a9001a361c02980eb1af201b403383cf07920f446c98d8d1b2a05b423d868f02fe0dfc1838d3303be0a366c28aad1b0508ce5ad8d8101d635e407781831b160f3c1e483d11b2612546c68d9508f6154c48b418396be363a006c0eb1af2035c00682330d42060c1e983cd0956364a0c1c00d01de03b45e18bbf097a08cc35080eb1af205ac06b80210a62060c6c68f4308da051a0c1c021001a14c408580eb1af201b4033816b03a635fc02980ed01de073482a86c50466423c35080d7003e2f0c5de8bbf03fa160c6c0862b0c6e06341688cdb0b8a060c0a3828f051a13bc2b184748a6303ac6bc802101de08cc35080d71b260c3c255d00d1b190c3e2478c70839b07346c983bf219e3632186c3b71b1d08ce08580eb1af205ac0e98d7f00a601b40338991071d07366c783b707810036006810b96a2363a006cd9501d635e40b581d31afe014c0368067177a2f041198b5520aa0e3c80f8fc90d3e407408584ab1b16148c29883511b120034187830d0e620734147828d208e36143338d330ede0d8c02c85f71b22182444744ab81d635e40b58439085e364c6c8862f0956363a119c5ef0a3a36540758d7902d60b040e98d7f00a601b407780ed00ce035c0108013003e2f0c5df85c509f207f46c0818d0466336c0f881ff0aa636345aa838f15a61a840a381bb08da35f47a181a91b2619043178ac4878310e46c5423380da019c06b86c320621a8483d8147078a0f042368d8b1eb236320e9cb0703a508a65df8bc30bde260a0e9c01f03a5019e1198229003e074c11980671b2a08f45994b5f86c204ec6994067846608a400f8066846735fc1198d8104522d6e00f81fc96b301846994b5784f647bc8ff4b558776363a5a9c42f1b212d460658d7a969304bc0324b47833e07f259fc0c91af508866c08d7d1b060884100889a967b05c40ac4b37971a0d5a599c2a31b0d26466c783b7077226446c54b2b81a602da594c167045e1c02585c06f046a407a09dc3591b1201041af8d910276018a583c2a11b090c7e1e5831e860f0c1c7cf8d8895a701bc85b4ac783b614ae6be8d8f06c234cc6c2852b06be364209dc13b1b09264621c8d928e77030c6bd46659af205946bd465b81a601940978d848a63148c18283c506a114ae09d8fce897b14c429544a7857e021c0b043d7a49e327c913439b8c9210b42c6425384a635b41b08f0a84a70d641ae8d72805b1844016423b8ace15944c84225889a114c5a1421785da383a0f6ca81058628f20ccca83058628fa0b1d1a715a1051678d8a72820f13c429440c78c922892016c613155d009e016826b004e2c4c0888b28805b09b41358145005a041c0978bef04d609b40a2802d020e04bc06341078b9e0ae459580c78242333a016c627026200ec0b0402784d6173c985802719920d9c1b08cbf15a63302013c627004e068c11285d10b9e07fc2c385470a3a031c5ef8d27005a31dc08382a1199100b605d802d03ba1cec82540c78b9e17442a385870c4e009c0d1822504d6031c1b583610332058c0f6811b0572333c2178cc083db173c2e88547215a07b429c8107054233020f6c5cf18d2094c63e416386c20dac1b385d10ba607fc33986750e5a19f432d839107b20f5c1cb834119e633e467783c9070e109c563846d19f6058c25341998a3a06645f28bd9023614e45e681dd215a199482541998b9e0ae45e940c18b9e458a013c5d10b9e06642c38547004e08746248c5115a612f2013c0510ba2174c0ff81ed1892314462f834106d60d841c88c571896109c29c876118b630e411d8bc9004e03040b48c1683db07fc10b8b0b19ea0ec46468cff06c208dc6778b070a72460c33d8c6f19e61af40c681ec8333066410e836718a1066619283b103320d9c5ef41998ba2173c1b3835d0a8e161c6288d271a0a147410b8c95046e460c68a830707360662563c5d10c4e09b45fa8ac700e634ba595c5cf05722fba594c5cf05662e7a589c5cf05722e7a569c04715a52c2e2e885d306820134584c3ad06260d1a583c3b117ae33bc8c1865b072e33ca4aac9c912aa) (ReplayFast.packedGroup 6 0x2f5616085eb17a9131e26380b681570b5405583a68ebf042c3af83009867261c5128f9498630c942104c2d8f5e309e0788c9c98470c9460fd169105505be19d816e983b3c944f0463f857e4262232c46509d912ee32684bb05fa09bc326863e983709bc2c1cad50b0518fe7b4842d0c7d305e16083d0982b09bc2c644b189624ac2609c2bd0c2a320a608cc630b2a47b2607c4a1065e11fc2c985951f76438a447c88f18212f6e2268bda98130af46364bfb834616a25f9c1ab09e209d48d7914697df11a432845078a0e45525f3c6490c2a3cc42d3802713063fbc124c19103fb07f44d782490c79057e15f80910e16057c1b8922097cb11045c84bdf9f7e088a5eec44523f12f6e447914e8d0312fc8bb418b8666106a03ec033040e062c03e868119b52f6613a80f11f192f5e2b284c097a719645e8c2bd06012f3632b8a629797158482f44c18c26130223fc56508fd2f262ed90ae978710647004bc1809649aa2dbc2490b6d2efe71e86091c852ef630d911688cf179c23342dd85ba031a2c1c583074e0f423cccc7b0d990bde3cc82f69773188c3138300976b08046ce43f785be4574174414d87ee0fd40124045808a06f206cc0d9029a00aa5d0c3cd07112e7627881ab0a1d2df62e9862891b346c4468c8c7018706a40d5894a80b705dc5be8a1e805700ac061811d00b5233646888d9088a23321d9c56704b206a41d9498f931e2cbc2b489b4931f159c2b2898e96bf12945af4b998bba12947bd46f38de60bc25cbcf3d1e9d2b9e2e48ae6972b11448fd4b938bd60c4414c8356971b171c854475189de455a270c7350dea05f47c0875109c12e2e2af8a288133115c04c4b83858627125bdcf1f19c51cf60d5873c96f32a2c2228a8e96eb00ec82383b086430c8428d4b47897e43dc2f5860d02e60e620f6c1ed158916de2db85af0b7a170c5a34299898e0a62447c565111d175624e91cc877b007c2ea439f857a0e7a185c3bd06150fb632b83ec8287034c0a141eb84d607aa56ac5eb15a924660358918951301cc5444b6b82e23ef21d1c5cb07452da62e58fc2810b0fbc042473d8abe1cf25b3c64f198526962e689a48bab004c2ea48818c4222025b0c56320c52d7e24e927094bb185c52e45a9857616a25adc4cd25292d6624c90d2875309ec8ff436980923e12129c04706260ea41a2424b84962f420efc1df04a60d8c1af835b1ad5077e0ef8b5906d20d946b74b599e0a0dac6b441df83be3c1a5aad0771db5292608280ff21e11a5612681d888ff127c197844514910e4e2e3844507c21a540da86f1072611fa5a9d087044d2d4689d85fc969312fc87c8b3fa3062fea0bcc45902f21a1259ec4bf21ee43a48bb4b338dce0a4a233c46725192c7e2bc9106960f0b044004af9959e00da569c191135d2b1e2618b82955b09ac84385a8941f0af432b8a0e94330afc63644ab857a12aa4c8d105239241b24c1c2bf18e906860e781a0922f1964276488f8942470243bc5c7223521be2248b388fbf13c4536478989e23ffa3bec5d31849145e2248a1883bf077c7884195832a145c5d8476980d6014405d909a817f076c05f473b8abe159c4bf45538832154a399c04b15f11cc65748b8c8e43038c5bb47098bce0ab4230864f0c151c067c3842b1e510c5e278828e82f30f9c615841b00960d14010831706260c4421f8179025640bc08c8ba100123442379c6f305251b0e2ed905e83cb1ad40f2450b8356142a356c70914d91a7e38d85cd247e42d2285c5cd0d16187435f86e10a1519a62b381ad0e821b64285cafb0a1519962e690ba8cb712748ce4641855a18de2308d1685cb3da432b810a81cf0f4c128863b02f60b9407382bd02c218dc320807513523da42e980e505d20aa401e80d48c8309440bd863b05ca039c15e81610d5a303a073c2510c76039a31bc63b02f609443c6807505cb262417245ef823e1df22c7c55f2579160e1d380c70859154e025916d068d14c603d820312bd14ae025878889570aa417d43998ed218321c9c39307321d2a021c15d0086056a23ac6890b321422218c5650ac22dc21f6c2bb141d0f462f592a0879f129439943c5835608fc14443c1888a47b21d9d28b0a150dfe0bd8660861f1d0436c90090a150c362b2855f163d0c1e2e68f3485a3284445d893f220a284a147c32f21c50a362cc8f26849f0afc0ad423f9eda143a119c3b1075a0c4c638422990da21bc2228876844319643ef41df84a60d9c6b841d787d2175c62e841f08820c944d541d388b630aa0e6cf472435066e161924e83070c941bc416f804a0fb40b6c333083d051e2e085b3054d04ee1dc816f0e01035e06480d682170af417e40cb81962dea077c0470769001e6c781831b16001c699836b16a503b60cd81d481af08c480f40079b1e001c59e8bc3177e04ec6c58d85025e2d2408c8063015210d414d80170a59019e0998119084a10c47274019862243b2006c16919cd001e03380d7004203ac6bc806d000e003400c8d95048a093c6c18d7f167e014c0768d8b0872364c8678d8d201a0efc7f340ed800e00646ca824f1afe09146c1806700a62cfc00680eb1af201b4076830d20f503b600380191b2a0914128824b1b0e360400980a71b06093c6bf810b044236140c68cb91a66007c8188cdb03fe06ec28c835d1b11006607680070032)) (q (ReplayFast.packedGroup 6 0x7640d18923069220dc1268cbd08d63f3c66d424d8ba217d401b861507ce17ac7a291e7036d07661e886c5005e17d415b853f0efa00dc2358e4d0802141473c910303b2093470844018bea0adc235802f0a7e176c2fb877b0df21dbc3b886d90c22239c45984f70e161ebc3c783df0c2a174428d8ed30b66100440e8c4f1cca22823c7c649208e2e4c591477d805e17d436486250a7e0adc3be8e4d0f1e141473c910310d216323c7c5db0bee1dc436c876f0c22239c45984f70e16220c3d7477d805e17d436486210c4a00dc29f83d10ba2176c2fb877b0df20adc1f385eb0f1e1df440e891b2082411c20f481d84aa161c60b82ee8efb17ac2ed85f70ede1b8c4598275085648e414a43d18bb617dc3b886d907a2068c8cc89d287a3176c2fb87710db200bc2fa82b70a7e1df401b846b1c9a20742828e7903b221a412683d0903b23c440e916711691df6362802f0efa286c614810501fe2014602477d8c22308c8fc888915ad1b1601786638bea1322282c1dd03b6357c8728ea489930afc36444578efa132468b43e586a6151a1dac379076a4be2017c45713ba0f9422b802f0bb617dc3bd86f90ede3c7c3b886d90bea466428286630caa31d441c86c5169d20e695c85468cc70bdc42d8c8b153d14163088c2d1a1a48642b091e322ce21c2239cb1116850f9622b89dd08ae00bc2ed85f70ef61be43b786e30ee21b6430887af01e231341f28c35185a11cc90c8561231621c459882c31f011326823808a88e7282c8f444578bb617dc3b887410abe115c802847288af176c2fb87710e821a8c192802f0eae1b6430883e717a6141420f83e501e226ac22b84c90cc6285441c46638ef21a640be8b94899328544fc4457942a22da01cc5db0bee1dc43a090a30d461d5c2af876f0dc61b6430891852336198c01c402f8bb617dc3b887410db235442fa82b7005e132457189e715b2158422b49e787ce0afc048833b00c6022c531858b16a5115e2fa82b7005e176c2fb87710e821b646a882bf08ae2bcc4f6861117c500be2ed85f70ee21d0436c8d510eae157c27990a30d46068c192855b0bb613cc2af8d53005e28544f34d53942a23ba6a8cd5111e625ec90d89ec9aa3428c49cd1d3160606a449c4d178efa16ec0459041083d334651686d292ab12744aa44578efa115c6684c238ac625ce2b0897291130ef4516811890cb47b41e088888d8b289c8b3888c8cc7157c78d876f0c22176c13a8667230913262ed85f70ee21b64432916713d911ce30886c30bb617dc3b786e30ee21d5c36c87410d46428c4eb919b00710f962ed85f70ef61be43b886d908e6277430885db0f5e03c4626885b07ca492c4b443e5956a345c7c083e503d911ce2ed85f70ee21d04308855f0d46308c361832517a6276c24b84cf13ca27641f2c649168d00e601c8bcf09e618442ed82750f5e0694415887f0612037400786630d8a0f9423986cd178e08dc83844c78992131a4d5c55f135525464e38a5714a625424d5cf6509e626ac6a1c1a3064a156a60fc49f0d85141684483250a0a307a607c445181d0a362c8828c853317ac14c43bd80420ef20b6c3eb02d9300e24e8c02817f08b405f4393892e0e4a23ac5c908e934ce0288fb28137014c04d41798bca05e21e7c497079d0f0624e83c087470ca41d1428d8c320a32298c2550a612ca60648b28819705a4065470b8b9a46ba2adc63f0ab61c2a611c5fd0ee21b643a0861109e6308c3514b1586562c52697c02d161a47e2436c32d065621b2693c0ad23f1199e2e384f319ba0ff43334d2386a614f268dca57093a299a68bcab5092e2aaa68acaa91536125c54e415f864a057a127c103049d010e05280429393272422289c69a2705dc3064acb8bb61764537419983322b2a4d4c2bd15aa160c05289a89a1b2a7c2508a909a132bcc24e8ae294d312fc1cc4a598bb646b225dc63b09751d3e534844514b10896112874e9a03174483f4be9a4ce281425089f894ab2fa452684a114a92fa624f849d1495256605380a501520ba4172495797d2255c2af895897d3158c2b38a708e771cec5f48afc933326644cb856316952c0680980368d931b2401b497d9602158c4be4cff87ce144267ed0d9214d2f8e24f9218896f12dc5f14c11956a127c54844099822166c2044cfb88aa112443d4b5b8c2225b24cacb5b132a12644cf4cf19a0233c210bce9d042e3a3a16dc2db0b0240d267bcb2d12f3128c4bc4cf381ea11348be4cf183aa090410f44cb82f6132a671c56113c1336e6af8dd1023a3872662c45b058d330e2fa803699731954232488387be4aaa3a7c883088a21ea3a2c5d70c1e1d3a049c5650e89010e15e814b0086024c4c44a2d87de28b2659c2bd02c132c68f888ba955b0aec5564cad8ba6185c1f485c4995310c45984ca785b602da64fc5bf14921072022c21f008a088a554c499093a2aa264ac027143d250e4a189e0991b410404547378bae125c252873682df040c0b743d39e520f4c8834c8b893a46e2588c49f093a2c42643c60f0c222dc2640c611158131de16980b698eb45848ec92ba98df0c945e9c457170908865e98221193205ec8fb45598abe1562633c441122d317e15f809102b9316e32c810a98ab19641804c4f833e07ea625c5c91a6131262c39056987b192461cc5d31e5930d630a864914c5) (ReplayFast.packedGroup 6 0x158451a4261807200bc130840f9efa2952204ca4b088a29321d2d1b714ad098601c82610c2217d432f804f809e47e2130c55f0ac2293a01cc03904c227842ed85f90ee21b6422b438b8bf21dc43b9874108e90a3e2cf840e84c300e42ed85f90ee21b641308c2d13c1098601c8a95071600e415f85f504c21b4423f4261805e0e2c01c82bf051e17441308f7d1546128431686c2851f0e2c01780391efa4adc2ed85f90ee21d0455184a10d8616641478c86871700e454a803915720e9430c8473005e00e42fa89e10692068c22f838b0efa2aba1d2c039005e3df42578b4509420e9420444af805e3df401c849f15461114204c5db0bf21dc438d8329081111ce01c8a95005e3df401c85db0bf21dc43a0877308e62d8c5a28565065e128423a4473807211cc23fc565158111ce0178f7d007211cc2228aa288e7127c01780390bb6117c23f8c81230a278222fcf7d15450e2e222855a84bf3d3c87080f102bd00e61c5802f0072176c30885f508021b2412f8625006e2d1c29f845f1552417c2b1896688bf176c30883c10ac624dc13a896b1bc6259212fc38b005e097c01c8cc50802176c54e86110bea1b243128037168e117c82f856312c5117e24b8a9a8717198c01cc45f0072157c0c1c56312d100e601784011efa176c30886c303060f0455a85db071600e41844183805e10047be8183153a133c24b8aa70c922d1c54d445f84be176c2fc87710db230b44ee855f0bf21dc43ab8741080b13cc66e8d432145060e017825f080a33140c185f508021b2401b8ae50c4a14fc5a3866b0c22176c22f88650ac625f46f1897688bf18444ba8ae115be158c24b86c2880b060c39d86110bb600bc7be84010bf219ac82f876f1a12199c53d41838bea132412f802f0bb63df420084050bf21dc40c18af315d62b8c1f080dc83071d040c186a2880b0afc00d85db145a40a45fa8983034617e43b887410db2428c8cc89ec8803117c61d425f880a1954200802f08be18442ed85f51efa4adc2748037094612bc4c5825f0bf21dbc78f8c010e89097e7be825e8803198c2398405005e197c32a85db0bf21dbc78f87710e821dcc22f8b9109d2128c2578c010eda10048028b308edb171c5a091e309822c62368c5d104c200da239c663080a197c017911304bf184422f865509d212bc12f86c2880b10140178f7d08e62a742008b7888e72de43088561183d10160178f7d080a17d423986d10eda34bc3beca2d0d9200dc31285eb14d11db62b189608da318442b084010d86127c54e447393161b4423944058cc61012385c5f50d9110160178f7d08e61014368c4010c22176c36183c117d200e459244018c221002239c61123c61b0c5f4803908e51b163d0918321f101de03b90208cbf3df4017438b8c22157c1c58cdc880b157c201c561152108de5e786cd178e08dc32f40ad9e7602b2200c56109421b0a1e8c93d093a25021c5c40320bd0c264eb849d13b5069630884f315dd037615f8091180500be01780dd034a115442641a581ba00bc22085db0612219c2fc876f1e3e069443e8445110e2e444498c010946139a184c02f08a6113406e8441034a30ec5a241a5805e03742ed844107ce10745ec89e081bb1b1406e802f034a112442341a581ba1b14308802f0882069416388450ac211041638845185620d40788b8d0936334442441a581ba1b14017844110960f9c615841b106a03c419289b281bb069406e802f0453112442a41a581ba0694017844d08a62a742ed85f90ede1b8c226870a834b00bc22680dd034a176c4ba85f90ee21b641e889e881bb0374362802f0bea2c0436840dd8d8a00bc2ed85f90ee21b642208c2b01e203743d7883e81bb20dc2ed85f90ee21b643d783490ede1b8c13a887f01b9069601786c508020694224883a834b00bc36284010452176c2fc876f0dc61dc436c82bf04ea46643d78c2d10fe03740d285d104c221544298863080a158443b41a58c2221ec43884050ac21b0a06ec0350bf21dc43ab86110b8e13cc5e78cdd034a42d406e830907161db2114c2290b7720ec222883c8453176c2fc87710db218442fa87af185a08a42b086c3080a127c43c44018bb617e43b886d9088217d436885bb0802132441f45bb8ba61ebc078841d0b76439a368c6d10ea3113c41e46d18bb617e43b886d908821b423a2d1cb0d851c2e4eb844d0882282c5c88aa68da3482c3d746c588aa00ba335c27513a510066378cdc805f00bc520802f0802217a2adc3e10da21d4441544018802176c2fb87710db200bc4f0845791d2486c4b64401805e27842fa84c90bb617dc3b886d90ab6459c01785f5056e10045a58505121910062ed85f70ee21b6461682bf0ede1b8c61a84570cd6100428282c316e119ae498892112521d14480455b8bb617dc3b886d9005e23dc2ad897f243627822adc02f0bea156c2648afc8ab700bc47b85db0bee1dc436c89e10a0b06ac8cc402f805e210c282802f0ab516ce2b1894c8ab728cc46489c50bfa1dec37c87770d72253412c906d034e079c08e920e8a0b17d4264802f0ab627142828a3c8ab717f43b887570e82234c2af84f325521a8c0d183250ab62854465450589e6157c0d592a88803176c8cc866b03b6494a1e8d21b11e1076601d904102c100be2fa802f03b2093625a803683b300bc2fa82b70d8a))) (q (q (ReplayFast.packedGroup 6 0x10c6218862d14522494498849f171a47e457380f108bf1104618444f9662321c8f4843113910a36061832f03d60cfc19780c30d9e01d45988c8716ca2d3c2188bdc81870a34061433f95320cfc4878c0f12490cfe2b28a288477128411d432f818609ac32b88010582467c38b423b8aca477a0f5c23b018601d451388c714020cbc5118c0f141a3df432b826b03d616a4531907900760cfa197c23b00ea289c500832f10822f6c4a78a0c865f1964513856508ca283419784a118ce2d4219fc76d08e10aee4908901181e243211dc0c304760aec4f0430fa33e27fa15dd0590eee0aec32b826b233e1562146cf5b100244cc1cf878d223d08ee03a89dc818701d440e830f018608ec5298a29115d030e03a881d061e08ec4638a0101860cfc511849f051a219c82f433f861e20744a7833f14a625c219fc8c7141a252c500832f181e3f5451187470dde319c250832f1922223a187c81d067e117c90a896100ea145c90a830f089e2292187c075131641643b8874103560c3c28980f10a770c948634517a42a262c4b0921520b21dc43a08517142a22aa28bd0590ee206ac86c830e88bf207428b90590ee21d0422f853b116d1c2e3a0853b890e278228bc93b08bf41643b88741142a278219fd0590ee2183c40e80750a2e485422f833f0f81117e90a845f0aca258228bc5170e1641643b88567035214ea28bc93b0a2e24f240ec075158a01d430785d712d2246c4ee905f182201d440e90590ee21b643b9865900ea171c41c88ff098202644894839834e20d686c8288903b246c68688768f073db4840470b867e183c82c87710e821c2c3e09215117222dc3c189e08f83227c44b88a10942477a385c8ff1216128447e453b8e8219a428992b3065a27d222fca2910ee24f4250893a889f127c47e440f889e2db21f8c231217d0ef641a8838867f24a445341b395d240b20a3c2bd140503f615f845680eb14fc66186150c9243044e28cc30bda25e407e8075005a06cc28d853b118603c405687c112e6051a0d9c9c5198603f44bc8615077a0cfc0d98a1a867f0cfc19b8cc312f227140a389330c2a25421decf7d01f9051e3e089f880eb0ef479d840f180a01d46568337126503f64bc870b1986271416d85d10bea11f44bf89c308d6117c07e851b03aa0ae42df85c109f6051c30a8ad50a5a3fdc31d83f081fb17d44e1832501f9117e2fa897912fe11ac22f8cc287e319242fe8d2f0ef60fc437c881d0b1925fe08889c481fb17f407e8d2e92f312d46614973971a417c2ec897887e30fc44b9897e943b0af4154830094370454209c33f066e104a4fccf3b1fc2349a0d0c27b034104a62f881fb0252313c21a8b5693d30aa462a47519efa1d424f3c2b5011527265c6920d23f12716017870b857a1c2a4d9c6171a0126ae54d80f510ad25f6069822692f3113c50e4349834e0d224bac5f30b8a0a7c00449558caa280a4a8c5151a21253622490e0925315942b3889e92372a442b4896891fb175c307905920be1dc445385570aca227a453c8a70ad223fa47dc8a5093a2282478c2c12069232e2c388ca919b185486848cb81aa10b2449c6490b19083e951820e85ff114c17f47638ec623f2445c1a9230107f630a819f03f922262268858910f06a41c2488394e2296c5358c0f14a11d8e24b849f11f50c862e4876280eb0c8428d8075180921f6215839890f304a47e0863c898b13144dd48438bb2222a11dc23b1085219e2c9838490cb127455a484d94fe127453d484989422a72423c5650c39211655e8b0514fd210e5988569136d0b3e4e0842b059d0d6e77e835b1dee0d7c77a435b86b60d9477d483d9f96053424743a58d860e9241dc5df0c662ccc3ca48098c1e49923e1c83b107a2d323e0c8090f861f0241ec329065a2cba41dc32b065a2c5a1c2c5c922fd02165168385010920e65a18329164920d6195832d161d19ae30b8009137e19aa17cc35d1cbd05960b28f8f05f11e662138b3e8f1f3d645bb80210fe90e368ba802107191df601083468edb2fac1bb44fd89fa146a2c7c58f16450e161c280b68e9f353c73983611ced1d166a68e6306c23982368d09f03ba0d9c72e46b580960d1a34dce4906c2392a0dfc519037d19ae1d8837c8cc735246a583591a8d197e3cc90a28b67147c23b835908f1156e5aa855b212a35722c7c58f1aba0d7c6ac458f86c642e22add06706b2355a267c0b5207912be2e4858e88ff1ad40f344758d36049a239c5cb0d161afc19685090b3e318a22fc7a118fe43e222bc6172121104e6028412881f0cfc0828c4684c31d043ab86a324ea1b32027cca121e2143201cc61b165a25e48e2402f807229040178401081e013c130803908ae28dc24e8a3a88af00e401783390206311c51c84971475103e027861b007200bc20784571efa346c4e4895112aa213a22bc40f009e186c01c802f1efa346c4a884f312aa4aa2207c04f0c36098401c802f0bea103c7be8d1b139228a4466440f9efa17f43b887570e82186c68d84f3255210266a186a2809f197c01c86110bea102402780390b65102615f870b0cbe00e430885f508120e944e4855f0a162332204c65f04c200e430885c70bfa1dc4346855f12ae272c52b8c271e81098601c802f081e098430880390cbe115c20485610072417c2ec853f0e9d115e01c861123f2) (ReplayFast.packedGroup 6 0x15ec0598103057215e42bd857d020a174c073802309fe0214215835325c241041be808b107a16240a880d4810b15ec2be810509fe008c1a9808506fa4b82073c4150fae04142e98a490a1a41ac08440b3805a34ac0dc80b3067e2ab4084808718ed03862e980e10c2e0fa45078f3b067600bc073850d07063dca073c0e11e76283c01783e90676045487840e181c216fc2778f67193e292420f8325193a110407385672119039e22090c50d46143c90f89e081c30f9c19d85031ece0ba40d080e702da05bc00492f91f4a06ec07081f282db3d9c1f3833b0a060ba40d080e70882174c2e2850d04e609f4199816d076a0ec40788157184a23342fe87710e821b6414289e11286428c1d28517092e0bda0b7c33b02de3df403182a1011505be7ac850303423d9c29e857b18e20084199816d02de41042d941a18ba6008c1d481cf034231c47ac87638af614f20d0c00925f23f040dc81a085c70b8c48e87628efb356c6b0847b1a711db617080088ec305dc43e475580261df23a8c03b12fa019238bc2431edd1b3e34a88691edd1b1669c8dfd06c237e2359cdb11a6a0d846d946a5817632bc35741c183824b147b74665894a3dfc7a745bb8b9e18543238f308b3f15b42b18808867b14544614335866a0cf44994101857e32e4048810116120ec2049c5c9012509de1bc92f9064a0dc413b459b835a19922bfc577121212644884577892e4a9a2acc1ab2301130e631859f18950f4628182f7093a0f440d484c287a323ec0d583d08a2f32c48f881a9127d130e0d688b8897727840d688aa87db0fb440b81ab104d0bee0828bc1083d0b4e15e82d305f512e6308885e88cb112c83243858ace0e1221dc2bd02010e4e1c98508870b06b41c243938b360e4c3a344299cb2396c1b0866287db06b440c43eb88aa1d421d2c3a508750f56281893887271bbc2ea4085810a10a2046c08d0d650da64119079054d0ba600f802e849301041a34221817a1a920c5d1bd25122812073c18b25ad02ae26183d4803f02ac00f82490bea3df415e80e71eb6195c4ac8b7d00be279a073c105253902ae1b9801f803e193412482bd0bea088418082b501ce0ba41b480ab011204ac0b04369a0522daa174c2bd0c9a4a141804221803e039c1378ad50155039e00f864d057a0bf412885870c7902ce19f8368803f092400f8091131209ac4008bbb1fdd007e00f86571ec5007e07386571e5e007c23282c102f626ec059856b0e2e0fac7c985db0afd02ce00f82490cae3cbc232817b13760af405985f504420e4c080850305d20fb465242e9857a195c128810105d1119615e82490cae007c05985f504420e4c080810b145a161c128850305d241841f6c02318e20d1c1d542e988ca14f2128c5b12261007e12485f50cae08841c985031eb6256400f8c9905d209442c6401f857a040432b82fb02160b942bd8061205211941f69061003e008c7ca834717c2077a1f6c3ed232111967ac876107550fb62d88009079214f21c9c2bd056a0bec1808177193108862fa85030a8d0406080929c83d716ec22684531409039e7ad8249057a30ec899844101ce07ac11085fd0ee21d0433489f3214625b20f5c393097212ec0f540e781222004073911e8443092461d844108ca17dc3b8874122663d6c15e85f513c2088413086a3056a2f842b5832502ea43bc28b83aa867f008c89a42ff85fe222454e424f8aee43a40ad42498a06195c127802d0c9634ac135810b05b2092431c911e849309ac32b839b04924792127c6570bea140c19f802d0c9643fc13583ed0216261c606824f05690fae2ac89d0867f195c362826b005a042c0d182c107d60cfc28185d720b21dc43b787410dc6428c4f0923d11050fae362826b0cae042c0168503057a006c7bc8aad010e447c3c691f6867f0cfc1f546c58a06192e0dc802c8b27159c443457f8bf21dc44d6855712e11566529895c8a2f0f2c7b44501865a2532255cc8f16f61cfa232ca59257234b211bc371046d0e2e2e3838b0b261644698443ba4f22344412443199c627ea1f5ca23141a303c50043a5a4f246c4412432990e20ca443d439f971a16442ce8f8c8727192c21d4085803a02121b9c6151879068628081a0865f195c60a418b87d6062a15dc57f05c90a362e68bf2818705840728986808717ac8ae402d81860a3416a880100ea030c14683d3220e15ac58f864d05aa12ac2188043005a0aec16e82e48577262c15d8a290f590aee3dc89e10f520dca016c02d00ea262c55a8b1d23f2417c229884280870af402182e51e763ec2146c0c30c9a0a341358d25073e042c16c839a851b10c403a80c305760e4c197802d0af23d6c4c585f513520ad47be8b0d051a296482f439381860aec03a8431131615e46408acb0a2e0cbe7ad857f057a19342fa80431ed20c0415a81330d890aee2188075018611941d28f5b0bea17ac4d4915d056a128c7be832f051b0e4c146889b16c20aea1c9c98b14510cbe016898b13c20cbc586888b117622f445b83931171145e55a8b1d20bd0e9603a85f5018610c4232802d1eb6262c4d482b51efa2c341d291f888cb030c3268766889f46548ae443181861d547ad82bd097647da1b9c65f13aa0dcc4ec432f928224ec607893c851b09d446441eb9ed243ba061c1eb00ea0cbc061828d089e10c44828b8b1669)) (q (ReplayFast.packedGroup 6 0x32c0e7403381a639ac02a8e77076e382c0678da100d6020433d8b291cde1a0c35486fb017204dc1028e7b006639d4185846d15e243ea019c0d31cd6382c0678da100d62ca47378c6918d60c4c0c58e69006638d40988fce840b034c73580cf1b4239dc7058081026e1a0c35483b70172135c1ee418b8b6e0c7c25e9038806700cc0358e77015208ac39780cb1bca39ec2448c70826f39dc0548391072e48c473a4081808202041c883971cea0c4c0c583430832370a040c08100fe38d46e181371f9d062e0c5870d0a3238d20f5c48916d5073e2158e7a83170d14399839100fe370a05dc6470bc6415c3c8863c805300a414581cf005e34541f5864f168e02ea014c0290177081401b835b03d602ec0c5849d154d062e55e80bb81760fac2eb91bf031508162a1854507a20d6c1d280bb0722073c426830906d2062c278910506760eca0f1d1c9220900a601481e30a8a0faa0f1c1e306120e941c881cf0176186c1e8818b09e2323c3a486e105060a24426835b04f20c341d941e38612062c1b480bb0cd21bd40e780bb109a0d6c7ef924e80530d6c18483a50722073c05d884d034e186c12c83330bf2468c2cb92270dba1ae410281e303ce084410a902b00521a92199c259034e186c3b8877b0d8e1b641998214839f0e042fa8d15057a02ec0ff8415076a195c50181b907a230fc15481cf08d6315a1e8c0bb03fe0f4417b849d0109105632b8381003e345430b82bd2122062a1dac9b31a290e0615e8d150c2e320c1f543699542127455b435b91c6127446f41eb9546127455c418b90ca2a7a05dc3a506d20fac20a835b076a024417182bf05d2006c0c580bb0346260c1c0861b082d062e30d81eb031628a42bb41eb857e0b8c00d809103d6068c4c18381875a0e045168bf483d7186c427811103d510561b4841507d5105e0c58a290afd10561ad83b50c360c24205ca2911c502ee30d80ba876b0ed41718ab4876b12741da43eb954a127455d43d585b602da1dac2e3153d0e967898849151d0e2e4c18ad31fdd0da62e7864f06d20e2c50c86171a290e2e501899486d30afc1adc963093a259a1a9c61b19ee124a19dc7490dc20cce913828904f20c3612c86f90d76493c83681e7023a059c349849d20650b6616c8a24829b41340a6416582ca0c0a171c54509910a3e377828e844b0af42d48f79155907ce07a8bbd18e507be0b182e903d9075e28c834083a307440eb8d3f06be35020ebc36106c638ba0e8ce2b1a7a0dac71641cf83d60894529882c837706ec45641c99ef206da0ddc1bb133a47f44a441bb925626744da40618c2a3e6403080a91f5a19aa0d0c5df05264b9431a416f838a486c12c8a6482db127407a844709c203fe36c871b01fd040e2b6855f095503fe14285a3081503963a280df94560dac1af8d48817f38fc1b18e428167151401b409d8cae051a003c11b0076037c05980e5020605b405f8007013a36f46db842f06b236e204ec09d023600ec06f80b301ca05b405f800702060a2c21782a101fe395472883591ca503fe386867f17da03847418e8106b239fa070c22d03b642f204ec11b0076037c05980e502da02fc00381031bae376c1ac842f1bb1001e14580e1054203fc11681db217a1abc33e809d1b7e047c003416d82364102081c11b208d039608d90e501ca046c758811f2082371a072c11b208e037c4078eaf1d5610bc1ac8eac8167037c059870e81bf046c06f811b020502ce08d80b301ca040e764811f20823722072c0b30236037e8238ec11d8e10bc1ac8ec2816702cc05fc11b1f9d02ce072851d023600ec30480df2082019406982a101fe040c08f80b31b7e02fc72b4103800e371c05f8dc081ff3a1408f8dc4817f062405f81db03910396304811b00ca046c05480ff020500f60b0815d01ca00f2094c2f702fa04261ea8b0313da069c4bd41038236411c1ad40ff83de018a070ce57023e370206fc11b0027019403180a500260462059c6091d62047c709408d8bc6191c215876122ed02164cb8f3f140d01f617485f11efa01f2023c04d008e0e72022c53d0b1641e4022407d81c2140c059807d005a013419f834480fb02142fa82b900fa0afc2e990e701160234031407d80fa021495280b3064a30d407080df0c2e03840428c3501660c9403e92a501be0ba42fa82b9057e174c281862907ce30ac1d487990396162c022836920f217048ad40df8bfa1dc43a086a30ef21bf4171838b0aca0c3456d8b2710ea2cd40be92ae816701f486340858a0603844c5807d010a037c28180b30c2203fc24f849b05ee145c0eb84b111b103fe1c5845f23f1037e06f91ab1275037e5298a29113d02ce4f08a29097502160708503131601f404283250a261afc3bb80b3109e0fac2fe40b380fa3132042c421088202ea03ec0e10a06040c0428621057e0af40ab898b016601f48f580bb909e307203ec5d305d217d415c81292082140c1ea83ed17a60bdc0be90271b3634ec70680bb00f9021604280b3882e0ba408185f50a06038405982b901be041420c834501cf0c442c740df8206041403140b381fe04142e980e70afa15ec0594085970a1f5c08282e9020602142fa850301c2105407382b9191a03fc2e983a9004a29248208d2303a2037c2ad40e7805a447c0dc40858ba60ba408280ff082a038428185f50afa) (q (ReplayFast.packedGroup 6 0x12bc29f8545100a00a47f084b321ba1fcc3f291c70bfa158c3b8825f0f7d12ce40280291fc2185492691f922d61f3a257c5450ff902b67f085450a7e02b43f987fd0ff21f842ec8bca89571874370828911d6069c4b7449d89e2164a01ec03b0079126e3c1919a89273db4850447f80a62602232c26b0371117e13a85e10dc60a5a157c6530b9e30240a38f2f19263e1c2d882bd055e1e3c127800888bb076429040838106018221ac42d016e18f4121858c848b091438b429985322cda210c6091721105e13a9293058641740ed81a0882b411c820842083e70cb40f944078c3a0c841f5c6e115f50f5685189e084c3096402c817d03ce1adc83640d782d20f1c06b41e387d621741ea8853082a078c43185dd07da0cec2038857094a18c43c9841710b6098442f44178a8a08a2203c85d080e078c43185dd0452185c50c8837105217341f7885f0ac6167c88584a30dd612341b88b2c870b13c41c24407880e0fb411484590051105642e81e310c615b442f43d590ba101c22083ed067608a424f83d90a8a216c376878906e21d1c1ea84070452116442a83ed0676078c4318b5f1756215a203c2290a8621742a2885b106e206c0d583ed0676101c30d8029092e323c42b874918ba1b8488444078ab2217a1f6c4050451078e0f1833b07da404c42a43ed83c60cec126885b0962215c24c84af10bd078e42f83eb03c621721f5c54304510f5637e84a316d9078e0f18857092e08a42a283d510b5078e11486150f3e1a041608a1910522cf44d48545103621440f1885a87ab08a42dd8829236a20da17fd241071108a617f885b045200da1dacc2722210bfe17f855f10bd0bfe43083ed106d08a643088370452216c1f582fe873f2b5416e83d485ff294c203882917ce214a114c861106e0bfc114807503461dcc7b58ffa84531dcc2fe8441058e08a217fc861106e105442b84b106760ed44298075093e068c20b88290ad20e7c4d280f10882317417f44178ba20afc3248a02876b0ed420b8828876b105442b885f097212fc5fb84b110c2171c2b1868900520ce41da81510761105643085c70c26093419d8497082a105c41486890ac6217a20bc61522d51056430853f10ba17642fc87710e36093419d84970c92184c30a85c710a60c34414824d14c6215417f8b38881713c428281ab1f2d078e0f1924e880b1174328428f83560a241e2828f0dbd0fde1f5883687db28a440d43eb8356206a1e8c565093e142a1e4c741035612ca1dac339219210820e7cb970f5d06962e481a48263177c0e740138262004a1d2c499170102b60568028872f0c641e48cb70e55072631086a7039241a417181bc8387070c36841bf8c22199a0d2c55f034901de15f8076809b01340df40a3814625621b7c469122d0da6329845d09d90d6e2af840486930244112425f8e361c9412f433d8d36351219dc8e3074a0da455b8349074a2aec19d8369156e176419e8a9d13b633cc1b7433d93b60cf417182aa867b1e044b3433b85561fac1d28abb06b6068c19e833a86b70d6c61a83a5006e0aaa1adc3a51576238c1cb835b06d22adc1558967076a096457c8a7e876b17642fb87770d72079c02c836e86d314fc155435b874a2aec1cb82ab1476176c2fb87710db20da455b84f906b60cea1b4c3a506d10d261a489da872f0e5c55d83a58a8a0aaa1cbc4551efa21621b4c9db0692238a155cab506d22aec17482ab06df044442c42ab85562ad44ed83691576294c4b3836f17ce2af21b7c8e3156a276c1b48abb08aa17f43b8871b06de1d040d58af722aa03c42d0853b0a1d0dbe54e8029065a11921b4c543156a276c4718ab706d226341b7438183560964334847e86df13c494f83c486d32a7401484af15710aae47189db055628ec55a8397151d0aae1d2838115762ad4547832b13b6238c0d583691f0e0aac681844110b207cc7e68a9c86d32a3c2b2832b157a06ac289864f0d7e183c2e48a7f0d160dbc30b8368874b0e0455d8ab5151e0cac2b289db0c2a191c1d2870114fe238c1b4c1ab0a261d2435d83690c8221621b4c05903ce09641b443a5956a2a3c4ed8a3b11c60e5e1958565035642c42824381951e276c55a856508150d261a4802f15750d2655d8a3b07020d244b34381957628ec0e285db1a322c1c92943699432259a1adc1a32332276a1a1c6d90a090cee6148074849b1514126431589f6146a186c5690d110c2e2f982088613266c4588899035a234a09bc8d9125a26dc0d38a26825b04b409b418b87da062a16ac1c50065097e1f0825e84573f3c3a8420585aa20020e6c5cd0399073e12c82c320b5064e1b58e40831720c441f81a7104106162ce92828197193479784c501560c547b48f91073502060c9827e806739dc0408e7900660d9473840819cee032c2178e7306b239c40989046806700cc7cf8e771a9e0dac040874e826f038c5e141278d2e049a065c42f0e9d02062178e78806739dc0548c6918d600cc73c836506be39c473983110196020421a852c819739dc0198e7906be10e473940819cee00cc73c83651ce20dac6a7804106be39cc18880a31266382c26e80a919da14dc00c80d309ce02040c28e6f0dfe2112019c42f0065020605280a7014624cc1fb40339cee1d3c73980d3019e01541ac8e6b1b42382c738806b010219ec0198e7d0462) (ReplayFast.packedGroup 6 0x93419d80cf8906051c3f340b58db202d43de87c70faa486c3d540b58c9a1c94036807106e603f43f18bc50fcd02b68518c7b179d01a62e4884680bf1fec02f84050fba02d42f380ad00d20414038806f06761ef406782c101ce3a4c3218e19054e0bb40ce87431d41039e035806f055a078c3e387ab02fa09640d3820f20d9033e036807101ce37ec15680cf1bbd039e038806f01ce41cc8b88e8d04b21eaa073c0711d8a0ab471180cf82fa078a05ac0ad00d201b4038806b0eda0b843ee87ff0faa0b0c70281551b7502b608280b50946033c3de80690159033e08287dd0f7a0cec06786f50c9e1eac12c8b1b0c821e72067c06b0d8e1eac7f4819e816b02d407380cf02ab055463640e7816a039c0bd806900d601bc0da8da503960b820dac1b7036a1f520dbc2c30fb906d619d81b500d601bc3ee81e302fa36620bdc0690ffd039e05a81050b9e3ee4073848b0bca313a05ac10502f607e40fd80b5004633a20bdc06d00de37bc036806f1bba0cec26b8dec80d304142e786150bc6191c0db9241037a01a48bb887902f606cc674417b80da01bc14f8de880d301a47b781bd020a06dc0f585e30c2a173c340817b229a2ba47a1417b8d023dbc2f186150b9e01bc0368de905364532034c1bd020a06dc0f589192482178c30a85cf00d205ec25f924322963d0c0448ca715d107ae32385e310f106f632385e3020a21e40db81bd03d601ac037917708de05cc16f81cb836a43a46d141b7820a191c2f1806d00e201bc0db88791bd506de08281b7037b191c30a85cf02aa18a20dbc6470bc601c4035806f10f2369a0dac06b00de0ab46d1419f8a8a1fb2082c0cf1431039e8ac91731f29033e7c78bfc815b1f743ea87ff24d21eaa02fc05f06d21fea02fc05f06761fec68187e7015a0abc22c87e2815b01b4038806f178a1ca437580ad057a320c4f08615179e1f4c3e5912d0a821fc2056c07100da2f14393871d0d821e7202fc7fb057a194c2e78a02809f0af43268456809705f463040398096294c4f285d70bf21dbc78f87710eae159c307905f242a013c19d849700fa27644ef83e900722782027c0290096159c529887713c9012e529833b009e17f43b8877b0e821d5c37c805f0052125c02582e913c20f543518325015a0dc45e386cd040215ac47882ee815b174c46682c513b1012e02589d280bf159c02791f90c222782027c33b08a620dc2228f7d13ad012e00f833b14a62784308804b0bfa1dc42ab83730051012e2298111106d011e2e9846b1386333a022c045057e056c1f3805f08360afc7be804505f6013c025804700421b245e682b701ce317c891405f809630d4010805f179a0b8202fc04b179a106415f8f7d008a0f9c17d804f008e30d401082b70d9207bc7608d5506ce3b1a027c05f019e0572025c0451efa008430b87650012317c1c640479efa30d401083e70ba611642f29299055e1c8450c85bd05c20e5c004404580423df44e0403f88b60b3a012d085044d00860db804b0042174c2f9802507ce3d140db91e7037900867be8025008a00fc0128f7d07ce06dc7e7808b0042285c14e89bf083d00860128f7d07ce01140db804700423f3c01185b90be60afc29e8587135e2ec4111841f04a60412023c047007f16e42f980a9007e022c1508762808f32dc08a8fcf020901161f38045085e106a022c42f07ce3df42f9841d022a41040e540259efa0094023828b057e0f9c022841f009e02b41138ba3125d02b6145804f007624ba027c1ff05d609ac10f822720f200ec1bb837508e203841168beb2002096a022c2bf008a087c15f858b16f9011602780451a2214bc1f385d30752011c41185f3036a0a9a027c1b70097011c2a34025857e3cdc0db80450be60f9c2e98115009e106402580ad03961d741a28025033e18fa0e5c617020a0c4c3fa4105811640bc004404f857e041405680470396013c13582b8809f045408283e7083610bc21582bf015a072c81782a11e6e06dc023804503fe089c0a8804f17fa11e42a8837720320b34238830302ca0f0c11c900117d6152a027c5d3009d0756214866306ce0be20e5c115057e3cdc0db8047008a0f9c2e9808b009f013c2a341b7857e1b24023d205008a286430f85b90c2e1a1402380911101011e1f385d3234a25d2022c045008e2f4c03a80b2808b01140239204808b06dc2e985bd0be60afc13d85c1008906de15f87d704f609f41f38047083e04141f28024836b200415c40478b7a0afc636804704f609f40da8073004a16f420983110b8217cc15f85d3008b298c2a381cb008906d613d82bf073a146413d82bf073a06f4023c27b057e011a056c03b12fa017a03ac25f15aa075491887a103aa0b7416d8ad50a3201dc0ea825f0a3201d412f81d50a8a02b430a85d10a2a4c34209832324562d749018325036e19242f68c3315760c745c385c30bf6128c5528443036a1d2c1ec8b2083ab151405681d5036e2b540888fcf05ba156c14f82e50571075616d80ad036e0b7456a86490a3615142df81d5118617ec31d858d1656044408a902f0ab507562f68ad50a3617042a282db0a7e075416e82e5041107560ea8fa709f906de324853f15aa0d5c0118017172613ec28d81b7057e1854848425f815a0e7c04480ad073e2b542e88f910a2a0cd452e8232815b1fe469087e9015a))))) (q (q (q (ReplayFast.packedGroup 6 0x12456a8357022604647be872082331064481411387ce10741268075159e17ac324845b0856046430681130ed504662158d13023101261f385eb0c2a17447a289230092251c20f403f8c2a19245be8339049a01d456a90c7058e00fc44a8157075d012602486152445041616b85810f6503fe07e87710b8e1a3443b870281fb03f42fe8441187503f678e833a80f7110c03d847281f7186c17982ef042a059c110405f80be0fc207cc05f165103ae02f813a81cf017c4d8409b80be026a06fc05f0d1d036e02f838e801f017c00740d980be3ed206bc05f1f6d034e010846a819f09342a340bfa2661e342c6406d92ee49ec4cf40318a0616ec0dc85430a2e23840188c130b7609c450f89f10c8e178c03680bf086a034c19e40bf8c8e178c304843501a60392036c0310b76304c4f8806d0c8e2e4c1ab8023002e070405f86091e7238dc0e18d4c817f1d6c2138c4880db00c460985bb0c8e178c2818587037209c44f88a1f20ae10d4069843901bd00c660985bb0a06150c01889eb127e06e428b82d111761d2412c86bb019e079a018c0d709e2304c2dd85170062159c64787470e921bbc37080bf01b2046c791806d250610842d1827504f20a2452f8a47119e17541d983d10d26264206cc0bf0b76145c06b80310ace323c3a486e10a0606e460982b1233638f45238259119d02fe06d84410eb60ab42a185bb0a2e035c0188567191e1d24370828304e6036428181b91826108453e80e704b202fc1c040e7903e114448840db8b76145c01885030372304c5df8a7d04b22382018c5bb0062036c073860901d63c8c41740eb8c1216ec60989770a2e140c0dc81f31326118c703817d133d039e2dd80db1146145c28181b90eb60ab4417805903e6353420a899281b711043ad82ad105e1144210899e806316ec45185170a0606e406b84f10a861b3c4a9834305aa178401881c50e9a182429483631c6d036632385e30c2a173c14c40d78a86284c60985bb0a062bb44d181ad037224541c08259019f064c5df40c786fe17a205ec31b0c12074205ac17302ea45da050c6090ab5027e0bb80c680ff0abc5b3407b865a166430c839280e3145c0f9406f889607ca036c619030901ae7ad858280cf029c0549024806307141a181ab03c900ae07a80fe801b257c29882071c79000e08e8169017a00ac33c869d0302135c036800300e21e1426b80671e2d000e0378169017a00ac33c869d030219d433e807f093e27f434886730e7200c410680510006082c12b800d074603e407d80db0b9a3f8c186400382d202f401586790d3a060426b806d006205a4106802b0cea1a4433e807f13fa02f433c869d0302127c037806b0b0e000a033c1331035000e0508169017a00ac33c869d0cea19f403f83910f0a19cc018820d0cee1ce4001807b016a027c1e183bf00ce035c152406780ce32d43ba8eb91d7603ac80a83870916033c65a843d022217147a2827e819f270414d8a5c80cf019c80a842f1d69027e02f82c100a211fc5858e67042e027c6f340a1814200aa05ac05f0e7207fc322802b0cea19f403f83910cf21a743c28169017a19cc0018051016a08e423f800d0786033c03380d7885e37ca067ceb9019e3aea033c0eb02e2019c2178caa819f0c645d040b5805619e434e87850e7207fc00180f1219a02d43218e6c816b07fc322864318ca05c40758066813f0a8409989c080df01c40b480bd005619e434e818109ae1e1433986bd0cee1ce40ff805100de34a404f805f1a3e190c63c847f078610bc683409f8c22325c11a8b0b03e20f0c0c3818d1a0e071c63c406f8c260364038802b0cf21a743c2873903fe01bc1058203013e033c05a824b032207d467540b59912326c05a8bfe819f316462280b517f1027e66c8c4104963212037c169017a00ac33c869d0302135c0368169017a00ac33c869d03021ce4018820d05de1bdc37386f50d8e135c33a867d13fa19cc3968ff500de16742c886130c1e0a54343821116fe027c256406f80de31e205ac29f026605dc4de406f83fe01bc67282071ffa314a038c05f02d202f401586790d3a060433a867d00fe127c4fe86910ce61cb4018820d0cee01441e380d70ed208f4035860f0c2612b2037cce5192e065c0fa406b85de1be4183806b01f501b60b480bd005619e434e81811996331c01586750cfa27f439c8169006208340ff84d1094601bc12b914500da3cd2037c05f09aa3ba405e803102d234cc1e1842f1db501b611c823500663a540cb874280d7172c3c3405f816a017c03582eb005e1fdc5e787590ee61c1482c85fd0d4611041928b8500de01b4406844d02221e8a037c07100de00a461740b5816a1fb4661805e816b1fb402f806b05d600bc056c24d00e901b602f8be50bf901ae02f806b016a01b408280ce80db017c073806b0fba007c056905900da2052073c0b500be1f74073806b0fba017c82c810501fa01b43e9410580be01ac82c80b50fba204c036cb1f00d903f60d581ad00be01ac82c87dd0f6e08143d240b580d602d402f40e7803e01ac067c7d90bb617e402f40b58a7e01b68d187f080d71f7403587710eae1fb45e787f680d717443b8872500da01c405a8657049a0cec0358205019e1ffa035c7c70d8e01ac03787bd0f56069c10985630fed02d605a85d10e4a01b403887ff0cae) (ReplayFast.packedGroup 6 0x159c8368cff0ded0316266860f005246a4483406f80a20cec02d854303c601b40d680c501c601bc59d9105120d038e3a486e113560a22062c06d035a03143a486e11069031694b805a80db0144470805b01c601b40228029057e15643e48c6c80e309d416186da80db03144d081e300b601b4220845900e2264a036c0e305d601b44cf80c503c6268428b81b908a23822071c40500b5037e02d8ab300620142062c54500b50146028805b95620314559801b02762aac0628ab11566006c61a813b01be404c02d40df818a2ac4559801b186a294c4b240c5956203144b280df05c62aaa06fc0e31562175c07e87710eae1d044b2835b0c1e011406f40e381c6259455880c5818a48544ec40c58c560312071c04500321f2487382e301c62aac0148ab101fa1dc438d86d90bae183c4ec833b15360ed432d844501ba168c28340e385c62ac407e87710c1e2aac06fc9d9151a08ec54d40c5806e2aaa034c5650c1e0c841f5806881831b5c78f836d1801016e49f8039142101462a28aaa808f06a451040278d62037c0298290804703240b480d88033011c00c85d3004e189c01e812f004d006601185d10ba6332402d8cc1003214cc0288cbf18fe333c21383ab19a60ef426b8c2080b7332402d8359197d016e01385d10ba601041a0834706263e641d640238c462a4c0118cc1084e13aa011c023004e328c66480cd099a17442e98055076e0d6465f834100820d1c1c8913318420c4c1ee83ad0e2219c407c8cba80a300641b28cbe808f008c311858c804f009c21c804700a20d8c1b58d0480a3011c01186230b1a2ebc1af8365175200645d2404780a2011c5d94051804e10e402880471a1501461b08d1d008f10ac013c047173e009c0238bb30266038a023c0270046188c2c685d10b4e173c2e985ad00a2031406080eb06c20d9c02383410eaa00641c8843f031a343c655846b205e0ee42668cdf00b60f72075cd1d01c7188c2e785d309d611aa060c02701c6347421780c081c7008c311858d004e169c2d68367008e006421f80c182660632023ccf9085e011a02dc711045e03aa023ccef19ea0d845d240278046011c01380c5019a2e6a023c04702422fc2023c0e30ba6016c700804680b704ac66440478046174431385cf0ba632f493f8cc918a20ec411382b9005a06ea013c623088213942e785d306d62edc01387130d3a011c0908b891386008c0958bb8808f2e7c589812b171e2e240b485ee804f134c1dc85d10ba60f741b58365072229e2011c1910b56009c02d8027032216ac023810f0182008c0138117022206442e886230b9e174c1aa843904d613a40dc8f691386315c3d487a71512070c63e410f8046044431185cf0ba6043c0a1843921ca13a44e18bb28287009c0c885ab008d043e01381910b56016e21780478b0e456a013c02301821744150802708ca30fa013c0230542009c08d80c1032214d488385cf034609ac0238187122d009e01185cf022208a2011c0c1032216ac013826704de3d6c2c3802322b60d5402d80b6804703042e881b90322173c2e99061028614e400a8023068e07540dd801f12d223940d389dc818303040138c950b9e0acc2e885d3037230fc0dd81090612006c1738137058632ea060cc950b4e16bc2e780c10486090410440c1804e27c41388b2b022217440dc85cf0181016e31385cf021e045c15a805a8183030458982b903160424610812302fa333c17b8193885644ca0c8c5d10b9e151a0c6ccc906c233020c3c5d105420a8c2158c3f19ae32ec669862f026d06162b3859a83031824045417b835610da0bbc5c90d1a1b945054175857a30e40ec837482e3404c00d406b8356496c285401b80d602b400d407799021a3200dc171057e006c16d82bf00ed05c62e384b5005203f43b880ad010e1a340b8896902e7157c4b64171896a00e406ac5631581021e5ad8039190101de1cf8ad505ba09b40438bdf00ed01ae021802e809f0a3430c840a801b257c0068bb51b55010e567864d05b2013c325804300d60af43368089202d013e40080d5009e02a4216911e82cf28f44ee8aab153e216c2ed91648297087401640c3857a030c4c440d5857a006a027c263074e021c06a82bd0c9a0c042fa804f026a0582065ccfb189a301a055c64d0c7a0cbc1d3404f857a19343af4043897e17ac05580431e521934306915d01963f2c02740cb879a2eb2027c01f009e0e9c04384a701e228f42ed82750bf21dc436c8bfb050d02ae0218f29003e013c32687cd01963d4c2d685a7015618348ae83a704d20e2a065cf29003e013c4e585db190212c419d89fb093e10c41e091ed140e11045a440438962013c794801f1902032c4c583ef091a3d6c0b3814b0bd22b2c0219015079a0aec19d83890c720f045748cad14ae00a436140cb809e0fbc246838301560af47ad864d0c2a30e412889a7011232cc35a80ca82cf1934247844f092216d41fa83cd0c1a0e2433683a682ab41744e3410b939e071446241058166349430a826b0cae041461a858322d6042c8f288231f7e11f209dcc35007d0466309880282270afc115407585b602dc1cd83d313e10126126864900ea2d1a01fc03f15aa28bc3d08acf049a01d4017803f0a8a48ac9018b5d00921f6c3e287d1039a1ed2024c04902260cdc18a41138bd60f9c12680750a7e)) (q (ReplayFast.packedGroup 6 0x37600d810a81af006c25540d580362b22069c01b0375033e00d92628187006c4c740a58036058a051c01b2405026600d880a8127006c408409180362a1a043c01b15b9021600d89e280fb006c568407780362a5a033c01b12dd018600d8a428087006c55240398036256a017c01b11d500b600d88c4804b006c566401f857a037a00dc01b016600b42e380fd0ee600bc018801f010e1304548401f805a1fbc00f802f007200c4012804300ce036c2fa83791f3e0404497404381fa1dcc01685c700fa13040214025805a00bc018801f0caa00e4042896900fa06e44ee8025034e2a7c65c8174805f03f400f80390c2e036c01782bd00c20e44021c771005a171c03e804300ed0186016801f0c2e036c07e87710caa171c4c5807701323432017c0e7003f0cec07e8771005e007c0d18091005a03f43b886d913ba0a0c2d180dd00c1024601685c70125007e07e8771005a171c049801f005e0afc00d85f5012218fc2d4839d20f2086413d830a8127024c5608a910ac201da049c02d1821021e2018ac080c3011454f402f805a171c017802901fa1dc403e8076805f00b42e380fd0ee60cec0178a0f006201f408c402f81fa1dc4016801b005e0e44030807d83062b02030c771005a006c64380390b8e1a34021c02d010e25a2017c02d190e171c4c58c110d19006e00d81710675006e00d8c35007200b4030804301aa018400d802d005d010e00d807d072203f43b8802d0b8e01dc01780fd008600b4043c9dd005a0ccc540407d899a03f43b8802d0b8e262c608807680c300fc00d4039805a239401c85f5027600da01cc01b198500b60168045007100b617480fd0ee21c6c01680310a0201843b985c717ae2a2a016c50300c20d0401c82bf005a17d407390dd0222034c0ec82b919c1019e0528066805b018401681a301fa1dc43a0806107aa1c1c196874121462c5438340618072327401c806101fa1dc43ab80f1213a068c31f81e901220eb41b88bc7035623a2030c0fd0ee21d5c3a0803913c20f542af84f3081101762468030807301840b9808700c200e431680fd0ede01743ab87410b8e1a344b8896d0f7624dc4b185d70d46428c11d81bf064a0c9c198896104f208dc1d5406180ba19a43a089e1090e22ca01cc5f500fa0184067803880c301f402e874100c205cc637809280c3021c03e80fd0ede3c7c3b9805d0b8e05cc05180610061028e1f4862d0eae171c346897112da0d4c4b54087803603f43b9805d0e82140c2e38087096a00e4155896d0abe1a8c08c83250062025e06f8c4702ae0ec2049c6a32021021e07e877300ba024c281898b0b8e021c26080f88127258433489d4810f140c01c80870676024c4b0405d8ee203f2012c3f9003611b424c80fe8017021415e861f0c2a185c018802504d6260c10f800b143a0bf418084cf1776132c1be815b026a1c52005c025057a09ac113803b004a0af4135821f20f2187c0ff82eb08e2022c1bb8053045a2fac0b282fd200215bc00580d6804b0af4090861f004a046c30b8615010a0af41758a1d05fa133c7d580c30996024410d837d00ba0c0c0b2847106ee15442549001207e014c673809680bb009415e861f05fa28741808faf00b90096012814f0c2e187c15e82fd0076030a012c08b0c2e041405180091eb2009412985b2804b04ac15e802517620582095c2bd024308740e4815c81470af4127408581460af40ec808504d6093c62d408581160212051c659057a0dbc65c8105069204843e1801f055227a4169814b014504860828cb906920d0406d82251f3211da087c657010503e62588030803300640d940ed80321cc2075c01901d903a600c814681cf00644aa40e3803207f206fc0191199036e00c90e681b3006429540cb803223e205fc0191e61028e00c8a30813b0064074408580323d42041c0190c5101b600c85c480c3046419d405b803217cc727400fa1ae003a017cc3512d1007e00f802e80a3032406c401f80c2014402d801f02cd016e00c809c80a3018402d801f00a21154065884b01e22f22028c05100b633f40414051803e010c507806100a2301c0368a7314c2255c93c406d803e016c0288061141e00c46038085008601b43bc86fd0ede1b8c78f87710e4a1dcc2e385db04ea21fc19d8119014626dc2b18b708147125c25283a113fe1cdc630840f05960b2444e83db01ce036c0bf86a10282120c240854907c60dea042d0a70107007c51e406d98320512030cf7d003201b421d82bd00a2016c00f80430372195c3148a03190e01841ba803101160214184813707c212642249059105649e4290877117c21c9409f84850a9a0522036c64b00a3007c028804315890146036801f0bea020c05182b5180e011460c876f1e3e17d41a0846b1da601441de40a380da3df486e801900da30643b78f1f0ee21c6c041801f0cae01440a38b25153a21bc01840838122020c21d8aac810717d415a8c0c80db010c7ad865904d6200405180be80b7007c4ee405180320af432b826b061e280c018c051006229f2028c05b1a06016c15782bd181207640c0403193b2020c036805b00a200c45598517086d031630781768107016c0288031156601b4161828b05d62864170806f81060b32036c05b00da1c2451c406d80a2078c037817d00da037c30785cd030a159c06288e1035a) (ReplayFast.packedGroup 6 0x214126801b0156004400f80910dba1afc03e80252102019a048c091049a006c0558011003e01f40128067035a02b4141874906950096126860f0036036c012807709e612640518320815b1b2c37c824d0c1e006c26681ad232e023c07a80f7094203ec12c802e8157010c016832d0035029601680d2814706ac01740a1838a20ea00fc01f0036157c0124093804200a2046c0930efa0d8476f8df908f63b6203fc07f1aae0d84767407f86b20d9c6ac404584ea177c3794021808a02840dc8f7d0042023432b807f189a12dc369407f80fe008415a807f011a002c05080a301a6381c050807f0016034c00d80252302136c19d408d804201fc15b80a100220294170808d1c89028e7be807f00420ad4725804500fe034c050c01f00ff116401085e500fe0f9c94840218042151400f802080b73b446ae835d1db5008605587ef01562774051920502220084055805b0372411c056837480b7028c02d864f16f9016e1f380a1014618940ab868500b629240518459004202ac05080f10be60f9c0bc801115ea2b04056843f0512128c36b8f1f158a471455f40ad92d2069c47240ab815613cc4f080ab014203c4051802109e213cc90283252166150c4dc40ab8146481419280a101e2008405583c52166226a055c0a3240a1164157802101563df4050832501e20cec41b8451067606e44a189e10a122b9c3a38699024a136c0948e628157028c22c8c3a8147028c7be82290142008406981b9057241046a28059005d028e0108f7d01450286626833b2532006c050856707ce074c1148021014602140d685110dee02440be906d005d028e32b80d3037205d2050d2990042019a04fc4330846077a049c0931dc50066278801907090266436832881130f2c04440978326245a049ceeb08f637f2047c5c9080d01ce039801a811b0114069408988da0df2043c46d1f2900c6247803080f71254018407987de00c203bc617006101d6310845c807f033401f406b8b922f5a030c5e11ee1017e1268100809318543b6403f8776017a01ac4990cc900b600880b2803f004401b40198c361362008c03f006a00640088f99005a1514324898b16ea0ec41d6846706260922008c035007e1514016898b0022192400f8b9318fe0eaa00fc03f006a151400c81b90bc6007c25a864900f60bdc024860b055a062c0be80bc809300fc3048035003201241928545096a06e403d82f7005a250c2f1801f0c921854035846700c209cc14080d91a6d01ae4a185e3031605b422c899880c300fc22080350a8a00b44c58f671286006430d864908ce04344cc8075082202a404480f1119605641d682330912415a016c019096a0cec00f8061007e178c2a28011096a192401a81b9005a119c0f1845100ee01ac24f8497006201e444d88b311ba06b404b8b75172601ee0728609067901e600f803f0a8a018401a8649096a0044016846703c601dc0be8079126e26444ef4079807e018400f80350c9212d40088545005a119c0f185e308a201dc035849700620fa40d585110dee2f547c0407792d223944ee81a704c101ae0be806b00ee277c4c888b280ef19a4270406b93ee153c270402d8052275c54f8aa112c6237c016910480c300fc25a801f0a8a0fe4014833b00f619244ee85e302da19040f1403f802200640568546806b192430a80be803f00d400f8090806b16ec25a854500321c0401a8a810676274c084873b191e1d2437087470dde2a1414185a30baa302c53d403580222a0a016c7490dc201aa00ec02d0a8a22fa00cc035003a178c00c808d00fd006600e8061006a00642f185450022192430a84610c6e027c1cc803f025e2dac0ef80cb063a0d1a030c035003a178c22c83e725222d9a01fc0ed10d500d601a801d055e19243048bd0806b3d6c60d4019803a00d43d085e30c2a006417f40358c9203a4030801d0a8a06e400886cf1ece00fc01a80b5098a053418e808f076100d6030801d0a8a192403b81b90c2a00442f1858d00f216047b3803f158e11b405b80e7073202e47c8808901960eb4244831f010e01fc1588b750aa64c3c69b86c50d66003419e816b006a02bc81b4087a5221ad484940779ece00742f18ac7048a161c05580ba80c32f9c61a801d0bc6004430a807700c201e6076903a80c300742a28061067e0bfc3d04077803a192488f858d04ca02ea030c01d0a8a0d0401f878b1f32012605081de807f00742f1864907de038a01cc27500c100760088649003a21a434a8ba6803b00e45f3801c8073004406a803901ba01240194039804a00bc2f5801101aa00fc01c82d50093007c159403f8022035427b80610022035432485e124361b7436b86d50dc63dc41608f9d14d9007603b84b506760074171803f008600945ac8031003a012432480e8803b006c00e802f00e706ac042401d8036159400880d52412021400d802f0a0a0182008c0d10af219243b38ad5002214fc2a18585003601cc25a80a30cc200c430982550582031c5fa8f690186034c7a5832b010d004603984b50022007403c8d210062150c29f8093004a026400d834507b23352039c6490c2a02fc33080d100e615e432480df05ea27c43b3823281a315e444940738af219242c680730cc217a412180d1098d021e79a808681cf0b8416f86490b021632005c657001602fa00dc01b1585))) (q (q (ReplayFast.packedGroup 6 0x5a411880c9004e1cf42ba4015918202644548567035a466c06280712526134400a891e806301f45374007800201f451f40018ada00040038a4080330e044c8811d0031008e00181e2800f15b447480210006078c01689e115822a8c278832d01ea0f12000c007000201b2003c001000e00b44ee4007800222cc27882c30bba071400380550279001e0e282c305220714057801f0586000414585dd0dd219bc37386d50f361bdc0838c0105de0bc41a684a302d2008421f807900d62e6401f8006800315c42b985dd000200cc01c82c30062014c0e280228073000401c804f010100e60638001008a148c22f873f0dae00e418b8275008213c42818b9d0a1e010c1fd87ae808b13c413a85dd008a14a43a9866f052d01160e280808087104407880b7193a0292020c61b07fe0ff42498284807708fc8cc403980420cb405440338002466c2b381ad241100063158001006600b40ff8275051602dc05582830dae1b8c05d8060806700b4161800104ea0f5c472400184ea15ac000800505864b6c37386f705de0954056858c800b00b401e4001800200b4055400184ea15cc2ee82c300660004002809510fe10dc37381b10dee1aac12e82ee80670b0c2b885730bba008e505866f0dce1e6c37b8f7b05e2008c177403189e209d416185dd008a0a4c0d081690dca1ba437386d90daa1bdc282852905de015402840038166000a00fc08b0005005e04d8002802b02c4060400380ce000a009d0b3001b03d40f1400380fa007c2178003003e01340068fcf0ab50036001802d003e013400680130316392472383590085004e00f804d057e08ac2ad400d8006004c2ad801f009a044c00f804d00860084820801706760f6403280a700c60054872803b018607dc0064013800600b400f804d0042156c01d80408007004c08a802d0006007c0268021208e2f0c1a0818f1a8a00c401980391a7500ce010802d193a0d02018cc9d0315000e00f804d0042015c001805900860d8401680310ab6063c4038e4903ba062c02d8032806310bc00f4003803e10bc00183610085000e00f842b005a004c08a8edf00ae007c02680210ab600c42a9880701de37346d880031c2d00c6009811500ae007c212811700f6021c02e4013803e013400f842f003e004c02189c108561094016807f025a010c03f81590062094c046407b811a01ea063c0210151030e49d80f51309023e04789e4817b00444764039807204a2024c0390091002e50c800a817700e40f640b98072066205bc039021102d632e800a81670ab400540b188d2002a057c5e5001502b6327800a815700e447940a9807229ea052c03911dd028e01c82e0813f00e44f7409d807223da04dc0390561026601c88f481171824005408380722bfa040c03911b501b601c89d2807b00e4540403580722a0a017c00b00ee151450c8996800f00d40178099000e023c0218ddb1c4a3c042158eff023e20dc0978d6508563bfc21c83631df5001e02184a3011e091c0998007106d00d601c80430c560a7c170402f801600e4315804300da00bc8218836805f00e4021811b05620264266802908a203c40178a7b117205f402c809a805f026403682c1099a00a422880f1006a00f403c80310946137c017855480db0264036845101160202003c0391c4a001c0be8d6500b222d2040c06d013200e4717817d13a500f601c811b00ee010c04c815302a200f405880811ae6398c717817d116a0a8474340818016010c303808280db20dc005804302720ab404c808f1dfe01b422188b880db002c01c8043013204e4156808f1dfe38a425181351aca147c0368e5503c2110c0aa8a7a80db002c3028601032a0274040806d013e146479981b8813711d42714007800e389204cc3f30675025e2b384c28123002c307849d0a8a272a047c0391706274a045c00b0c12010a042c00b07f22fbc014405b857e33c2026c4610015010e0058f23008501061d880411611010e0058f0900b600840428ccd01160e5405f800b0086013472585450315022e02d800b0042021466686030116392c05f800b0a8a010c0c5408b83ae146464e88071f05016e0108ed1011610bc02d408b8016010c01d83b10a8a0262042c00b0116333402180851da2008403e8c7f0a8a0eac04c408b999a0214820855a810b2f0c2a9800b0bfe145404e40439c3602146ae8123023a3ba46e7812d00850216005811b007636cc70d8ccd2082411c7e7806521ca373c7688e4b014e3a8c08f870d1dd2004c217842b0cfe0a2c2f38edb1dd6109480e8bed060a0f0c1a880e10a3a03ac019403980160abc3048038802f411c03280631b96373c054801706b20d5c6e6407d8a86002a039c32d051d019e7e3800a808710bc2ad403980160af46048d0303b2022a01bc0f50056049a017c7350b2a43d200fcf090015006e02c81e680170084021808500ce03d41148085006e00bc00d82a90072004406780290646002c00f86891ed602941414067810a004400d800b019e00dc0148323003e035a01bc097003500be008801b001600bc01b81b8805f00bc00d800b014900be00d8c43057a043a012c2790135006e042801b004a00a405583230022007c06780430676019c30e86e1088600440678c630b46489c017401b804a00a4055801f0022033c01782e3003601cc04740258086) (ReplayFast.packedGroup 5 0xb40f1801b0052007c54f8b6502fa111c02c8036803f00840ff85dd0002007c54e817d08a20f3c017401f88960084014802b0e6a0cec025800a8037078c016800d0012008406d801f00ea112c54f401980120062006c0210012007400680bd0046000c008802d136e223454f8083026e03d412c82890dba1ae400d4023801a02f4004801d005a00444db808302de29ca006c009001a006601688e4801b00b400c8009147a0074006802301ea009400480010bba00cc37a87930c62128c4b48259163644cc19d4033803a1b6414481a713ed00960168009007900660008009003a09d40e287230009005e13a82c3014100360048021005a2a7a004c021001a237c0568021001a005c000801d0356006405f8aa30206197c160837100110066010800d0152005c00e803f0c1e00840548a3712c6000c00c81e2802f00340108011154d003600b8003003a00340194017802200e452280010bba005c00e802509e2007c057832d07921d343c985250c620d34251843f080201e4252833a8067007401284f1065a0f12012c01d0076206c07a844b004a186c19690a10e8e1bbc01985a30819009600e803b10360044476803901ea00042ee84f1065a112c832871f0e321afc36a8f1f0a1e149429381af069e10440128632807700e4001832d010a2b9c46b4039803a0cb401c80010076183c24d85e104ea13c42e680410e8242d435183e1001622aa020c0010076178413a84f10e9a1e4c2929161069a01040d2809c808302bc00f83df186e10fa01dc3c90e9a1f7a01cc32d09e2004447681ab007500ce196840d0082104200ec021003a007c01988b9088630ec19d401d8042007c01988b9003a0cb461d80290086008401988b90072183c04b88968087008401988b90676110c014801111da00b445f832d001609dc252926f07b222da019c02d006500fe00081c5058600fa019c03313b900fe8b0883b0f2a1684356403980222792019c01113ca008403e806d0066000c41b80590072010c49e8a09007e4412021c0390066000c41b805900da0cb449b8fd5007f44040234039804200e401f89d6807300844eb8499001500ce0088033011e00e201fc32d15ce2782019c0210a06001c03e803f0052010c036813122c200cc4a24043926a02444e6403f8802005a005c077001500ce3cb87de804f1ebc36b86e31415003e0c4800e800f01f40038001157d001e003802700660b0c01cc62b014601bc0054033800200d2013c001000e005c056862b002a009c04f80b90bbe09d428286d70dc60a52013c001004e25140cd870b0de9009e161800104ea14140d584170dae01c43bf83c70dc6)) (q (ReplayFast.packedGroup 3 0x5ec00a840101250056000918114e9003e3078003003a000446a87b104ea009c2ef922522c23ddc391801501ee03cc11687930016003c24c83e109ea1a7a00ac0ad002900360108aa080130004018400580fa00d4000c009000a00b4000801b0006003405a800b01b6017c04480488003006c001801d00320034004801f0bba000400b8021015a002c52b8a67094a18c43c98725074a0dc402480be803f002400f801116c9007e0108009153e110c0108009153e006c001801d001a1734008800b14e6073c13a80f10042178454f83e10c2600a45b884f70aba16945b48ca90de2057a00dc021003a006400680090022) (q (ReplayFast.packedGroup 2 0x22140058069088609dc439400980260072003c005065a007407a80070016000400e90b312d5001e00e80f5000a000424c807311cd00160008abe800700740008003000a2dbc53b80bd04ea1cf45b94005800600740028001000e003c493800904ea48947bb81db0e45003e0018007003a0014196800f0356) (ReplayFast.packedGroup 1 0x16807d000600040064003802200740008003000a0cb4003889107ee00241f688330126)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30337 : (runProg 6 (evenMask 217) (s30337,get4 s30337 0) p30337).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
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
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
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
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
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
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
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
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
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
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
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
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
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
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6239 := (m.poolC false [12, 17] [60] 0 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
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
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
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
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6459 := (m.poolC false [20, 30] [60] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6583 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6687 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h36 h64 h75 h78 h80 h84 h90 h93 h104 h107 h110 h116 h117 h118 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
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
  have u100 := (R u36 Z1818 36)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s30337 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4420 u29 29) u93 93),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1077,(R Z5372 u90 90),Z1077,Z1077⟩,⟨Z2145,Z6248,Z2145,Z2145⟩,⟨(R u116 Z3106 116),(R Z7359 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z270,Z4881,Z270,Z270⟩,⟨Z1296,(R (R Z5515 u29 29) u93 93),Z1296,Z1296⟩,⟨Z2318,Z6448,Z2318,Z2318⟩,⟨Z3378,Z7598,Z3378,Z3378⟩⟩,⟨⟨(R u78 Z477 78),(R (R Z5144 u84 84) u117 117),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R Z1658 u80 80),(R Z5643 u117 117),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u121 Z2548 121),Z6628,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3656,(R Z7788 u104 104),Z3656,Z3656⟩⟩,⟨⟨(R Z780 u14 14),Z5245,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1899,Z5930,Z1899,Z1899⟩,⟨(R u120 Z2860 120),Z6889,(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4762 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1125 u118 118),(R Z5401 u90 90),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2188 u110 110),(R (R Z6310 u28 28) u80 80),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u126 Z3199 126),(R (R Z7452 u28 28) u80 80),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z5063 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u75 Z1375 75),(R (R Z5546 u29 29) u93 93),(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨(R u62 Z2365 62),Z6492,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3446,(R Z7691 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z561,(R (R Z5174 u84 84) u117 117),Z561,Z561⟩,⟨(R u65 Z1704 65),Z5730,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2631,(R Z6676 u104 104),Z2631,Z2631⟩,Z3713⟩,⟨⟨Z859,Z5286,Z859,Z859⟩,⟨Z1942,(R Z5992 u28 28),Z1942,Z1942⟩,⟨(R u57 Z2946 57),(R Z6961 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4024⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4798 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1161 71),(R (R (R Z5427 u29 29) u93 93) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2242,(R Z6363 u28 28),Z2242,Z2242⟩,⟨Z3260,(R Z7517 u104 104),Z3260,Z3260⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z5083 u84 84) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1553,(R (R (R Z5573 u29 29) u93 93) u117 117),Z1553,Z1553⟩,⟨(R u107 Z2440 107),(R Z6542 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3521,(R Z7733 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z5201 u90 90),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R Z1759 u100 100),Z5767,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z2694 116),(R Z6789 u80 80),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3776⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5309 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),Z6031,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),Z7086,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4212⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),(R (R Z4824 u29 29) u93 93),(R (R (R Z190 u67 67) u84 84) u100 100),(R (R (R Z190 u67 67) u84 84) u100 100)⟩,⟨(R Z1207 u56 56),Z5482,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u107 Z2278 107),Z6400,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3322,Z7548,Z3322,Z3322⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z5107 u29 29) u84 84) u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1601 u93 93),Z5610,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R Z2477 u64 64),Z6576,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3570,(R Z7753 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),(R (R Z5224 u29 29) u93 93),(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨(R u36 Z1825 36),Z5837,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u62 Z2780 62),(R Z6845 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3824⟩,⟨⟨Z982,(R (R (R (R Z5336 u29 29) u90 90) u93 93) u117 117),Z982,Z982⟩,⟨(R u57 Z2089 57),(R Z6084 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3033 57),(R Z7303 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4380 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4540 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1086,(R Z5377 u90 90),Z1086,Z1086⟩,⟨Z2157,Z6264,Z2157,Z2157⟩,⟨(R u116 Z3117 116),(R Z7407 u80 80),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u78 Z288 78),Z4887,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5520 u29 29) u93 93),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2336,Z6459,Z2336,Z2336⟩,⟨Z3385,Z7629,Z3385,Z3385⟩⟩,⟨⟨(R u75 Z522 75),(R Z5150 u84 84),(R u75 Z522 75),(R u75 Z522 75)⟩,⟨(R u1 Z1668 1),(R Z5649 u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2581 u52 52),(R Z6636 u104 104),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3670,(R Z7803 u104 104),Z3670,Z3670⟩⟩,⟨⟨(R u1 Z814 1),Z5261,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1920 u117 117),Z5958,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u120 Z2913 120),Z6893,(R u120 Z2913 120),(R u120 Z2913 120)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4770 u29 29) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1129,(R Z5410 u90 90),Z1129,Z1129⟩,⟨(R u107 Z2221 107),(R Z6324 u80 80),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u126 (R (R Z3210 u110 110) u118 118) 126),(R Z7458 u80 80),(R u126 (R (R Z3210 u110 110) u118 118) 126),(R u126 (R (R Z3210 u110 110) u118 118) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z5068 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1426,(R (R Z5559 u29 29) u93 93),Z1426,Z1426⟩,⟨Z2425,Z6504,Z2425,Z2425⟩,⟨Z3472,(R Z7696 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u75 Z574 75),(R (R Z5179 u84 84) u117 117),(R u75 Z574 75),(R u75 Z574 75)⟩,⟨(R u36 Z1723 36),Z5736,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R Z2637 u52 52),(R Z6687 u104 104),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3738⟩,⟨⟨Z877,Z5291,Z877,Z877⟩,⟨Z1957,Z6002,Z1957,Z1957⟩,⟨(R u121 Z2950 121),Z6978,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4805,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1169 71),Z5441,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u36 Z2256 36),Z6370,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z7524 u28 28),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5088 u29 29) u84 84) u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1571,(R (R Z5579 u29 29) u93 93),Z1571,Z1571⟩,⟨(R u107 Z2446 107),(R (R Z6550 u28 28) u104 104),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3531,(R Z7737 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u78 Z626 78),(R Z5206 u90 90),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1763,Z5773,Z1763,Z1763⟩,⟨Z2722,Z6799,Z2722,Z2722⟩,Z3783⟩,⟨⟨Z940,(R Z5320 u90 90),Z940,Z940⟩,⟨(R u71 Z2016 71),Z6046,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7128 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R (R Z4260 u29 29) u90 90) u93 93)⟩⟩,⟨⟨⟨Z194,Z4836,Z194,Z194⟩,⟨Z1222,Z5489,Z1222,Z1222⟩,⟨Z2287,(R Z6410 u28 28),Z2287,Z2287⟩,⟨Z3326,(R Z7568 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z5111 u29 29) u84 84) u93 93) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1605 u93 93),Z5625,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R (R Z2503 u80 80) u110 110),Z6592,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3577,(R (R Z7759 u28 28) u104 104),Z3577,Z3577⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5229 u29 29) u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u36 Z1833 36),(R Z5848 u117 117),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u62 Z2792 62),Z6856,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3835⟩,⟨⟨Z1023,(R Z5342 u90 90),Z1023,Z1023⟩,⟨(R u121 Z2115 121),Z6108,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3055 121),(R Z7333 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R Z4392 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4668,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1098 u30 30),(R Z5391 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2162,Z6280,Z2162,Z2162⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z7434 u28 28) u80 80),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u78 Z293 78),Z4897,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R Z1362 u11 11) u28 28),(R (R Z5536 u29 29) u93 93),(R (R Z1362 u11 11) u28 28),(R (R Z1362 u11 11) u28 28)⟩,⟨(R Z2345 u110 110),Z6468,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3413,(R Z7643 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u107 (R u75 Z529 75) 107),(R Z5165 u84 84),(R u107 (R u75 Z529 75) 107),(R u107 (R u75 Z529 75) 107)⟩,⟨(R u65 Z1689 65),Z5711,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2585,Z6644,Z2585,Z2585⟩,⟨Z3689,(R Z7823 u104 104),Z3689,Z3689⟩⟩,⟨⟨(R u65 Z843 65),Z5267,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1924,(R Z5972 u80 80),Z1924,Z1924⟩,⟨(R u57 Z2938 57),Z6897,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4778,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1139 7),(R Z5417 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 (R u75 Z2225 75) 107),(R Z6334 u80 80),(R u107 (R u75 Z2225 75) 107),(R u107 (R u75 Z2225 75) 107)⟩,⟨(R Z3232 u64 64),(R Z7483 u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z5073 u84 84) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z5564 u29 29) u93 93),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2430,(R Z6514 u104 104),Z2430,Z2430⟩,⟨Z3501,Z7701,Z3501,Z3501⟩⟩,⟨⟨(R u75 Z581 75),(R (R Z5189 u84 84) u117 117),(R u75 Z581 75),(R u75 Z581 75)⟩,⟨Z1732,Z5742,Z1732,Z1732⟩,⟨(R u116 Z2644 116),Z6708,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3756⟩,⟨⟨Z887,Z5297,Z887,Z887⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),(R Z6012 u104 104),(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,⟨(R u121 Z2954 121),(R Z6994 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4169 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4813 u29 29) u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5460 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u36 Z2260 36),(R Z6382 u104 104),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R u126 Z3302 126),Z7531,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z5095 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1579 u29 29),(R (R Z5586 u29 29) u93 93),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2458,(R Z6556 u28 28),Z2458,Z2458⟩,⟨Z3547,(R (R Z7743 u28 28) u104 104),Z3547,Z3547⟩⟩,⟨⟨(R u78 Z683 78),Z5212,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1791 u43 43),(R Z5785 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2732,(R Z6829 u28 28),Z2732,Z2732⟩,Z3789⟩,⟨⟨Z961,(R Z5326 u90 90),Z961,Z961⟩,⟨(R u71 Z2022 71),Z6056,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7133 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4308 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4853,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1229 u84 84),(R Z5495 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2299,Z6420,Z2299,Z2299⟩,⟨Z3341,(R Z7589 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z440,(R Z5117 u84 84),Z440,Z440⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5631,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),Z6604,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3613,(R Z7765 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R (R Z5234 u29 29) u93 93),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨Z1871,(R Z5859 u117 117),Z1871,Z1871⟩,⟨Z2842,Z6865,Z2842,Z2842⟩,Z3859⟩,⟨⟨(R Z1049 u29 29),(R Z5350 u90 90),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6150 u104 104),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z3059 121),(R Z7343 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4403 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4752 u84 84) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1105,(R Z5396 u90 90),Z1105,Z1105⟩,⟨Z2177,(R Z6296 u80 80),Z2177,Z2177⟩,⟨(R u62 Z3181 62),(R (R Z7447 u28 28) u80 80),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z305 7),(R Z5058 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1366 u11 11) u28 28),(R (R Z5541 u29 29) u93 93),(R (R Z1366 u11 11) u28 28),(R (R Z1366 u11 11) u28 28)⟩,⟨(R u62 Z2354 62),(R Z6476 u104 104),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3437,(R Z7649 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u75 (R Z540 u67 67) 75),(R Z5170 u84 84),(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨(R u65 Z1698 65),Z5716,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2602 116),Z6664,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3707⟩,⟨⟨(R u65 Z851 65),(R Z5273 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1930,Z5984,Z1930,Z1930⟩,⟨(R u57 Z2942 57),(R Z6934 u80 80),(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4788 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1146 7),(R (R Z5423 u29 29) u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 (R u75 Z2233 75) 107),Z6350,(R u107 (R u75 Z2233 75) 107),(R u107 (R u75 Z2233 75) 107)⟩,⟨Z3255,(R Z7502 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z334,(R (R Z5078 u84 84) u90 90),Z334,Z334⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R (R Z5568 u29 29) u93 93) u117 117),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2435,Z6532,Z2435,Z2435⟩,⟨Z3512,Z7714,Z3512,Z3512⟩⟩,⟨⟨Z588,(R Z5195 u90 90),Z588,Z588⟩,⟨Z1755,Z5761,Z1755,Z1755⟩,⟨(R u116 Z2649 116),(R Z6769 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3762⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5303 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1986 7),Z6020,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2958 121),Z7002,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4192 u90 90)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z4819 u29 29) u93 93),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1193,Z5468,Z1193,Z1193⟩,⟨(R u107 Z2271 107),Z6387,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 Z3306 126),Z7539,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z5100 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1589,Z5602,Z1589,Z1589⟩,⟨Z2467,(R Z6567 u28 28),Z2467,Z2467⟩,⟨Z3564,(R Z7748 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),(R Z5218 u117 117),(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨(R u36 Z1819 36),Z5822,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2741,(R Z6841 u28 28),Z2741,Z2741⟩,Z3805⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R (R Z5332 u29 29) u90 90) u93 93),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u36 Z2041 36),Z6074,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u57 Z3020 57),Z7138,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4347⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4861,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1245 57),(R (R Z5510 u29 29) u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2308,(R Z6431 u104 104),Z2308,Z2308⟩,⟨Z3355,(R Z7593 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R Z462 u14 14),(R Z5125 u84 84),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1653 u80 80),Z5636,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u121 Z2535 121),Z6614,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3619,Z7772,Z3619,Z3619⟩⟩,⟨⟨(R u75 (R u71 Z749 71) 75),Z5240,(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨Z1893,Z5898,Z1893,Z1893⟩,⟨(R u120 Z2856 120),Z6885,(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3863⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R Z5366 u90 90),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2136,Z6239,Z2136,Z2136⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7355 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,(R (R (R Z4408 u29 29) u93 93) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4467,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1079,(R Z5374 u90 90),Z1079,Z1079⟩,⟨Z2147,Z6252,Z2147,Z2147⟩,⟨(R u116 Z3114 116),(R Z7361 u28 28),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R Z273 u14 14),Z4883,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5516 u29 29) u93 93),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2319,Z6452,Z2319,Z2319⟩,⟨Z3380,(R Z7600 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u78 Z479 78),(R Z5146 u84 84),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1659,Z5645,Z1659,Z1659⟩,⟨Z2560,Z6632,Z2560,Z2560⟩,⟨Z3661,Z7791,Z3661,Z3661⟩⟩,⟨⟨(R Z782 u14 14),Z5246,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1902,Z5942,Z1902,Z1902⟩,⟨(R Z2877 u117 117),Z6890,(R Z2877 u117 117),(R Z2877 u117 117)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4766 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1126 u118 118),(R Z5402 u90 90),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u107 Z2216 107),(R (R Z6312 u28 28) u80 80),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u126 Z3200 126),(R Z7455 u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z5065 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u75 Z1384 75),(R (R (R Z5547 u29 29) u93 93) u117 117),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨Z2401,(R Z6494 u28 28),Z2401,Z2401⟩,⟨Z3469,(R (R Z7692 u28 28) u104 104),Z3469,Z3469⟩⟩,⟨⟨Z564,(R Z5176 u84 84),Z564,Z564⟩,⟨Z1706,Z5731,Z1706,Z1706⟩,⟨Z2632,(R Z6678 u104 104),Z2632,Z2632⟩,Z3715⟩,⟨⟨Z864,Z5287,Z864,Z864⟩,⟨Z1945,Z5996,Z1945,Z1945⟩,⟨(R u57 Z2947 57),(R Z6972 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4047⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4799 u29 29) u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1163 71),(R (R Z5429 u29 29) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u36 Z2253 36),(R Z6364 u28 28),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3261,Z7518,Z3261,Z3261⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1560,(R (R Z5575 u29 29) u93 93),Z1560,Z1560⟩,⟨Z2441,(R Z6544 u28 28),Z2441,Z2441⟩,⟨Z3522,(R Z7734 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R Z621 u14 14),(R Z5202 u90 90),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1760 u100 100),Z5768,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6795,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3778⟩,⟨⟨Z917,Z5312,Z917,Z917⟩,⟨(R u7 Z1995 7),Z6032,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2963 121),(R Z7097 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u84 84) u100 100),(R (R Z4825 u29 29) u93 93),(R (R (R Z191 u67 67) u84 84) u100 100),(R (R (R Z191 u67 67) u84 84) u100 100)⟩,⟨Z1210,Z5486,Z1210,Z1210⟩,⟨Z2280,Z6404,Z2280,Z2280⟩,⟨Z3323,(R Z7557 u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R (R (R Z5108 u29 29) u84 84) u93 93),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R Z1602 u93 93),Z5611,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R Z2480 u64 64),Z6580,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3572,(R (R Z7754 u28 28) u104 104),Z3572,Z3572⟩⟩,⟨⟨Z705,(R (R Z5225 u29 29) u93 93),Z705,Z705⟩,⟨(R u36 Z1827 36),(R Z5839 u117 117),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u62 Z2781 62),(R Z6847 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3825⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R (R (R Z5338 u29 29) u90 90) u93 93),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u57 Z2100 57),Z6092,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3045 121),(R Z7310 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R Z4383 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4548,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1088,(R Z5380 u90 90),Z1088,Z1088⟩,⟨Z2159,Z6268,Z2159,Z2159⟩,⟨Z3120,(R (R Z7413 u28 28) u80 80),Z3120,Z3120⟩⟩,⟨⟨Z289,Z4889,Z289,Z289⟩,⟨Z1341,(R (R Z5532 u29 29) u93 93),Z1341,Z1341⟩,⟨Z2339,Z6460,Z2339,Z2339⟩,⟨Z3386,(R Z7633 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u107 (R u75 Z523 75) 107),(R Z5151 u84 84),(R u107 (R u75 Z523 75) 107),(R u107 (R u75 Z523 75) 107)⟩,⟨(R u1 Z1672 1),Z5652,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2582 u52 52),Z6638,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3672,(R Z7808 u104 104),Z3672,Z3672⟩⟩,⟨⟨(R u1 Z817 1),Z5262,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1921 u117 117),Z5960,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u120 (R u116 Z2922 116) 120),Z6894,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4771,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1132 7),(R Z5411 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 (R u75 Z2222 75) 107),(R Z6328 u80 80),(R u107 (R u75 Z2222 75) 107),(R u107 (R u75 Z2222 75) 107)⟩,⟨Z3211,(R (R Z7469 u80 80) u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z5069 u84 84) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1427,(R (R Z5560 u29 29) u93 93),Z1427,Z1427⟩,⟨(R Z2426 u43 43),Z6506,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3491,Z7697,Z3491,Z3491⟩⟩,⟨⟨(R u75 Z575 75),(R Z5181 u84 84),(R u75 Z575 75),(R u75 Z575 75)⟩,⟨(R u36 Z1724 36),Z5737,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u116 Z2640 116),(R Z6688 u104 104),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3739⟩,⟨⟨Z879,Z5292,Z879,Z879⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),Z6004,(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,⟨(R u121 Z2951 121),(R Z6982 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R (R Z4135 u29 29) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4807,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1171 71),Z5454,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u36 Z2257 36),Z6374,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R u126 Z3293 126),(R (R Z7526 u28 28) u104 104),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z5091 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1572,(R (R Z5580 u29 29) u93 93),Z1572,Z1572⟩,⟨Z2451,(R (R Z6551 u28 28) u104 104),Z2451,Z2451⟩,⟨Z3534,(R Z7738 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u78 Z629 78),(R Z5207 u90 90),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1764 u100 100),(R Z5775 u117 117),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2723,(R Z6801 u104 104),Z2723,Z2723⟩,Z3784⟩,⟨⟨Z942,(R Z5321 u90 90),Z942,Z942⟩,⟨(R u71 Z2018 71),Z6048,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7129 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4837,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u120 Z1223 120),(R Z5490 u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2294 u100 100),(R Z6412 u28 28),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3333,(R Z7578 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R (R (R Z5113 u29 29) u84 84) u93 93),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨Z1606,Z5626,Z1606,Z1606⟩,⟨(R (R (R Z2504 u80 80) u104 104) u110 110),Z6599,(R (R (R Z2504 u80 80) u104 104) u110 110),(R (R (R Z2504 u80 80) u104 104) u110 110)⟩,⟨Z3579,(R (R Z7760 u28 28) u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5230 u29 29) u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1836 36),(R Z5849 u117 117),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2825,(R Z6858 u104 104),Z2825,Z2825⟩,Z3840⟩,⟨⟨(R Z1044 u29 29),(R Z5344 u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u121 Z2117 121),(R Z6112 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7337,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩,(R (R Z4396 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4691,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1101 u30 30),(R Z5392 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2164,Z6284,Z2164,Z2164⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7435 u80 80),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z296,(R Z4900 u117 117),Z296,Z296⟩,⟨(R Z1363 u28 28),(R (R Z5537 u29 29) u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2346 u110 110),Z6472,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3415,(R Z7646 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u107 (R u75 Z532 75) 107),(R Z5166 u84 84),(R u107 (R u75 Z532 75) 107),(R u107 (R u75 Z532 75) 107)⟩,⟨(R u65 Z1692 65),Z5712,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2586 u52 52),Z6652,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3692,Z7827,Z3692,Z3692⟩⟩,⟨⟨(R u65 Z845 65),Z5269,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1925,Z5974,Z1925,Z1925⟩,⟨(R u57 Z2939 57),Z6898,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4779,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1141 7),(R (R Z5418 u29 29) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2226 107),(R Z6338 u80 80),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3233 u64 64),(R Z7485 u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R (R Z5074 u29 29) u84 84) u90 90) u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5565 u29 29) u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 Z2432 107),(R Z6516 u104 104),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3505,(R Z7707 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u75 Z582 75),(R Z5192 u84 84),(R u75 Z582 75),(R u75 Z582 75)⟩,⟨Z1743,(R Z5748 u117 117),Z1743,Z1743⟩,⟨(R u116 Z2645 116),Z6713,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3758⟩,⟨⟨Z897,(R Z5299 u117 117),Z897,Z897⟩,⟨Z1977,Z6014,Z1977,Z1977⟩,⟨(R u121 Z2955 121),(R (R Z6996 u28 28) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4171 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4815 u29 29) u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1177,Z5462,Z1177,Z1177⟩,⟨Z2261,(R Z6383 u104 104),Z2261,Z2261⟩,⟨(R u126 Z3303 126),Z7532,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z5096 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1585,Z5598,Z1585,Z1585⟩,⟨Z2459,(R Z6558 u28 28),Z2459,Z2459⟩,⟨Z3548,(R Z7744 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u78 Z684 78),Z5214,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u107 Z1805 107),Z5788,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2735,(R Z6834 u104 104),Z2735,Z2735⟩,Z3792⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R (R Z5327 u29 29) u90 90) u93 93),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u71 Z2023 71),(R Z6062 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7134 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4311 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4854,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1235,Z5498,Z1235,Z1235⟩,⟨Z2300,Z6424,Z2300,Z2300⟩,⟨Z3351,(R Z7590 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z450,(R Z5121 u84 84),Z450,Z450⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5632,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),Z6606,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3614,(R Z7767 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z745 71),Z5236,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1879,(R Z5865 u117 117),Z1879,Z1879⟩,⟨Z2843,(R Z6874 u104 104),Z2843,Z2843⟩,Z3860⟩,⟨⟨Z1050,(R Z5351 u90 90),Z1050,Z1050⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6152 u104 104),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7346,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R (R Z4404 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4754 u29 29) u84 84) u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1108,(R Z5397 u90 90),Z1108,Z1108⟩,⟨(R Z2183 u110 110),(R Z6300 u80 80),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u62 Z3191 62),(R (R (R Z7448 u28 28) u80 80) u104 104),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z5059 u29 29) u84 84) u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u75 Z1370 75),(R (R Z5543 u29 29) u93 93),(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨(R u62 Z2356 62),Z6479,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3439,(R Z7651 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z546,(R Z5171 u84 84),Z546,Z546⟩,⟨(R u65 Z1700 65),Z5725,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2611 u118 118),Z6672,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3708⟩,⟨⟨(R u65 Z853 65),Z5275,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1931,Z5986,Z1931,Z1931⟩,⟨(R u57 Z2943 57),(R (R Z6936 u28 28) u80 80),(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4789 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1148 7),(R (R Z5424 u29 29) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 (R u75 Z2234 75) 107),Z6356,(R u107 (R u75 Z2234 75) 107),(R u107 (R u75 Z2234 75) 107)⟩,⟨Z3257,Z7508,Z3257,Z3257⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5080 u84 84) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u126 Z1541 126),(R (R Z5570 u29 29) u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2437,(R Z6534 u28 28),Z2437,Z2437⟩,⟨Z3515,Z7719,Z3515,Z3515⟩⟩,⟨⟨Z592,(R Z5197 u90 90),Z592,Z592⟩,⟨Z1756,Z5763,Z1756,Z1756⟩,⟨Z2658,(R (R Z6783 u28 28) u80 80),Z2658,Z2658⟩,Z3763⟩,⟨⟨(R Z913 u84 84),Z5305,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1987 7),Z6028,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2959 121),Z7003,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4197 u29 29) u93 93)⟩⟩,⟨⟨⟨Z162,(R (R Z4820 u29 29) u93 93),Z162,Z162⟩,⟨Z1203,(R Z5469 u117 117),Z1203,Z1203⟩,⟨(R u107 Z2272 107),Z6390,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3318,(R Z7541 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z5102 u29 29) u84 84) u93 93),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1597,(R Z5604 u117 117),Z1597,Z1597⟩,⟨Z2469,(R Z6568 u28 28),Z2469,Z2469⟩,⟨Z3566,(R (R Z7749 u28 28) u104 104),Z3566,Z3566⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),Z5220,(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨(R u36 Z1820 36),Z5830,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2744,(R Z6842 u28 28),Z2744,Z2744⟩,Z3806⟩,⟨⟨Z971,(R (R (R Z5333 u29 29) u90 90) u93 93),Z971,Z971⟩,⟨(R u36 Z2048 36),Z6076,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u57 Z3022 57),(R Z7140 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4364⟩⟩,⟨⟨⟨Z247,Z4862,Z247,Z247⟩,⟨(R u121 Z1276 121),(R (R Z5511 u29 29) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2310,(R Z6432 u104 104),Z2310,Z2310⟩,⟨Z3372,(R Z7594 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z466 u14 14),(R Z5140 u84 84),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R Z1655 u80 80),Z5637,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u121 Z2541 121),Z6618,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3620,(R Z7777 u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z751 71),Z5241,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1894,Z5910,Z1894,Z1894⟩,⟨(R u120 Z2857 120),(R Z6886 u80 80),(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z3864⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z5367 u90 90),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2140,Z6240,Z2140,Z2140⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7356 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R (R Z4415 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4524,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1080,(R Z5375 u90 90),Z1080,Z1080⟩,⟨Z2149,(R Z6256 u28 28),Z2149,Z2149⟩,⟨(R u116 Z3115 116),Z7364,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u78 Z284 78),Z4884,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5517 u29 29) u93 93) u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2320,(R Z6455 u28 28),Z2320,Z2320⟩,⟨Z3382,Z7601,Z3382,Z3382⟩⟩,⟨⟨(R u78 Z484 78),(R Z5147 u84 84),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u1 Z1663 1),Z5646,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2570,(R Z6634 u104 104),Z2570,Z2570⟩,⟨Z3663,(R Z7798 u104 104),Z3663,Z3663⟩⟩,⟨⟨Z783,Z5258,Z783,Z783⟩,⟨Z1908,Z5950,Z1908,Z1908⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z6891 u28 28),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,Z3875⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4767 u84 84),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1127 u118 118),(R Z5406 u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u107 (R u75 Z2219 75) 107),(R Z6316 u80 80),(R u107 (R u75 Z2219 75) 107),(R u107 (R u75 Z2219 75) 107)⟩,⟨(R u126 Z3203 126),(R (R Z7456 u80 80) u104 104),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z5066 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u75 Z1386 75),(R (R Z5549 u29 29) u93 93),(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨Z2404,Z6500,Z2404,Z2404⟩,⟨Z3470,(R Z7693 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R (R Z569 u11 11) u28 28),(R Z5177 u84 84),(R (R Z569 u11 11) u28 28),(R (R Z569 u11 11) u28 28)⟩,⟨Z1712,Z5732,Z1712,Z1712⟩,⟨(R Z2634 u52 52),(R Z6680 u104 104),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3735⟩,⟨⟨Z873,(R Z5288 u117 117),Z873,Z873⟩,⟨Z1949,Z5998,Z1949,Z1949⟩,⟨(R u57 Z2948 57),Z6973,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4802,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1165 71),(R (R Z5430 u29 29) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2254,Z6367,Z2254,Z2254⟩,⟨Z3263,(R Z7522 u28 28),Z3263,Z3263⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5086 u84 84) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1562,(R (R Z5576 u29 29) u93 93),Z1562,Z1562⟩,⟨Z2443,(R Z6548 u28 28),Z2443,Z2443⟩,⟨Z3524,(R Z7735 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R Z5203 u90 90),(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨(R Z1761 u100 100),(R Z5770 u117 117),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6796 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3780⟩,⟨⟨Z926,(R (R (R Z5313 u29 29) u90 90) u93 93),Z926,Z926⟩,⟨(R u7 Z1996 7),Z6040,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2964 121),Z7098,(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4248⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u84 84) u100 100),Z4832,(R (R (R Z192 u67 67) u84 84) u100 100),(R (R (R Z192 u67 67) u84 84) u100 100)⟩,⟨(R u120 Z1212 120),Z5487,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2281,Z6406,Z2281,Z2281⟩,⟨Z3324,Z7563,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5109 u29 29) u84 84) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1603 u93 93),Z5615,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z6583 u104 104),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3574,(R Z7755 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5227 u29 29) u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u36 Z1829 36),Z5842,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u62 Z2789 62),(R Z6851 u104 104),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3830⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R (R (R Z5339 u29 29) u90 90) u93 93),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R Z2105 u43 43),Z6098,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7322 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R (R Z4384 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4587,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1089,(R Z5381 u90 90),Z1089,Z1089⟩,⟨Z2160,Z6272,Z2160,Z2160⟩,⟨Z3124,(R (R Z7424 u28 28) u80 80),Z3124,Z3124⟩⟩,⟨⟨(R u78 Z290 78),Z4893,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1352,(R (R Z5534 u29 29) u93 93),Z1352,Z1352⟩,⟨(R Z2342 u110 110),Z6462,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3388,Z7637,Z3388,Z3388⟩⟩,⟨⟨(R u75 Z525 75),(R (R Z5153 u84 84) u117 117),(R u75 Z525 75),(R u75 Z525 75)⟩,⟨(R u1 Z1674 1),Z5709,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2583 u52 52),Z6640,(R Z2583 u52 52),(R Z2583 u52 52)⟩,⟨Z3675,Z7812,Z3675,Z3675⟩⟩,⟨⟨(R u1 Z823 1),(R Z5264 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1922 u117 117),Z5968,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),Z6895,(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4774,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1135 7),(R (R Z5413 u90 90) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2223 107),(R (R Z6330 u80 80) u104 104),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3230,(R Z7470 u80 80),Z3230,Z3230⟩⟩,⟨⟨(R u71 Z325 71),(R Z5071 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1430,(R (R Z5561 u29 29) u93 93),Z1430,Z1430⟩,⟨(R Z2427 u43 43),Z6508,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3498,Z7698,Z3498,Z3498⟩⟩,⟨⟨(R u75 Z576 75),(R Z5182 u84 84),(R u75 Z576 75),(R u75 Z576 75)⟩,⟨(R u36 Z1726 36),(R Z5739 u117 117),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u116 Z2642 116),Z6690,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3750⟩,⟨⟨Z882,(R Z5294 u117 117),Z882,Z882⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z6008,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,⟨(R u121 Z2952 121),Z6988,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R (R Z4136 u29 29) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4809 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1172 71),Z5457,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2258,Z6376,Z2258,Z2258⟩,⟨(R u126 Z3294 126),(R Z7527 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z5092 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1574 u29 29),(R (R (R Z5582 u29 29) u93 93) u117 117),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2454,(R (R Z6552 u28 28) u104 104),Z2454,Z2454⟩,⟨Z3545,(R Z7740 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z5208 u29 29) u93 93),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1765,Z5777,Z1765,Z1765⟩,⟨Z2725,Z6802,Z2725,Z2725⟩,Z3786⟩,⟨⟨Z943,(R Z5322 u90 90),Z943,Z943⟩,⟨(R u71 Z2019 71),Z6050,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7130 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4292 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4849,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u120 Z1224 120),Z5492,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2295,Z6416,Z2295,Z2295⟩,⟨Z3337,Z7584,Z3337,Z3337⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R (R (R Z5114 u29 29) u84 84) u93 93),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨Z1614,Z5627,Z1614,Z1614⟩,⟨(R (R (R Z2506 u80 80) u104 104) u110 110),Z6600,(R (R (R Z2506 u80 80) u104 104) u110 110),(R (R (R Z2506 u80 80) u104 104) u110 110)⟩,⟨Z3608,(R (R Z7762 u28 28) u104 104),Z3608,Z3608⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5231 u29 29) u93 93) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R u36 Z1839 36) u52 52),Z5852,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨Z2836,Z6859,Z2836,Z2836⟩,Z3854⟩,⟨⟨Z1046,(R Z5346 u90 90),Z1046,Z1046⟩,⟨(R u121 Z2119 121),Z6124,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3057 121),(R Z7338 u104 104),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R (R Z4399 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4719 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1102 u30 30),(R (R Z5393 u90 90) u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2166,Z6292,Z2166,Z2166⟩,⟨(R u126 (R u121 Z3151 121) 126),(R (R Z7444 u28 28) u80 80),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z303 7),Z4903,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R Z1364 u11 11) u28 28),(R (R (R Z5538 u29 29) u93 93) u117 117),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨Z2347,(R Z6474 u104 104),Z2347,Z2347⟩,⟨Z3417,(R (R Z7647 u28 28) u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u107 (R u75 Z535 75) 107),(R Z5167 u84 84),(R u107 (R u75 Z535 75) 107),(R u107 (R u75 Z535 75) 107)⟩,⟨(R u65 Z1694 65),(R Z5713 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2589 116),(R Z6654 u104 104),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3696,(R Z7843 u104 104),Z3696,Z3696⟩⟩,⟨⟨(R u65 Z847 65),Z5270,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1926,Z5976,Z1926,Z1926⟩,⟨(R u57 Z2940 57),Z6900,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4784 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1143 7),(R (R Z5420 u29 29) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 (R u75 Z2230 75) 107),(R Z6340 u80 80),(R u107 (R u75 Z2230 75) 107),(R u107 (R u75 Z2230 75) 107)⟩,⟨(R Z3234 u64 64),(R Z7491 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z5075 u84 84) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5566 u29 29) u93 93),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u107 Z2433 107),Z6518,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3509,Z7712,Z3509,Z3509⟩⟩,⟨⟨Z586,(R Z5193 u90 90),Z586,Z586⟩,⟨Z1744,(R Z5749 u117 117),Z1744,Z1744⟩,⟨(R u116 Z2646 116),(R Z6721 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3759⟩,⟨⟨Z909,Z5301,Z909,Z909⟩,⟨(R u7 Z1981 7),Z6016,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2956 121),(R Z7000 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4816 u29 29) u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1182,Z5466,Z1182,Z1182⟩,⟨(R u36 Z2262 36),(R Z6384 u104 104),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7534 u104 104),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z5097 u84 84),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1586,Z5600,Z1586,Z1586⟩,⟨Z2461,(R Z6560 u28 28),Z2461,Z2461⟩,⟨Z3550,(R Z7745 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u78 Z686 78),Z5215,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u107 Z1808 107),(R Z5819 u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2738,(R Z6839 u28 28),Z2738,Z2738⟩,Z3801⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R (R Z5329 u29 29) u90 90) u93 93),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R Z2024 u104 104),Z6068,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3018,(R Z7136 u28 28),Z3018,Z3018⟩,(R (R Z4315 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4855 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1239 57),(R Z5499 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2304,Z6428,Z2304,Z2304⟩,⟨Z3352,(R Z7591 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z456,(R Z5122 u84 84),Z456,Z456⟩,⟨Z1634,Z5633,Z1634,Z1634⟩,⟨(R u57 Z2515 57),(R Z6610 u104 104),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3615,Z7769,Z3615,Z3615⟩⟩,⟨⟨(R u71 Z746 71),Z5237,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1885,(R Z5871 u117 117),Z1885,Z1885⟩,⟨(R Z2848 u56 56),Z6878,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3861⟩,⟨⟨(R Z1070 u93 93),(R Z5363 u90 90),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u121 Z2126 121),Z6168,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3071,Z7349,Z3071,Z3071⟩,(R (R (R Z4405 u29 29) u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4755 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1114,(R Z5398 u90 90),Z1114,Z1114⟩,⟨(R Z2185 u110 110),(R Z6304 u80 80),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z7449 u28 28) u80 80),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R Z5060 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1372,(R (R Z5544 u29 29) u93 93),Z1372,Z1372⟩,⟨(R u62 Z2360 62),Z6480,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3441,Z7656,Z3441,Z3441⟩⟩,⟨⟨Z557,(R Z5172 u84 84),Z557,Z557⟩,⟨(R u65 Z1701 65),Z5726,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,(R Z6674 u104 104),Z2613,Z2613⟩,Z3710⟩,⟨⟨(R u65 Z854 65),Z5276,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1933,Z5988,Z1933,Z1933⟩,⟨(R u57 Z2944 57),(R Z6949 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z3995 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4792 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1149 7),(R (R Z5425 u29 29) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 (R u75 Z2235 75) 107),Z6360,(R u107 (R u75 Z2235 75) 107),(R u107 (R u75 Z2235 75) 107)⟩,⟨Z3258,(R Z7512 u28 28),Z3258,Z3258⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z5081 u84 84) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R (R Z5571 u29 29) u93 93),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u107 Z2438 107),(R Z6536 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3517,Z7727,Z3517,Z3517⟩⟩,⟨⟨(R Z598 u80 80),(R Z5198 u90 90),(R Z598 u80 80),(R Z598 u80 80)⟩,⟨Z1757,(R Z5764 u117 117),Z1757,Z1757⟩,⟨Z2665,(R Z6786 u80 80),Z2665,Z2665⟩,Z3764⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5306,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),Z6029,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2960 121),(R Z7004 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4199 u29 29) u93 93)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R (R Z4821 u29 29) u93 93),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R Z1205 u56 56),Z5471,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u107 Z2274 107),Z6392,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3319,Z7542,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z5104 u29 29) u84 84) u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1598,Z5606,Z1598,Z1598⟩,⟨Z2472,Z6572,Z2472,Z2472⟩,⟨Z3568,(R Z7750 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),Z5221,(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨(R u36 Z1822 36),(R Z5833 u117 117),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2745,(R (R Z6843 u28 28) u104 104),Z2745,Z2745⟩,Z3820⟩,⟨⟨Z973,(R (R (R Z5334 u29 29) u90 90) u93 93),Z973,Z973⟩,⟨(R Z2054 u56 56),Z6080,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z3029 57),(R Z7295 u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4371 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z4864 u117 117),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u121 Z1277 121),(R (R Z5513 u29 29) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2313,Z6434,Z2313,Z2313⟩,⟨Z3373,(R Z7596 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z467 78),(R Z5141 u84 84),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R Z1656 u80 80),(R Z5639 u117 117),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u121 Z2542 121),Z6620,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3645,Z7778,Z3645,Z3645⟩⟩,⟨⟨Z777,Z5242,Z777,Z777⟩,⟨Z1895,Z5922,Z1895,Z1895⟩,⟨(R u120 Z2858 120),Z6887,(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z3866⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R (R Z5369 u90 90) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2141,Z6244,Z2141,Z2141⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z7357 u28 28) u104 104),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,(R (R Z4416 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4528,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1082,(R Z5376 u90 90),Z1082,Z1082⟩,⟨Z2151,Z6260,Z2151,Z2151⟩,⟨Z3116,(R (R Z7401 u28 28) u80 80),Z3116,Z3116⟩⟩,⟨⟨(R u78 Z287 78),(R Z4885 u117 117),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R Z1312 u28 28),(R (R Z5519 u29 29) u93 93),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2332,(R Z6456 u28 28),Z2332,Z2332⟩,⟨Z3384,(R Z7623 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R Z490 u90 90),(R Z5149 u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u1 Z1666 1),(R Z5648 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2579,(R Z6635 u104 104),Z2579,Z2579⟩,⟨Z3668,Z7799,Z3668,Z3668⟩⟩,⟨⟨Z811,Z5260,Z811,Z811⟩,⟨Z1919,Z5956,Z1919,Z1919⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6892,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,Z3876⟩⟩,⟨⟨⟨Z35,(R Z4768 u90 90),Z35,Z35⟩,⟨(R Z1128 u118 118),(R Z5407 u90 90),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u107 Z2220 107),(R Z6318 u80 80),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u126 Z3206 126),(R Z7457 u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z5067 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1389,(R (R Z5550 u29 29) u93 93),Z1389,Z1389⟩,⟨(R Z2423 u43 43),Z6502,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3471,(R Z7694 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R Z572 u28 28),(R Z5178 u84 84),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1720,(R Z5734 u117 117),Z1720,Z1720⟩,⟨(R Z2635 u52 52),(R Z6686 u104 104),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3737⟩,⟨⟨Z875,Z5290,Z875,Z875⟩,⟨Z1950,Z6000,Z1950,Z1950⟩,⟨(R u121 Z2949 121),Z6976,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4803,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1167 71),Z5435,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2255,Z6368,Z2255,Z2255⟩,⟨(R u126 Z3291 126),(R Z7523 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z5087 u84 84) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1563,(R (R (R Z5577 u29 29) u93 93) u117 117),Z1563,Z1563⟩,⟨(R u107 Z2444 107),(R (R Z6549 u28 28) u104 104),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3528,(R (R Z7736 u28 28) u104 104),Z3528,Z3528⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z5204 u90 90) u117 117),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1762 u100 100),Z5772,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z6798,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,Z3782⟩,⟨⟨Z938,(R Z5317 u90 90),Z938,Z938⟩,⟨(R u7 Z1997 7),(R Z6044 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7119,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R (R Z4259 u29 29) u90 90) u93 93)⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),(R Z4834 u117 117),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨(R u120 Z1217 120),Z5488,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2284,Z6408,Z2284,Z2284⟩,⟨Z3325,Z7567,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5110 u29 29) u84 84) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1604,Z5616,Z1604,Z1604⟩,⟨(R (R (R Z2502 u80 80) u104 104) u110 110),(R Z6584 u104 104),(R (R (R Z2502 u80 80) u104 104) u110 110),(R (R (R Z2502 u80 80) u104 104) u110 110)⟩,⟨Z3575,(R Z7756 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5228 u29 29) u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u36 Z1831 36),Z5845,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u62 Z2790 62),Z6852,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3833⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z5341 u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6100,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z3048 121),Z7332,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4391 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4624,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1097 u30 30),(R Z5390 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2161,(R Z6276 u104 104),Z2161,Z2161⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7430 u80 80),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u78 Z291 78),Z4896,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1359,(R (R Z5535 u29 29) u93 93),Z1359,Z1359⟩,⟨(R Z2344 u110 110),Z6464,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3390,Z7639,Z3390,Z3390⟩⟩,⟨⟨(R u107 (R u75 Z526 75) 107),(R Z5156 u84 84),(R u107 (R u75 Z526 75) 107),(R u107 (R u75 Z526 75) 107)⟩,⟨(R u1 Z1675 1),Z5710,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2584 u52 52),Z6642,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3677,Z7814,Z3677,Z3677⟩⟩,⟨⟨(R u65 Z840 65),Z5266,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1923 u117 117),(R Z5970 u80 80),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2936 57),(R Z6896 u104 104),(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4776,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1137 7),(R (R Z5414 u90 90) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 (R u75 Z2224 75) 107),(R (R Z6332 u80 80) u104 104),(R u107 (R u75 Z2224 75) 107),(R u107 (R u75 Z2224 75) 107)⟩,⟨Z3231,(R (R Z7479 u80 80) u104 104),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z326 71),(R Z5072 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1439,(R (R (R Z5562 u29 29) u93 93) u117 117),Z1439,Z1439⟩,⟨(R u107 Z2428 107),Z6512,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3500,(R Z7700 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u75 Z580 75),(R Z5186 u84 84),(R u75 Z580 75),(R u75 Z580 75)⟩,⟨Z1729,Z5741,Z1729,Z1729⟩,⟨(R u116 Z2643 116),Z6700,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3754⟩,⟨⟨Z884,Z5296,Z884,Z884⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6010 u104 104),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u121 Z2953 121),(R Z6992 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4168 u84 84)⟩⟩,⟨⟨⟨Z87,Z4811,Z87,Z87⟩,⟨(R u71 Z1174 71),Z5458,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u36 Z2259 36),Z6380,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7528 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z5094 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1577 u29 29),(R (R (R Z5583 u29 29) u93 93) u117 117),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2455,(R Z6554 u28 28),Z2455,Z2455⟩,⟨Z3546,(R Z7741 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R Z651 u93 93),Z5211,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u36 Z1768 36),Z5778,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2729,(R Z6808 u28 28),Z2729,Z2729⟩,Z3787⟩,⟨⟨Z958,(R Z5325 u90 90),Z958,Z958⟩,⟨(R u71 Z2021 71),Z6052,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7132 u28 28) u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4300 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4852,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u120 Z1228 120),Z5494,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2297,Z6418,Z2297,Z2297⟩,⟨Z3339,(R Z7588 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R Z5116 u84 84),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5630,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2507,Z6602,Z2507,Z2507⟩,⟨Z3610,(R Z7763 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5233 u29 29) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R u36 Z1844 36) u52 52),Z5856,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨Z2837,(R Z6864 u104 104),Z2837,Z2837⟩,Z3858⟩,⟨⟨(R Z1047 u29 29),(R Z5347 u90 90),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6130 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7340,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R (R Z4400 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4751 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1103,(R Z5395 u90 90),Z1103,Z1103⟩,⟨Z2171,(R Z6294 u80 80),Z2171,Z2171⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7446 u28 28) u80 80),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z5057 u84 84) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1365 u11 11) u28 28),(R (R Z5540 u29 29) u93 93),(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨(R u62 Z2351 62),(R Z6475 u104 104),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3433,(R Z7648 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u107 (R u75 Z538 75) 107),(R (R Z5168 u84 84) u117 117),(R u107 (R u75 Z538 75) 107),(R u107 (R u75 Z538 75) 107)⟩,⟨(R u65 Z1695 65),Z5715,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2590 116),(R Z6656 u104 104),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3703,(R Z7845 u104 104),Z3703,Z3703⟩⟩,⟨⟨(R u65 Z849 65),Z5271,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1928,Z5980,Z1928,Z1928⟩,⟨(R u57 Z2941 57),Z6920,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4785 u29 29) u90 90) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1145 7),(R (R Z5421 u29 29) u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2232 107),(R Z6348 u80 80),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3254,Z7497,Z3254,Z3254⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z5077 u84 84) u90 90),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1445 u84 84),(R (R Z5567 u29 29) u93 93),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u107 Z2434 107),Z6524,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3510,(R Z7713 u104 104),Z3510,Z3510⟩⟩,⟨⟨Z587,(R (R (R Z5194 u29 29) u90 90) u93 93),Z587,Z587⟩,⟨Z1746,Z5752,Z1746,Z1746⟩,⟨(R u116 Z2647 116),(R Z6738 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3760⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5302,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1984 7),Z6018,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2957 121),Z7001,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4187 u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z4818 u29 29) u93 93),Z141,Z141⟩,⟨Z1184,Z5467,Z1184,Z1184⟩,⟨(R u107 Z2269 107),Z6386,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7535,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z387,(R (R Z5098 u84 84) u117 117),Z387,Z387⟩,⟨Z1588,Z5601,Z1588,Z1588⟩,⟨Z2463,(R Z6566 u28 28),Z2463,Z2463⟩,⟨Z3563,(R Z7747 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u78 Z695 78),Z5216,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R (R Z1814 u67 67) u100 100),Z5821,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨Z2740,(R Z6840 u28 28),Z2740,Z2740⟩,Z3803⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R (R Z5330 u29 29) u90 90) u93 93),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u36 Z2031 36),Z6070,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u57 Z3019 57),Z7137,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4316 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4857,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1244 57),Z5502,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2306,(R Z6430 u104 104),Z2306,Z2306⟩,⟨Z3353,(R (R Z7592 u28 28) u104 104),Z3353,Z3353⟩⟩,⟨⟨Z460,(R (R Z5123 u84 84) u117 117),Z460,Z460⟩,⟨Z1637,(R Z5634 u117 117),Z1637,Z1637⟩,⟨(R u57 Z2518 57),(R Z6612 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3616,(R Z7771 u104 104),Z3616,Z3616⟩⟩,⟨⟨(R u75 (R u71 Z748 71) 75),Z5239,(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨Z1888,Z5890,Z1888,Z1888⟩,⟨(R Z2850 u56 56),Z6880,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3862⟩,⟨⟨(R Z1072 u117 117),(R Z5365 u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2128 121),(R Z6236 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7353 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,(R (R (R Z4407 u29 29) u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4760 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1124 u118 118),(R (R Z5399 u90 90) u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z2187 u110 110),(R Z6308 u80 80),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u126 Z3195 126),(R (R Z7450 u28 28) u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z5062 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u75 Z1373 75),(R (R Z5545 u29 29) u93 93),(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨(R u62 Z2362 62),Z6484,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3443,(R Z7688 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z559,(R Z5173 u84 84),Z559,Z559⟩,⟨(R u65 Z1703 65),(R Z5728 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2626,(R Z6675 u104 104),Z2626,Z2626⟩,Z3712⟩,⟨⟨(R u65 Z856 65),Z5285,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1937,(R Z5990 u28 28),Z1937,Z1937⟩,⟨(R u57 Z2945 57),Z6955,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z3996 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4793 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1158 71),(R (R Z5426 u29 29) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2236 107),(R Z6362 u28 28),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3259,Z7515,Z3259,Z3259⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5082 u84 84) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R Z5572 u29 29) u93 93),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u107 Z2439 107),(R Z6538 u28 28),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3519,Z7729,Z3519,Z3519⟩⟩,⟨⟨Z599,(R Z5200 u90 90),Z599,Z599⟩,⟨Z1758,Z5766,Z1758,Z1758⟩,⟨(R u120 (R u116 Z2693 116) 120),(R (R Z6788 u80 80) u104 104),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3775⟩,⟨⟨(R Z915 u90 90),(R Z5308 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1992 7),Z6030,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),Z7005,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4200 u29 29) u93 93)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),(R (R (R Z4822 u29 29) u93 93) u117 117),(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨(R Z1206 u56 56),Z5481,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u107 Z2275 107),Z6398,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3321,(R Z7547 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z5105 u29 29) u84 84) u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1600 u93 93),Z5609,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2475 u64 64),Z6574,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3569,(R Z7751 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z5222 u29 29) u93 93),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u36 Z1823 36),(R Z5834 u117 117),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u62 Z2777 62),(R Z6844 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3823⟩,⟨⟨Z976,(R (R (R Z5335 u29 29) u90 90) u93 93),Z976,Z976⟩,⟨Z2083,(R Z6082 u104 104),Z2083,Z2083⟩,⟨(R u57 Z3031 57),(R Z7301 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4372 u29 29) u93 93)⟩⟩,⟨⟨⟨(R Z269 u14 14),Z4866,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5514 u29 29) u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2316,Z6440,Z2316,Z2316⟩,⟨Z3375,Z7597,Z3375,Z3375⟩⟩,⟨⟨(R u78 Z473 78),(R Z5142 u84 84),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R Z1657 u80 80),Z5642,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u121 Z2547 121),Z6626,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3649,(R Z7787 u104 104),Z3649,Z3649⟩⟩,⟨⟨(R Z779 u14 14),(R Z5243 u117 117),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1897,Z5926,Z1897,Z1897⟩,⟨(R u120 Z2859 120),Z6888,(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3868⟩,⟨⟨Z1076,(R Z5371 u90 90),Z1076,Z1076⟩,⟨Z2143,Z6247,Z2143,Z2143⟩,⟨(R u116 Z3105 116),(R Z7358 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩,(R (R Z4419 u29 29) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30337 ok30337)
