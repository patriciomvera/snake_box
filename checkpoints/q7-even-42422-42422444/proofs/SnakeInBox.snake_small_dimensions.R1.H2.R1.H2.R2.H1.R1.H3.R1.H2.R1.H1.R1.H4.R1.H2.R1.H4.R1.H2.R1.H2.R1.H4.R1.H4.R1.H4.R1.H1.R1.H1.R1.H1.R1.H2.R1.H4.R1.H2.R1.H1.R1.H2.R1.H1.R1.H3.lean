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
private def s27903 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13690830855) (lf 57349) (lf 57349)) (node (lf 11745452195) (lf 1144030862041055284) (lf 11745452195) (lf 11745452195)) (node (lf 7449731147) (lf 1103503966308384816) (lf 7449731147) (lf 7449731147)) (node (lf 958517) (lf 7969885249331675054128) (lf 958517) (lf 958517))) (node (node (lf 614411) (lf 7822320290746845429784) (lf 614411) (lf 614411)) (node (lf 3557187603) (lf 116561923440716) (lf 3557187603) (lf 3557187603)) (node (lf 1777753) (lf 101164197216264) (lf 1777753) (lf 1777753)) (lf 3195139)) (node (node (lf 46732801155093) (lf 1026926274868150312) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115691389105) (lf 8265096220299510841420) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321375) (lf 6272586620770541846548) (lf 15101321375) (lf 15101321375)) (lf 3424565)) (node (node (lf 1826975) (lf 8043681230626878980140) (lf 1826975) (lf 1826975)) (node (lf 15503843527) (lf 1103490769752735756) (lf 15503843527) (lf 15503843527)) (node (lf 2040039) (lf 7969759141945038684196) (lf 2040039) (lf 2040039)) (lf 3539301))) (node (node (node (lf 1204363) (lf 1008916274136809479) (lf 1204363) (lf 1204363)) (node (lf 103915460059301) (lf 119858981978166) (lf 103915460059301) (lf 103915460059301)) (node (lf 12396644407632502292496) (lf 104461859684414) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023655) (lf 999907981276201030) (lf 2023655) (lf 2023655))) (node (node (lf 7527046280383705464964) (lf 9371954879332323426328) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1396180759832092710) (lf 125359358771296) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 15101272265) (lf 6124985642184786214924) (lf 15101272265) (lf 15101272265)) (lf 3326217)) (node (node (lf 1499283) (lf 1035947767908483112) (lf 1499283) (lf 1499283)) (node (lf 13624713411) (lf 8265123246295321624660) (lf 13624713411) (lf 13624713411)) (node (lf 53332287299617) (lf 7305766418486741418004) (lf 53332287299617) (lf 53332287299617)) (lf 3195205)) (node (node (lf 15235063971) (lf 8486484153190006341676) (lf 15235063971) (lf 15235063971)) (node (lf 13490512069) (lf 134700509823002) (lf 13490512069) (lf 13490512069)) (node (lf 7315693645) (lf 7305793448880598712356) (lf 7315693645) (lf 7315693645)) (lf 3449251))) (node (node (node (lf 9463472261) (lf 1116976278524985368) (lf 9463472261) (lf 9463472261)) (node (lf 3154468903) (lf 9150503894947532996662) (lf 3154468903) (lf 3154468903)) (node (lf 51132995624981) (lf 134704670638160) (lf 51132995624981) (lf 51132995624981)) (node (lf 1007707) (lf 1071961172301447230) (lf 1007707) (lf 1007707))) (node (node (lf 1695919) (lf 100059182432296) (lf 1695919) (lf 1695919)) (node (lf 105565532897432) (lf 8265060184905422045248) (lf 105565532897432) (lf 105565532897432)) (node (lf 104576584825608357357961290) (lf 7453178237092054122508) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3522841)) (node (node (lf 101715094446217) (lf 981879282806980652) (lf 101715094446217) (lf 101715094446217)) (node (lf 55531042086981) (lf 8486529217773582450784) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892579) (lf 7969786158045244817434) (lf 1892579) (lf 1892579)) (lf 3178833)) (node (node (lf 94569074278532) (lf 13422362676) (lf 94569074278532) (lf 94569074278532)) (node (lf 13893214411) (lf 1103490771363348516) (lf 13893214411) (lf 13893214411)) (node (lf 17114718439) (lf 972878685722574886) (lf 17114718439) (lf 17114718439)) (lf 3441023))) (node (node (node (lf 40134926016521) (lf 1008889885857579032) (lf 40134926016521) (lf 40134926016521)) (node (lf 1450033) (lf 112163071557696) (lf 1450033) (lf 1450033)) (node (lf 1098997070629994644) (lf 828752500516749320) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 140203773386943)) (node (node (lf 96766755176584) (lf 1008906378532012072) (lf 96766755176584) (lf 96766755176584)) (node (lf 140200686117047) (lf 9372062987713613070400) (lf 140200686117047) (lf 140200686117047)) (node (lf 6510321741) (lf 7010555458514021908492) (lf 6510321741) (lf 6510321741)) (lf 3326247)) (node (node (lf 10335977612) (lf 119858310889516) (lf 10335977612) (lf 10335977612)) (node (lf 125908377182341) (lf 1103490769484300296) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892455) (lf 108863999754272) (lf 1892455) (lf 1892455)) (lf 3440987)) (node (node (lf 126455515504802) (lf 918844280247222324) (lf 126455515504802) (lf 126455515504802)) (node (lf 44535388872717) (lf 1103500667102363686) (lf 44535388872717) (lf 44535388872717)) (node (lf 679987) (lf 101166478917674) (lf 679987) (lf 679987)) (lf 125353654517800)))) (node (node (node (node (lf 548869) (lf 14630469643) (lf 548869) (lf 548869)) (node (lf 26941055131661) (lf 1026943867054456884) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198023) (lf 111063023444042) (lf 13893198023) (lf 13893198023)) (node (lf 8523817079) (lf 909831590682116158) (lf 8523817079) (lf 8523817079))) (node (node (lf 1663115) (lf 9371846792941266337816) (lf 1663115) (lf 1663115)) (node (lf 29140480991253) (lf 136353133035596) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526426865737) (lf 7305766411889671651336) (lf 66526426865737) (lf 66526426865737)) (lf 3293443)) (node (node (lf 10182981059645284720644) (lf 1117002666804314152) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 9445602264933595545776) (lf 8265123241897275113548) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 17114587355) (lf 7305649324896429572116) (lf 17114587355) (lf 17114587355)) (lf 3408183)) (node (node (lf 10625612834976808763408) (lf 7822338316140471222316) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 48933166964805) (lf 1103503963892465676) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876169) (lf 7969786163542802956324) (lf 1876169) (lf 1876169)) (lf 3539303))) (node (node (node (lf 1597587) (lf 981896874993221643) (lf 1597587) (lf 1597587)) (node (lf 97318390243469) (lf 136351656640566) (lf 97318390243469) (lf 97318390243469)) (node (lf 1745107) (lf 1103490773510832196) (lf 1745107) (lf 1745107)) (node (lf 1693419988264583256) (lf 130854232637520) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 647199) (lf 819749693805658152) (lf 647199) (lf 647199)) (node (lf 12819308727) (lf 126459138850916) (lf 12819308727) (lf 12819308727)) (node (lf 14564270233) (lf 7010429357724455305228) (lf 14564270233) (lf 14564270233)) (lf 3293453)) (node (node (lf 18143619751945) (lf 1117015860944044072) (lf 18143619751945) (lf 18143619751945)) (node (lf 14161600707) (lf 8412724220483030745172) (lf 14161600707) (lf 14161600707)) (node (lf 12986944727638820388896) (lf 765696601867157530) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3211591)) (node (node (lf 12013887651) (lf 9150593961442522431532) (lf 12013887651) (lf 12013887651)) (node (lf 13490512009) (lf 16443179040) (lf 13490512009) (lf 13490512009)) (node (lf 69826438291535) (lf 7969885242734605287460) (lf 69826438291535) (lf 69826438291535)) (lf 3187075))) (node (node (node (lf 10000375941) (lf 7379472332187444281368) (lf 10000375941) (lf 10000375941)) (node (lf 7449468967) (lf 9150539923744552026166) (lf 7449468967) (lf 7449468967)) (node (lf 51132995510293) (lf 130850138996816) (lf 51132995510293) (lf 51132995510293)) (node (lf 1711434936395595868) (lf 972885277557784644) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 2214731789) (lf 112155286732840) (lf 2214731789) (lf 2214731789)) (node (lf 136352328261784) (lf 8486457142587358347328) (lf 136352328261784) (lf 136352328261784)) (node (lf 122610245066907) (lf 765688905285763084) (lf 122610245066907) (lf 122610245066907)) (lf 3277083)) (node (node (lf 972878684850651272) (lf 1144008871808237612) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 117111478853827) (lf 9372063005305799114848) (lf 117111478853827) (lf 117111478853827)) (node (lf 1859747) (lf 972878684917268506) (lf 1859747) (lf 1859747)) (lf 3293521)) (node (node (lf 1026915284114751620) (lf 15033172020) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120410416439491) (lf 1103500666968145956) (lf 120410416439491) (lf 120410416439491)) (node (lf 17248936113) (lf 7305766428382346068006) (lf 17248936113) (lf 17248936113)) (lf 774702701744422923))) (node (node (node (lf 79791760605864921497911300) (lf 109961363914776) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11215908654132681310224) (lf 125357211287616) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 16577716441) (lf 7969732104954111623176) (lf 16577716441) (lf 16577716441)) (lf 1153061708313116862)) (node (node (lf 1220755) (lf 13422362664) (lf 1220755) (lf 1220755)) (node (lf 140200551833759) (lf 9150539933640156676168) (lf 140200551833759) (lf 140200551833759)) (node (lf 69825498701915) (lf 891813890684928012) (lf 69825498701915) (lf 69825498701915)) (lf 3162411)) (node (node (lf 12617678988) (lf 136350985551916) (lf 12617678988) (lf 12617678988)) (node (lf 8412670170696942895236) (lf 972852294557827080) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13208400238163494748198) (lf 909831583300042784) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3318163)) (node (node (lf 26940786663461) (lf 1035937872303685684) (lf 26940786663461) (lf 26940786663461)) (node (lf 13758972100) (lf 101166479269930) (lf 13758972100) (lf 13758972100)) (node (lf 2007251) (lf 855785096081817648) (lf 2007251) (lf 2007251)) (lf 11543863340)))) (node (node (node (node (lf 548875) (lf 15435874315) (lf 548875) (lf 548875)) (node (lf 11068262641749675245580) (lf 1117018059967332404) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16040714439) (lf 134704671424600) (lf 16040714439) (lf 16040714439)) (node (lf 8523800631) (lf 891820490707484740) (lf 8523800631) (lf 8523800631))) (node (node (lf 81000834017446539126980612) (lf 9150503878454858579992) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1387172460461588500) (lf 125358553464916) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 53332287234073) (lf 882780299124572168) (lf 53332287234073) (lf 53332287234073)) (lf 3514795)) (node (node (lf 14295441557) (lf 1117004865827602472) (lf 14295441557) (lf 14295441557)) (node (lf 1153027620096901296) (lf 9371927886321861476428) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 17114587343) (lf 828759098391920660) (lf 17114587343) (lf 17114587343)) (lf 3244351)) (node (node (lf 10625756967207516176400) (lf 8043735273822407524396) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 48933166964745) (lf 134702523645972) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040878251) (lf 101166076264484) (lf 16040878251) (lf 16040878251)) (lf 3342703))) (node (node (node (lf 872488965) (lf 774702701744554008) (lf 872488965) (lf 872488965)) (node (lf 846773498580123788) (lf 8412580088802280210486) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1794259) (lf 1103503967650562116) (lf 1794259) (lf 1794259)) (node (lf 16712130777) (lf 7305793463174249873470) (lf 16712130777) (lf 16712130777))) (node (node (lf 1302673) (lf 918828887084204072) (lf 1302673) (lf 1302673)) (node (lf 12282388647) (lf 139653412798566) (lf 12282388647) (lf 12282388647)) (node (lf 123709622493337) (lf 666609716033650700) (lf 123709622493337) (lf 123709622493337)) (lf 3244303)) (node (node (lf 1261056276323049480) (lf 1144039658134208552) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 8338874188302428700867) (lf 9371972926716181774420) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 17181712606) (lf 828753601236353050) (lf 17181712606) (lf 17181712606)) (lf 3342663)) (node (node (lf 29140078370853) (lf 9371981911925203976236) (lf 29140078370853) (lf 29140078370853)) (node (lf 14564270217) (lf 134705073340448) (lf 14564270217) (lf 14564270217)) (node (lf 13503584176538181550126) (lf 828759099599880230) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3416479))) (node (node (node (lf 13221666949) (lf 8264916047727113371672) (lf 13221666949) (lf 13221666949)) (node (lf 12819243183) (lf 8412724203990356328502) (lf 12819243183) (lf 12819243183)) (node (lf 102762974726246480931749908) (lf 7969624018563054534664) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 17181868220)) (node (node (lf 3288473609) (lf 125351036878888) (lf 3288473609) (lf 3288473609)) (node (lf 1564735) (lf 8412697187890150195264) (lf 1564735) (lf 1564735)) (node (lf 122060489244826) (lf 7969732107153134878732) (lf 122060489244826) (lf 122060489244826)) (lf 3244321)) (node (node (lf 14698143899) (lf 7822239236948668891180) (lf 14698143899) (lf 14698143899)) (node (lf 117111747322053) (lf 1103463281693196296) (lf 117111747322053) (lf 117111747322053)) (node (lf 13134604257418382426148) (lf 101166075904032) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3424597)) (node (node (lf 56628003282983) (lf 17046683700) (lf 56628003282983) (lf 56628003282983)) (node (lf 8043708269824413548682) (lf 1103478676869480486) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974947) (lf 7969876236634862157862) (lf 974947) (lf 974947)) (lf 864774695634010119))) (node (node (node (lf 83572548509828) (lf 123155503644696) (lf 83572548509828) (lf 83572548509828)) (node (lf 106114751766673) (lf 112163608428616) (lf 106114751766673) (lf 106114751766673)) (node (lf 14967005383) (lf 7969741112153366380552) (lf 14967005383) (lf 14967005383)) (lf 17249067201)) (node (node (lf 1269907) (lf 15033172008) (lf 1269907) (lf 1269907)) (node (lf 1144019871287591070) (lf 8412724213885960978504) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 12913288357932668928030) (lf 7305766414088694906892) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3391789)) (node (node (lf 6375612447) (lf 7822284272944942678060) (lf 6375612447) (lf 6375612447)) (node (lf 56629748359235) (lf 1103463281961631756) (lf 56629748359235) (lf 56629748359235)) (node (lf 16040911015) (lf 972885277557686304) (lf 16040911015) (lf 16040911015)) (lf 3490145)) (node (node (lf 1333091880732508196) (lf 1008918473160097844) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 13758922892) (lf 972870986255499306) (lf 13758922892) (lf 13758922892)) (node (lf 2023603) (lf 972878686393663536) (lf 2023603) (lf 2023603)) (lf 1144008871808172043)))) (node (node (node (node (lf 1138821) (lf 17046790270) (lf 1138821) (lf 1138821)) (node (lf 11068532859376786243596) (lf 105565330604086) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 53331750395977) (lf 1103489673596534846) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130743) (lf 1071964475802632260) (lf 16712130743) (lf 16712130743))) (node (node (lf 112711552868493) (lf 8412697165899917639704) (lf 112711552868493) (lf 112711552868493)) (node (lf 1396149973036711974) (lf 123159932829786) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 15101272277) (lf 972852292208951304) (lf 15101272277) (lf 15101272277)) (lf 3211529)) (node (node (lf 1253523) (lf 1026937269984591912) (lf 1253523) (lf 1253523)) (node (lf 5033746499) (lf 9150611993433217990732) (lf 5033746499) (lf 5033746499)) (node (lf 53332690051105) (lf 891813891221798932) (lf 53332690051105) (lf 53332690051105)) (lf 3408193)) (node (node (lf 2886000675) (lf 9150539918246993887276) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852041) (lf 1103503964429336596) (lf 48933703852041) (lf 48933703852041)) (node (lf 15973761194) (lf 7231979450987862016036) (lf 15973761194) (lf 15973761194)) (lf 3252619))) (node (node (node (lf 1409392645) (lf 918817891967893528) (lf 1409392645) (lf 1409392645)) (node (lf 3288719403) (lf 8412616117599299239990) (lf 3288719403) (lf 3288719403)) (node (lf 14698569875) (lf 1103500669249847366) (lf 14698569875) (lf 14698569875)) (node (lf 141303956054201) (lf 7969885257028256448574) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1433739) (lf 1026915279751708712) (lf 1433739) (lf 1433739)) (node (lf 106115288719513) (lf 8412616123096857378880) (lf 106115288719513) (lf 106115288719513)) (node (lf 136904298930329) (lf 693631310576697356) (lf 136904298930329) (lf 136904298930329)) (lf 3178773)) (node (node (lf 14563877013) (lf 864785690750517292) (lf 14563877013) (lf 14563877013)) (node (lf 55531042021443) (lf 9150593986731289870426) (lf 55531042021443) (lf 55531042021443)) (node (lf 15504023779) (lf 765696604417376282) (lf 15504023779) (lf 15504023779)) (lf 3342667)) (node (node (lf 55528894275589) (lf 954863182198259764) (lf 55528894275589) (lf 55528894275589)) (node (lf 12175202411205714526218) (lf 134702523777060) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1958063) (lf 882806693175001126) (lf 1958063) (lf 1958063)) (lf 3539325))) (node (node (node (lf 319495) (lf 9371720692151699734552) (lf 319495) (lf 319495)) (node (lf 16040452267) (lf 8486529194683838267446) (lf 16040452267) (lf 16040452267)) (node (lf 119311307415701) (lf 74772159660040) (lf 119311307415701) (lf 119311307415701)) (lf 14093884496544902529086)) (node (node (lf 5436219409) (lf 12214255656) (lf 5436219409) (lf 5436219409)) (node (lf 69823216672799) (lf 8486511185782886891584) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510321755) (lf 7010528436916257636364) (lf 6510321755) (lf 6510321755)) (lf 3162407)) (node (node (lf 10403094669) (lf 105564659515436) (lf 10403094669) (lf 10403094669)) (node (lf 117111478853765) (lf 1103478674856214536) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369789637) (lf 972870983906312224) (lf 15369789637) (lf 15369789637)) (lf 3178841)) (node (node (lf 88859811084653856798556166) (lf 981890277923356724) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388921869) (lf 1103490771497566246) (lf 44535388921869) (lf 44535388921869)) (node (lf 1007699) (lf 7969786166841337839658) (lf 1007699) (lf 1007699)) (lf 9328558120))) (node (node (node (lf 109961364504713) (lf 139648178307096) (lf 109961364504713) (lf 109961364504713)) (node (lf 864788446912544912) (lf 125357748158536) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1827015) (lf 855785093397463048) (lf 1827015) (lf 1827015)) (lf 2105569)) (node (node (lf 14161240211) (lf 918839882200645672) (lf 14161240211) (lf 14161240211)) (node (lf 35738356162593) (lf 9371972920119112007752) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202833862875) (lf 8191210129628363997196) (lf 140202833862875) (lf 140202833862875)) (lf 3244337)) (node (node (lf 1302683) (lf 8486367059599694495788) (lf 1302683) (lf 1302683)) (node (lf 12027736546106338197510) (lf 1103473177566429196) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076870067985174806694) (lf 828753601907441700) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391845)) (node (node (lf 10994466657705893576714) (lf 1008922871206674484) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6376005711) (lf 1103490772168654896) (lf 6376005711) (lf 6376005711)) (node (lf 1108019663920054450) (lf 855780691592855600) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 12214255627))))) (node (node (node (node (node (lf 90117) (lf 13690830859) (lf 90117) (lf 90117)) (node (lf 783720904639398026) (lf 1008926169741606964) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989319) (lf 134702926594110) (lf 6375989319) (lf 6375989319)) (node (lf 2040053) (lf 7969903263730184568880) (lf 2040053) (lf 2040053))) (node (node (lf 1155211) (lf 8265042148516679974936) (lf 1155211) (lf 1155211)) (node (lf 12282388643) (lf 119860458373196) (lf 12282388643) (lf 12282388643)) (node (lf 53332287332425) (lf 972878683709308936) (lf 53332287332425) (lf 53332287332425)) (lf 3227907)) (node (node (lf 46732801122309) (lf 1035933474257109032) (lf 46732801122309) (lf 46732801122309)) (node (lf 106115557171377) (lf 8412670172889455689804) (lf 106115557171377) (lf 106115557171377)) (node (lf 140202833862863) (lf 6493992585651732906004) (lf 140202833862863) (lf 140202833862863)) (lf 3473717)) (node (node (lf 14966841503) (lf 8265042159511796252716) (lf 14966841503) (lf 14966841503)) (node (lf 1035941177416278210) (lf 1103492968776024076) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 1892553) (lf 828759099465662500) (lf 1892553) (lf 1892553)) (lf 3408231))) (node (node (node (lf 1335435) (lf 1008916274136809483) (lf 1335435) (lf 1335435)) (node (lf 95119232770189) (lf 123157516910646) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396644407632502259728) (lf 1103500668712976446) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16577781943) (lf 111063023091786) (lf 16577781943) (lf 16577781943))) (node (node (lf 139271) (lf 9371972893730832941080) (lf 139271) (lf 139271)) (node (lf 101717107957927) (lf 126458870415456) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711950553) (lf 6272559594774731063308) (lf 16711950553) (lf 16711950553)) (lf 3178765)) (node (node (lf 1499295) (lf 1117012562409111592) (lf 1499295) (lf 1499295)) (node (lf 14161584323) (lf 8486484175180238897236) (lf 14161584323) (lf 14161584323)) (node (lf 12986944728738600517712) (lf 855765298430066708) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3227973)) (node (node (lf 11476983971) (lf 9150566939844758159404) (lf 11476983971) (lf 11476983971)) (node (lf 110514274869385) (lf 134701180551200) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315693613) (lf 882795692287361060) (lf 7315693613) (lf 7315693613)) (lf 3473785))) (node (node (node (lf 10000343173) (lf 774702702281457688) (lf 10000343173) (lf 10000343173)) (node (lf 4228243499) (lf 9371864823832450269238) (lf 4228243499) (lf 4228243499)) (node (lf 46734814781461) (lf 118755510911056) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007725) (lf 8191327250706466537534) (lf 1007725) (lf 1007725))) (node (node (lf 927837191354318986) (lf 426024) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 136352328261814) (lf 9150503900445091135552) (lf 136352328261814) (lf 136352328261814)) (node (lf 104576584825608357357961242) (lf 693631313797922828) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3162395)) (node (node (lf 119307280490633) (lf 1008900880973856812) (lf 119307280490633) (lf 119307280490633)) (node (lf 55531042021381) (lf 9371972933313251541088) (lf 55531042021381) (lf 55531042021381)) (node (lf 15504007363) (lf 891813891624452122) (lf 15504007363) (lf 15504007363)) (lf 3211601)) (node (node (lf 125355869642914) (lf 13690830900) (lf 125355869642914) (lf 125355869642914)) (node (lf 120410282221763) (lf 1103492970386636836) (lf 120410282221763) (lf 120410282221763)) (node (lf 17114718415) (lf 999900283486847014) (lf 17114718415) (lf 17114718415)) (lf 3473791))) (node (node (node (lf 40134926082057) (lf 1026904284635496472) (lf 40134926082057) (lf 40134926082057)) (node (lf 35737416622125) (lf 116561118134336) (lf 35737416622125) (lf 35737416622125)) (node (lf 14967054547) (lf 7231862342004387381256) (lf 14967054547) (lf 14967054547)) (lf 1153061708850118878)) (node (node (lf 1204243) (lf 1026920777309929512) (lf 1204243) (lf 1204243)) (node (lf 140200686117039) (lf 7822338331533634011208) (lf 140200686117039) (lf 140200686117039)) (node (lf 6241820749) (lf 7969786150348663422988) (lf 6241820749) (lf 6241820749)) (lf 3408169)) (node (node (lf 12617728148) (lf 123156845821996) (lf 12617728148) (lf 12617728148)) (node (lf 8412670172896167502018) (lf 1103492968507588616) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61029808136231) (lf 111063023042592) (lf 61029808136231) (lf 61029808136231)) (lf 3162463)) (node (node (lf 126456052375714) (lf 954873077803057204) (lf 126456052375714) (lf 126456052375714)) (node (lf 100344827939109294114947140) (lf 1103503965637296166) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 111830139851395718072385586) (lf 972878685991010346) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 126453166161960)))) (node (node (node (node (lf 286727) (lf 15033524320) (lf 286727) (lf 286727)) (node (lf 24741897609229) (lf 1035951066443415604) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972619) (lf 12348989520) (lf 14966972619) (lf 14966972619)) (node (lf 8121147495) (lf 104465953325118) (lf 8121147495) (lf 8121147495))) (node (node (lf 1155085) (lf 7822338305145354944536) (lf 1155085) (lf 1155085)) (node (lf 1387172460461703204) (lf 139651667968076) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 48933972287513) (lf 855758701360300040) (lf 48933972287513) (lf 48933972287513)) (lf 3318163)) (node (node (lf 10268876947) (lf 1144024264971190312) (lf 10268876947) (lf 10268876947)) (node (lf 1153027620231151800) (lf 8412697194487219961932) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 14967070879) (lf 828753600833699860) (lf 14967070879) (lf 14967070879)) (lf 3424567)) (node (node (lf 10625756950164884619280) (lf 8265060173910305767468) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 40136939708425) (lf 1103512759985618956) (lf 40136939708425) (lf 40136939708425)) (node (lf 2040009) (lf 855785095276511268) (lf 2040009) (lf 2040009)) (lf 3244399))) (node (node (node (lf 1597603) (lf 1035944471856726100) (lf 1597603) (lf 1597603)) (node (lf 103915728511117) (lf 139650191573046) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698586323) (lf 1103492972534120516) (lf 14698586323) (lf 14698586323)) (node (lf 206716307161204) (lf 999917876880851032) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 647215) (lf 11543085096) (lf 647215) (lf 647215)) (node (lf 12416639143) (lf 136354743648356) (lf 12416639143) (lf 12416639143)) (node (lf 16711884953) (lf 7231790286609372577804) (lf 16711884953) (lf 16711884953)) (lf 3326221)) (node (node (lf 48930482233365) (lf 1144037459110920232) (lf 48930482233365) (lf 48930482233365)) (node (lf 15235342531) (lf 9150593983432754987092) (lf 15235342531) (lf 15235342531)) (node (lf 140752589668568) (lf 909811792090497050) (lf 140752589668568) (lf 140752589668568)) (lf 3227975)) (node (node (lf 15235113123) (lf 9371954890327439704108) (lf 15235113123) (lf 15235113123)) (node (lf 14564270277) (lf 134703328296992) (lf 14564270277) (lf 14564270277)) (node (lf 69826438291503) (lf 972867685371740196) (lf 69826438291503) (lf 69826438291503)) (lf 3219847))) (node (node (node (lf 11074117765) (lf 7527046284777389129752) (lf 11074117765) (lf 11074117765)) (node (lf 7449600047) (lf 9371900852629469298742) (lf 7449600047) (lf 7449600047)) (node (lf 102762974726248130400632900) (lf 1103503968992739416) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2105589) (lf 972886377069412422) (lf 2105589) (lf 2105589))) (node (node (lf 3288473613) (lf 116553870114856) (lf 3288473613) (lf 3288473613)) (node (lf 12953559213) (lf 9150539929242110165056) (lf 12953559213) (lf 12953559213)) (node (lf 122610245001371) (lf 6493992581253686394892) (lf 122610245001371) (lf 122610245001371)) (lf 3326235)) (node (node (lf 1269787) (lf 100067101294636) (lf 1269787) (lf 1269787)) (node (lf 117111747289283) (lf 9150621013826612281444) (lf 117111747289283) (lf 117111747289283)) (node (lf 1876069) (lf 7453340374375221149722) (lf 1876069) (lf 1876069)) (lf 3342673)) (node (node (lf 125355869642884) (lf 15301640244) (lf 125355869642884) (lf 125355869642884)) (node (lf 13893198019) (lf 972867687720615972) (lf 13893198019) (lf 13893198019)) (node (lf 2105521) (lf 855775194034716710) (lf 2105521) (lf 2105521)) (lf 10200743943))) (node (node (node (lf 79791760605869320014209030) (lf 112160387203096) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 106114751783085) (lf 126456722931776) (lf 106114751783085) (lf 106114751783085)) (node (lf 1827033) (lf 828753600028393480) (lf 1827033) (lf 1827033)) (lf 17249067257)) (node (node (lf 10403094675) (lf 13690830888) (lf 10403094675) (lf 10403094675)) (node (lf 864796144030826654) (lf 9371900862525073948744) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 69825498701903) (lf 101164465651724) (lf 69825498701903) (lf 69825498701903)) (lf 3195179)) (node (node (lf 1302559) (lf 139649520484396) (lf 1302559) (lf 1302559)) (node (lf 8412670172895966150788) (lf 1103503963624030216) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007367) (lf 104458973855776) (lf 15504007367) (lf 15504007367)) (lf 3342687)) (node (node (lf 22542605918217) (lf 1117002666804314164) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713499443340) (lf 855777395943653418) (lf 112713499443340) (lf 112713499443340)) (node (lf 2007219) (lf 882806693846089776) (lf 2007219) (lf 2007219)) (lf 900814488306286603)))) (node (node (node (node (lf 548883) (lf 16643981323) (lf 548883) (lf 548883)) (node (lf 11068532859376786292772) (lf 1144039658134208564) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16040845519) (lf 134705074077790) (lf 16040845519) (lf 16040845519)) (node (lf 7986798647) (lf 107764488208452) (lf 7986798647) (lf 7986798647))) (node (node (lf 9887797121270329483274) (lf 8412670144302153367576) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1499191) (lf 126458065109076) (lf 1499191) (lf 1499191)) (node (lf 66526963769369) (lf 7969876220142187741192) (lf 66526963769369) (lf 66526963769369)) (lf 3547567)) (node (node (lf 14295408773) (lf 1144026463994478632) (lf 14295408773) (lf 14295408773)) (node (lf 1597507) (lf 8412724216084984234060) (lf 1597507) (lf 1597507)) (node (lf 17114587295) (lf 7010555462912068419604) (lf 17114587295) (lf 17114587295)) (lf 3309887)) (node (node (lf 1335331) (lf 8265096202707324796972) (lf 1335331) (lf 1335331)) (node (lf 48933703852101) (lf 1103486372243030036) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040681643) (lf 972878685588357156) (lf 16040681643) (lf 16040681643)) (lf 3482023))) (node (node (node (lf 1409359877) (lf 83566373699608) (lf 1409359877) (lf 1409359877)) (node (lf 846771849111306380) (lf 9371810780636921724982) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1728707) (lf 1103512763743715396) (lf 1728707) (lf 1728707)) (node (lf 16712130745) (lf 882809985938522174) (lf 16712130745) (lf 16712130745))) (node (node (lf 1433745) (lf 954857684640038952) (lf 1433745) (lf 1433745)) (node (lf 12819292327) (lf 139654620758136) (lf 12819292327) (lf 12819292327)) (node (lf 119311307448473) (lf 7969660049559096819724) (lf 119311307448473) (lf 119311307448473)) (lf 3260687)) (node (node (lf 10330573015638421438472) (lf 1144050653250650152) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1613893) (lf 9371981933915436531796) (lf 1613893) (lf 1613893)) (node (lf 17181712600) (lf 6494019610548032061466) (lf 17181712600) (lf 17181712600)) (lf 3457353)) (node (node (lf 55528357437477) (lf 9372062976718496792620) (lf 55528357437477) (lf 55528357437477)) (node (lf 972888033719779464) (lf 1103473179177041956) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1958119) (lf 7305703377987562766374) (lf 1958119) (lf 1958119)) (lf 3441021))) (node (node (node (lf 13221798021) (lf 8412490000317058220056) (lf 13221798021) (lf 13221798021)) (node (lf 16040468655) (lf 8486511180285328752694) (lf 16040468655) (lf 16040468655)) (node (lf 102762974726248130400518164) (lf 828747002958528520) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 2089087)) (node (node (lf 5435957257) (lf 126450682724392) (lf 5435957257) (lf 5435957257)) (node (lf 69823350956087) (lf 8486484164185122619456) (lf 69823350956087) (lf 69823350956087)) (node (lf 122060489179290) (lf 828753600296828940) (lf 122060489179290) (lf 122060489179290)) (lf 3277089)) (node (node (lf 14698111123) (lf 8043600165833586163756) (lf 14698111123) (lf 14698111123)) (node (lf 125907840344261) (lf 134699301470216) (lf 125907840344261) (lf 125907840344261)) (node (lf 13134604253569890156580) (lf 972867685371379744) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3473749)) (node (node (lf 56628540153895) (lf 900825483422728244) (lf 56628540153895) (lf 56628540153895)) (node (lf 1679437) (lf 134702523793446) (lf 1679437) (lf 1679437)) (node (lf 974931) (lf 972868784883367974) (lf 974931) (lf 974931)) (lf 1008889888743620632))) (node (node (node (lf 900803498022609028) (lf 125354526933016) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12953460909) (lf 116561655005256) (lf 12953460909) (lf 12953460909)) (node (lf 1827027) (lf 828755799051681800) (lf 1827027) (lf 1827027)) (lf 2105593)) (node (node (lf 1466515) (lf 15301640232) (lf 1466515) (lf 1466515)) (node (lf 9371810785588483047582) (lf 9150593976835685220424) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 12913288357382577569822) (lf 7453340366678639755276) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3457325)) (node (node (lf 4228112411) (lf 8043645201829859950636) (lf 4228112411) (lf 4228112411)) (node (lf 12027628456416746422278) (lf 666609718919331852) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16577781959) (lf 108857020432416) (lf 16577781959) (lf 16577781959)) (lf 3514795)) (node (node (lf 1333088032240467976) (lf 1035940071326974004) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1695823) (lf 134702523875376) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 999900284157935664) (lf 1859795) (lf 1859795)) (lf 425995)))) (node (node (node (node (lf 1204357) (lf 900825483422728199) (lf 1204357) (lf 1204357)) (node (lf 97318390292645) (lf 109963377180726) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750363153) (lf 1103490773108179006) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114783975) (lf 909835988728627270) (lf 17114783975) (lf 17114783975))) (node (node (lf 11610988677) (lf 8412724187497681911832) (lf 11610988677) (lf 11610988677)) (node (lf 11437512784544503578662) (lf 125358956118106) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564368585) (lf 5682263784414951669772) (lf 14564368585) (lf 14564368585)) (lf 3227913)) (node (node (lf 12282224793) (lf 1144030862041055272) (lf 12282224793) (lf 12282224793)) (node (lf 5570617411) (lf 9371972922318135263308) (lf 5570617411) (lf 5570617411)) (node (lf 53332690018385) (lf 101165002522644) (lf 53332690018385) (lf 53332690018385)) (lf 3440961)) (node (node (lf 11208532131) (lf 9371900847131911159852) (lf 11208532131) (lf 11208532131)) (node (lf 12101460469257547055112) (lf 1103472078994309146) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15973564586) (lf 7305766427282834440228) (lf 15973564586) (lf 15973564586)) (lf 3375481))) (node (node (node (lf 2483134469) (lf 981868287690604568) (lf 2483134469) (lf 2483134469)) (node (lf 3288719399) (lf 9150485880549023481910) (lf 3288719399) (lf 3288719399)) (node (lf 1744981) (lf 972886379418288198) (lf 1744981) (lf 1744981)) (node (lf 16711884985) (lf 909831583702794302) (lf 16711884985) (lf 16711884985))) (node (node (lf 1695883) (lf 1035922479140667432) (lf 1695883) (lf 1695883)) (node (lf 136902151184567) (lf 9150485886046581620800) (lf 136902151184567) (lf 136902151184567)) (node (lf 9150593986187708924056) (lf 6125012663782550487052) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 3195157)) (node (node (lf 12416393353) (lf 900814488306352172) (lf 12416393353) (lf 12416393353)) (node (lf 46734412161093) (lf 9371954915616207143002) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876195) (lf 7969759136447480545306) (lf 1876195) (lf 1876195)) (lf 3391821)) (node (node (lf 88255274378863047984037892) (lf 1026920777309929524) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12175256455500821782538) (lf 1103486373316771876) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 17114718439) (lf 891813892429758502) (lf 17114718439) (lf 17114718439)) (lf 3359103))) (node (node (node (lf 581639) (lf 10200973336) (lf 581639) (lf 581639)) (node (lf 12819226791) (lf 9371972910223507357750) (lf 12819226791) (lf 12819226791)) (node (lf 1098997070630109380) (lf 972852292208558088) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 14093884496544902398014)) (node (node (lf 9731940489) (lf 918834384642424872) (lf 9731940489) (lf 9731940489)) (node (lf 11732417495893667069982) (lf 9150593972437638709312) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6241869909) (lf 7453250294686092181516) (lf 6241869909) (lf 6241869909)) (lf 3211559)) (node (node (lf 12684845205) (lf 109962706092076) (lf 12684845205) (lf 12684845205)) (node (lf 125908377247941) (lf 134702523547656) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789605) (lf 101166881308704) (lf 15369789605) (lf 15369789605)) (lf 3277145)) (node (node (lf 88859811120685952419553286) (lf 1026926274868150324) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 42336231399437) (lf 1103492970520854566) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007667) (lf 855785095679164458) (lf 1007667) (lf 1007667)) (lf 100064886702120))) (node (node (node (lf 106507) (lf 8412580072309605793816) (lf 106507) (lf 106507)) (node (lf 1466419) (lf 126457259802696) (lf 1466419) (lf 1466419)) (node (lf 2023647) (lf 882806691161735176) (lf 2023647) (lf 2023647)) (lf 2105537)) (node (node (lf 1220629) (lf 954868679756480552) (lf 1220629) (lf 1220629)) (node (lf 175926223028272) (lf 9371981927318366765128) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025195679) (lf 7305793435686459179020) (lf 123710025195679) (lf 123710025195679)) (lf 3309873)) (node (node (lf 12819095707) (lf 9150449846254446313516) (lf 12819095707) (lf 12819095707)) (node (lf 13490512067) (lf 1103475376589717516) (lf 13490512067) (lf 13490512067)) (node (lf 1892581) (lf 7305658340891777351716) (lf 1892581) (lf 1892581)) (lf 3424613)) (node (node (lf 1342097980609806346) (lf 1026937269984591924) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 7449747535) (lf 1103492971191943216) (lf 7449747535) (lf 7449747535)) (node (lf 991349) (lf 7969849220534656024624) (lf 991349) (lf 991349)) (lf 12214951990))))) (node (node (node (node (node (lf 155653) (lf 14227767307) (lf 155653) (lf 155653)) (node (lf 1417261) (lf 1026940568519524404) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 134703329247300) (lf 7449731143) (lf 7449731143)) (node (lf 2007269) (lf 882809992917844030) (lf 2007269) (lf 2007269))) (node (node (lf 1269899) (lf 8412616101106624823320) (lf 1269899) (lf 1269899)) (node (lf 12282388627) (lf 123158993305676) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769429) (lf 999900281473581064) (lf 66526963769429) (lf 66526963769429)) (lf 3252619)) (node (node (lf 10182836929063844724740) (lf 1116998268757737512) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 141300197695665) (lf 9150539935839179931724) (lf 141300197695665) (lf 141300197695665)) (node (lf 140202833862815) (lf 828752501322055700) (lf 140202833862815) (lf 140202833862815)) (lf 3522869)) (node (node (lf 53330676293657) (lf 9150485875051465343020) (lf 53330676293657) (lf 53330676293657)) (node (lf 1646665) (lf 134699570298892) (lf 1646665) (lf 1646665)) (node (lf 16711999689) (lf 7305703376888051138596) (lf 16711999689) (lf 16711999689)) (lf 3424615))) (node (node (node (lf 1597579) (lf 1144024264971190283) (lf 1597579) (lf 1597579)) (node (lf 103915460059277) (lf 125356540198966) (lf 103915460059277) (lf 103915460059277)) (node (lf 1728595) (lf 1103503967247908926) (lf 1728595) (lf 1728595)) (node (lf 2023607) (lf 118759604551760) (lf 2023607) (lf 2023607))) (node (node (lf 253963) (lf 9150620972045170425880) (lf 253963) (lf 253963)) (node (lf 12416639155) (lf 136354475212896) (lf 12416639155) (lf 12416639155)) (node (lf 15101272217) (lf 6493920523659648335884) (lf 15101272217) (lf 15101272217)) (lf 3195149)) (node (node (lf 100066162573458) (lf 1026943867054456872) (lf 100066162573458) (lf 100066162573458)) (node (lf 15235326147) (lf 9150566961834990714964) (lf 15235326147) (lf 15235326147)) (node (lf 12986944728738600517664) (lf 7969849205141493235732) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3342661)) (node (node (lf 12013854883) (lf 8412724198492798189612) (lf 12013854883) (lf 12013854883)) (node (lf 14564270279) (lf 134701314785312) (lf 14564270279) (lf 14564270279)) (node (lf 7315497005) (lf 7969876235535350530084) (lf 7315497005) (lf 7315497005)) (lf 3506553))) (node (node (node (lf 11074084997) (lf 94568200896536) (lf 11074084997) (lf 11074084997)) (node (lf 7449468971) (lf 8265096208204882935862) (lf 7449468971) (lf 7449468971)) (node (lf 51133264076821) (lf 134705073340496) (lf 51133264076821) (lf 51133264076821)) (node (lf 1007709) (lf 891820483728162884) (lf 1007709) (lf 1007709))) (node (node (lf 1187857) (lf 105557411659816) (lf 1187857) (lf 1187857)) (node (lf 136351858475160) (lf 9371864829330008408128) (lf 136351858475160) (lf 136351858475160)) (node (lf 104576584816600607743361050) (lf 8191048000041778364428) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3195163)) (node (node (lf 119309428007061) (lf 1035922479140732972) (lf 119309428007061) (lf 119309428007061)) (node (lf 97926090784102505085681668) (lf 9150621011627589025888) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007331) (lf 909828290133966874) (lf 15504007331) (lf 15504007331)) (lf 3244369)) (node (node (lf 1026915284114751620) (lf 14227767348) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13758980291) (lf 134701180911652) (lf 13758980291) (lf 13758980291)) (node (lf 2105583) (lf 1071957877524906022) (lf 2105583) (lf 2105583)) (lf 3506559))) (node (node (node (lf 79790579942186610048679940) (lf 100065759117336) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 35737416605737) (lf 119859653066816) (lf 35737416605737) (lf 35737416605737)) (node (lf 1777875) (lf 7305649318299359805448) (lf 1777875) (lf 1777875)) (lf 1153061708850118846)) (node (node (lf 1812111379) (lf 1035927976698888232) (lf 1812111379) (lf 1812111379)) (node (lf 140200686117023) (lf 8043735289215570313288) (lf 140200686117023) (lf 140200686117023)) (node (lf 1826911) (lf 855785093665898508) (lf 1826911) (lf 1826911)) (lf 3457321)) (node (node (lf 12617728140) (lf 125355869110316) (lf 12617728140) (lf 12617728140)) (node (lf 7822338331541218279556) (lf 134699301863432) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13208400242012121219142) (lf 12348686368) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3244383)) (node (node (lf 126456052433063) (lf 981894675969933364) (lf 126456052433063) (lf 126456052433063)) (node (lf 100344827939107644646129676) (lf 1103512761730449446) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2023669) (lf 7969849217236121141290) (lf 2023669) (lf 2023669)) (lf 139646432772107)))) (node (node (node (node (lf 155659) (lf 15301640203) (lf 155659) (lf 155659)) (node (lf 26941055082509) (lf 1117015860944044084) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 16443179088) (lf 16040714443) (lf 16040714443)) (node (lf 8121147447) (lf 972881985465417790) (lf 8121147447) (lf 8121147447))) (node (node (lf 9887652990688889487364) (lf 8265060162915189489688) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1387172460461703188) (lf 119860995244116) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 66526426865689) (lf 7969849198544423469064) (lf 66526426865689) (lf 66526426865689)) (lf 3350935)) (node (node (lf 14295408787) (lf 954875276826345512) (lf 14295408787) (lf 14295408787)) (node (lf 1153027620231151792) (lf 8486484170782192386124) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 140202699612367) (lf 7010510426915794632724) (lf 140202699612367) (lf 140202699612367)) (lf 3473719)) (node (node (lf 10625756967207516225552) (lf 9150503889449974857772) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 48933703852103) (lf 134700106776596) (lf 48933703852103) (lf 48933703852103)) (node (lf 136354878750920) (lf 882806693040783396) (lf 136354878750920) (lf 136354878750920)) (lf 3285391))) (node (node (node (lf 873787397950750852) (lf 1144030862041055243) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 846773498580123812) (lf 7822284278442500816950) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14295916739) (lf 134703328395332) (lf 14295916739) (lf 14295916739)) (node (lf 1693419988264583256) (lf 1071975470918910040) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 81605370723245044590002182) (lf 864785690750451752) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16577405111) (lf 139653278580836) (lf 16577405111) (lf 16577405111)) (node (lf 123709622493385) (lf 7305577262904345001996) (lf 123709622493385) (lf 123709622493385)) (lf 3162383)) (node (node (lf 48929945329673) (lf 1035953265466703912) (lf 48929945329673) (lf 48929945329673)) (node (lf 14161633475) (lf 8486529211176512684116) (lf 14161633475) (lf 14161633475)) (node (lf 15101313240) (lf 972862187813208090) (lf 15101313240) (lf 15101313240)) (lf 3260743)) (node (node (lf 8338730055520019054755) (lf 9150611975841031946284) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119310502109321) (lf 16442327072) (lf 119310502109321) (lf 119310502109321)) (node (lf 1648378493358686254) (lf 6494019617145101828134) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 3375485))) (node (node (node (lf 13221601413) (lf 7822194189957278826520) (lf 13221601413) (lf 13221601413)) (node (lf 11879702699) (lf 8265123229802647207990) (lf 11879702699) (lf 11879702699)) (node (lf 102762974726248130400632852) (lf 1103512765085892696) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2105533) (lf 1071975465952673872) (lf 2105533) (lf 2105533))) (node (node (lf 5435957261) (lf 119852807651368) (lf 5435957261) (lf 5435957261)) (node (lf 1581245) (lf 9371900858127027437632) (lf 1581245) (lf 1581245)) (node (lf 120410684874907) (lf 828752500785184780) (lf 120410684874907) (lf 120410684874907)) (lf 3178785)) (node (node (lf 1270031589404983306) (lf 7379517379178834346028) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 125907840311491) (lf 9371981942711529554020) (lf 125907840311491) (lf 125907840311491)) (node (lf 59930162274341) (lf 855768596964950042) (lf 59930162274341) (lf 59930162274341)) (lf 3375445)) (node (node (lf 1368103) (lf 15435874356) (lf 1368103) (lf 1368103)) (node (lf 14698537163) (lf 1103503965503078436) (lf 14698537163) (lf 14698537163)) (node (lf 17181819056) (lf 7969849215037097885734) (lf 17181819056) (lf 17181819056)) (lf 10200743947))) (node (node (node (lf 110511187370117) (lf 116558433779736) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879702701) (lf 136352327729216) (lf 11879702701) (lf 11879702701)) (node (lf 1777863) (lf 7010510420318724866056) (lf 1777863) (lf 1777863)) (lf 2105599)) (node (node (lf 12013707411) (lf 14227767336) (lf 12013707411) (lf 12013707411)) (node (lf 1144019871287656622) (lf 8265123239698251857992) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 69825498701855) (lf 972878683977744396) (lf 69825498701855) (lf 69825498701855)) (lf 3309867)) (node (node (lf 2214846491) (lf 7379562415175108132908) (lf 2214846491) (lf 2214846491)) (node (lf 8412670172896167501956) (lf 1103512759717183496) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15504007335) (lf 972881979022753824) (lf 15504007335) (lf 15504007335)) (lf 3408225)) (node (node (lf 26940786663433) (lf 1144024264971190324) (lf 26940786663433) (lf 26940786663433)) (node (lf 13758972044) (lf 1103489672254357546) (lf 13758972044) (lf 13758972044)) (node (lf 2023651) (lf 909828291610361904) (lf 2023651) (lf 2023651)) (lf 1008900880973791243)))) (node (node (node (node (lf 548899) (lf 16644137080) (lf 548899) (lf 548899)) (node (lf 11068532859376786292748) (lf 1144040757645852724) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 44535523156041) (lf 134706147819630) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114800375) (lf 972885284000301124) (lf 17114800375) (lf 17114800375))) (node (node (lf 11611021453) (lf 9150539907251877609496) (lf 11611021453) (lf 11611021453)) (node (lf 34638307680295) (lf 136353669906516) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526426767385) (lf 891787498379329544) (lf 66526426767385) (lf 66526426767385)) (lf 3383707)) (node (node (lf 954846693886673028) (lf 981901273039798312) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4765294659) (lf 9150593979034708475980) (lf 4765294659) (lf 4765294659)) (node (lf 9371954918371161129118) (lf 855785094202769428) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3350935)) (node (node (lf 2617548835) (lf 8412670155297269645356) (lf 2617548835) (lf 2617548835)) (node (lf 44535120437257) (lf 134700107169812) (lf 44535120437257) (lf 44535120437257)) (node (lf 15235375275) (lf 999900283352629284) (lf 15235375275) (lf 15235375275)) (lf 3359091))) (node (node (node (lf 2483101701) (lf 10200875032) (lf 2483101701) (lf 2483101701)) (node (lf 846773498580074636) (lf 7822320307239519846454) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1728659) (lf 134703462613062) (lf 1728659) (lf 1728659)) (node (lf 17249018073) (lf 7969876249829001691198) (lf 17249018073) (lf 17249018073))) (node (node (lf 1695889) (lf 981879282806915112) (lf 1695889) (lf 1695889)) (node (lf 16577454263) (lf 7822320312737077985344) (lf 16577454263) (lf 16577454263)) (node (lf 136903762026649) (lf 8191020978444014092300) (lf 136903762026649) (lf 136903762026649)) (lf 3293455)) (node (node (lf 10268876937) (lf 819749693805723692) (lf 10268876937) (lf 10268876937)) (node (lf 46734143692867) (lf 9372062998708729348180) (lf 46734143692867) (lf 46734143692867)) (node (lf 1859683) (lf 7231889373497756303386) (lf 1859683) (lf 1859683)) (lf 3162443)) (node (node (lf 55528894308389) (lf 12214255668) (lf 55528894308389) (lf 55528894308389)) (node (lf 1663051) (lf 1103475378200330276) (lf 1663051) (lf 1663051)) (node (lf 2089199) (lf 7969786164642314584102) (lf 2089199) (lf 2089199)) (lf 3473789))) (node (node (node (lf 7231862348606289805445) (lf 8486276976612030644248) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11745452199) (lf 9150593966940080570422) (lf 11745452199) (lf 11745452199)) (node (lf 119311307530389) (lf 101164196823048) (lf 119311307530389) (lf 119311307530389)) (lf 69826438225983)) (node (node (lf 3288604689) (lf 136347495333928) (lf 3288604689) (lf 3288604689)) (node (lf 69823350956079) (lf 9150566950839874437184) (lf 69823350956079) (lf 69823350956079)) (node (lf 120410617757850) (lf 7010510422517748121612) (lf 120410617757850) (lf 120410617757850)) (lf 3326241)) (node (node (lf 120407194820755) (lf 8412535047308448284716) (lf 120407194820755) (lf 120407194820755)) (node (lf 112713432342661) (lf 1103472077786349576) (lf 112713432342661) (lf 112713432342661)) (node (lf 107598678076771388835266596) (lf 101166210138144) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3490133)) (node (node (lf 56628540203047) (lf 918839882200645684) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388921925) (lf 1103486373450989606) (lf 44535388921925) (lf 44535388921925)) (node (lf 974899) (lf 828759099868315690) (lf 974899) (lf 974899)) (lf 94567328481320))) (node (node (node (lf 109960827576452) (lf 126454038577176) (lf 109960827576452) (lf 109960827576452)) (node (lf 11879686289) (lf 119860189937736) (lf 11879686289) (lf 11879686289)) (node (lf 1728711) (lf 828759097586614280) (lf 1728711) (lf 1728711)) (lf 17249018081)) (node (node (lf 1728659) (lf 16643981352) (lf 1728659) (lf 1728659)) (node (lf 1144019320927797406) (lf 9371954905720602493000) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15101321435) (lf 855760900383555596) (lf 15101321435) (lf 15101321435)) (lf 3522861)) (node (node (lf 6375596059) (lf 8265006130714777223212) (lf 6375596059) (lf 6375596059)) (node (lf 98531217785703672605851654) (lf 134699569905676) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15503777959) (lf 972886377069330464) (lf 15503777959) (lf 15503777959)) (lf 3539297)) (node (node (lf 1333091880732491784) (lf 1144026463994478644) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 5436465227) (lf 1103486374122078256) (lf 5436465227) (lf 5436465227)) (node (lf 1859763) (lf 7231979457584931782704) (lf 1859763) (lf 1859763)) (lf 1138740)))) (node (node (node (node (lf 1335429) (lf 954873077803057159) (lf 1335429) (lf 1335429)) (node (lf 103915728511147) (lf 112162400469046) (lf 103915728511147) (lf 103915728511147)) (node (lf 101553310987325458780586000) (lf 909831586588475454) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2089207) (lf 108863999836230) (lf 2089207) (lf 2089207))) (node (node (lf 13758472325) (lf 8486511163792654336024) (lf 13758472325) (lf 13758472325)) (node (lf 1396180759832092722) (lf 136354072559706) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 16711885013) (lf 666609712812425228) (lf 16711885013) (lf 16711885013)) (lf 3260681)) (node (node (lf 1302681) (lf 1008926169741606952) (lf 1302681) (lf 1302681)) (node (lf 6644359235) (lf 9371981929517390020684) (lf 6644359235) (lf 6644359235)) (node (lf 53332690018337) (lf 972878684514615316) (lf 53332690018337) (lf 53332690018337)) (lf 3522881)) (node (node (lf 11476967587) (lf 8265123224305089069100) (lf 11476967587) (lf 11476967587)) (node (lf 12101460473106039078920) (lf 738675009538785306) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 15168258218) (lf 855774094523088932) (lf 15168258218) (lf 15168258218)) (lf 3408249))) (node (node (node (lf 4630618117) (lf 1008889885857480728) (lf 4630618117) (lf 4630618117)) (node (lf 4228259887) (lf 9371846809433940754486) (lf 4228259887) (lf 4228259887)) (node (lf 48933972369429) (lf 1103503967784779846) (lf 48933972369429) (lf 48933972369429)) (node (lf 9445854497302812229816) (lf 972881979022901310) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1433759) (lf 1116987273641295912) (lf 1433759) (lf 1433759)) (node (lf 136901614297241) (lf 7822338327135587500096) (lf 136901614297241) (lf 136901614297241)) (node (lf 1794139) (lf 6272586616372495335436) (lf 1794139) (lf 1794139)) (lf 3227925)) (node (node (lf 14563877001) (lf 918828887084269612) (lf 14563877001) (lf 14563877001)) (node (lf 55530505183301) (lf 9150621008329054142554) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789635) (lf 8191120065332397817882) (lf 15369789635) (lf 15369789635)) (lf 3457357)) (node (node (lf 125905692565667) (lf 1035927976698888244) (lf 125905692565667) (lf 125905692565667)) (node (lf 12175256455500754599946) (lf 855774097408770084) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 17114718415) (lf 909828290939273254) (lf 17114718415) (lf 17114718415)) (lf 3383707))) (node (node (node (lf 1122313) (lf 900803493190074392) (lf 1122313) (lf 1122313)) (node (lf 16040452263) (lf 9371981917422762115126) (lf 16040452263) (lf 16040452263)) (node (lf 1098997070630109332) (lf 6125057697579801018376) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 14093884496544365527102)) (node (node (lf 11879456909) (lf 954863182198259752) (lf 11879456909) (lf 11879456909)) (node (lf 11732696719070564040734) (lf 9371954901322555981888) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 6241869901) (lf 7969759128750899150860) (lf 6241869901) (lf 6241869901)) (lf 3227943)) (node (node (lf 12684845197) (lf 112161729380396) (lf 12684845197) (lf 12684845197)) (node (lf 117111747289221) (lf 1103486371437723656) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369543845) (lf 855780690384781344) (lf 15369543845) (lf 15369543845)) (lf 3359067)) (node (node (lf 88859811120685952352403462) (lf 1035933474257109044) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 51132727140421) (lf 134701315129382) (lf 51132727140421) (lf 51132727140421)) (node (lf 811091) (lf 882806693443436586) (lf 811091) (lf 811091)) (lf 327691))) (node (node (node (lf 221195) (lf 9150449835259330035736) (lf 221195) (lf 221195)) (node (lf 3691421747) (lf 136352864600136) (lf 3691421747) (lf 3691421747)) (node (lf 2023623) (lf 891813890416492552) (lf 2023623) (lf 2023623)) (lf 17248821441)) (node (node (lf 46730922074131) (lf 981890277923356712) (lf 46730922074131) (lf 46730922074131)) (node (lf 175926223028256) (lf 9372062992111659581512) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101321423) (lf 7969885229540465754124) (lf 15101321423) (lf 15101321423)) (lf 3375413)) (node (node (lf 14966579355) (lf 7527172396562072010796) (lf 14966579355) (lf 14966579355)) (node (lf 13893181639) (lf 134702523580428) (lf 13893181639) (lf 13893181639)) (node (lf 16711999717) (lf 7969741127546529169444) (lf 16711999717) (lf 16711999717)) (lf 3457381)) (node (node (lf 11745468587) (lf 1035944469373550644) (lf 11745468587) (lf 11745468587)) (node (lf 5302214727) (lf 134701986218032) (lf 5302214727) (lf 5302214727)) (node (lf 958565) (lf 7969876242132420296752) (lf 958565) (lf 958565)) (lf 12885426187))))) (node (node (node (node (node (lf 286725) (lf 14228217940) (lf 286725) (lf 286725)) (node (lf 26941055131685) (lf 1035947767908483124) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 134703463465030) (lf 7449862223) (lf 7449862223)) (node (lf 2007253) (lf 891817192172601406) (lf 2007253) (lf 2007253))) (node (node (lf 1400971) (lf 9150485864056349065240) (lf 1400971) (lf 1400971)) (node (lf 100067571941522) (lf 125358016593996) (lf 100067571941522) (lf 100067571941522)) (node (lf 53332287332377) (lf 7231979435594699227144) (lf 53332287332377) (lf 53332287332377)) (lf 3260675)) (node (node (lf 10182981044251920580612) (lf 1008916274136809512) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 869299194305118384) (lf 9371900864724097204300) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 14967070927) (lf 7010501419716539875348) (lf 14967070927) (lf 14967070927)) (lf 3359031)) (node (node (lf 53330676293649) (lf 9371846803936382615596) (lf 53330676293649) (lf 53330676293649)) (node (lf 44535120453701) (lf 1103500665357533196) (lf 44535120453701) (lf 44535120453701)) (node (lf 2040037) (lf 792723699739787300) (lf 2040037) (lf 2040037)) (lf 3457383))) (node (node (node (lf 1335443) (lf 981896874993221639) (lf 1335443) (lf 1335443)) (node (lf 103915728511141) (lf 126456051843126) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107603027) (lf 1071961173174108222) (lf 6107603027) (lf 6107603027)) (node (lf 2039929) (lf 122058139484240) (lf 2039929) (lf 2039929))) (node (node (lf 385055) (lf 94561490010152) (lf 385055) (lf 385055)) (node (lf 105015777091751) (lf 139653010145376) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711885001) (lf 828743704692031500) (lf 16711885001) (lf 16711885001)) (lf 3244301)) (node (node (lf 1253401) (lf 1035951066443415592) (lf 1253401) (lf 1253401)) (node (lf 13624729795) (lf 9371927890719907987540) (lf 13624729795) (lf 13624729795)) (node (lf 12986944728738332016672) (lf 909808493958610964) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3162439)) (node (node (lf 15235080355) (lf 8486511174787770613804) (lf 15235080355) (lf 15235080355)) (node (lf 119310502125705) (lf 134701985955872) (lf 119310502125705) (lf 119310502125705)) (node (lf 1957999) (lf 891802891542118436) (lf 1957999) (lf 1957999)) (lf 3539321))) (node (node (node (lf 13221568645) (lf 7084324427007554584600) (lf 13221568645) (lf 13221568645)) (node (lf 4228243495) (lf 8486457137089800208438) (lf 4228243495) (lf 4228243495)) (node (lf 48933972254741) (lf 134706147213392) (lf 48933972254741) (lf 48933972254741)) (node (lf 893021) (lf 7969885260326791331908) (lf 893021) (lf 893021))) (node (node (lf 1140957193) (lf 109955995041832) (lf 1140957193) (lf 1140957193)) (node (lf 1116998273120780440) (lf 8265096213702441074752) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 122610245066955) (lf 8781343810401557757964) (lf 122610245066955) (lf 122610245066955)) (lf 3244315)) (node (node (lf 119309428007049) (lf 1116987273641361452) (lf 119309428007049) (lf 119309428007049)) (node (lf 112713432342723) (lf 9371981940512506298464) (lf 112713432342723) (lf 112713432342723)) (node (lf 1859779) (lf 101165405175834) (lf 1859779) (lf 1859779)) (lf 3260753)) (node (node (lf 125355399856260) (lf 14630469684) (lf 125355399856260) (lf 125355399856260)) (node (lf 14698520779) (lf 90168208523300) (lf 14698520779) (lf 14698520779)) (node (lf 1958065) (lf 7231979452087373643814) (lf 1958065) (lf 1958065)) (lf 3539327))) (node (node (node (lf 79791760533807327459983364) (lf 105563317338136) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11215841098488869093392) (lf 123158187999296) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14967054535) (lf 738665111048454152) (lf 14967054535) (lf 14967054535)) (lf 1153061708849987774)) (node (node (lf 3422724115) (lf 12885426216) (lf 3422724115) (lf 3422724115)) (node (lf 140200551833775) (lf 8412670170690432434248) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332690034767) (lf 882806691430170636) (lf 53332690034767) (lf 53332690034767)) (lf 3522857)) (node (node (lf 103364428988556) (lf 126455380754476) (lf 103364428988556) (lf 103364428988556)) (node (lf 8412634141899923931268) (lf 1103500665089097736) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13208400242012121219110) (lf 118759604551712) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3277151)) (node (node (lf 1035927981531652258) (lf 1008916274136809524) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 112713566560397) (lf 134702523826218) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007267) (lf 972870983906623530) (lf 2007267) (lf 2007267)) (lf 11543085067)))) (node (node (node (node (lf 286731) (lf 15301959780) (lf 286731) (lf 286731)) (node (lf 59926403915789) (lf 1144037459110920244) (lf 59926403915789) (lf 59926403915789)) (node (lf 14966972615) (lf 12349038672) (lf 14966972615) (lf 14966972615)) (node (lf 8523800679) (lf 999903583229689918) (lf 8523800679) (lf 8523800679))) (node (node (lf 9887797105876965343236) (lf 8412634115505134338072) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11363716796102272647188) (lf 123159530176596) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 66526963769417) (lf 7305793433487435923464) (lf 66526963769417) (lf 66526963769417)) (lf 3449251)) (node (node (lf 10268876933) (lf 1026932871938015272) (lf 10268876933) (lf 10268876933)) (node (lf 1153027620231119024) (lf 9150566957436944203852) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 140202699612319) (lf 828755799856988180) (lf 140202699612319) (lf 140202699612319)) (lf 3522871)) (node (node (lf 87046201075363972919787536) (lf 9371864818334892130348) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 44535120453641) (lf 1103472078591655956) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040878283) (lf 891813892295540772) (lf 16040878283) (lf 16040878283)) (lf 3309935))) (node (node (node (lf 1089541) (lf 1144039658134208523) (lf 1089541) (lf 1089541)) (node (lf 792728653582860428) (lf 8043645207327418089526) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916691) (lf 1103500669115629636) (lf 14295916691) (lf 14295916691)) (node (lf 206716307144792) (lf 1071978769453793374) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1187979) (lf 900814488306286632) (lf 1187979) (lf 1187979)) (node (lf 12819292339) (lf 136354877866086) (lf 12819292339) (lf 12819292339)) (node (lf 136904298930389) (lf 7453151215494289850380) (lf 136904298930389) (lf 136904298930389)) (lf 3211535)) (node (node (lf 48930482233353) (lf 1117018059967332392) (lf 48930482233353) (lf 48930482233353)) (node (lf 15235375299) (lf 9150611997831264501844) (lf 15235375299) (lf 15235375299)) (node (lf 140752589668568) (lf 828752501724708890) (lf 140752589668568) (lf 140752589668568)) (lf 3293511)) (node (node (lf 1351717) (lf 9371972904725949218860) (lf 1351717) (lf 1351717)) (node (lf 13490495625) (lf 134704670638112) (lf 13490495625) (lf 13490495625)) (node (lf 1648386740299874350) (lf 828755801064947750) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3391869))) (node (node (node (lf 11074183301) (lf 8043555118842196099096) (lf 11074183301) (lf 11074183301)) (node (lf 11879702695) (lf 9150566945342316298294) (lf 11879702695) (lf 11879702695)) (node (lf 102762974708232082422267924) (lf 5460866824533992112136) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 2007229)) (node (node (lf 2214731785) (lf 123151745187880) (lf 2214731785) (lf 2214731785)) (node (lf 1548461) (lf 8265123235300205346880) (lf 1548461) (lf 1548461)) (node (lf 122060489244874) (lf 7010501415318493364236) (lf 122060489244874) (lf 122060489244874)) (lf 3211553)) (node (node (lf 10404368998033136959498) (lf 7527091331768779194412) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 125908377182403) (lf 1103458883646619656) (lf 125908377182403) (lf 125908377182403)) (node (lf 13134604257418382426180) (lf 972862187813601306) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3391829)) (node (node (lf 30239724216359) (lf 16643981364) (lf 30239724216359) (lf 30239724216359)) (node (lf 14698504387) (lf 1103512761596231716) (lf 14698504387) (lf 14698504387)) (node (lf 1007735) (lf 7305793449980110340134) (lf 1007735) (lf 1007735)) (lf 10201686040))) (node (node (node (lf 110511187435657) (lf 119856968712216) (lf 110511187435657) (lf 110511187435657)) (node (lf 12953460911) (lf 139650862661696) (lf 12953460911) (lf 12953460911)) (node (lf 2023641) (lf 7231871349203642138632) (lf 2023641) (lf 2023641)) (lf 17249067233)) (node (node (lf 14161191059) (lf 14630469672) (lf 14161191059) (lf 14161191059)) (node (lf 1144019871287656606) (lf 9150566955237920948296) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 12913153249393756454942) (lf 7231979437793722482700) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3326251)) (node (node (lf 4228128799) (lf 7527136367765052981292) (lf 4228128799) (lf 4228128799)) (node (lf 1630279) (lf 666609718516678668) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 999903577189629984) (lf 16040911047) (lf 16040911047)) (lf 3440993)) (node (node (lf 26940786647049) (lf 954875276826345524) (lf 26940786647049) (lf 26940786647049)) (node (lf 112713499443340) (lf 93466743406634) (lf 112713499443340) (lf 112713499443340)) (node (lf 2023635) (lf 101166881570864) (lf 2023635) (lf 2023635)) (lf 1026915279751708683)))) (node (node (node (node (lf 77978150488493595035746308) (lf 17046683659) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068532857727317475340) (lf 1144050653250650164) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 53331750412361) (lf 130854232744046) (lf 53331750412361) (lf 53331750412361)) (node (lf 2040055) (lf 999906881764573252) (lf 2040055) (lf 2040055))) (node (node (lf 13758505101) (lf 9371900836136794882072) (lf 13758505101) (lf 13758505101)) (node (lf 65425170161703) (lf 139652204838996) (lf 65425170161703) (lf 65425170161703)) (node (lf 12691792317210304249880) (lf 7969885227341442498568) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3178761)) (node (node (lf 12282175635) (lf 1008922871206674472) (lf 12282175635) (lf 12282175635)) (node (lf 5033730115) (lf 9371954907919625748556) (lf 5033730115) (lf 5033730115)) (node (lf 1843297) (lf 882806691967041556) (lf 1843297) (lf 1843297)) (lf 3375425)) (node (node (lf 2885984291) (lf 8486457131592242069548) (lf 2885984291) (lf 2885984291)) (node (lf 48933166948361) (lf 1103500665894404116) (lf 48933166948361) (lf 48933166948361)) (node (lf 15973761226) (lf 1071957877390688292) (lf 15973761226) (lf 15973761226)) (lf 3391859))) (node (node (node (lf 4630585349) (lf 864774695634141208) (lf 4630585349) (lf 4630585349)) (node (lf 1433647) (lf 8265042165009354391606) (lf 1433647) (lf 1433647)) (node (lf 14698569923) (lf 108859906195526) (lf 14698569923) (lf 14698569923)) (node (lf 17249018041) (lf 891817185193279550) (lf 17249018041) (lf 17249018041))) (node (node (lf 1302667) (lf 1008900880973791272) (lf 1302667) (lf 1302667)) (node (lf 9076653869361651925158) (lf 8265042170506912530496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622395033) (lf 8781316788803793485836) (lf 123709622395033) (lf 123709622395033)) (lf 3326223)) (node (node (lf 12416393365) (lf 11543150636) (lf 12416393365) (lf 12416393365)) (node (lf 46734412128323) (lf 8412724223781565628506) (lf 46734412128323) (lf 46734412128323)) (node (lf 6913040483) (lf 7453250302382673575962) (lf 6913040483) (lf 6913040483)) (lf 3195211)) (node (node (lf 55528894341157) (lf 918834384642424884) (lf 55528894341157) (lf 55528894341157)) (node (lf 99739700883462732043010058) (lf 1103478676735262756) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1958095) (lf 855785095410728998) (lf 1958095) (lf 1958095)) (lf 3506557))) (node (node (node (lf 73735) (lf 9150359763266782461976) (lf 73735) (lf 73735)) (node (lf 12819226795) (lf 9371954895824997842998) (lf 12819226795) (lf 12819226795)) (node (lf 117112149942421) (lf 891787497707929608) (lf 117112149942421) (lf 117112149942421)) (lf 14093884496544902529118)) (node (node (lf 5436088337) (lf 139646432870440) (lf 5436088337) (lf 5436088337)) (node (lf 69823350956063) (lf 8412724209487914467392) (lf 69823350956063) (lf 69823350956063)) (node (lf 999919527894007962) (lf 828755799320117260) (lf 999919527894007962) (lf 999919527894007962)) (lf 3227941)) (node (node (lf 981871590588432522) (lf 8486322023603420708908) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125908377215173) (lf 1103473177297993736) (lf 125908377215173) (lf 125908377215173)) (node (lf 13134604257418382180388) (lf 101166478606368) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3539285)) (node (node (lf 88858040197222780681601030) (lf 954868679756480564) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 59928820162635) (lf 1103489671985922086) (lf 59928820162635) (lf 59928820162635)) (node (lf 1007715) (lf 7453277332776530870314) (lf 1007715) (lf 1007715)) (lf 3489988619))) (node (node (node (lf 109961364447364) (lf 136349643374616) (lf 109961364447364) (lf 109961364447364)) (node (lf 12953460881) (lf 123158724870216) (lf 12953460881) (lf 12953460881)) (node (lf 16577716423) (lf 7969786148149640167432) (lf 16577716423) (lf 16577716423)) (lf 17249018049)) (node (node (lf 12013756563) (lf 17046683688) (lf 12013756563) (lf 12013756563)) (node (lf 1581121) (lf 9150611991234194735176) (lf 1581121) (lf 1581121)) (node (lf 123710025195727) (lf 7969849200743446724620) (lf 123710025195727) (lf 123710025195727)) (lf 3178801)) (node (node (lf 6375858207) (lf 8412580083304722071596) (lf 6375858207) (lf 6375858207)) (node (lf 12027736546106405347334) (lf 1103472078054785036) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 131407143297191) (lf 118753162035232) (lf 131407143297191) (lf 131407143297191)) (lf 3375461)) (node (node (lf 1400875) (lf 981901273039798324) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 1103489672657010736) (lf 5436465223) (lf 5436465223)) (node (lf 1728691) (lf 7305766433879904206896) (lf 1728691) (lf 1728691)) (lf 125353654517812)))) (node (node (node (node (lf 1597573) (lf 954873077803057163) (lf 1597573) (lf 1597573)) (node (lf 97318390292621) (lf 116560447045686) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396576851988690042896) (lf 134702925742142) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 17114783927) (lf 972886383511928902) (lf 17114783927) (lf 17114783927))) (node (node (lf 13758734477) (lf 9150593950447406153752) (lf 13758734477) (lf 13758734477)) (node (lf 1396180759362289702) (lf 139652607492186) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 14564368537) (lf 6051198665889813790732) (lf 14564368537) (lf 14564368537)) (lf 3293449)) (node (node (lf 1499289) (lf 1026940568519524392) (lf 1499289) (lf 1499289)) (node (lf 13356277955) (lf 9372062994310682837068) (lf 13356277955) (lf 13356277955)) (node (lf 53332689952801) (lf 7231979442191768993812) (lf 53332689952801) (lf 53332689952801)) (lf 3547567)) (node (node (lf 12013838499) (lf 8412697176895033917484) (lf 12013838499) (lf 12013838499)) (node (lf 119310502125765) (lf 765696607303057434) (lf 119310502125765) (lf 119310502125765)) (node (lf 130857051963562) (lf 7969849213937586257956) (lf 130857051963562) (lf 130857051963562)) (lf 3424633))) (node (node (node (lf 4630683653) (lf 1026904284635398168) (lf 4630683653) (lf 4630683653)) (node (lf 7449485359) (lf 7822338321638029361206) (lf 7449485359) (lf 7449485359)) (node (lf 51132995625029) (lf 134703731048522) (lf 51132995625029) (lf 51132995625029)) (node (lf 1040507) (lf 999903577189777470) (lf 1040507) (lf 1040507))) (node (node (lf 1695903) (lf 1144008871808172072) (lf 1695903) (lf 1695903)) (node (lf 136902151184537) (lf 8043699256020504772672) (lf 136902151184537) (lf 136902151184537)) (node (lf 52232909840411) (lf 7305604284502109274124) (lf 52232909840411) (lf 52232909840411)) (lf 3490073)) (node (node (lf 14564139161) (lf 954857684640104492) (lf 14564139161) (lf 14564139161)) (node (lf 55531042054213) (lf 9372063002007264231514) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789603) (lf 7305703371390492999706) (lf 15369789603) (lf 15369789603)) (lf 3490125)) (node (node (lf 125905692565637) (lf 12885426228) (lf 125905692565637) (lf 125905692565637)) (node (lf 120410416455883) (lf 1103489671851704356) (lf 120410416455883) (lf 120410416455883)) (node (lf 17114718383) (lf 101166210482214) (lf 17114718383) (lf 17114718383)) (lf 3408255))) (node (node (node (lf 22541666230281) (lf 954846689523826712) (lf 22541666230281) (lf 22541666230281)) (node (lf 16040583343) (lf 109964048269376) (lf 16040583343) (lf 16040583343)) (node (lf 1098995421161226388) (lf 6493992579054663139336) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 140204310388927)) (node (node (lf 11879456905) (lf 981884780365135912) (lf 11879456905) (lf 11879456905)) (node (lf 106115691372703) (lf 9371972915721065496640) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510321749) (lf 828759097855049740) (lf 6510321749) (lf 6510321749)) (lf 3309863)) (node (node (lf 12684796045) (lf 116559775957036) (lf 12684796045) (lf 12684796045)) (node (lf 125907840311429) (lf 1103489669972656136) (lf 125907840311429) (lf 125907840311429)) (node (lf 1099004218327990436) (lf 104465953177632) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3391835)) (node (node (lf 100067236438178) (lf 1116998268757737524) (lf 100067236438178) (lf 100067236438178)) (node (lf 59928820162629) (lf 91267720151078) (lf 59928820162629) (lf 59928820162629)) (node (lf 811059) (lf 909828291207708714) (lf 811059) (lf 811059)) (lf 109955994943499))) (node (node (node (lf 352267) (lf 7527172385566955733016) (lf 352267) (lf 352267)) (node (lf 3557187619) (lf 139651399532616) (lf 3557187619) (lf 3557187619)) (node (lf 1108007568621060294) (lf 909828288926007304) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3187075)) (node (node (lf 46732801122323) (lf 1008911876090232872) (lf 46732801122323) (lf 46732801122323)) (node (lf 175926222913568) (lf 8043735291414593568844) (lf 175926222913568) (lf 175926222913568)) (node (lf 17114603743) (lf 972854491232206860) (lf 17114603743) (lf 17114603743)) (lf 3391797)) (node (node (lf 1564831) (lf 7822320301741961707564) (lf 1564831) (lf 1564831)) (node (lf 15503794375) (lf 1103489670241091596) (lf 15503794375) (lf 15503794375)) (node (lf 15504023753) (lf 828755800930730020) (lf 15504023753) (lf 15504023753)) (lf 3506533)) (node (node (lf 11611234467) (lf 1117009263874179124) (lf 11611234467) (lf 11611234467)) (node (lf 6375989323) (lf 1103500667773452336) (lf 6375989323) (lf 6375989323)) (node (lf 958549) (lf 7453376415266868084784) (lf 958549) (lf 958549)) (lf 12886040640))))))
set_option maxRecDepth 524288 in
private def p27903 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18f6301863c9ce701147394f1580823c5279ecf3d00c9053603e814c9edb14841cc8f6c9f43151c0164f9f859608b27cec5c50ca13df606a8f7c9f3714547ccc43109a93e5e2da87138cda19a2187c7690e250c1e187864d060d1ce638a87389d1b01147464f2f80863cba361c7a90d851b7e03d80cb041a00ec0464689802e1a2436f4f95836a397a7c9c19b1f2309747c7c57103c13e3600f83829f17007479346b38aea0782056c0ad0d661e343b384ee8dd71bac0fd4f89830214527c3c04500e93e0e0208f829f0b1acc0564f8382763c520a6c0e502993e061d480749eff1a340484f7d85f206227adcef70d2d1ab60568f5b0d591a2e02b80810d163d7a743c0571d0d076e0ed80ac9dbb090476e4f7b825e062a7bcc7290e6f1eac39b4f77810e09340614f7580ae02b435687a90d2e01a400386dc9ee709d4061472b88d614ca358c0ad0d5a1ac43d487990d2e1cac033800906e51c9e39387a90e82108a7b8c24f01853dbe1ca841c9edb01ac7b5cf0f031d39de28b8e769ed3049c0924f6785260bd277dc25b1df53d9601880909ec7049c14981249d0f07b47434f5f87ea015c18c8f5e9ec3015c7afc38f06e93d760618275012a08d2743ce871db93d5e7ab80ac9eb71ea43a0841e9eb3015c1c783769eaf1ac434d80688d6f1adc0564f5588b23d4e09c84ba9cdf147c7374f518d361d127a7c6ad01591c4610282668dbb072c0ec42db8dba1e6438882da9d0f3a1c13447978f621e5c2f14f4d80ae07ac01a80649e971a6c37c4f4985f209a27a3c51f08453bfe04f823283b73bfc0ed4eed815a3bb40c747238f321c8a7a2c1c3038e067411847318e2a1cc2346c68d01593d0e02582231e8306740e046af8d5e02b2779c0ad1de60532737c0ad084639bc35646bb8066015c06780670d76041279fc0dd04f13cf678781889e7709cc11842a783360a9a79cc057018e02340338f378d361a9a79ac17b04a20bc20fcc07f03f11b963728f1b8bf63c6a372c6e50f453cce13282fe9e63013c02581689e5f04d40384f2d8e961c5435546ed82fe0bc2354c6ed0ed21aa2795c0dd045209e2794c79f0e351a263b486889e4f093c0ef4f258c563c8e324879d0f621eba372c7930dca07c2790c7031e3f1e4c3724ec58bf6109c24684db1d891a4634887549e3b093c76b4f1b8c1218aa78cc7bf0ebf1ec43af479f8f421e7a35ac6b5015918b62fd86090c5a109c26d879d089a1d3e3d8874e9d8305ec17a47bb8f7a1eec76046bb8d761eac34c4f17857a0bb2778c17f05520492375c0ad1de21baa374c7a90dd13c5606d80709d1701147454ecd80823b32789c1990ac60772788c7990db93c3e368869b8f321a6a786c0431d153c1605f82f49d7f18041458ebf0c551a963d586a48def1bdc13347ad8bf61eb476046958d2a1eec7544f018f561baa77fcf010db91b6602c8f048d1b1ab43d486a28d171cc4056868d0d6d19fe36c86df0cfe1a2c34b872f1dfd3c2e35880ac9dff3bfc0344f098f321caa783c6df0ed21cba782c19903b13c0e02180709e031e6435846fb8d161bea77fc00906e93bf62c180749db701940568edb0d2d0a9e12d82a703bd1b263c686c89df70acc17a4ee59dca1b6277cc7a90db11b163d586c49def1ea43934685815a1ac4342872b06e53bd60568ef38d8a3bc63d586ae9ddf1b340c54eed9db61b32775c0b104f13ba607481249dcf05040384ee58f521a5a771c6cf1dc31eac35d4edf8d161b7a0e5c6df015a1a2c35a41c3838600740e54157810a055a76ec19903ad055e07881568def02b437b8edb8f521ab276cc0b101660bd276bc19b03bd3b560cd81e09da7011c03a4ed18c123af432c4ecf80560702766c0db00e91eb63dd86950f5a192272cc08502ad0bbe3048e5885db0bbc05e82ec9d9719b42dd86648e1f181c1a8845a8d271a4c3874ec98c0e127431e4ec7834a069c2fc4e99859a3a62762c44d0eaa18b4348c6910f493af63dd86951d793b0e04b83f09d8318247544ebf8f3a1bfe3d886fe8d1f1e7c347871b05f53af63cd86289d77098417d4eb9850600b275bc6190c0619dc15d863c9d6b39ec0164eb38096071232dc6110cb53ac60c282fc9d5f1c5c383c7bd0e0d3ab6291874f0f621db2755c6070852127c088845c9d5318fc32d47018e020bf4347871a9d4f1eec3de86fc9cfb0a343248e7d0e013a9613e81d305351d463d087509d47185433246bf8d221afa750c74d0ebb1ef43ae4e9f8d1e1c2c14e4e9d8f421c0274dc27704de030a74cc09702c93a5e2f38e629d2b095c1014e93878e0fa2748c5230edf1e7c3d0876e9d1f1844169829a8443067411082029d1b037c0384e8b876201da736c3271cd93a261338e878db21ea437b4e85870615ac2b985f89d0702ec0164e818bfa155c73fc6490ef639f63d087b29cf7067c0d085f89cf3104c0614e7787ea10823b1c7a90ec539d630186150c7939ce06f80749ce30ebc03a4e6f8f521d02736c08908120f42735c64905f61ebc3d887189cd317a4733c2cf0ca139962f48e63859a1942730c1a30405397e2fd862b0aa239763ce87798f621de2379c64109ba169410986490de61e4c3da4e5b89b2130a72cc62b0cb2395e3cd8e558f7a1eea729c5fb091e18ba728c5fb0c1a18b2217c42d085e00b2727c1a304aa079a314c5fb0c51) (q (ReplayFast.packedGroup 6 0x93410d90ab833a080a3ddc7bb0f3542a672e862aa14f0f641ea8caaa14b17ec7918e50a1470c641fe83912143403c1b9509f858218f280bc4110cc50a861fb838f202e0dda14cc2990baa0a8284ec03107b2023a84dc4bf076d4266027811483cf15dc0f3509784a209e23d9c7710f653e9601f8fa4a12b021c12b80c2a1271af4083509181ee396428482eca11f0944175508d81ee3962340c6810d31396e72d8698a117014c2ae81c6a113014c01650878472065c10381f8a10b030405a81e1003a01d283ac40920e9420e12b82eaa1033a7438d507f813e05a283ec25105e941ee29b85508f8b1dc43e250798cee194283bc42b08b5088612c8220a0df180c8375075864e0e0a839c09f046941c6147836d8bbe15521b1c363003e0db2837c6730ca141b602683e706420d92835c27d0e0a0a2a834c7550f65419e27484d90a494196215845ca0c71e7482150618e9e1de42a785dd0895417e271834107c94176214849908b9416e215845ea0b319e4299505784fa0b4c14e505588521172829c35b0abd40161e39004a0a319e4328504f8ec21e7c315504d8a76165a825c3c7099d41263aa87a50c51411e21390458ec21d4422650438c1218a2820c79d0c5140fe33d8650a07b0614294503b8666153a81cc11308bd40de29f853d005940d6242844d01f605a2819c42b099d40c621884d09ee709b47b9502189b64082817c5bf01853ca679482fca05b1264297502b82221172814c14502c5409e32485cf0c5140962da8664a0473c8c3145021884e1312760c2571d81003e02c872f1e123b7c785800f03b1407e00d81c0a03b013c0e3501b8d4a1ca280cc375202f3d6c03450158c0a071a809c5410b2d404601b838b06ea403e7ad8066a01b141c805c431099d39c606f80471ce1402609b8124a00f0be40b78f3ca00b10c427a84cea00704942358148a003033401e83e101213ffe01a80689f4315247d0432b89fe14aa194c32b065217e27fec73106e53bce03f82431de51bae03f82430dd53fee214845a9ff3109c2604ff7832a3d3477281d69fb3037c7ec4ff5874e01ca7f9c67b06153fc61d083829fdf0fe439a4fed82fe030a181c3030ca13fae30e866f09fe199a7f4c031072a0f840338fe79e6e023a7f2c39900ce3f8e350874b08453f860c081249fbf172c3284fdd8b9219427edc5c30cc53b9e06f8ee69fb304ec778801b00e13f5e0bf825106020aa41754fd58b6a166a773c0431dcd3f4e1fd86ac9fa3060c1754fcf830639e27e6c5410b391c3e24d84290e1d3f2e290841c9f930c541b94fc78b6e030a7e2c2cf04653f0e2b083828d9f062c04786a50d9d3f0619183689f7f138c3244e7984be39e27dec53b0b393eee35e86a68d53035401c86a89f730f840474fb7875a01da354c2090d513ed601581c69f670a2c37f871905f53ec6290818a8d871a5c361814c9f5f161c0e14fad80560d9a7d4c7350d6e1a5c3988fa89f571a74369818a9f5301a47d3c00906e53bbe06b8eee9f4b111c0834eef8a421cd47774f7f8cc20bb27b7c69b00d13d1e06883991e8d3db630e86629ecb05fc7744f61863e0e841b44f4f9cfe15527a4c31f06d11aa604686a903f10c8e19283230bf13d1e1fd841e9ceb19ac73a4f398cde187427f86629e271c1c37e4f078e7e1eca768c4270676112a743c6db1cb71a9404647bd8c4a0ada3dccf0706e91ede02b8f6c8f6b01ec7bf46dd80b21b720edc05903b51a2e1fe868a8f6308ec743467f80b619fa3d7c0d31edd1eb61fc8f468f5708f47a447a980b63c4a35dc0e50d751e8631f87ac8f3301ec79c42ef8c7e0bba3c9c3f71ec11e4603d8f648f1f18fc768465b8c7e196a034c05700d1019602b806480cf015c033406b80ae01aa260c6410981154e2fe85528aab17f42aa41d780b2075a048c07b0121053e03e814e86eb016c1ba408d80f602321dcc08107710dce02d837286f3016c1bc437780b60dda0eec05903b9076602c81d8876f02041db43bb81020eea047c07b011d024e03d8092851f1804147428d8c020a32148c6010521113e2ff844e88a717fc22944518bfe1142226c5ff08990a2e300828a83f701fc0fd43bd81020ef2315c5fb0c55195e31f8656898b190426244c38c82130a3c6c6411cb518be2fd862e889717fc22546598c7e196232ec63f0cb9155e2fe85568a9f17f42a745518bfa15423c2c7a10f091c2e3d0870a8ef71e843bd47738f621eba39dc7b10e751bc63d886f08d071e6434146d78f321b5a35ec7990d791cd63d48f4e8e3f1ea439a471d8e3e1c72382c71f0e091bd638f86f48dcf1c7c37346c18e3e1b023b8c7730ee11d563b987548e7f1dcc39f47878f261e1a39ec7930e791cce3c987328efb1e4c3be45e38f7a178a38ac7150f211dae38a876a8e971c543a547258e2a1c923b4c7690f1d1d9e3c687668eb71e343ad46d38f1a1b4a340c7ab0d011c863d587208c931ee432447b38f6e19223d7c7af0c911e563da86488d0f1ecc32445e38f2a178a00bc687002d1a0e34180168d031a0400b4f3d819e015c79e4fa380ae05b4068812903da00cc79e4edd80b23b720a6c16d02993b2630b8ec89d2b021c74a4221810e08821e8c08907a1028604180a08407021c1014e61810e398222ec60708b9157e302855e88c3181c230445b8c0e116a22fc60708bd) (ReplayFast.packedGroup 6 0x37c7c04791818e1e42912c56310214856338921481f305f407c51ef8ada47ba888c675222144e63369138a1830afc8604ea38cd63a8a730c2551cc119fe2b1867ea447126c7fd52218826487e12c80c2a43b07bc803521b836e085a90cc0fb0521485e0d987d6a42b0b848a852138366168c83d5211849e0792907c7790dc54286013801b038d1ac6358800300224282906c2a303c5482e0cd81e2a4131cd480cc01106e5401e0948033200d19fe80c867ea40f104c0c186610a2945260cc91489cb71d3c22644c98062396a07cc0f9099139e606d8e78a40b0e642908422a407065412381d6a403086c8ffc55d033a07123dac0cd07f61ed22a2c54500593af63048ebca3fb19ec2e651fb8ade456a72dc0c71cb601928e3c17b055247dc0788ec1027e3964218914f0c3a11fa6bdcd7b03da471a8fcc40b099614528fbc0f11de147d62a383c50b2d47ce1679050a2bf007c190915ea01303a41529008a3e305fc17951ef8bda179c2f98ec7049e07828f6c39307c200f406683f7062a45943948f090e421d141a28487083947ae18a83f720021a9c8f4cf0906e5479e02383af00e5479606f916ca3c716842a751e18c1614dc89d862aa3bf168472f51dd8a6e18ac3ce87790f2e190c2a751618ac645828edc4db084e112a75ecebd0cad476601c86cea2cf06548b351d781f64172347c68f0c5d1ece3d98528a3ab07042af51d38cda198a8e8c66d0ca1473e0b8818aa39b41941b251cb841a02328e4c08b02c1471e0f58d84a38b00e4064808e9f7700e40648fbaa38717cc22f43058852117a048c20d01210c0e1828302a3830b3c8cd51bf8d6e1d2c21051bd832a075a348c6910c5d46ee3828290a373129408a51b7871e38928dac3991c3946ce0cc86dca363168c0db8291235f44042ab46d984821b627fbc1eb1fed46b63dd8f1aa2cf07a48b351ab9fd643fa87ac4db21e946a66b2838f1ac13eae7d58f4ca34f132c72c51a58a6e153a8d1cdab1ba707ac6e951a18dfe0a428cfc0311db546761c58e12a337181432851998c12195a8cbc3c70b2d465604f83f0876f0c641db519389aa05741f651918f3a463e37f828aa31b06dc2d18556a31719ec7314fbb811e3eec0835189a30a31f280cc015000e40628c3c3d306d5445e2d19116a30b0e3c1ca8e10a3071a5c77b8372a037406c04751818202114a8bfc4df08953ece13e8fb2a0230c548084d7b9af607bc6d94c7783d207ac63b517da2020a2a8bdcf4b04cd45e6169865b22ef0bec38e87c6a0ff0b3c83f5175843609e28b9c1ed03d6360a8b8c6dd22df00541bc50df8c9e437a8b6c3b100f145ae34e872d071e45a61b9800900cd459e11d86dc8cff19fc0ec5165862a0e241b95163832a458612481d8a2bf116c08a4f6f9ede1d128aec04101b601ca7dbc0471f6d456e2088382a2b319b47ed515787ce455619083d0a2a702c4059850905e9454630f86648993132472c514f8a1239628a6cec703bd452e25f814e886710cc19785f8a29309040ee5147877e4032377c1f90dde1c542d647f78fee16b28a2c1851e5218ba8a1c58f0bf145061678165227f05a40758e58a27b19bc24c832a8047078401180c2a2771e743bc854ea27316ec30d8662a26f16941f15135885244ce31285f8a25f16848975131808601da838c33f20e2113c2ee85e10aaa440414650718ea61d5c3be870520e10a3e2ef828ea1e3174c2ea90f0a1cb187c17090e4a25f0cf42a7512d8baa18aa110c53b1f7a08842cb512b878e0fba39fc5370b42153c1f1873f0efd44a629d81fd0b31449e312847ea24b136427484c0a2470b3c04f8230a243168c0d9826504313f3604480871f99447e6358db9071636ea88ec7810dce07c288dce9d05153b2e30d8ecaa233083466b51178366155a88ac6771d91444e044808509a5444625190cca21f1d54225510d8106008400c8085022a059a884c2cd2211442e2d38658a213181c81f5107851a1c143d38628a20b020c00c80870046071c11951038aa244063be87029e770b2c79d50ff84fa0a3287ec60d0c551fde3b486b48fb31f640d881b70fc11f663ec81b30fed43ee044808307d943e624c8532a1ef0b343ff50f5884e1132875c089010a43aa879c0fb02c143c622690ef851a43b63828756a1d710ac26a50e98106021c11950e780620192872c6710ccd438e25590e18ce6433286fd015046543763ca877d0a9d436e11990d98032008c0e350d1a1a218aa79dc083010e3cea86bc089010e3f52869c60d21a53a7e74f87c0a1ab434414e4feb8e0a3faa869c29d0c52434634987a6a19f13a426150cb811202147cc48198062019c79b8790900f0b3418547ff810602140b247fb804202dc0928083010a432c86781370ff62054866864d02c91fee041808502ca008405b8125219e1fd43fd860d04fa03ec755880701720b3414682eb0ffe1bf438287070f4e0a7472882d3090a2062867c083010a0582866c6170c79432e0418085219304e40b05069a0d2112a863c5b50b9943162fd86290f3a430e3bc87730bae1542860c617095619dc31e4feb8f4e18aa40cc80b1fd6206285fc2550346078285ec24f1da942ee02680a0a17306a40d585f89fe30c7c7f850b78ac60dda85ac08107fe1cd2859c24702ee3c2a858c51b09e142be30786589c2b38541ca8e24a15b))) (q (q (ReplayFast.packedGroup 6 0x1bce0d882650de51d4697783332319113624381010d0e39f43a8844ca377137c08091ba8aab0ccc2aa534989be4b6a9a3d2291d4f3a9c94e44b5822212d422e53458dea1e029a1c5e1223527de26f84d913ed20ce0d988328eeb169c75146c18d821dd29a0ceb121020a3299fc1d30acd4cf609b8162a6770d4425953398ec21e3299bd10305154cd619992eea6670cfc4f0533180920452997c49115d14cb60c2884ea65717ec91852af830a4abc3245329867610642418ead23b51d863b0875123b54c9e0d882651b0d4c9602681668f6710643d94ecf80a63b3c1b2532384ca45e2990c4e109be27ba98fc4e124754c760a58162a1e31234878531b89ca199a98cc27d05392c260c282fe95ff2c2457f4e9189060cec20c844b07c61cf43a94b219d2218a23c6c4270f192bfe59084e109b22bfa590cb0109ba2c8298bc5d320d1408e81387050516176c2ea9022a19f109c867512da25a0a2a98ad315112941262f085d5209148f604e923ca62b121c2458af2a62729542418a3aa62309f4306829a9673137c26d8b38a61b4c345634a158c162852987c26505f548ae91589eb141a120c4ff522ba61e48ac24789e2a61f279c24489f8a61b123c55a4a45948a122451b4895913e221c2418894a49b137c9264ea189b63a82985c6090c1a182c52e51d58056007c29e91d4a613123c42e5307892a279a721c40b081a4aa26b7ce431c7e14846b74e438a3a146c6b54d6d9ada38f428f8e429cfb180473e50278f4e409a198c3310059474630291d0a26f3c1c89b5305883244da981c493091e3aac44447b389221eca259c111096611828bbd1770cb14c060d8828aa5df10a497752ffa4da0b4c8bb52fd8296131297dc1b125394b1e32092c6a55319ac95452678852499a58bcb170b9e176c88352f99e364bde72f879d0bbe463a8bec5d522f94bd692f862ea5e7440483d4b0b89c2136458552f1836e06d445b5267893a499a977c49d08b54bb65278ad505a62cfa975c1b7036a22f2921c09d06ba0fc2791c5fb1e452cee33d8530962f17ec9214b11962e13642708b10962f2c5c26e8b3a959f10642914abf957e2b0426e8ace957f13642708abe966f2c4c26e8b36a5d306dc45a52e78bf6408a946c05106cd490e94686870baa490a972c1b112494b8e8818290a5c312cc22e52df8856014c027845ea5bb0b4c8d6506b8c0241aa96dc99109b2264a96cc6010ee54b5e0db92bea5ab3a448214fb385a63eca969c5a30ee54b46887877ea59f06dc0da88ac9d0306dc74052cd82024a1a965c483067e112a964c77b0e354b1e2139068a58b0d048304a0389b6137c5014b0989b6138c26f8b08a1e3040487852c3813e40d2960d17d20f54afe0d88918a1df43bc22952bd836a22fa95dc4e30f294ae629b860b1cbd4ade13e86130bc5282e2428a0a9d770b4475d52b5836a22ca959c1b311954ac631f860925191ece0c287b2a55f1c7479950698bfe41a2956c1b72323464472852ab83620a42954c6150cc54a9e305862aa54b169c2e64f258bf63c92951c0df04f14a86242928ca53f06dc94ec27d051546ee8dd8648a53706dc14852978056007c94b52998d0e1dec8f1506ba0d6192294bc32f0642475294ac55f0b120d92949c4191c2548d624290f1a1e248d2831d06120c54a4620685cca51f16848f05233a4661142946c60120454a2e71e8e39070e38d273fce7f0aa1464613e9190a51318842fc5287a4be18a2942c089085e116c22e8321250704340165281a4fe2bc424a889aa4ff123c2498884a4fb18742fc503986ba40e293dc5fb0bfa284293cc66b246d49de1698f28a4eb095c0bd82f0a4e700a400f8114a473181404f82cf232a19442e59238a4e3009c72c4ec582023b1281ac485206a18ba937c2c9177149b630882d30cb140d63ce874f206949ae3388662a4d318842bc52678c2e11fa922d2450f8148d6314879d0dfe1d3c91a444d8bc21132932d1910c5d48ee31f923aa4c71e7431750478906411c92e52618dfa0a2a6f9cdef1ab6147c6f9525fa3421e7292ec4272249413e21391250c12413a92dc4350bf13a8621390211d42112a92cc2d12359495e830879ca4ab13a48d64e159c2a320a929c01f038d494633c8530a49f1794328524d890a114a925c271046941e630190788edf1dbc31747bb8f7618a2824d0490895492602983f0a48f0d541f84f299e523942922c79f1e35490e74e828ca48317ec2ff89fea47f09cc8fe523d86be0fc291dc7730f3a3c6a91cc55d046943b622990ed052148de30a8666a45f48bc28d8521176148d622692338bc20a32918c63f0c12408a791cf230c5d48be5d7851f189548b61618c10a457120c24289eaa41b188485c514589264512801c18120053bce0b98ef28dd705cc37547b781a61eda902c0d32409472e06a91caa3b303248ec516b81a645aa8a7c17d229d1cfe19e873ea16701648594f7b819e3dea858c3f921610a8606982a0a123060c84846a984721aa2345c0d30d151ec606887b09cf3020c73c4091807602428a5c175229544d63039134a16f101485b4fb9819a3ee2195c66f06553fa60668fe88f5b035c3d647ab81aa1eaa3d4c2450f511aee09486ba8f3300c43cc42ef8bf60bba0d2c1a5241948060299200a3f305f48fc4efb82fe3bea0f3c25d03cd48a6169865aa44f) (ReplayFast.packedGroup 6 0x81402683e501ba171c05083e720990f962ae8e83040a3b3430283e50cf217342d3850120ea41b41f390bb018a4fac2c9905124a214cc0ae815f09ca120425882c90dda3af43d989df1576241443e81b126b51ece43b88f504ca31d2376c2c91bb61bb43d982071b2231846c78d2f1a0a015c1fb80e51de51ece63a88788ddb35fc6ea8c731aae4874687450187ca19e42e68fbd1d06081402686051f3a4944209815f0ab2020c8b98259005641741b280970a02030a1f2c55d0ab23a0c10283331d9a022c37683b520da0c841f390bb01664f9416181e5167e23dc31f8eab07ca210449488d5120a242448886010b4a13843d943e59e361e7439d88eb11e2169427083e4a0074f5c46c46ed9d06400c1ad86ed040a42ec058855922e6009c7558124a007400c7de53a39b2a29b26edcddb1b16081c6f450038dda0b0c2ae85591d060ccc76690bf167e23d41029173004e0b0c76690bf167e23dc56d93a31f32402c0ac9002a747356c2d3904c9ab74e8c6ad5173a702413259fd3a918c245cc6bc46ed8dda020c0268559069e3ae2379cb1f15c2285c4998b3f0c021bca376ce830dda157456593e683e306c40f853e7a7ce4fa656d93bb952a4eec5524adb95b62a3c2478a72a7cf081473082ab27cd45fe317879d0e9e3af48bf8a8f23b62a628bfc4e922fe2a32376d3e90ab21bb42ce53eb816602c417853e9809a4fa41a680830c4a047c16493d9056d4c56312811f05924c529f4ce83040a013485d8365016600ac1018fbca7cf37c46c982071bc53eae0d888f488d3118c2348e7a9d073a0c0268fab01ba02841f38279049a3ef29c0c59d0b72080a997c983090a25fa7d5ce830c0a15647d5906d06420f9c85d80b522ae10ac85d80b3009a4cbc9c084d0a65f10ac041815d02b2054c328845d005a17149978598a7034f9c2cc938104054f9e2e2865102be11ac22e53e5809a020c75c53d985064f6275cc1211d7244d29f1c2a50bf14f864c289a9090626629e3c46f08ca17e2395c72b24a14e0623d90b89f5715742ac8e8301061814826859d0b8a16dc2dc93c720a6025c32880c302be42fc7d5850124a13eae0b58ecd03024eb408d8fab023a4e0444a53df935213a44d153dda48a25a29e3c203035200ac013804d21760d940588eab226a04929d4d3c727514f6e9ca8598a7b30a1401653d785a6239a9eac25d03c14f4e32b860f155d4e4e9c98a0ea7a3174c22553cf8c5249943d289ed0ee22b3a997c46f217138be30486290f361e9472a87712452219450e8a23143606142708e2ea62b1bb415b4e2f883214a2150cdc31c420a847174895a62a22549978b2aa79b054c26a46ed84ae1bb29e5c4df09c22a02714ce290caa382a150c56305414f263178ab2a78b18bc3d28771151613842919129883229fa741c04d272a0b3c29d904d0b3244a4836832103fe4f14741810d01e2058a9e3c1ef03d231aa9e2d06d012a0b3c026808322ae030c942815108b2058a9e1c15102c54f0647a8835092623c29dfc625086a0a142fc4b45968a195a9dec42f005a043422e53bb890629f256dc489090a29da561caff15862b6a9dcc4e524894ede16490af823e0b0a7d5cdf11a3a37046b38e2b1b26320c712812901aa147c7d5411b8592046c1614b45a4da288c2748a208cbb19748578b3d09d22d129daca9515120cec53e53b3938a270c19d89c0a7632a545528a9d09d24ce259acafd06762cd29d7d3af023a030a9d7c0e1028605829d6c11d09754c4e04f83eca61b449c31285f7056d2b2e08f84ba94934c4c5244ab7956e2aec565848315b52ade9868489090a2ada57acaf515fa2cd42418b4895eb2a5c244848515e94e8e9d19042a7571d3c56aca9f23b62a5a561cad51585356e53190430f3a1d3c8ed8a649a2338346f882f91acd31d66888d5b025231d29d4cdb122e631d2358c05b0d614e9e02881149b2b0b4c51442a19b2a32146e18e211c4e00d48b982a095ab2b542748ada9483293c5208a4914764ca452a53a58e161f029d1d3850f3a1d3c50f91db14414e8607680ef0bf14e7e72c8160a73b0af415b539b84fa288a9ccd29d14553a9e753926ca72f074c7475395859e18147ce4ac395862b54565932915754e4e9328b488dd7066437553919252074c5a2538f8c561e7437f929d14462884515904f143d29be5338a6514c6413c537538d887213429c5cf21051549169229198a7131ba43665387812a08c29c2c2d30f1d4b8e0db92e290b33aac42c538390be12544f15381a70212242468848a70325fc24a884ca6ff3f8423f42f3816602c4179537da61618a29bdc25105e54de616982faa6ef12dc82c537589fe44e29b9c4a506554ad60db92b4a6e3128482c52b3a56624fa9a2d34504314dbe2729250a6db0cfc88b536b867a445a334c5030cd14da63378530a6cf19ec18653658e720ee29b1c67b1d360c428bed17d0aa1151631085f90a87150c2a2535d8b464d729b0c74b0da94d4e2fe93528f7718243dd535f89be245297cc6090b4606dc97c535d8bfa06dc34385558ef63a74148828b01f6177c2aa845ea6b7018c6305359893641529abc6f10e313c6626f84e9219e3c6432d53559e5a10729a9c1b720454d4638f86a2a69f19b4332534d8cda45429a5c0fb257939f60db8e7ca5d306d497452bd893a415273ed2bd1291)) (q (ReplayFast.packedGroup 6 0x339c6ad896299cf252c9ec8ce69ab74514755884499cf44d44a5496fa61a3e8a423c96f12da22b44ba8419073a018c7558846934719340b4465d8cba268c5594abb829643ca50cc41909be3a441f185d91e0d268e08d8a1907da268c2ae83f09347286429d855f06be1974561811b076a0f1c1e08ce70c9a356c55d85cd0b72164c0b080fb1346285404493af09752ce66ea91191afd268e4cc89a91346261459c904695773bac9e485c7212e14542cc81610406009c08a90c9026e2aea6adc3c70a76157c199814b27611e361e3853b0b321e341268eeb19db49c41014ce7878e05940b480eb21a928662bd853b0cba2b0c08d91a9143203ec66e81af1a3a013c9ad8f41079a16642d385b919ce40c427293d30f7e1bfc14889ce99bb14ec66e8f12943346a432e8ac30236286468e81690c9a490459e85cd0b72164c0b08ce781123b3c52793e700ee339c4b490af1bc637c41048cec99cf051c4b493b51bba339c1048dea99c7381470b86551c3128668d4853b02363c4c2af8ad50112011c0b4864d2482286459e4cdd8abe014456a4cd18112415a56acf892529285650a8dd919c6082c6c44a15942a081c1068cdc942b33441048d8092970b4c4a548d991d6138c476465d823623641f688d90c5e1e743a7811b078e19741f8833315a9197632e864d0af641d446c83c71586493408d85cd0b4e3af41f884e5142929be26f8528942b0ccc6ad917f084a21f23c6c64d0b9919762bd88d9078e2b0c317879d0a76046c3028f9d0b320fc491e833327560f1c85f83c502ca02241da814b14de1e3432e93d92629236646c802b003e4a5c0e08f1291b3181446c904d1f3a088478948d98c5e1e7437f857b0a76493408d860521562cd446c93e5035e4fb432685cd0b722a2c9cc93ef27e24e4c50a84e520614fc613d9132a7df02249f38a4f023e01da9f6cf9d02d216640278f40a7cb2cd4044853b0236157c94a804700a205a4714c64d143317342dc8a4f02c123668558b351586493408d8e290c9a4f942e685a70b723af42729031035e02249f38a4f00ba01dc08f862f0f3639543d18f1f143249b446c93ad129528664df919114314f9e0228a4ea7cb193459a80890a76157c94a80470b9a169c2dc8ebd09ca40c4527c151149d38a629d811b0c0a3e742cc8e291e824f6e02781689c53046c2af929500a205a2150c11f05862cfc1508e2911e223a420c88eaa15703042db853b0b3242ac94a801d04054f5e05780b904f14ea69d482b6a73327444b588f703624e629e7d3d922654e360a9938ca26710c489944d39f36134a976c0c125d949368d4811b07e20ccc1f683c7249a4aae31793ab0f3949368d4811b158614ec9e483ed07e20ccc1e383b51dd6410c3ce86ff0e9e171c2cc82030f1a009c72c816101f64aac8ed924d15314aae47692ab13894f2612682530b3146a629d91a91e264a5c2e392950b3200746f4c24d04052cf69419241166a3c4a592cced041a37c2587cde919ca08346c54a4f81c2030a491caef167a248c5928b0f149e0cec0e98dc6a75b09940fa4eeb817a3baa84bd3eb212d4ea608f82c8a6b73d0472b530d8a76157c2e3904d0b320c8412683d125db02d413c4fb9807a3ee2941cd1d166a49062db9291209948760bc91d581e204928d4d0ad0a76466e2e38598a24f05ec72c50d582f2396280fc027203d415e190802c9f470c8494883d09f130c842af4f139e26413278cc2a906193c4e29d93811da3007401592949d0703041014e578a7616642ce85b7166b4a5c1e84b2b84e608d258acb35163d2bce5958b1506762bca08dcac3023538b63a78a97153e29fc7688a8a958719ec166919a87cb0cb41e8411b82360f94716804b1e862b0c0cf8ddb038128562709265142a4f3a716c0830abe38ae2f9853d0a7e117c08992829bb714ec9ed4ac387ca046c302855b0852116c522c46f0bf111a623484d0920b2914247890494832b0c57f92ed05a629542748a408e031c041454d67890214ca08dc11b0e5719e43954d578c0249026a4d3b520d1350609f82c89a5f096c0f04d2d88f61342688cd4105f234b2488c40f0705046e08d891107ca181429d855f1a3a012c0e08f430b321714328815d2062131c23d8e7a95970ed41f4489595b62252484c61120ad046e688891107ca15ec302853b0abe012c68e83b520ea34bc04b83c10235197678d87a70e3a1e743af8b450cba4c3c46c88f111de3c64476478d92c62584827895e8cbb0b4c32a8a21143e1e34511411b809606bc766808303823d0c2cc85a70b8a16e42e38651018605740af811b05a219745378a6c8cbb2424177865d0f7e1f1c37f875f0e3a2b2c14585e1153a44945524acb928e4c3c46a490995ea4f243d3871d05f623dc132896a8237169c0cd811b05864eb4484814915ea22545a28ab682373e24565811b261934be05080b507a1347629d904d0b3a06749c04d1192220f948ea4d0f879e41325a2c6091e36395c5a24c75a3523152488c53b122131ce08c802c9577383471586551c5928ee23e85f8946b4a74789905693bf030c285c50b12530544268491187ca157c11193da921334746a48c831be237046b38d111f45241651a8a37090a28ea43ecacb224d210630490d520851ece47f84e911f90f962bd83e48ddb188c9ec85f88a0300cc03343e59d06) (ReplayFast.packedGroup 6 0x19721a7c60500c20b3c08d84530462414411a90bf08ae2b0c1a79395215e15743c6811f0ec22c7c5a48afd162a4a4a3b0c2ed0ec11e368fc81648ec30b0c5208ce31246383c2748af288a71b94229836088af115c08d86f387e21b962ae86e488a7114c03046e580c20b3c08d839c88af018408d82cf15860e742298231010e15740de81bf035e181482886510b8a413432e8adb08ad19766878c7288af42bc08f862f0f3a2bfc7168609076a0bb49c7816523f24ecc67144538436376a1cec2350c0a3f7a1b0c53b0abd0d3e9ca904c866b1d8492e40618af6018205fc4931601018605f86791ace018216bc5b92792173216ac4e50a5d0a8627a9030817f02fc08d8abf017e01849dd848115b608861ad8ffa817f018405f8af515664c0c55340bf80c2120405f822120ee4fa2110c0bf1586018424086050a760884875842b20ca0d3c1b08111059201dc150815b09aa13441da907509ca0b5453693cf05da36547038c791abe04bc1c8888685ab01dc164853b0666181478d9245235a4f3c3d385a70e3a166485f82d504c20b5c16982ff1446061443242d79e361e746bf8958854302fc110836100c212048328111069e43ac29d811b0542059216ac55d167e4f02150ceb92439088629d80bf1586046c30291a91d9e33747898ed121960f3456a80471c5241d421881671f3a47e42cc887d217e3a54150921c817f02fc29d8a4f0abd02fe5618061017e193424086050a76395c52790bf261a25bc59e904d22e60d842d38d0520aa491422b811121720b2403b8625167e2d143d940bf9586046c302853b1cae293c32885c5209a02fc59a8ed11d05018616a8061023608841f883ed06660f1c9558ab2844301841108ac323520cd416b8b14866b0e7476782d715c226cc49982651bd60cd46fe439d85ae2b844d98933142e09940d88d831b120cd625282c885af25ac6ab8a8b13a22a5c47b85a509c60e72030c06105ab088433c90f880c314ec08d86e50abe0fc411081af1aae145c5618a4f08a64ed432e86f327663c6c3d3871d0f463c7c304928724ca0b5401f828104fe48c42d28a8111d6200c5388801020209949878f33066a1a0c0fa82d70da201840c546f38de63754918465d92be257419d895a88a7355c33c84531aae317a229c51708a619744238b1105ab191c78d87a70e3a1e8c78f879d0dfe1bc430492870516236413f82651e664c3c10c81f5042605bc16a88588dcb0884561811b06661b941af83ed076a0f1c3c68969139e2a5454e88f509b63a840d88abb21d91e3633c8ccb0f1a1732665c5a726de3af23c6c3ed0c0a414429d86792792171c2cc878d0a66080c0b0802723711b9619982210a7619e4561811b23523b3c59e8cdd1e262b540238d570cf21b9462fc969139e18fc54a8a8911ea169427181b10d0e4d0c6a446e58a2e410c3ce87a70de21c74229865d108e1b94588c9c509c6270a372c64711b20994799930f03621b9466582131a06317c0b782d50332216606481fb02524e240c54847a46216944e185a520861e7437f8a811c2e4124145465d8cba1bce53184e314c11976821879d0dfe48c42d28abd13aa23e4824930088a7410c3ce874f12be25742718453126e040442284a508d313d4297439d8362408a110c11b073a0fc432e853b073a157c80f860508d219341108d8101124a5c21592df005a117c73d815b1a5911a629d8847073b11a432e833306b61bcc559839d15162a9c42c83b5206613949e248598c5e1e7439d85a509c244a41f1439d9366263c4d588bf130e18bc20c87a30e660e7403188588de72b0c32e846906b6395c58881f71b2e377437989b29bbb17ec317879f12d61a1c2d28a8a9b2f190454f4ce7869e10b422f44698af611a2592cb25153213745424b2589b2138454146a98b661662234c65d02362afc29d865d0236181423486a9158629b4673904d1a3a171c5528b2512d134165368aa5164a4f7c9ee4ce786660ed44b48aa50c7e29f44e78a89083218042d284e1226d2c9653e88f5139e2a2420c9326817f0d8405f864d1bb91aa632e811b0d522afe1ad83f08d5314ec32e811b0c0a1aa42344a4f9a3a395c59a819d1d05211e2af865d0c0a339a354cac30cba14ec55f86a91f7a41348b990bf0b4e06a475e84e520664c545a246a99586046c32e8847157e0d84592864d1bba0f34215808906c20d3c29d8ac3023618142ae8d970b32169c2e385b91d7a28542728459271a13446f18cd1149e064c03b8147167233346828d830d5235426cbc0890b26365c6f1ce171bc6272470cc1b111e1385e4e181b111d5378e2fd8de29b2f3aac9e782c905da38bc6cb86551b15378e2d2931e9bbb4d6c4b74b259586046c32e88470c0a19442ae85cb1bba05a422c811105922c926eec16908b204441648d92817f02fc72b4abf8666046c561865d108e410c3ce879f0bf618fc6bf83b5209a169c75e84e520662afc3438dd58b4a29826bfc73b14c2299c52f84e1260902fe59a80c1017e080c0138e5902c9211e29d8605108e11a62af8d7f0c9a360421592df08be116c0e0815b08d1360672b90ad250535fe7ce85991e82356e089816899cf19442e285991e82044c1824847a0861e8c3998333108e0d841a78d5b0a763ef482680870b4e339c3c74d5ba0861e8c3998333108e0d841a7853b0112)))) (q (q (q (ReplayFast.packedGroup 6 0x52416185e50c9617a40d6830d134a3bec23f8e9b0a0e396277dc4791df526962f285e904d6396428384cf081211fa0d6c1af02f209f430182c309021794327864b0bd20c040d6847f1df608b44d290171d813bee302916b09f9269632787b3212a08b227ed2f125ca26920d6c30105a206bc0bc80f10ff6179c2f5864f0c06181c2728479229e471c11682f51df602cc11b825f035a13f402690bb005a0d1c6bf8af489fb2eac5eb8c3316be30a4067839103d619fa27ac0f10c9614bc27e84f5224d45ce08f84448237046c44e44fd8c96193c30182c3061a04743fd852f09fa3a6a0c4cb55174606245dd411b8c06046c2428a28a1d7177c145411b8902192c299811a851307b433f411b887a111c30286030c0e046c5288a550512160c529489d888a227408f8607143d227630389c5113a43aa739c5211745227613e8481088a03ec11882930c060524161860d0c561e743cd86ff0e0e0a74168929d1b2a226644e86050c0e2264459489d8c0a181c96b44c38d261e22118c4450462111c8b983af02763012118c44522fa130c118889d088a148409d8c0c846311148be823102762ee2118c2310c0a01140e3819d038645ec8bf42318c0a01140e3819d0386193c7668e73046145fe2228127070a0ebc09d8c05181a301c29083f7092e459477b8758a2fb04ec5d4517b8c9e0ea49138ecd046145ce07d864f1d9a05a244cc1b51329111644c8444a0c306cc49f489d8c0a181c5948917036a27e244cc12d025603ec327889902d1226e1648ba891333c545a94445888a180c43b444590b61114303886c888b12244348445098610f422382890b062272261c48121a9111624080fb0c0a193c3038893087a1114242889b0656228c78d879d0ebe418427284f511324c7426150618c9614aa7adcf5b1a5925be2d19060851314dc305862b12de1e7414487790aa5076611d81d8a2d712049178bad0a3a1484622515f87ce0daa80dc0cd1a5a0f6480d513787422d7a894c3a1180944660698932a197009486550f98a224562879c6050c0e3d22875c6030c0e2a5286ac64b0a652276242848d1139432e3028607003202241f6836aa1930d8c5af4d03807e340a862c613267d3c8679081f0a187181c73350b984b64532830c1b71bc53eb683090409d13319c1c88da6913f00747d6483d9d1241523e9c57b113620f42c0889f0fa62184855c1b51bc51f4e2bd889b0fa6168c2d08851111a17047e5866d22723b2c1e081831ee61732333c61d0a26199a831c33b09c6168483150978826102c809507788620f9282bc51f031941263038650a08f13a48cc465d8072032404685a523890106020865ca05f259449b81b51155407e82e84991d13014422d46a98a821aa2065c20d01963a227efc6f904cd3f2e2d990129f63193c0b1467f880a19fa7d1c16f01ae1ada45ec92f11aa06dc45e4f89836206cc50849559f1226ec0d889549f1306d40d989349d4300d47504f57806a019a7a0c2cd02c93c4e85c82029e0f102c26591549da3102c8aa4ecf83463e3a75ed0b91d293ae62b685f89d4307bc0324e9f848e1cd2748c03100cd3a0e33e90f89cf3006c73c4cbd80fe01f465e4e7980520d9a392c7250d5519d633a85329caf035c7d84d6d9ade35b2717c1a304aa077a5a5c04302292cb65a08b2d090a2d2a716c38d1f9538a620383fb0a45385e02c829e9c1f0f1c26a4deb84ba07926f1cde30ba245f26f1d2f70c553776068917b00d1376e1fa841e8393014c0e449a98bfa43142e885cf1cfd215e20583d0909b376c42884851099121e4cc89a9090e215a6edc493091a264a6eac42f08b516de94885b70b2d1f0e3c387c29b2f0f3c2674d95859609cc9b34d818a12402a51ac611146935fe3088e9f0cb5357e02b8f569a9315d47f84d2d87fa0c641b94d0f81ca05b40a741ab840606ac2cb4d058a3a05c47bd4d03862a0e24671c4470689337629d859899973aec2e64c738b6a166262fc2e1058906260b7818896930b4498d4b4581a201a259ec4e10b424b9a59ac4df24692c7e27087728a4f1e9c38e87a50ee2061c2938b1581b20bfa588c3b50b2d2bfe08892e08313033c0c48f0f00cd2bf693693a51d1d2bce1d5845e8d031a040344ae1824e0b122e4c64d0b9208d256ac57727a91a260ca868924052afe01c91ca95770fdc8b54a4f813e0fba524c1831cf10246065809090fb19ac43e4a458c7e365a520c60124f5285e196915e92df17f48ee47b98ac61ee48b04933872a00dc0334923808a3ad2482c5fd25a51f1629187c51d5123662fe90c284d709c413580c289ff19bc27f853089bb1374343487d8c2a198c12f923690cb010c039485980a20d92423c5050a6116f62de902e85c70b9417180c28fff13a432d47b3812a492a3c6c04700ed1d862cc8e610af11bce041808907dd1b96042808909a91b1604b83ec8cbb036c05045c589b64b1a22bc6c50d310e760c182f0869f133c26a900d02fa030a08dc9051491018608d8061059e0d3c3728361037a06fc30287ff073a10bc22f810d005a19442e2812302ca343c72c439d80c20b3c3728361037a0d3c3ff81bf0c0a10bc22f845b021a00b4143853d14890d3e2bd834f00c20b3c08d839d08a705a40b280eb21310d3e08d86f30c0a046c03082cf08a608d40df8231033a021c328834f0b8a) (ReplayFast.packedGroup 6 0x2e1a3c8c1371135105620a8b750f22034c20a864f000a00d43018273040a049c164889b011a1a9c784869b00d207ac5e985c722fa15d460a8561180e0fec1bb47918c0609cc3c88127059230323c8c415040a1e645c244158c9e00140d782330c0a180c10283850b8e16342b08415170a311c3c88bdd1c5e0aac6064791818e00d40f58e8722c510563018605070a16342e3864f000a06bc119827301a60e641c78b79082a1e4409382c9182211b460347918c0618142c68f4d0f2215d471782ab180d1e463018bd31a822f8220ac38f07320e541c286050c0e081434b86990ec61a943c883d3083210541ec8363185630bc61484091cda119c86d84bd186205ac2774b798ac2226c5c58b81024e15d45bc81eb1e9a3b948b14b7b80a60daa5bac2050f31226e30182c916f92066301926e8f6b0c5c13644c38452107a136c3d51bb608a63a18737077100161368273000a033c0638ba31e562dd2002c6050c06466c00283850b8e16343da8229177e2f1487984c28f6b0e1402b86050c0e081440c8bbf178a2f3c1b18399071e0f4c5e48bc108ce15d47b08bcd176609245bb802f0f6a05c45d148198bce086c2cc4005a3363ec4302860704da09cc1028005178a30b45d68f2b0436014c8ee8b8521be461c40c4005a3363ec41398205000a2e6c44d8bab245a2dfa44dc21b21be1814301860704e60814029836b07a62dec5ba889b10312dee3028053038e066c10d8fb104e64774302860721be0dac1e9864f0c0609cc10281650f322dec5bc8b890e8a3c445be85c71ec20b0c5c58b8105261ea25c4c7ad083e2e241f9817d21b52e6e5bb92310f3100168cd86050c0e08a45df804d000a0c848af4005a33608a45df821f176a01fc1398ba32462015c7d886050c0e17a45e183f5239e019c0028033171e4e9c0ac809f17361354779836302da2eec9bb92350d961adc0a78245097e2f3c9038bcca46b0fd43a5920507562f228e7c3f50c0a181c350874b240a107c5e483d307560d8a8cdd1cf043e179c8cd52318c0648c28e7c20504e609b48e7803706663ec432783f1246a2e145bb83950436477486f80670d421d2c3d68b89246e104c6ed8b8307a2132c0b24ddb87aa376a91bc5e70b3148d67d886050c0609cc1029235070a0e542c68bc504361aa291ac0370c0648b45e290010d4e1a6c0339231824e49ba916c79923bb181c09381292132470a8e7c0370c062e8c5d68f2b072a2dd480086a70d36019c44dc1271135436e302864f04ea3dcc7bb808321b53ec607480f11f61472e301922ca387180c1648b909fcb034c7f251b982362e428d4cb6702362d428ccc60305862d6a8c7c6d3239d45fe796841ea2fb42fc85e8232a2f7180c1648b5aa1bf00ac00f90dea1e70134879517387da0c841b45045884e4114260514f85a6288a89bc515016e030a7f5c2d314353f1646292cf12013ef62d282169f6b18fc53f4fa381be051c03c4f3781be01e20e4c3690056072277dc01d00560da2379c429251112b6256905889a70d6c37940bb8106021c7e240b7817602dc044808509a530ce7848d2c817302e405b90f705d52ff604480870b392fb622c8368974f1cc47d14ba186320ff41bc4a11836a497c78d4a0d859a4742504c35b2386414a4d2c6472155227604380891f7914fe29f81bd20a51fee2848f6c8d7742fc8f7859889eb3cdc3c844c3871e2f02222c3c10b2d0dee3bc8231a31e177c2a941ad81a603445fe418988f20eca0a4c60d1fd64a7208dc4810c9614cc222811f0902111407d82310ff6180c0a482c3113a046c0c48a090c0e48ac22386050c9e130c89b81ad02d23ec483f809b119e05e40f7837d06f609ac1b58bf68987120422280fb04621fec30181490586227408d8189141217942f484c3090a047423f84f51b2a481c91f44c38902180c08d8607245608c422280fb0ff60524161889d031228241c28a0d11aa130c08c811d03de1aec2908273174d1aee30182c3175a2ff435d89a51741282630286031412121450888d50366251a504c6050a0f233c50481b31285062608d889d088e11142408231024e18143018607023e06240e18b5517462efc01980cf21aa48ac1c283a100ce2f045e286970d4214841fb8ef70e9628345048377251e38b20c4c4810c9614cc0c4419180a63ed41b441898902111407d8231029222740938191031113d62728603141a193c32585070a1209ac50792590619130e5a9852116c9062622387fb0c060b0c07d86050c9e181c0b48fb120fe025404d818900662d7c5aa8fb506d50646301811b0c0e48ac22280fb090208c40a482c305ee227422381270c9e44dc019819102d10a262b484c3053106b623c916a83231814303907f013611e41bd836b0511046e44e84470902111407d82310292049c302864f0c06181c081917305861fec08d82f702d23ec427a81ad032241fc04a809b031211e4144831f06d50a263028bbf18622eac5af8229038e05c45fb819b1e7a07b45eb4189890218142f2864f0c9617a423f8189177e2eac5af8c291e8608a40e380cf17da0c345fb819b072208e47e78bd7051230ca0c4c2f70c0a193c303836b06c600ac1c281c703120c048e3822c8323181430381c316aa2e8c5df80cf009a2f147b08521178206443698aba835b12047d8817901e2193c0b487fb0c06)) (q (ReplayFast.packedGroup 6 0xa400d83bd07760c6418b83d3195a32ac1d08366863b0fcc2088413081a32b465a8caf02e712fc18c83bc802b00540b9811901e2326c0ef8ca101e603d414a805916e211ec2fc8591063905ce00a811901e2326c0ef8ca101e603d414a81730d92038c65a85e3229632ba2f1cc9b00b2164c18ec6eb19450a565b88295196a100c1ff8cad195e0c6e2c78a3a852f0fdc6584173823203c464d817303be328402c807d1f1e45f47c2429599620fdc8c341dd87f232c200ac015023347ec6584015996e03c464d817303be328402c807d1f1e2dbc5b991f124961ad47c28f0b1dbe1d9c7848119216232b42b18c2b216e0de46558385002a0c7418d86dd03ba0a5c14a878d194e178c627879b0722018c3148cb30c762292858c0f1193605cc23c846d196a32cc32a90b1196147c631080f501e62dc42a085f8a30f11e465641df9f16077a75ccb710c423ae20efc02703bd3e3e8f88237004e077c8f88f8f196e092c8c34147871e051c6274f8fa3e208dc0138f8ea3e3328411d8ca52372008411b91f1048e32a406182411946092465b802716e23a542c88271277e0baa8f8cca10482328c1238ca9049232dc11b91b916e247c417a82850b220ad492d51f18492170c65b4435846e0fe427291b916e247dc1548ef1193603cc21a846d08de32b42fc838f23e232bc25f8d2d0e5a1d9c279865305e947c6154823724be329418091f10b1e4aa4163525f847e08e465b859319454976053817706ea0aa465452598e963ec24bac40923ba25d46274d5982ea05dc64d8ca912ea049c6ac4975806e146c4ba523180ae146c1fc91fb0e6a1d043d7923107a639b425e80ac8f33069c0d1859884530fec657879924620c5c114524d82e239ba925c3fb196149061fd824b1e1548f6654816f193948de0f68b44a46b10741e983771cd948c68fd8caf0f320fd420e4377897a13ba008cca1032a32b48b086e11e221cc420282490ac60164615837906ee32ac0088047246232d4658838d21bd48c664e81711e16031403a522d819e04bc03351fb81ae32728eecff11955473e1c38fc8a38f04ec03c51c381aa3272750c0d11d413b5e1558ed6a37305e40b043b987ea0c5c1dc51b3993a035c1d883af196632ac0fc916587ee1d147849164a3370ca41c15187856632a2133c239040e099a8beccb107ee0fe47438caca2d305c464e4e6f87f239ba693c045193e07a46938ca4988f0ea46235085875215d484283828033006404480af195e01d465883a9186632b28b1c0df0185457e0b7823d0e69436e03f82431e15422665382ab19413b3e19190889867051c06b805b07ea020486d8ca51d9e30cc3a28f0b02e232d40fc90df88d632ca86dc0d707ea39c485390df027a436a879c5c7196d437e73890a701ae0fd48f290db996638b461987449d9f08dc11c823b047e328c6508ecf196d051e1c38cab008e0e346598385028e01da85cc23b07ee016c06c80b50826103465a8caf010232740b88f0b1e1234b41c3838d195632cc0a391e6a12332940f780d9047e42fc1338207194542061808ca6a0230fec65b500f9ee23ddc6508c9319453f6606980689f630364211478b8f5232840cd878b1e123dfc2b081e31f170aac6534f7f871e3dbe20283768ddf3e2c03a4245848a1bba7a6c07f23653cae0f48bb5993e32c43d4c563080a03647728c4f194e2ed46598c9d03f20e343d48744828f051c6534ee581b209240f6867f871e19fa743c479196935668fb8ca68f730dd465347a99e120dda1bacc9d02da05c40b78c9b196a32a490e8127027604fc23c8c4f196632b41c883751e121a6c8b4437588e611ec5b886f906ea42e4650437588f2471c6518cad243a04ec627813f19660e440938375196e3dfc17b8301194a07b4134437586ea42dc004900e86eb10142b1819900fe092402c8b710f720dd40f681eb0e5e3c243988ca5193e3b7c35087a90526376c7858d59024e40440338c9d195600bc0b6817102de326c65a8ca9010a03c423d8473060239ec84883230059376e0678c9c9ab348746a0cc9b02da3272649cd270752324c6564d2781be311e6238078992739c465580df00fe092402c8563080a0c5464e8ca71fb204ec6548079070a0dd45d38cb0988f04ec6534c2b8ac60c542028378976b051c7454bad874247ea5d5c2cf012a05a25cdd30f21024c025c5cb8b19260e3c7244b8b870e0e2c64c4b898b4616844c74b8785f235625c2ca6917030b4c5124b7f94d60b4c513494b92b2252c4b545778aee37aa5bcd3a315652dd67288a5a936714dc2b4497b936626ac242899a92eb0fe47f2484d92e225d4242897a890f2134243489b8cda199a3ccc7991a4e0f6c658479987c20f54657479181a63dbc6ed4415a3723042002c41504e600148bd811f2331105613a82731e5e10543cc813b172209cc13a8f2f082a1e6409d87908f33180c16491c30f23046c60844158c9e04f478a816883f30fdc290838d084500161398603276e00143258533000a192c2358530800b10540028fb10c06181c1398ba9019e07e499891c30252046c60884bb070a30347ab86a10e961eb42358c1283f32ea40678005082a087c5f38197024e171c6068c1503f21a5c7ab8933070a0e3c3c88c0483f3091410286e903f11e468798c06882b09cc20a8b7d113604fc3c88b710236) (ReplayFast.packedGroup 6 0x32bc7af8f090e8a05cc65180871ee232842e3841f196e429c12482f3240207ac64f4173995a086c00c8c4f1962089c6578f5f0e5e3b7c1fb91fb02e6328412091490d160c0e14987b882e707dc1138197237247bc0b9859e844f065c8dc80891ee232846568e9b0032313c2e38cb71962092417981eb193e172c5b8824d0ca2089c66e81c2849b09348ba42f38032313c8fd867e832f2dc40cb82f325d9065e102821b07e62dc42e38cb70b96194410e82271946327c0cb824485e70c0c6534229871e3f6210dccb10452171c65b82f31942158c6568561063a41d465784010102092400c8c4f00ae003c8dc91fb0b5e09347bb8279081e086c65a8c9f03d6065401a91691e163b6c7888f6303ad16c61cc851b1fc63f622d7c5c7196e0bcc6508563195a158418e90750b3511be20083950f690c761798ca10b8e32dc12491b9196211bc7bb8479194632d403f840484530bcc65085612372171c1378cb7196209242b18cad063a0e141d283a1196632ac23780c3011208a42908c9c88df103c2048cb5195e0204202431da3f646e49258019189e015c18e9075081e32bc65a8081210232a432a81770d6e1c542d74405874232ac1d28cb3070a00646278d5924610eee7ad8068863b030c012838285e7158414b418d9d8e07820a3c23f1e1500666588c9d001e46e400c817102da32d464d8479195a30cc8d38cae803332748dc8147194a037c00c82f3063a063465b8cb50816403a179cc9d195e30cc1798cac831b13940a38ca51ce232ac0c683bb075211b49138327196614b48428393120e349c65043bb87f2051c6528e71195606348fd8cad070e0c543938372863b1034129916285e7051c65280df188d051e00791b916e2051c6568ca7075204ec8e3812500ee02d423a82a5003e3a120a3c1471956011c1d78ca7027601da0c6cc9d0a3e148486f8cb4828f0fdc64e91fb070e0c540c6846b196a147c0a3418d862a0e1c64e83f723f632cc2908147994e3274007813b1de232a41b982f90e5a1b4c0c64011995a32840a38c9f063a32dc7728c4f236600420a3c23b00b647ec1f987a9196e10342098caf196a020418c814705e50c7611d840d195e104c65a8147010247ec1f990b9189e00d48b48d5e863732dc2068caf082632d40a383190102016c8fd83f30346328c11c82f3a2d21a1215ac7990d650a5e7c59210852b00d49168c9c800f07b411d91c3001e46e434d8f1100d63d8c00341dfa386108a0edc2ab241505d609f812508ca11bc9f1417384ba15c40114119863e2eb2010c1712169005618c8378800f07b491b800703ad003e7c780e316e203c407980f5193601f40078015004232dc129825d194a32848e18059023232b423c8cb5063632bc8a583ff1de904660078021196e09746508253194a3e3c02c91c3002a03c464d807d02320a5c3574119801e008465b82591946097408c402182e6003c0108ca5049e328402c80f119360934651801500fa3e3c92586af1926376c6274173801e0084652824d1946093c08ccca103323e3c78081fa804300846508ca701e603d401382ab1d72078a010c00f0166006c01081ed1e56313c7c08cac8043470c00a800f018203c464d807d1f1e00a40108cb5080e04646278173195a05d42b083a9070505d664e805923861ad437d8f4d1946095c3d58ca882e7470c2b191671769046600a805901e2326c03e8f8f1e163c2435a8edf023232b42b1916f22c1046600a80f1193601f47c7800f018203d4079802916e204641c28e8482333dd46af8561006e4772010d24b00b2470c00a800f01e2326c03e8f8f0d6a1bec76f802119521eac64e402184ae328c0cc9161230d00560788d40801f32740ba8cb7249603c464d816d001e05d465b80212372046406180c503be328402c807d1f1e1ad43b480150b61003e0078cad023203c464d807d1f1e00a42b0838308da11e41c28ff1075232cc65a8cab196248c4627401581e2326c0b6807d1f1e00848dc8119018603140ef8ca100b21adc3a5800f195a00a432980150ac20e0c23c8385196a1eb4658401583be32840788c9b00fa3e3c01091b90232030c0628173002a076c654400f82ea32dc0b980212372046406180c503be32840788c9b00fa3e3c2b18405193a05b4007917082eb46e400a8ca902ea048417a41db9ece076a0bac0212372046406180c5002a32a40ef8ca100b203c464d807d01ea03cc7c78b710ca6197c33085f9196a05d42c78caf07fe12fc7c2876709e505ce01091b90232030c06280151952077c650805901e2326c03e80f501e63e3c0148b7102e632b4742838507420ea41d28cab1962313c659803703da329c65282a906020bcc64e816d245a48c434b8cb50e6a19848084173802a32a40ef8ca102e60c7465b417381e203cc07a8119004246e40618b7103be328414a80c5002a32a402c8c9b00fa3e3c15a85f90776198465a81750d6e1ce40b9858f195d0eee8dc82f50552329a15ac65f056a0bd218ecf2b194e3f5c652411982320fcc00a8ca91f1e0c74653837585520dd218ec3f303be328402c80f1193601f47c786b50d6e1da439c831d196e0eec20485e2877703c464d807d1f1e0fcc0ef8ca100b21adc39c831d195e32dc1f9807d1f1e016435b87390d6a1da482683bb097e32d420785e3995a158c2d643bb87e6))) (q (q (ReplayFast.packedGroup 6 0x3d0417844eb8256395a20bc48f082e13ac96a465f85c6226c2de45e38ae237aa2d7c60b1d7d167e028927306d115b60458209167115ae1a089e289f716d490a44f194ee061452f446f872e3414787922c886b04ac72b8ee31f4910461ff909a881308a41fb9182880b1a1c2eb854e880319cc76443758596412218ec5b5063718749a742338b3a08cc2069156861313ec49443038056080c12c91f485e706d41228290856b0f1c7ea42b18a92066a14bc04500ed0a569a28550851f1de437f828f0aa109e63008e6a84e3281446689412426281a133c5b91f8d09761a091e284a7175c72f424d859e058a122d1010aa50906445888d090a2242113c67d100d086e139830883bf2e2c1ca8c9683bb127c82a41db81aa1bda0ebc2d3261d0746199919483370f1c2ce4197813a0d741f7414787f205dc39a40a9a31609e2034c0d5028d008e166830c8033010c7fa401181ae3fba007c04d19a1001e00380c50032313c02b800f237232c464e80111dee45f40118f69025e3e2c6538cb319420aa42368ca9195a05bc123838f2411008e0cb8ca1015245f40088007193a031400c8c4f00ae329c1548ca902de091c39a807f1946065c6508019189e066c0f58c9f000e008c64e8cb1018a480465589330b8e1a8465b874b249601a49028cb28337066c17b81971942004477c80a905263b746518763000e008c64e8cb1018a006462790ad193e3fdc901917d014e09246548cb727d619843298cb5039f147c278419b832e32840088ef901520a4c76e8ca3023e18940038023193a32c40598019189e2dc441b82711bd23c4c0c9846503ae32cc05387b6832f3e2c054c023032e328414b86210151065e0038c9d032e32b423c8cb502e232c41fc846d1966148400c8c4f073214b400880c500ae066c0e8837f120e28dc41181ce83a3249c5298811039f073c39a419b800e32746588197195a11b4659852108f214b465a8011018a006462780570ac225d4657802103a20754470419780223bdc0118cb10032313c1c790b721e502a60088ef7000e008c65880b30032313c5b882970ac2453423a8cad22fa3d62008c02316e2004465082970c4202a465984651d8e3c9c00890888153001c00c8c4f0046004465082970c421a5c64e8cb1018a02bc0078b71073204bc14a8933193e32ac78e819b05623b3a008c7590e821a5c0038023193a32c40628019189e00440f58c9f194e01a46598399025e14849168933092e00bc655843b240215746518f61048232b41fb86b106ea48f2034cc9d19620064627846d08d632b465a838f0f5900460038c9d1962031400c8c4f00d232cc236846b195a32d41c783f702e201ac0088127048e329c21a8ca880d30e64097806a8047006407080068023001c0628019189e015c658838f1f52000c1144007996201a40088cad004632840548019189e11b423c8cb3196a0e6428d80070e8a077a034c011195a11e40ee8cb4802332c41b780a90046328400c8c4f03da46e47728011196e01a46518087243d05ce02b8fa880d3008c650819900fe0fdc00c8c4f071e02a411d81ed2386015c7d483f70032313c1c780a90046328411d81ed00d2075c3708ef90d2e48dc0048ffc80d302a40118ca10476470c18140238152470c00c8c4f004608dc12e8255196e328c65883fb02e632b41c78069193e1e2c0cb85610b59065e00c8c4f0152470c0118255194632c40b98cad071e01a40ed8c9e82e705cc658802304ba32dc06080a9238600646278d490aea32ac83a846f195d05ce011825d196e02a46588255194601fc11b91c30032313c1c28069193e05cc0cb82271959065e0cb856103b73e2c9054197832e086a0b9c0a9004608dc12a8ca3196201fc1138cad02e6076a113c4051d0d076e00c8c4f0152329c8e1802304aa328c1c28069193e0dbc1d981db001e46e45b8856d02e901a601a81ef00d21a7c37d826682e7006462781ef193e066c8454023996202a400c8c4f02e632b401185610ae232dc11f8197043607bc64f8ed7194d086e8e18019189e08a40178009006e00d43c98cab193e1cbc2ae819b0df61c440e241978032313c34b8ef71efd008e0b98cad0152098400c8c4f23723b5464f803503de08a434f86fb2122078418d802282e70ad42ba91b90822008a054cca502e602a46508575052d02a66588ca52372093405483fb07ea32dc65782530112030a054cca521e6329410d81971946090465891fb0032313c02b8227032e328c0cc8ca7194a086c054923d04a20c042e38279196e0814122424d832e328c1208019189e329c65891fb194a05cc10d805707e6103c2088cb5196e4974113c07f0fed065e00c8c4f032e329c0f58c9f196247ec652817300ae46e47bb824d2402103c2048411060232ac65a8caf196e32746548395010209240b78e6e832f32c48fd8ca502e6086c8dc8ca7044e3ddc0cb83f3081e10242088c9f196a32bc65b81950102092492e86dc844f329c65891fb194a05cc10d8019189e015c8dc8ca300fe090436c8f111dbe0bcc11380c307e6103c35a925d1969089e04482270fc50bce651807f23f60064627805704a6094465b8ca9247a4902113c56b0ade167a0cbccb1194a05cc00c8c4f23723ddc9008409195632bc01b83950f2105ce0cb8cad0436006462791b9196247ec1c783f7044e) (ReplayFast.packedGroup 6 0x15349324f8f8cda399c00290c6949f0b3c04f8a4f02ce0ed497e4f8b9f9616323b0c5410ec117162e28a7914ea29f426d8f8b12b6168c7c78adb1f3d3e3e53c85c51f16256c2d18a7509b63e3c7cfd35313813e2e53a84db084e3e2c53b82cf25853e2e3368f8a9f1f12041954f8b813e14c428291409cdf0b3483c4c958d8e1af408245c58b8a325430a86030cda16d465592a918e648fc2f74c95992a29c22f7c257035617bc75e4c9594e6171453c83410b42138c30a85b51cde32ac954818318e6095c1758a7514f6109c8d2877f0eaa476c22884811cea0af44e0810110d131ce7ea8c9518e517162e28a709cdf44e476581830b76186c33685411f961aa484b8e6d212a1d8413a85cc8b8b29e453e8a730682168453a8a730b6a39bc2e24eb5920e498a737cf3915b517be2f783e5098e3f6a1deceb50779201e4038e92996b19b465a4d97886e365c0164ccb9f4217e264bc341156932562a388568c8b3ed43228a5f0ce2190465a8a748c8b27043228a7d0bb6325437f828b192e06c44744c979f6a19ac3018f810ca132567da864514fa19ac38c85b519963a8a322c64114ea3ed43228643192e39bc4348f8b14ee124c64a871d0a123e3a64bc64114ea19142ec85cf0c8610ec7cf8adb192e18a40d7879d0e9e112c199836114f20d049a98a7112b6027c8954f9f8c8a43c443493731f6939be3208a750c8a190c539842b1cde2c5c240902a9cdf39bc5394f8f9f6a19b42da8ccb1f2d3e2e7c58a7d0c8229d47da866f0c8a21a4878846914e53e2e7da84a306553e06167895a991f0d2c22d4c6f98de158c6474345862a0d127bfc5a109b93de633e82cd062132be2728cae9eef07a45ab476f8ede14927bacef90d2e48da7b8c3f706e5137632084dc976b16845da4f698b4214dc94c4f678c1a46aa7b1c459274d3d868cb85f3209531c60f78c709ebf014499242598b2e167412c8f129eb7360c31d8d88873714dc1cd4f598c8e43b244dc2e91135197e32f82e306353d36242893e8a0f010c03a44fd89fa141a666c64b0c9e0c42103c20719993cae175926b05e9330603d80811981131e263840b07c93c76217845e886f10e421b802c8e670fec211439b8efa1ccc3c38553073607ac2b44f0f8c7e2aca22bcd0f08ae3afa780c54903fe166277ac08724413b9629b81b50aa53b8e244848513053b7e7c488f49daf39f476ac8d71d9f06cc0da89489d8f05fc7f98eea9d7f00cc067812900c93ae603f82391e153ad67bc8d2c852b168c13281b3052926364c68b190b4a26b24c6c5a30b422632758c3c7202532462748c909d5f183c2748ea88f171e2c17e4e918c82271a743c3b51f9539be07d81dc9c97187418f8511070539167f58a7e9bb74f64016854922692eb62d08bac96931db438c818516923ac2348c69119652d265a485249ab310341e84d4983fa166a6a0c0530aba3d82693c0c721cd11a624c8468936b0b4c4da4cbd9502121454240bf891a02fa65bc247048636ba5c2cb85155932d62da87fa8a23144480b4c3382da30ca483c5a1120d11be01b846e83f3035c0fc4cb389be4b2a658c4db20891bce30386f28f670b343d943b787fa0eda1dcc3d5077132be33e852e86eb19ec1ba4cad87ee473a655c66d20491bbe06f86ee8033050c00c4ca9818e3a42653c2731f3d329630e90f8994701ec65e4ca18852407a64fc0832195055e0bc8156943317fc50c4c9d870e47aa1a7c431069d326e339909e992f18048114c958bf6409a649c5a32435324626f932896570b2c5954c4f8a2e4d22623c4db219d013e0278eb4986703240c54c2b809a0c841f38366971705ec84a41df83be2e2c1c8838d071232420efc1df18560e5c1c98c94985739141cc8c8e83bf077c7234beda312387212dc25b03c92ed62708341090a3eb25d6c5fb0d0e4b9c3bd85d1225d2b2e56584c096e7495c3174325893a0c947644b718e160a6a5b7c2d11b292b3e50680608a1b14348ac4a5384e63d1459545d7a5ce18a42eb913a94770b3c8374a3788562bfa4efd21325923cca4bac2cf20e524ce33e8532920f138c96248e18bf648ea452c5372189224629b912e911b181c82848378912418a0efc1df1c95086e165867b043506860d0855b2039201e1b18369009a0fb23fbc07b00ae031c8cf40cb83d2032a3f1c17102de1eea3dcc34f079a277a3dbc5fd0bfe2b9a3dac6030c2e41dc2fc47ab8b1201823d4c4590b3d1e860288bec8f3303a49bf47958c320af425586730c791e4e75b846b21c91e4633586ae84bb14dc12e43258852415422d805106ce00a4192831f08fe060409b8125201244d23c5ceaf05351e163068f248ecf1b8c0f94759836a1baa39cc5090e5f10c482547278f0a4312392c6010c7e1dcc3d092b10e32147417e441f87ee107a388c03d068a1c9404746eb8c021e54324877d0e0a1baa37dc5a3036e1de437f86eba1d6154236ec5350ba2442c2cc46d9833617cc707413180ae04c2359c60123751ac626f92a0889b137c300844c8d5f0af425590cc8d1742ac474467f9d3619ec01143ad9f4216721cec3ad06c50bc6209825f0cc2060c178839d059a05a433f868b010a4d8c74d860701d60bd415c8b4b01c11a7e2cf83f08d17462c1ce468589c22b3a198c11308b20cc21cec25f0cc20e7233fc6610306097c7e7808505e3)) (q (ReplayFast.packedGroup 6 0x722776c0c91dd93c166bc8cd3041636ba032c0d103da09a47a5806498cf3194633838718c5063e067818e97db2fb4782919d190140c68188c81071a31f2818c39123693c168c2838718f51b8e0608f048d831b8c0fa41338d8204ca816c96109b6257a563c5c513d928265608341158d16c61fc85b0880b18ac3ce879f0ef210122a7c7790e9e153c2ee84508a7f28241ad853f037e3c72815c4891d69293e87a91db01f6293a813cecd18d53d762529058992f0cf464b406d81763d7202ac06d00a9250e49f84df128540964e284df13911156167809f08a9217e42f848510c1408e0da929ca03f45748988168a03b162427f8060a02f48446f585cc863709842e3831b05f5404e16785891cf940468ca8cd12625403e9678fc5036624e2804c5c515d53ed62428fb48e67036439942538b9e094a0e7c3f9039d38b606b8e2c966f035c59b45118c3a1442660c07d19812b2e26c8aca88ab137c81a433188aa0cc2065c23b019508ce1198598880b17f42024edb80ae3b6a136c3f504d91a2602c86888d03015c3404a178052285a192c617064916c606985b094330cec50c47b988621ee2204c38f0811094e32182528adb09842b64ffd81aa457a008c1710021073e0b881ce9dc7128486a4e2d87ee38b259bc17120ad264e4c993e082a3189c0a84993a65e3b8c247899296172c2c59b4ffb867e0cf44454ff5970a168c4a548978912125444b4ff39662137c5a147d3891e12543e94af195e22a3426c8a8e9fd712844994a4f8666293a623d0f520ce053462349f393e6138c4fe4f6d8c9a08b2150c1530541233e46784851195144e2898f6c96ff4a745124ab196fe2ac25a4ca9109c62a1a282c6610a0927ae4f58b4916253f8e5998485168d282e50589fc9fab3aac310837f093610a43cc935893e34c844fc84e313e13f1e52b848514953de605980b1016a0bd433f4f29890a4caa73ed1d100c1391621485548bb32a842708a868897176422541db9ca21e9c38e9385080e49dc9bc817103b53796306827d020212348834dd98dfe4bea627cc4f25b6136c4ce4cafa17e32ba5c3c09907d916fe6f28b871bb10b9e17385bf2699359e080848d250d32be0f0824f045912c633c84b098e70d249de4b3d8c1218fc59e4b1f8b422c7a0e2c02b003e07125a4c4e31651142e218850a835706ac2cd4b3ba5d22332590c0b1016a145257cce7d11ad294e1658a5295ef181c21585f895e3136c26f8a9895cf00147754ab9891a122442e4a7f8c1213642748b209483138c8784a39994212641b38ffa896f12dc49944f789ee2cea4f5c4e109be2c0a4c2c9e309b62792485c15114f91eee24c8e0c8d2b12647fd42279ef2089c83e81831675054634a9109130a2b6c34a89851436242c821879b1caa171453c8a7314ee27ac16887bb0ffe139453a903102a23b0483e8fb514e2448c7f549eb9b2a3faa485c5c515f22bd44f69191036a242a4c2c695059a22344c249d3890224ca4c2c69513d6171453c898505a236544ad92f9138126164c287bb09ca2cea463c3cf0b2d1a562e288c71436274c4f58a5f0d2a29dc755886909e2124c79446958c1a19e451c848120ba270407d852f04fa0a3427286950df928e633c87bb09ca40b24e9c5c5118e286c4f58a7914e628e45738a771ca2137c3ce8a4113824ac459a85a101f6274a520c6451f8d28e633c8d6726de1eea4f5c5c514fd27a6167809f02c9274e83f8a70930b120456d8a7f195e46b2463ce4514bd171646385c48f0b17f486e45c58f0a17144c2861508020aa465549858b8a1e142008429096a0b022f7c66d0b6a17bc655496d8b8e4aa24a6c25718e51e163c288c78cda17143038e628f0b1e1453e48498cda430a3c2cfe30f0a19b42e288c721862122463c85d12de22123c2c9e90f0a171453c8a7d0cda430c4ad86470cda270453b81b709b24ae47ea8a748f0b27a433685c521861e1453c85a312b51e164a685c50cda430c093896d118e10a43c28a3892db171433690c3148219144b686490ee61c143ce8e51130a4a7c4f5496d8c8a429457b494d8b8a19b486189d30cda29e42d1896d129a26144c185b522a20b448a249d38b8a19b4861812713a6231c2148a39092629da51cc645130a4d744f549d38b8a290451c866d2186191430e842913a62ae49ae8f2313d5274e322896d26ba274a55cc6451692260a51cc66d0c8a2ae451c8af10c3e2d222f7c5ef18e5231e57b927f15e102e617080b905c522be45788c698bf008c62f83109fdf03ec83f4b498ee62d22457c1b7115d3fae50d895b255a27024f3c9e709c227827f1ceab0b893bfe1678efe93d344f42e24669a57227a2258c4b10a6514163388505061a09dc338866890ff09dc32fcca50cbd19a674d85bd0cd10c6e168831a8f0b19143c245ed868221fa15ac5b5078e0ad48cb81ab0bda095c6554fdb859a19b42da90d70ca217942868fd799560b8c13b85cc89f313e49b445c5996a17127eaca7b0b761fea7e3c90512b53ed62718341176a17442e992d123c53ad648390408f6f123475a477b836a14dc13e92b724c1171653985c50c0619b43db8e670c8a29e453a895b0b02136c2d18a7b0d0e1dec90988e89f5b44049094fa9897219d2573cadb14f91a2e53c8a7d12b6168c34589c08b8b17145738ae91f1e25fc4b789e29f3f) (ReplayFast.packedGroup 6 0x9cc33d91f31e6217a42f3901514a616dc0158f0103fe02542dc83ad06120f424e9c9d316392cc62a58a56962325bc4af4a5783860b7a51ec5a3126d1b6652b8fc7091e1c3c51e44d58b4642b20d3c1e3217e069a115cf1b0f4e1c748d6851f05f908961e380b70862451c7cc904b02fa0fb404c913704ce352210ec6790b661aa42e68005043a41420aad0fb0cf20f1c26a8e9307da013404c822b044a173436c83ad02aa099a563c93f13522502449c5a312de224a26ac3c70ca217a42f384cf09aa465c0be8b8704cd23662fe877311b23a440db90a69573411c5889124953310ac4f9d1972096169c9dc49d3968e3ed459949a9867e432a4a4c63f155924ae08d8c228baf168499585d7158d243e34a903b22691bb62a086ec91ff16841a0840491af32d447f44058bf610142e885cf21b9231e24785d691274cac76a89a8817b02f412b8b1a911f2a6482d8a8e8baf16845d6833d0bad22165078a011f6a27d2423cab927050cee4478893067622122f6cffb0bd919be2d185a112790f263378846804b00941e448bf8be61662216c42d191d0cc608683309173035c926426d862e09b23bdc6010ef522ce8898d968d23121434842df85be21fe86b887f21691ece74d91fc89ef2a2c27b891b1f6a24aa371c5a1151513de2d090aa861343dc27b83088ad7138c2d092d888d34a9482342df88d219ec65381fd04e61ecc79d856b0b9a099c16f80228ad719ec01184b78dc63fb2234c7fb08d212dc2b588c712de42ac45f456b8ff611a425b88c711ae27d4767856b141e1384129909f1e4915ae25b84691d0615ac4b7896a8ad7235c500894913ea0d047da9117141e1dfc3aa89d309c60d049e88eb48a9f0ccc18244b7a2123c6c3ce863f08d21fec25b92f90a9e22e4459454fa5f22e9c2d0895c896f12dc2a78f1b0f3a27c431f89048a9f12dc2a78f1b0f3a1de42d181b30ad6484c31f89050b0627ca25bcf1b0f3a1de4304893d127e229c2d08eb51e9a2cc424684b7108511a63fd8aad0ff618fc30489652172272c79285d90ff62d2478d879d0dfe1e7c33e87fb0bf6437c48784dd08d2247a86fc1b1176b475c1484b49a1722d244704b31976a0d0427e8556920f44048c6454f917219f431f8f1b0f3a0b3459888b325f2232c464890709c60d042a7811b0ca122ce45888a71166138c96c4b31921e24642718b308ad71de437d85570ad64ccc4f7456ba6d615aa867c3410aad3d361a088370aae06d449d4ba7a156238449f84e31279282e5d383729337123c34248cf847e46fa147c28f09fa3d3424288cf13364be4459428f8aae41ec5058fe31e361e7497c828f088e265a7a6c4fd036606d47a650cd8c4e48ac97c899296274d843d641a7834e1662580cb011625430e03780e09173430c45c444b89c6122419d844aa09b14ec30f86050cda0b9c61d85b50b2e198c26391c11e25015604d810f00a92c462d38b10889717ec225879d0c52173c98b444b8e9e112a809c2cd05720c42450c48f092a22826f8c53108c614ca693ceab261221823fdc6272026349c56187fb06c1349e31387aa99bb2a34080886e9907037c11a4c3b8b6a33725b4c64516d230ec1c78c4289eb13d46934897836205223fdc5b50cda1fec641444b88961dca444c89715d612344444c83a09a173497691548d77320c6c981eb03de37046f885c70d75432e24491daa18b16842d1894ea18716842d188b0a1732a1c2d289649663182431f8f1b1e4a1e7445c89050b4222c245cc8b90b4a243a4cdcb331662246c909899a846707fc11948b7916e137c45950b58b6a42c633685cc929b16d4043492984264d5c9874683a6ae084207ec0fd0d0523fe2da866d0c3a24a418e48fb920223e447f8fb511f524a6494894d0cc542b60d98e7e9ed30d047b450a78c8225827e8c12301853d3e2fe8f4e925319b42da8fd11955151e2f9854706ce117a287c50f12513f467e88662845300d4114503b8a6a40ea58dc2670b31231e5c48b1a86073e84181802c810f31dc0438fa1118e00b2852c25f04ae166284fc5d11cfd426e29b8566a12f0eac74945ef8cda16d430e8cb50bdd424633685b50bdf17bc331508989be2a82842ca6709be298a840c4e3151d41f6553914f14cd33f62d085a313151b161e386c50f712c6e58d85a5135d0d461a883f086130c240614c5199fa314282bd07520ae22060158b2e8bdb22042f688848baf173c2eb5049943a0b4c530500da5164034719838d1c6140361c483931c6d2dc62a3830386064032597c54720912c9e308865916e21f0258cc63f0c822c9a581cb030b42168c4c44b05960a2c645974b03932a16945815077952e298c1698a1e96330cec19f8b18960b0cf419f8b04a0e72ff4831c26718ed39fe2fe8e7ea0af0e0c8ad9075018206aa824d3810b2d40361e2859c879b0f3480643c98a160f241a74b29a61618aa589cb2906762c4a580c33d067e2c0267fc38b1b4d150e31085430af133f667e8cfea0631504379402980520da267ec399071e33f270fd0311c3d178e71785e319b90f261e480c2a083410463550458d5233742c64e1f9c3e46dc64150419b760e3c6df4c778b32166c0448fa098e331c463b8c6903da3622638cdb518e235f281acc691b560e3c6d44da5a34607ac1ca8da480cb08ec0324f4b9b1e0e3c6c841c98aba))))) (q (q (q (ReplayFast.packedGroup 6 0x32a011c1271e2a008c02180cb9c1a04ac68a84f12261010e01181271f6e38140218e0b1e2a032c06f8b0f19ca175e2368c9d1c0d010e011812700e2010c68a812b22da3832065c127052e008c78a80cb09e30ea43d98e0d19ca382c70291ed1c0d032e0938e8a8047008c06581270b0a0a5a065c0230ac2049c78a85850c761d84898807901be0aac0ec84f10256175c67b80cb1b3d13c60038d130196341a0eccdcd02563432065c195019607a40ec40238c76049c011858b00f1008e0938023016a22bc75b86370b1613c24cac16902ca03ac5a5497789fa06141f2c3e51f8a276c0d8897689e3049c3d9900d0a6613c2457c3a91f1a01da33bd2231695008e0938f15115e3b9c1608677004522be093921d02c1217e64e8e38907b367c0958d068f670ebc3c640fd8e4638d48068e39068a0c5407e401b894e006a3b0c127003701e403b80b1003604922ebc63b1bf604ac6ae4433932a4afc4fd43c590be22ba196caf90c4615045fe85b31f96181c2a583c50ec200ac00f832d079e0c9c1908433250a160c3d985791d563c7413d848123e60a8c03b80fb0c5e2fb43ce86ff051a27844f385d68ec315045fe860708521bb441e876106170b3c18547618c4616cc2368760878b15045fe8fcb078a10a430390390dd92be6354860708522be49068113021a16cc3548e2f0a822ff47e5802d064e49a257cc5830a9603dc30385410852117c73c889f0c420a1c2fc4af398fe321425f8c529597070c2c4819d1d2a3ebc0e1831d00c10d4e1a980608cfb19f40e34ac78bfe4aea55cc79d0f361d7c72a8ab88f5f0fd41ea87ae883f0e1c20f4a45a00623da494c265125100a600d8028946f3c54641807884b7096c6f58ea288bb2bcc22e4a0f9b76100c6e14a039a5e4f5475149f99a46347c0038c9d1a4125ee3af84c0929713a475690f49287180c3358e668a9b10c4302853b0a99245e302866d0b6a30ec33184631e2523661998aca916f1564715435f93b60614431434d869a0d7c9ec48b38bfa2c7a450c3332255224e8ca931306660ed419a46b3836e1aca430c63f12d5217e0da81b3127521462e08760909b06d483048439066245c26d891c906713649af4785a0d217743c244b38a9613f426f8833036612ca419c8b7036a250a418cb3b25d206cc4a044b3836e232a1acc4b3106206d4421428f89360d64147480782263d7c22f435982260d6422f47b38a820964736876086ab0d5404e912a8db3122c8c0442d8bfa138c7b4435d885a4ef41ae811308c11aee2d181b71cfd15361e382588a8736846d1838f18cd12ce0db8832890f349c249930687830f040d544458b463a02217ca0f09be28021f2c54b201d0f460ff80bc8467044416784b3146e2bfc1ac85f3085e0f94119430b8136356a147cc731ba903de07b854b044f089c04f82cf12ea08ae33e8f44844f00142e58e6681ef189c07b90fb0cf2089c14785410d5216cc16b8e2f040614c400e802720b2119c2a14227a6e203de31380b904560b1c3d9830b0f3a152c11383d1090e3f342a086a9088a181c9218429206218840d48f1306060b5c08680f70c9a058a222c54b02a21b6405c82ed0c4e12ec2228ff51c19121e313828f8a961632113c54b0386189c05c822b058e1ecc2c182270d760a3a113c70f044d0a3e05c82ed06161e742438d8b1c1a1c3c1d584450a9a3812115c54b0456054405c87b305da189c16181c307a20a3c24784fd20fa362a1e8c3c71f150a3e05c87b30a96070c31382c304560544176830b0f3a1d3c75583d1088a224c7fa8ac7115606d46c5422ba67602e43d982ed0c4e152c16181c30b06201c14785a31fea25ec4268d8b1c1608ac27e48078c4e02e416187b305da1aec24384a91c191aee749854b03860bb484b83af1c1a364c35d900315f11ece33690c71dd6423c18e46d9892a123c450886125f22142243ca450172152c7fa894b1e4625bc24346cf808e0da233ec09d2491141604e92468a07032436744f7878e201a25bc3c50059121e4e484d9138d111646c83d1989e25bc1e4ca0313ee27e205ed38d116502e688480bd0ce20f441668627088a0c4416283c9090e12dc05c8097026e05a225bd14702ad121e1668671267a0c42222c0bd079209dc65280b8879302f433882cd061a493c2e3866486173c6c317862b0c1a1b62184c241009d02f61e880bd013e3d041398d951d82448a178c67b1d2d0a3e2a5930b21520a3a113c627090e25bc0b5c85f091a124c4fc40bd87a219ec74b80bd05e22ff47bc8181061102f60b5867b1d2e2ff47bc80bd096d05ae1e8867b1d2e189c1138bfd1ef2152c0e182cd207e0c2c1628127061205ac1e484f722d60e1427e8bcd17462f145898e568793152c1e481c3175e2f246258c41081b147c27e43c98c4e04fc16243098cf63a5c5fe8267088a19fa178c183214a0bd2113d0f707a20b3492882f1044e0f2428185050f650bc604f8d9505e248fa113d0590cfa399474b92510c4e0b5c87b82cd1ef2089c18482c5205205f46768b1a87cb05a4111859d0b3210341f242418056494a05fc627017e0902529c89f1cf2003a27bc627219a2bd21e8c54b07a2295c13990b487a3152c1e8837514ad0f462a58b3104e619ec16f802305a20f4452985a705de13dc4424a53859a3c040e3809b27b50f4685082cd220a) (q (ReplayFast.packedGroup 6 0x8a66de83191aaa05c406e8db100b636fc1fc8091018a08a46d791e91d7108a60268dbd01ba036c6df852d0452088c8ff422998d62cfc1148d788a5b0c646df83f90122460a1b3c5931b8902b66df83f9012203142118d5500b636fc1fc80910e8a1d04784852d20320042053cdc3015a0d9c6de80a719a614b606e852c814f370c05683671b7a029c63580df0a5b36c411f82391b8a164c6d740a786ce36f40538dbf07f20244062852d0d2e1a843b1874b246914b66aa8031012215ca1b3cdbf07f202441b387450e861a6c39b852d1b62037406f8cd31aaa31ac0188573a45a11d2296c23f1b8a36fc08c83b91b710d9e0488dbf018a10741ec8cd301ba3ec46d840ad9b7e370c1fc80ad19a6036c1788c6b1aaa36fc04880c506ce04bc23ac46d1b810d9e02b87450e821a6c008800300cd0bc60488dbf018a108a056cd551b8605c403d8dbf07f2024406282f10e6a02b43a084bd083a0f4c1ec836685e3024402b8c6b07522084236852c812336fc05a8bd3070a02446e08393071a36e46dd831f0ae60bc423a8e848ae736fc048850f9b820e341dbc4791b750bc66df80911b820e4c6dc839918d6011c1c68dbb063e02bc9ec8d550a4202d47f885730232037c29682f1060e36dc389907c86cf39b46de409188da0242178c0b1016602bc9ec8f2a81230e146df90411b76037c06d805b070e36c46698d551b7201ec04886a305e2371411f801107590bc606f8db100b636fc1fb8d5501b6334c03d80910d463ff46db86ab0e961c7c3748047018a0bc42878dc306ce36f41db84bd1cee481a1b3c0df1b62164c6d783671af204f4745450f81be36c406d8cd3008e36fc6aa80910d461ba417886ab0e960fdc062851f08410d9e374908685e336fc1e983d91b7a0c842c983671b5e15748438d788123011c04883d307b236f419082f106ca11646854091812247146bc8d0b02863a2a178c2f1157e15746bc450d823236ea265cf63223d12ce236911e877f132c0ab43ad88d6370a178c3670f420f4c8e28d0a85c3355463581291dd2342a0b5c741240902de36d8af10e722bc417087ab016e1b6c0b5820516e20f1c0a98fcb0b1a0d541f683ad086e025c100834e85c316042c382f10cce1b6c0b583d305c242148128677077e14dc909865b052910be964921285c30b84287816b158627ac4b789f085e305ac10284b309fa137c21942e18cce2b0c578850f059a19ec9278e650dca0bc436f82e11fe6269421742e185c2143236fc50f01720efa178c67b1cca2bc417889f30a1d19fe88e92128a1f0b3483c87de8a1b1434287867e8cef2a4c26f8aa28ccf23c426f88ec87930f1c98943bfa1122a420b5c6db0cee1f7c42f86670dbe027c91c82cf01ee44140b583c9035e25d41df864710850f263238de3107a27da0b5c64702d60f24855883282d70b3c91c9105013e05ac0d78975077f0fb41df850b1ee505ae3238de3023e05aa41ec62f1cba20f242fc67710be1f7a421c3c92156210a42fc6670dbe191c8128857a15623c241ec6471142155a36fc6df24722a8236fc4df0dbd1f7e54a84df154910de21b93cd00591ef617380c2887315fc030415382a610e470747618c324e7236fd23915211b6e9e5908115090f461678235045a026c1e846778c0619cc32882cf0ccf257c26f89628cb71e04382930105220a04132871d0dce4c3c79981f5025205bc7dd84df23b10b9617286668baf4f643de455b82023d6483844f196f203dc5c244878aba0d8a20fc5870b8910460198fe487b7132c42b4323862e0f6c2089351011d0ab6156832318b20e3462d4323871e0e446bb42ad9ae6315c1cc8d7483b322f40ec8f8925d6251a0ecc92f1f1226b20e5c627090e48aa0e2c61105364e9432d419584fa0b4c9a040f583a64bec1328f2080e340d4021ce8907320e34632402f9b0a0e446c440238b0e1eaa003c1271e2a010c0118293005e03540ca84f100e203d41d88007199e33d467782ab08d611b466a8cf919e2016411d81e901fa05c420183870fbe072a003c007024e3c540218023005e13c403880f5032a0354149846d055607146ce8d99083e366a0e2c20d157e1a9c78880fd1b96372464e8dc681fb08ec0f491bc800f049c78a8043004600bc278807101ea065406a80071a0e347c691820d07c24004191846d1a4103d6149883d0556076411d81e9237a1b6c35286df19ee04ac003407189e2049c01180431e2a011403880b1054a03f42f485f301ea44cc9cf40fd824e3c5402280710046010c2788e8b055a0a9405780fd032a175c14b83a9024219dc2fc89230ab6071410289f90256217c67b467792562e4a278c127032a44c40748676883f0f847dc83239e5a107a0cac1270f65032e0748323009d00be09387b30196010c09384f11dce037c746807900e200bc07ece3d0256348a017c5d70086008c15581d9107a065402c802f024e3c541d480fd000e34848f68d2481fb04ac67b807b07c203f435391c48baf38d40958d1e89e3032c0938f1519c237d46fd812b1a2644c46fc91ed075237da065c3b1024e3edc0218f151f4644c46fc8ce11bea344c1f091c50d4e11b47848cad1bed008e021802315c1010e0938f1519ca03240218fb71c1638141f08f0d1a2a4714355874b019601e414b80df161e175a065c3a7083e381a021c1271e2a) (ReplayFast.packedGroup 6 0x37040018bd3015203047f8857d132648ac56d8faa812331ac6bc83d3002236c475086a10e963d1c6df4019802236fc00c8dc1012202bc06581111105032e6df801901263702058c0030a0d02be0018393073236e4635805100e902461c280191b8236fc21d8011000610a40488dbb15fe488c8f38c6b15761d6c24b80938a423552048c3a12445006624d801880df3c0c63540199b7e006424e849f0121006624f8dbf08b236e400c843b0022000c4328c6b006e01bc88c401980060e1c1ca8dbb003231aa048c4591b72120407d801107ba0f841ef8cd322ba31ac1ca885d162e221a046c39106320ff48c18ca880df1a643908345009f11b46dd401180223552024d0d9061100f60748f62807703348bf808e804b0f843884011802231ac09380031b7e009400191e71b7211b41d88e8b23ca36ec8ae8d791b62334c1068c9c804b37040958f2f1a1500460978dc108da04bc6e0846b002204a468580e9024e2f4c23293c7004a334c04180490a8a40dc998849b24ce1632012ca0f1b7603a47b180671b723f240a78728802304bc6e0846b1b8605c40948d0b01d2033c02b812700062f4c2fb85f10076334c03d8031007a0abc1418db71ec636e4033846d1b76283c04680111a6202140ab900b004a01bc0278dbf1e0a3272008cdc302e2033c008408d846e3c2c7848fc88023052c008406f80f6080c2c982051b8a0234125868c80cf03a47b1805d096500f601d8cd300ba04bc6e0846b1b8605c40948d0b01d2033c0938f65243a11b46dd8a0f099600461148d311b6e00c403d8dc300ae0c8c7e480111b7900ee02e812f1b8211ac6e181710252342c07480cf00ae00ec0bf81791a6211b45078dbb00fa36dc024808317a6057c01e81a9005a0c4c82083731e123c2c11e824b1b623f746e2403d9b7636bc77990db00263c2482083728077012404185f508d603a409382e1055e0a0c2eb846d1b6e056408a83131b76283c6988459066201f488f837300233c2486d8f0b1b5e092c1b340038022334c06e8db10006370c6aa8dbf0a3e0fe4048803b24b21b5201dc01119a603746d880db0006370c6aa81711b7e147c03380c501622cdc0c582f9024e36dc15782e08023000c6e18d5502e236fc28f83f90122031403d803d083a1d0c3a087470d4a1b4c59b818b011e049c000803b006200446bc8c6b1d1a36c41318092807b36fc1f08db9007a36fc05a83d307b245546de403d897a35546df80031b860fe403380c50162147c037803d1b6d02b61f093551f7101be0018dc31b7e147c0378cd3015a2cdc17c8db101be31ac6828dc108da0ddc6dd40ad8006370c6df8091162501be6df80031b860fe403380c5016203746d88d550a3e05c401e8db705f22cdc366876309dd00f60798171055e049427781270ed61b540c540039b7e01bc6dc8003007a31ac88c86971dee32b41db403d876e01bc6dc80db19a600f46df83e1195a1ca4352852c8007049c0378db900ce36fc23c8dbb07ee03cc2358fe11b820abc8f68db70006334a037cdbf00de0fec1fb850d1b8901be07180ad00de31ac065812f1aa901be2408dbf1aaa148406d8cd301be36c402380670be217dc0488dbf015e2f4c15780f308f24dfc6dd806f026a342c01c901b1b7a0c846688923035215b41178ed90656260a065c0ad00ce36fc0588c6b1aaa0abc23c8dbb15761b4c72b816d1a62454c84640ad9aaa36dc0568c6b01be011c18380cb01c711ac6e040cb815a31ac06f8db105f208f40b7800319a601ec03380911b7e02c405785210196049c0958d0b08f23ba46dd93d900b60c4c50540cb80f63bb440d90c30fa102b60b7800319a602446df803108d6370429080a7a45a1a743698f7a800702446df80c501b603746358db11aaa0be40b7846b1b82029c001816a814f14840978f6b2459019e6df80a700ce2f4c1fd83f707ea37146dd8dbd08e211dc8a14067815a37040718c6b1aaa04bc6df85211fca019c6dc80e318d6029c0578bd3006600d46858d7908f611cc065416b80ae3ff40b54067815a37040718c6b039e334c6aa812f014e11e403341cf9aaa038c6358031015a370405380911b7e1484916812f0d321a7435286d3186634c41788db907720f4c1ec81ce85e3038c63580ad1b8200c4048922d0d32053e3528fb91b7d038e0718dbb08f2029a071c0db19a635540568dc1014e36fc0578bd305e236e4023857307a60f646de8321098e3b441ed84bd1a6205b432d814f01c611ec665465b8d961d2c0fc45739b7e0fdc6aa80ad1b82024471687450e863c243528fa70a5b036c66983b9818a023a178cd5501b6334c6df83e122ca38b211ccd31039f3c1c6de40ad88d6029a033c0db18d636ec04880c5006e019c34b8dbf1dee32b2053c0a71b7e370c28f8d54814f370c0538dbb015a334c6aa807b00b636fc04888b9039e36fc1fc809106ee31ac06f8db1047236bc17887451e12164c6968dbc86ef05c46df83f90122031405a83b90e8a1d9420e83d307b20f846de8db906ee45521dcc031012236fc784869b195248b409381291b82342c0748cad04533d8c6dc41cf9b8a355402d80911b7e08a43d687450e820ee43b185ab039d0ee60488f091edd08a66aa807b1b7e024445c40ad814e36ec6e180ad1b7a036c6358dbf1b860ee41148db887731ebc3a187370771))) (q (q (ReplayFast.packedGroup 6 0x27249cd81b50182086c15f887100c64e2c0f940c19392258c7d690228163414c3fd40afa25610ac82d81591c1d02a62c3901c814f169434340a1a5da16da049c625275102464aa88c1115206dc471408f9dae24c44d781b1142500f609c803c80230d64008404180822652046c187162a29ba041c427157101be2158153153240e47d0404f83a6000a01fc153078e0fb498986c5013a3e841818201033500ee2138a4e804b0a5c51b401984ca0b4c8bb40138732361a008c85310c606c441f40098bb64cda001cd55002200940b88dbf01ae147c0c586d1009e00946df801319a600fc6dc800301060f4c02680a10076139400c8dbd00120c7c037903302ae0932041c0251b7e147c06b80191b7a0ffc0b8801108424d840c5404f8076004c6698dbf1b76020c820838d009e4572041c0191b7a0c647848f711b7d019e0cf8286807f00ec0098cd3004a36fc28f80191b7a00440339026807700946df851f01ae00646de83ff0012342c0088385010636ec01d8db9007e0c5c1ea8067083a31ac3a283a70e46338c6e0403b810636ec1c280251b7e147c0b880091a160e7c1d18dc1007631aa041c385004a36fc0b880191b7a004418c80831b720eac6e08f710e5a1b4c72b4083803236f418c80251b7e147c06b83ff07aa10743a28f091ee1013e09e8dc0807700cc05340259b8600646de802507fa0eda012cdc3009e371400180251b6e00ec0468083196e060477a408d9b86016c1db4083804a36dc1d68dc102de00646de80810e6a1b3400880a8809f00946db824b075a37046e184791b76016c6df816f003236f404080111ddd00ee06b8dbe804b0eb46e080091a1600446df8521004a104463540258026334c1d68dc11b7e148406b8dc3003236f40048d0b0a1e013c6dd803b1b720f54012808280770ebc01d408387aa340a01dc0130075013e00180831f9e37140c180191b7a103c061823704a236c4399874904da1da46dc85ad063e0e8c7e1403b9d9a334a00cc01908d635546df80d70022370c0b8851f03161b3401d8db900323bdc656804e803300ec6dc8d550012342c6e080191a6203940088fa50d7a024201dc0130162334a00cc019077e370a012c7230e8a38b200ccdbf1b82004428d8d5502e2035c0c586d50e9600646dc808d0f59006606b851b002205c40c586d50e960e4c3d640139b7e03340048d0b0072004400c8dc1007636e41c984471f7200943538013212500ee00c8dc11b7e03340048d0b0072000c049831f015e36f41ec83f5011e00ec355838507321d2c6358421008e3bf428d89111b8502be049831f003237046df80091a1600e4008808d015e370c28d83f900763f941e98c6b1cda011c1d191cc815f11e4049c0191b8236fc0048d0b007236ec1c683f700760f646de83211aaa0fdc0048d0b00720e3401d83d91b7a0f4c06680110a4207e43a386d3031630cc0b88d3107b6370a00ccdbf0012342c01c801908da36ec04980af1b71024e1fb83e1070e00ea00ccdbf0012342c01c801118d63fa46dc80c100320f640498dbc818311b482040b18162002482a8009018e01341f383210b120daa058c00307ce42ec16783ab20da294c24e8e7c81270eac2368dbf012631ac060849f1f6d024e058846b1b86355428f8092818f415483640c1a0da334c1908dbb0012342c001804700e60d941e9813d1b8235548e28f2d1c5902c66dd838d20823704057c13d1f6d02361c280031da60232048c0091a161b1c0a6406f87a60f641b2804d19a5019e88c8f510f5d00260338cd30012057c5e9905080cf002428b80671b7201bc6358d55012234c40758dbf01260e646e084a51ec5024e0638011195202bc34e918f1b8502466aa806f18d6022c00485170022052c61981650da2193434d8ca90a6614c42339040811b36fc635839908ea4102037c0031e5d019e03380c91aa9019e0378dc10012145c0088003027211ac6e18f2f18d635540b8818b0da21a6c0338ca880df000c037808d1a62002428b8011072e32a434e86d318663552046cf2f18d501be0048bd302b6414200ccca9018e3f9a004cdbf0032370404980031e5e31ac6df8d55011a370c0378db900120e14057809119a502be06b8011006232a434c869d0d4a1b4c047909d18660f4c11c409198d602346e180191b8236fc00881591a6205b472b86d308f22aec6dd408d803237046df800900063cbc6358d55070a2c4c682406f80323704001806f1b863554797846f18d501be19980190012000c7978188803300242548dbf000601bc008803d1b72446434e86d31aaa035c7f48cd302b234c40b6818b0a3e0eb2004c003011a02bc6358019001236e40088dbf01223fa466940af82862192048c15f20dd006604680191ea502360048db91b8202c46358397011a00648708895023e242a046c00921c2023403083610b6a2b2c822408da1c201d61678e7c8013002407480191eaa12ac9d34009812236ec6e0807518d602341e98dbf1aaa0fdc1c88e2d0e8a3c2434d8373001248b2046c0911b760e4400c801110b20c846de808d1a5a334c39681590da63554698816d0153395c6df407580a2000c03a4091812200640288f490ab203bc07680511e920c7c1b28bd3274249f430b8352812300640288f49063e0d940018115027201d491c8d41023237146e080911af2) (ReplayFast.packedGroup 6 0x41320e0cd81224d026644e82210af632943368589041e392c1c190750056007c29e83eb0abe02640e0420f913a088404b8587113a0b9c44d8221194a19b42c4861f0c0a28347c78ec307da0ccc1ad855d0ab20d341da80b7277e44cc93e8e59084a0c7485a85b5122e0b4413091630cc6058427280fb066a083c1a2845113fe2ba44cc81b100e10d163a6875d09822a72107c0b7041e11443ab87550e3a1e9431782fb156d083e05b8a8f14e601c42478b691e461a3c628820f12e10cd647488f511da12243478cb111f90cc629b84d486572e4432843239e2a265218bc907253d0c2688091a4860f122c2ad430380b23a7a178c27303850ba613e86130e0e0a7a170d0a121310afe2de80c30cca09442e642bb88521e62157c51123350a3e31d832a847309f49a382d322f207a40e242378f6644c42304231867e156a114c6491e9e1c14875406982e2101c034421d8392185c0cbc22910ea065c11c81c90ce608c443c860f046e030431f8603043a21bc27486570f7e0a3c4398e67120a2112147c5870391087610e886b10ea08e411888790c7e072451d885b108a09342a68872849b14dc35d4239849a08dc0e4849d016d065e10e886b046e03043e785a7047202dc26c886f02a6465c1e381971f4108e610e828f0eda1de40e488750b0e21cc3398603106a484c11c428f90d6169c14781c90b1621a4339824d090208dc06086030a46149420d82af232e19441e385f323250abe43a81c90b4e21ac41a823110f2093431d828f0b0e21cc2c588690b5616a4240823701821f343e5886f055e100443642af8c1e0cfc8ed833526721d4c0b6839b0d6e0dc49b2428f846e0304118887909ca13a47b0886e843b21d41268481046e03040e484e1055e21a420c858710e61cfc44883b50efe087414742af8b160722147c24d039212744368237018208c443c84a710d23244805886e849b07242c088750b0e21cc29b885b106a06d433982370182093432380b709b241ec437878120ca1c1490c424d846221e431f81c90c06135411cce67108908de0e781c88463072430a822910ea32ac2c382d110e620d4737894310ce07cc42242298b02072210ec77109ca1a120e4c21d039221cc10d8060843b07242c48872839321dc10d887910b64be44228f1b0f3a1d3c37f821d0392191c114886d03a208be7f79232845321dc10e821b10f2216c2a592f9108a027c1678f1b0f3639543e7870f111a01bc060886f208e169c78091f507e241fc3d0835c839321dc0e4885a843b21dc42d886b0b42072210dc87710b6086c10e88728443329444d87bc843b25bc7c78844843721dc42d821b043a1fec0d7879f1d3a44b210ec79f0c5618bc305848110ea08842bf886d091221a210dc71b0c3a21fc0758866840314dc81181b5220507e613281b30cfd07ce217930e839f128c33a41c9a15620d20cfc58714f1066e2d084e10eb106263bc81b50461061e30693188033184400c413d82de3df200dc13d003505ae26d8ff8829f134c29f414d839a36920a5c53b0a8d05262498b3c80db0b3c036414380a6072209cc21d0b19049601a8f7501f904469c88a5481df1d3c3af803a81db0ba47b940eb99563aec85a40e3a4462a3a06ecf4b18c1033605b88e0819710a414740c18182032c2c58aa48197032c2c180c08197272406080cb12c625bc06e40cb9546182c4e480c1019616240668aa0819718ac3ce86ff0ef22724060828b0bbe032c06ec5891541032e2a991df0666465454240c191e203bc06e8aa301d603bc55280cb01ba2a8c30580c1151e27246b380ec818327240d780e3018248e43fd85871549038e70c89628197030440580ef154a032c0d788b70161032e065884901de018406040cb81de2a9453b88f101c6032c06e8aa30182258c0888265159e299a088c60b0c521e8c78f81f500c603b206ec57b0181032e0778aa501c60304511860d0c521e7437f80dd154614e406580b081bb03bc06e40eb81d62722071c0e3154a03be2c380c081c729dc24a8eab10e103764e480eb11e1030655080c1154a038c06e80ed823e21c206ecaa113920304552896f12c603747c78aa681bb23c453b8aa11392030455284950c5e1e743a780dd0ef206d4508926501f6177c2a78552818339bc06040dd951e02dc19f86d88183160453b8aa1139203740608a6711e203b4553879110e2018c079894312c503b655180ed266a03ba079c1b504ca1bec36040ef8a6e4d2c17940ed8c7e180c54780b7067e11144b186731ccd037647889c901ba288c53b8aa101de2a1206ec0ed154a29dc5508a85067a272447881b501ba3adc15d90c1090221c42ad9115151d037654285a1067a19cc53381b50aae1e0437380dd0d5e21c206ec06303ea099406e40ef867a16840da91af204503b654289c91542168442b40eb81d62a9451181d30586052400181b50bc62a82075caa5144603ac44b896281d72a9451181d30c1a43445b7931081c7272453b85fd0a96288c30680f7150a3d9c31585a108960cf407d879f151e478420284dd15462c9444786210a822bdc73c889f050d030647889c901ee2a942c08aa30b16030206eca3b12c503360da88f0819706bc94e89c88183288c30981d3273606d42d78aa5018e1c243c1829b21360b443ba80c0818f1bfc81140c194ee288c0e982d120fa)) (q (ReplayFast.packedGroup 6 0x85c14586470b4a178440184c51a3a0f1c40440a5900a408440440a19006053c402400d902605440e787fd014a1864050800d1476020403f80c10fce03e4168815d1bbe39846b182b705f206a46f48dec82bb186403d807f057a065c3f987dd030a09940d886831e6503e630c807d010205746a282bd01f234aa0aec08100fe057479a92751bae09943ee415d8c32020470482bd1ad203e60c28196814b0284006807d010201ec17687fd102e1fe41698d4b01f233ca050ca3b0142139405287e7001a059a052ca3b0ffa1f9c06080a50e3219cc3ee826516121abc3e640a580f61bc43ee912103a9028605280a101f3057483740a1814a028407c8617001a01ec03f815f19b20884176415f82f6057c3fc417b85a61ff20afc0c103b601ec03f87fd032e061466440f9801a205a050c595014a28ec2c9867305ae17341018027035202847758e591ec21ed2052c0a50b26029451d807d00f6165407c815f198903e60528595147601f403d80f91986057e33985cd05ae3cfa07cc0a50b2a28ec33980c100fa01ec28f85cd05ae3cfc65c40a580fa01fc69e807d00fe34a4060851f1a71003600685b5255100360e08a3b01f205ec6518e430cd6180c00680a500fa01fc28491571a6a34a4328815f1a72340421a846b1a7505ee72186150c0601f403d8e610b2a164c75181831d7a425426380971976331c2389269244a32fa07cc1c10c2a28ec301817b0b264aa475180f91d7905ee0e0830b077e01ec03f927910fa05ec175822183b647dc66b41c18cd628ec30181c104420c7c51d807d010201fc69b82570b6a06aa18fc61519550c2e33586030443057432841c18c2a180c040807b00fe336c66081c124f23a8c07c859104b1070603d808100fe336c6608e95004e07020edc07b00fe0af466b41d58b0e20320cac183226d059e3fe87f9102e4c8c3ee41519cde204a071c18520cd02f605e807301c616840b180bd019a05444c1833d23c20cb44d3415181c603342a5815109c2231a071c16301ee257403980bd818206547da80cd0a9605440ca833f0d221774242862f0f3a1de42a980e30f4e1c743d28771016e02343cd8707084e178407b816312ba28740ea80bd02ce2a2a05ec0f705a60bbc20b92dd09da4de474785a709ca09848b38f01017a20a20eac691090a18bc3ce879b0e0e17842e980f71c2e270c0638803053e059c0ea8a8b03b64b720cac0cd01ee06545718a3f091e39443ce8a3f13de031c4864195832a03342a58150832b02dc46340e3816e033407b80b90c4e2adc0718195157a28b455a85a1192e183420c91e10c522b243ce873b1d0e0f8a0cac0f701723ed453040e3819a02e43138ab7016e03dc5608a09151e16845b940cd82ce088407180cd0b060652066c5a1251e0d040668a96832b038c185822102ce03dc4e980b7018206547da8a46832b168416987251f6a27f2071c30b044216840b381631d5601cc9118fd501c64d6419980fb23c226c44ab8855032a2512185c2210b4202e40b1830b00e6488c7ea833323c225e2185c22102ce02e41858add1f6a2b32185c0b90616182411085a10b062b2429b80b901ee152c4eb8f9511f50c2e05b82210b4202e41a091e11e52160c56c4221817203dc530816701ee058c06082211d5601cc425898f129e4d6449e80fb03290886060816701ee058c05b85830442290c58e92a70f3a1bfc4fa90231225088607b895d150203dc50e8485270a169c78090430f36395491484ed09ca1e943b88e2905a61ffc3d3871d0e0e03dc046937904c208fc05e8b0d1052209c37b81d3053102f616783d11e6202f20b3c0b901ee235a071c0f702c6262c4d38cfd23c20ccc1a080e282c7058c4b789d10c12168c31f8f2525f2059c06084e109b21fd44e1806f138d059e05b81630b4625bc47089d082c725bc0b141658c3e03aa04ec3e907e20274182416382c626fc0b2862f0f4e1c7418d90b482cb0304249885b090a3aac4e2416389f602e206dc60709762254608407382ce0b3c0b1842901b6116c16780cb1d56059c40380731476012473e8375058e242c0b289e92519059618f8e1e81b7212402480db06ea0bb206dc37508b2120416780cb1d56059c214880700e628ec4248049058e39f448580db16f22e14278832d15624df429b879d0ef244bc8248a8a81b7381463c83951c1501ce03980db02c9059e0248eab2439032e9118357059e44143878607019607fc78085b902ce3f749c387b882cf00ac2a481ff0441052e04d82348113150c633839519fd012602485f5066a0c2c0a58283050a022401683cf02ce0b3c0b28223012a048c83943358296012414282830616022401683cf02ce0f2c2fa8607066a16640fe82cf068a08d404a8fd0868b0b3c10f8164866b0b3c2c98fdd04590c2e02485f50b2e0b3c3038f9c860b022425b414b82260c2c0a542218b3235642ce414b80920a1414185f5059e052c874830519a216740fe8bab069e058c0b3c285024639620a5c049050a0a0c2fa814b059e10a422f816719a2088c2ce414b80920a0c1428085005a339c0e34049866a088424d8049226a10a422f805320fe052a19ac625059e10a430390e9066a04846654335809210a422f804d059e356a110d0550093189489a810d0a760b3c2148607009243a40898cca841f00d420440998132) (ReplayFast.packedGroup 6 0x152c0e18081046226442578d51030a2672063c653128601ec45a88310a96070c04083851cea0af44278063046231a411b899080f7194c04084811cea0af44278491051e2672027c653128622d4418854b038602c429b80810b02096c4a980c7009e184c03d81d30f0618ec2b483911af9032633586150c060aba058c581140e39bc4a186530102152c56989a1036e070c49080f304ca004e0098f5a815f31d431d82ac815739bc64d40a7906208c2052c48b04610026321800881032a7c04080a50b8a162c54e40a58b12107c57740a1a1ee197a040c081138e2a6c045c96f1f1e2582040c58914e901fe1c2806080f7074c06381b50ecd01a659c856d0416360a01cc327065e15e200ac129002900861558576802b05c40648ebf0d3a1b4c0c5851f00fe00540348d050a3e02947264015801a02840b880c91d7e1a74369818b0a3e1a6435291c509c2341432e8ee10d2e132401c8f3d00ae017404584e5002a09841068209200e098c76d802107e6139c22b808100f62b1c50c87050e7a01fc1f18337014e0414340827f0515029e07f80a701c2353c6b68b8b1bcd029e09f885a8103041c08480e70c02446c053401582e2032475f869d0da6062c28f807f007205c479e8ebf0d323b8435291c50cba032434e86d30316138405080810b8e0052052c13f10690056057817101923afc34e86d30d321a948e283d31a0a1a5c01c8f3d0d3613240458015014a100c1ff80ab01623442055c0ab17fe28547008e0301e2163c73684cd01f22ffc23e811f0bf239ec14340f9a43a0a9489940ab8156163c2368dfe814b003416880570606436c6d685bf014a34ca057c6c31d7d005600685911d7e1a743698d0502e2032434b8057002a091c1818021080602bc05580b188da34fa057c5931c0502ae078817902ea11b45fc40159d7e1a743698d05002a100c05880aa802b3afc34e86d31a0a1a5c77b84c901f602c405591c9015e36d415585931c9e380c2b08014815f081405740b188da36d40d182ab03cd02be2c88e6117a205e40788174815738046d98d3f014b0aac09f921c814301a40b880c91d7e1a74369818b0a3e341434b86e90d36015c0508c49014a003462180ab17be0c0c201846d186d02ae0d18f90814b2fbc12190db03f6100c0c98199186e2b545ef40a18c82115c0348ebf0d3a1b4c682817101921a5c264820500723cf402b80a1041a08241318021015602c405280af033a3a5461340a597d62fc40528b9e81632f2c5de80a5173902be0ce85931d2a3072055cc1717d2164c60440a182e2032475f869d0da6062c28f807f02e2032475f869d0da6062c26480391e7a0bec38d870b0e321bc428f86990d4a197434b87631df202842ed85cf0c8218fc14e8edd04263fdc05584f2814302845ef40a5855204fc0bf91d4814308140508c2104160a9c5e34069801a05c40648ebf0d3a1b4c0c586990d4a4714270865d1dc21a5c3b180391e7a1a6c02b840700d21fdc12580810c7e190427940a198422fbc0d18e9481030bec38e827900f6042203fc17101923afc34e86d30316303c6058ebf0d321a9432e84c902e200e479e82050a32139404082631be601fc7354081801a147471280c9007205c476d840308da387203fc2470486000c6f081a31bd101f65a0892503a6294203dc5ff1f7d0036006807d0f3a18ac30588110af601fc006807d0f3a053c31585d11e3601ec050882f052a1f9203fc00d00fa1e7403f862b0c1620443178f1b010202943f893750fda124c08f87c8814b0294050c00d00fa1e74315860b10224dd405085830b890296006807d0f3a01fc315860b102218bc78d8049105a12242c188248103003403e879d1e36020440b800d00fa1e74315860b102215fc006807d0f3a01fc315860b10220294317804926ea207c2428822814b003403e879d0c56182c40885c11e720286006807d0f3a18bc24784890c56182c40887d31d562a3a040c00d00fa1e74315860b10223c6c3f893750afe1fb472987ea80ff01f43ce800d21fa1fe203ec7f3014a1bc4006807b00fe01f43f38c93101a14ec07c80b080fb0544052807d035e0204406835b06c10206052815102be01f61e9800d08761d7c37f877900fa0204148828b01f6177c2f085d5014220342a98e5f0666191c05784c51011054605286ff100605443f3817b253a01243fc417b801a06bc3fd880d02bf06d43ee41518de2003403d807f192605ec40681af0a7602c2052c15102be200c1e480a482bf057c0cb87e7035e1bc40a7807b00fe084413280f90fad065e011800d0ff60ad405241518de200342fd807b00fe0f4c0a8880509c6065c0d487fb0fde169410a877304c218fc85a882e83531bc40d7817b0fcd065e1e981a9035e065a0d4c00d0ff620320cbc6ff032e1fcc94e87f8832f1fcc0068805148220340068627037e06f40e480a5022e16244a6806082f701ec03f8fbc82a31cec0a8880482cf189c21c415d815202620a7c7fd029e00340ae80b91e3613ec40b415d901a053c006857b254e20420a7c7fd0f3a2b0c0a7815d06ea057e40686f100f601fc3f38c930b46485c10b415d901a201400680b909f619ec39d8e630bd2179c0a8881713e6200a0a8c08100f6168482f414f8f3a4424052c75f00fa020405240f98fce1d7c37f86f100fa020403d807f035e)))) (q (q (q (ReplayFast.packedGroup 6 0x181c5ee8bc500fa076e242843282bf18140e18c4118222f245f08b67189a034c1fd8301012207ac04780350492057c16c8c22822b047c013800504c204520e6cc0d071e301a08ac6050c06181c0e182c3233216340018c0d177212a40ec8091006a07ac1f291cb010216c48bc808e804f009c85e824f03ca001430381150102171c0cfc60505560acc2358bb9182a300c6098655011d045600286050c060764083c2ab1771009e12781e503c2007401382ab0c0e105408f811480f7027c1e1834707dd00ee01d807a81cf168c359407b80f629ea01dc581007501ee01d867300f6180c73340b1836a28d2041c5fd0ee61c24484407b91d2020c53c80b1127601ec3228330816300ec2c3807b0c8a29e4126895a8107161c01d407b80f6256c51d803a80f701ec4e0803b0b0e29e447492130f021c140d982911436020c7378a5e8107484c3c08705260209ec01d81f301e6277c0fc82d1025207343b0886880f723a401d819f0c8e08044e0403b80c2242c53e806101ce171403d80b103b6020c3458adb00760f240fd403b816e29f403f879d0ebe1d3c01d8107201107ee05b807f0f3a1d3c37f89e515ca2bb459a8455088608ba083c0b707a629f403f87a50ee21e6c72a879d0ebe1d3c01d8a63151e2074274904720ce29fc8d68527049638a40b7810683cf109c27488d923b5020e53e807f0cf63a5c73282cd0106027c1398b2b2026114a041c98712fe260c4f980831301076e024868a816329f4030807b01ce01fc3ce8a790c8a02c4024897d1166260a058ca7d00c201ec03f879f0f3a29e42fd8645016e1a1c2d080b113c101ee53c807b1eba21a2073c07f0f3a29e42e2820502c6168c37d807b13da216c47084b113c6261427180e713c106fe0e681be80c3026403041d5909202020e0d005044906fe1688092810302040b5c0a101db187433685b51956198c0c1908f2169020604085b521ae329407640818142187433685b50cc60b9c03f87a70e3a1e743af8779010203ac53140818b6a06ac1da809909ca05ac65a80a10ca6020485a831b11fa25cc9b68ad08353170c1e041978912065a070c77b0c860802034cb3900d2081c66f40a1941a19c417280e114ae3f6c05082cd1d32025c89f40e19b2a06a407080b50b7a48fa0d4c2cd2209038613582e3012a038416686710622189c0d4814102d106f63388fd683530b343388c5e834745e44dc419d80fe2ca2076c66d22a203b42e640758b12161c03a4139a4da48a420382d304fa1c74382869305f60bf494e8e8f01aa05c409c419b836e010a09ec2cf004903e60b7823d027a1b4c07c4099941a16d461d866d01520c7404c85132105065e2478a8e81930b7418780c88327189c0c94167823e285a03fc07f0c5e120482c407f8c4e065c0cd807f032e066c315860b1e3606740cb8167033506762c48afa8337066c024862f0c56182c78d819d091e068c2c189b102c62d320d1ca7902c6261a0cecb4302c626aa0cdc62f0c56182c78d862715ea160c7f14197832e030444d8ca5013218bc315860b1e36121424790090b0620ac0cd8f732169066e3138b2d02c6265a0ccc17f1521065e31786270182124c755821a83272a5c24681c88317256c0cb89690316064a0cbc33f126e152c8178795060e08720c9c7e901821a447da842712ba00fc4b0418b926e256c19f87e9087613fc4b588371e3625743ce8f5d0e9e087401f902d0db105fe58889c482f7191c17f82fb043205bc281400d801a3f4a0bcc00d119d05d60068ffc82e700340b94147801a051a0afc00d1db5055600688b882a30034344414f801a357a09cc00d22cd042600690b2820f00343564017801a005a07fc00d0d6d03e60068f8481e3003478540c9801a1ad2063c00d0ded02c63228a710ad629ca03dc07b0a96189c09c83c480f701ec4b780c70c0e3e04828407b818e02c4196807a818f049c2a585c5018e27b44f188470f6e2784064862d13ca0554073c3c7110213da064c54b0b8a27b478d879d0ef2211c4f1864501f641fc49d85a30aae112479140c7818e3c6c3ce91a1020229ca063c1270a961714575888902024bd2058c049127501ee4b785a30cd1013e02484ba8087168c375401392e64cb44ce40098a96250c0e18581106223bc00486531cde250c9eb8eeb25da020433586150026010c15f80df01b9010e33586150c760afc06f8070802700244a18e6f25da194c0408013070a19ac72583830056007c50180430c76489c6be814d18d1010e73a846712d900be0fa80630d5e216a009c0091cde250c32980810cd618542a585c703864f5c9768eeb25520afc06f84790085002673789430ca602042a58581001227644a081c3106209c4466878104ca1b9c00981f4801302c429b8653010239bc4a18831009e168c83d877f0f021d54382802f00f6049c8718009266e0a3c2f0827d05020a445268a2f11be32cc14a819b1f76277a03dc02f128620c4058804f0b4641ec3c087050a96070c73782c1253e360c517826511bd00be03d84811cea0af43298081070a16044a188310162013c2d1907b0f021c14145827b0192152c0e18e6f051e29940638265005e03ca063c83b0922247203dc9431062013c2a581c31cde3d6c532826511dd013e4a1804f00f6031c31d80e721c6213a073c63b0ca6250c73789731062) (ReplayFast.packedGroup 6 0xde922808e805311e40064027801a11e4013803b00520e441cc8c348053009c01d80050c9617345b2838d07262d8408c8b5e804f009c0108b66804f003423c8027004230e2013c03b071e3104010c46b001b00845ad8021001a2d9c2368b6100b62d945b583f900be180c09f802716be32b478482c505520aac05c8b5c804f00340108b67027e192c301860707560222010c00d000a192c2e686050bca180c30385e900ae06b401380ad00420e141c7839500ca0d8c014811907a611fc0e68c3d17f212ec77883f90a2e306c03e842080430014301803b01a60e941d08bff1896304461783f9058a008401b82a917c2035c61140d3807600142f285e908fe0eac0698c07180a2fcc18a8037081207bc0f68bb91f26000a069c0050c060b1415482ab01a630a45fb8c3118322f5c1fb823d02ee07b40b940d3800a00dc0698c3d17f2306c5ec83f901af05dc11e81ed029d034e01b8057000a0fdc65683151e12102406180b9180207b45f140c3800a2f540f68bf4817300140bb810901e208f45e840ad800a06b43018c41188a30342368c35080602b401d83ab058a30b415482ab1f92307c5ee8f09021102b632586030c0e0e14044c5310975009e0068089188212a4236813f004d0226002811f035a0034056803b0952472c0448ccc815b001432585cd001a17942f4839500ca046423f813f03990196617846d00c9022662583f9024e04dc9178b9708463d44280407d8e8208f40a34065985230b41c78b5e80bf0014032400d800a017c0068065835a03645ac405f80be046c5ca405f81d2181c03293a700bd019609b8c0c80bf0014302864f0c06181c84c9331181a2f141f8823505920b7c0ec400d8c96120429586030c0e00345b583f90a36017c3a386d300fa046c5a880e900ca4e9c44a933116be0e140568b4e80cb001409b8ccc801b02241cc80650a36017c3a287470d361b4c006812722323d5c65485010172030c09b8b8c818705c40c740b98c0a181c6028bb916fa070c12080a1813e2dea006c3990076120400285e50c0e17a423f80a117e6105489480e9213200dc0068bb881430014325864f0c060b2478c82c480cb00141cc864b090217342f286030c0e17a46008065182611fc162811b00420a4c0908b9917c642640928bcc80cb0e6401d85830142304c09380051802192c09b82b91732405c019806517c5028630190af18250226002860305ee02246008c1305860aa45d882f91849022632584810a56146c060407d96b645ec09b8b5316a205c4275405f8a360fe43028607084610841c2839907260f4c86440418082017c5aa81ed1765017e0f78f76808300145ac8bb703d62f42013c1cd007500360f78b44800b00342f3804100fa010400685e700be022401380050082048c08f800d0c0a192c301860707020dfc23c803b04e614bc0e18e9b112a2f243ec87d5193e05345f04089800a047c006864b0c06181c04480a106fe11e479b852f112a2d9a050c041001a179c02f4089808200342f3807d88da017e2e39268808300140138605055601041788bb8808300141558041024e009c0068571242a180c0d7805f04e6036c0cf893280bf160c0064041800a180c08f81c8800b009c00685e7000a09bc13b90f70b06171c02092690702017c0614041804e00ec30281c3001a180c3038f270dde15d400e802b06d202240ec80b912ca23cc0d889ca804f009c0028ae70c060b0c302860703862ee40ec83e5012202049bd808f05a6300a013cae70bca17ac301802704a2093c9d44027800a4bb49eb9163023e18140e18603004d003600680df000a181432786030c0e39c42c683b11e5e105409d8f8307e2010202fc64f0c06047409182c51d8d003603e800d0c06001430281c3004f20648bd82c900220f945d4812f030a304427e846b24a100363018277001a028440a865e801b180c03e8605000a070c0138607022200340e481d916aa2ecc5dc805706022e8c5dd8129025e04841238b8f179200f4998846b177e0fc45e68b0502aa2f12006c005004e180c30281c314ae0f4c0068b5517662f145dc80570b8e16340698301179e0e145d18bbb049205ba006c005004e01f408886050c0e023c02f800d11324aca006c0050c0a01f40088027091a003400286050022123414980270c06048c06b8ba517c2163423584a117ba10345f140d7800a1814008848d14ae0bdc0f580d7248a1e3c0bb824705b6480a06bc1eb006a09248de86e11df21cc434b86050c06163487d83851d3642dc7ec837d18690036302800514ae0f4c301800c80bf0014302807d0022295c1e98603004e181c219848d00be00365ab8b5b00b20c042e3858d16a62d745b28b6d070a035c3f182470019017e002860500fa00443038433091a182452b83d3004e015c08a83010246057c031805f03d6171c5ea8ba517ca2f74125816f82de00320afc605000a295c3f088d11d363b148a3891e822b18142f285eb056e000c60882d108da07ac1778c070ac624b2088c6030c0a070c30382c516b62ee400181d9012200440f580b912323794468407d8c0a180c2c68605000a04540e1811f21ee09dc32f80270c0612a49bb807d03b22ecc5e28bc91ce6044203ec5c726ee181400281c3024e181c05c815f03c201f40ed84fc80fb18145d98ba30a4201f20f0c6050386)) (q (ReplayFast.packedGroup 6 0x4514584818501c6036411e876f026205dc27380c8826b09b453f41258b42433a08ec84d1521046e05382cf056a2632036cf6d03fa01b208cc1df076600ea002c0050319045600286ec8223001481f4109800a4242083c0050bdd03fe00291f281cf001412c40db800a414206bc0051fb9034e0028ebc81a3001478940cd800a399a063c0051f81031600293be8187001489940b9800a4e82056c0050651029e0028650814b00142fc40a181d231da04bd2b50865022e002862527c5020e7668bec806f020c045803b002600dc049c00523e602f201bc037012e03dc24490c50896024c9314097810226e452592f912a100de30680f7006e025c8158198812f183431587a70f3639543ce8081012e0cfc8f089c30df604e44c7409793de1bec4c4403781022e24581866f091200da049c9b70df6253a045c013017a024c04b80f700e63284150808a812f00ec009806514c60cfc24480bd012613e404b862701ee0d8c75a8ac5014213e425282ed209238d2050c4f9058e0bb48248e04812f18243068a32812700ec00980650012020c0408a63091226a43aa87a5208639445194083802602f40418113021a03dc039808b8d2a28e444f8cd1165d020e009905d0179004e032803b0026020c51889db01162b5c247807307ca4642045c0650106004c01d913d0c4e0bb45c28eab09320b1c43d84951c19020e0098eab0026020c30e808b20aa0aec7b284791f2d022e30e846b011316d48e94083955a2894032801305a6020c044827d01164a04869408b9d56004a044c0c1039649dc755835e8107289416980650106189c009803b09620b1c17689650112216c24a87ba81130b4c13e8b9b106a125401b408380e6004e032803b0026272a01bc27d05a62102009c01309122a42009c081170a004c3cd8707030e289201ac0d5018d004e8218b748013004c0048a6480632fb401d40139cde00d2004c9c7006e004c01a803100122a7c4188a3480d718fc0414037947600d2009c03500261e5451040138062087401b8185002601ac31f860101ce168c04488ef036e168c7998e450e35022628b863f016e4abc48a40378062030401a8581043a004c0db80350112022c04980a5006d024e59192131229022e3c0870519ba0a42044c013036e02243c08705176902263a88034802700d451d8012810b09f4169870080bf124401d401380be267c10e803500261204253849d0076029c4c84013810a0bdc009899d00be087401a899f0b1600ec41881c30922354a042c1cf006901ae01a8a9f001200c202fc587006900c6018803580be2a7c04c8a9b00be2a7454f808110920264035913d006901ae02f8a9d01162a7a02fc05f000a2a7403580bd23e6258454e806500d602f433c8a2114ca271c956929f0902014a035c06b12c22a7402f92f9138d017e329805e80d701cc035407d813e0d442c6406b800a47cc03a806b153602dc54e807f0f3a1d3c37f86090c7e271c0608a8d045e1ac424284550bc23e7a035c075153a01fc3ce863f1536271c541856b15190196002918a80bf1eac54d40538dfa395416a922880830cfc01d40378b1600ea01ac94102c62812018c587153500a60d993ac804f1c5407f80590531003606a8171018d001605680050c0e0034327832302760032002c005004e003430383b1005210540748b4a805300341d78c0507623044606864f0c96181c5d48521151e111c09a832a804f00143028607007630340148c07023215bc0138c0520ea304423383e918262c0428f8ba88053303401d8029070e3012014c00d0c0a181c023836306d20c8476683ec800b192c86a8005180e119c2984005800a003486a83b100762fcc60680d90a2e1814303805b07ee0e1c602839d008e0da41e9925117520c8421083ed0e8229240ba8c02804f003408c83a9180a00861c9803a801b009c77180ad001a00a40c1802100fa001420980650cc2097c7cd859305ea4fac14982f700622d6c5f980030f622f9a018c2a9005300a403e85eb0c0600c4049805e806300140148bf500fa2f5411d8b5d01a2030c01383850c0a181c17b82690df21a6c91b8fff00d600cc5dd812705c22e4a014c031004e193c01480050c0a181c01a84a10766014c01a807d008200dc2f5807d0c06024c52240379fd6009a01ac5e500fa17ac301803527520014327864b061900d6013864f000a192c18680888063001485a4021801a0efc01380210142181430380b9000a192c01385cd0b4e021403e804100520e1400684e500622fe45ec8bc1047600d46ee8205006d00c6002800d02fa028432585cd1dea02140d68031012e0312018c07d0082009c1c280cd077600c401a8b76819b01f40208027070a00145fd8bdb17862e0c11d8035041a3772062c005004e42d4006817d0142192c2e68ef5075601f40208085070a1814303804d06d614cc1898b21097a031461f820f178503161fe83bc810b00340be80850052009c1c285e716c22d8c1fe83190b2e099c0628b6509860f641ea8b4f16be0eac0ac91a8817309047a183ed16f502862f3859c80a7014c12081c301423d12010c02900420eca056c0050c961732044c6050c062de40668b8480fb009c00684e5000a193c32585cd0b063e4c2d39017217e08b408380378c0a180c30381d9010200da032c66104be065202fc2c31805) (ReplayFast.packedGroup 6 0x234204cc0ed1cde3e3c30e90d70b6a02640448cab030642d4128908f035206f204cc0870132004c07b806d01f306d404a40f78026168406880c325e60254009806d204601fa068c66d019a3b2c07b82510c3644e435480d108e2214207bc5bb216103be05f8e7e81c7106401d40d780ea1684009c0131555034e009811a8193004c76f40c380262aba05fc01303b102ee0098f0e8143004c4c6409d80262de204dc01314d9025600989ce8127004c4cc408d80262aca043c0131511020e009896880ff004c514407d80262a52037c013102901b600988f480ab2354009c05500ca01bc1138012802f027c06682cf0b92035c115401380de0b3c036800900fe020c0609105002e2c2c03e9255170a0a4c534807d002606743d3871d0f4a1dc435f8609002e252479284e900de2a1c064899b10e600ec1198a91090a413c1eb8a7e810703fc037407f802e01f4556406d802e01f4556806f059e441407f8013002e182455489cb01824a9c3ce86ff00e601b454881af090a4b345bf811f10e501b616780a7079a142c7b9806c80df01540098017155201fc041805500de005c953879d1bb2272a03fc05500fe005c512408380aa005c4b2407f80fa189c3d5801700ca01fc3d3871d0f463c7c3ce86ff00de189c4e5896514d24c04987826503e209ec0df40818e1e163203ec0130c4e02040ea816b00fa187c04c85b505ce02242c681ab0e1e131c22e80d1014101f60b581d50102004c313801d022602642da82e70b1a117410188be8073035407c4013807215ec00b8583002500e603e8087050600e435485b30cf237a42e6407d8af601fc3ce86ff010e01f4041827b002e3fbc14689ca810701f42d98eb10012021c14282831f960c14354827b0bee01fc3cd8e550f3a1bfc311857b00de03040698de9269a055c04684690c9a020a046c017135e4c045094083850a0a0c7af809c80fb021c2fb807f0f3a188c2bd80170bf601f401c86a90b66034c9a6894921721dca01cc087059e3f2c2d98fcd050617dc311857b019a023404182a30072172c0a58114810703342e58082811b3cc40e34083859e3f2c7e68087050a0a0c11a809b001e4f641938583010600ea03ec57b00f9021e2a086f30186188c0528425010e030433c8df0810f1504004808100fe15ec00b8ab9155901f600b85d880df005c47980558c4e013e04c87aa806f13943978008802f005c0398036802f00dc049801701fe00da00bc06f009e06bc03f879d0ef2015409280811516013c02a80b70a96436403f879d0ef206bc09287a50ee21d7c3a786ff00de00dc31382cf018212144e190f105160dec8d081c910020a0413f8343067203ec00b86c9188e002408b93c302d23cc45d5822320c5015603f879d009e06bc077404f8a9601bc02a8363007600dc167807d0c4e036c0cb811f009e407c1648e1480ab4dc404080b700de015447080872156246c47f8912810f0204442405580de020404686e30b42025447589c3006e0b3c05d807f0f3a0624508833301f64f0c5d5811704ce3c0402a8086811b02041c2806f00fe1e7c2fd80091efe2a2c2fd807f0f3e01f47bf87a70e3a1e943b8879d00de2a044e188eb0182298465e904f0312023409a40958c4e01f4040806f00fe1e943b8879d0e9e1e7c2fd8095001203dc7bf80bf21ea038c08081c8812b00dc03782cf014e189c03e82c9016e02ec08388ff0212172c1678235045a025478a8b3f04aa1ee2084c0b7107243c446441078c4e01f41648081006e01bc1678a8f0b06172c11a822d1e2a42fc59f891b106a052448640f78102002458c80f681c727d4060885b01c6275207bc08100fe1e943b8879d00de298c54788b3160e222c05f80e281df03bc12988b3151d03be0378a8080fb00dc03dc2cb022101be037807b01ee01fc3ce81af234203ec83f803680f701ec01b854b01de01f404f869f20fd03be01b80bd9dfe41fc0ff810b021e404203dc03720fe00dc03780f700fe1e7403d80fb0216043c8d080cd035e027c2e48f01202101ee01b806f01ee01fc3ce807b1fde468203dc0370e1e01bc05e86090c4e0724167910d035e06d477f88ed1d8a00241aa807b03fe054c01640bd80de03dc03f879d006e189c0e4870f01020b3c886874f152e064c08090f500120d5403d83c7086e07fc158406f806e03fc01b80f700fe1e7406080bd0ca601f44e2806f0382002203ec0370a96189c03e40bd818200dc07b807f0f3a152c31383c9001201bc05e8a0100fb0cb403e40bd9f1e00da037c4d9090a03ba01bc065006d00fe2678008806f00fc01b810902c602f443080c11166257201fc107006f04240b1803700fe1e9c38e803f12d605944ac403f821202f43af874f00de1c3c87d81630182257c24281e7007e0022037c10902c600dc03f87a50ee2189c01d80c10fd2062c4ac848f12be01bc00480e31d560722084c109006e13fc5b89371017a1de42a581310b461bec4e888e1027205fc27b84db001104e687d8b7124864f644874131a1f62dc40c5895f248604846ed4109a6e200ec01b80bd0ef2042409886fb031625740bf8891065a259a084c4f90c3e042201bc54b006d02f62a5879d00fe00de01b9371017904c6098832d138612b401d833d251e2732098ca3d138604c4500834109c61012098c8e109c605fa064c493207a))) (q (q (ReplayFast.packedGroup 6 0x2ea03ec0a900ce0b4428b80b700be03ec04480a701860024272852300fa1f12033c0a900ce026c02fc07f00bd026e04d80aa800f01940098d6b000e061464580a5118902ae03380a900ca35dc0c289be814f019409380050152056c0ac832308a6029c64c8dab1aee061446282ab1ba5029e00980050c72029a052c4a700c5019e42d8013000a051415e80a9013a38f403388cb0b160372033c01300ca00140548145057a027471e8d6f09ca050464580671b3a02ac0f780dd0346298a033c0130c6e18cc0d080b900ce029409c855d1cd2070a05dc1330a5102ae64580131b3a07bc0f58df91b9616149084007800e35aa054c72b018102862d18784813f004c31f83310b0e26ea04ec065136a26fa04dc0130c760012041c01308763ea405b4081859e32ba002c0130b160012037c4ab0025001600990e30009011e1f8804722e5001600990e100de01240418081134603340098005028636442c38010810301bc0098049010618d40408d91019a004c2c3800500210206243855d20fe3bec759406f8092384c040846d00dd0206009800522ba0fc42c380808107004c04d80050106384c024808d20ea161c1f480808137020c898803081073d8c3d480130c62156405c40059aca01fc0028c81025e04a47128d1b007a020a002cd65024e0014712812b1a3603a40248b4a800b004c2538013024e3c546758d6522621e3414b80791e6e346c7098d91016637bc0958abf1c4a006c236846b0d4e0a4c30c8e1d1c4e11947848f11062a100c1bc80fd0ac200140014097821636a204ac049012d007e3c6807900ee345c68d80b5003e04541c18d18811b16040094087a222004a041c46d006101fe2c5801280fb1db42e98e5a80eb01d403e8c8901ee38e203ec0ed021e323203ace35190e0424718406da1c2004a027c06303e9004e02480650025005e14081508027025403a807f016e013c6ab802f002e02ec03e80c101061924382808701ba01b40d881250b12004a043c02f017641a42f0930100d901d603f80b7009e005c01780bb00da01d400980f9024901fe03e80950152004c027807f0e061df407f918d010501fe04d80a90026013c0178017011a03fc04181b700fe0a2c3c0836c80ff1bd438e80a90c7e004c28b81b725360494080810309c605ec132806c809f01f404a807f03a2021c1a0804e80ff005c03f8023002601049b880c080ff00bc05d844d0392137c04e906b023e01fa04ec023017d005e00b809d0046028204ec01701ae021a027c0750025005e00b80db059e027200bc04f0026168c041802f002e023403e80c1026a027c03dc0c907d9005e017808d013a005c03d804f0026026c036807f0162025204ec04f0026168c0414017809e004c2d18083009e02740628017262614148ca8f0119a102762a493130cfa165477f408b809202da039c13115e6042c7108d43097e386a030c06118f6042c7084061822a041c63e405184fa18443c5404980e601840e18eab2212012402882c700c200bc04e82ed0236362a030c08b00a20182045c58900a200bc06580bf03860194028804905860bb404e8d8a80a312740248617015610a425a40498092161c024805100c101be7098c81021e3872028c58900930124407814700de039c9774049809201bc214853500a2022c76440518ce601ba024c06f25de0ccc0a380fb0092014417991b111550146037858b0ce60c94977834b028e043402887f51bb5039e0868051093a189402484291bb63e840b380e680df051c089810d0292488c1a4806f1bb505260328eab0392051c02480bf03860b248988c6100c601b20a3d05d01824af400981470b4610a40ee81c9221202540db85550e36026c0c28f3300d9051e95e8049010504e62388463023104d606e8892826304c471140718a6e01c4126408181020cea098ce27097e351a092c5fd045103e607c8012823701cc05f41179af60424638403b86e200ea08ac387007504461c6803a821f0e2c01d410b871e00ea084c3910075041e1ca803a81ef0e5c01d406380c600ea077c48b007503b61c4803a81d70e6401d40dd890600ea06cc4bd0a29034e25e8e588013134400440d189ae0022064c3c70011030e21880088127036404940af8bfa3dfa04cc6131d49024e1fd81788113136c4a540818a9617b2011c02f004501c632392e2805f00bc17b8f8f01320b9c03892a3216901c67c780990102161c0e1858b007600bc06884ff0cda415c03884fd015e0614044407180e218ec06e40898d5e0042040c0d109fe030c04c8f8f02ba004c29b8081087602dc04480c901dd022627f8081087602dc01780991f1e0574173861f0cda034c2da80eb011200240d5871909ca109c1da897a810303b404c8f8f02ba004c06880f70b46020404940f79f1e02640ae80bf01a2030c04c8f8f02ba032427f801301da14dc73f8081016d03b604c8f8f02ba034406180a1010e03b4064c0130bb6025404180c9258103b604c8f8f02ba034406184ff002614dc05f8e7f09c20302017c02f10fe026a017c9430b0e02643c98a6901321e4c47384ff018200bc2c3858b01321e4c07683e500762564909877f0f021d5438293010522178407d8cb3257a298a017c66d0b0e162c04c879301da0f9401d88c51272484c3c090b50dce098401740ed81a229aa02ac0550b0e) (ReplayFast.packedGroup 6 0x109c075910e800f158403f85a70022001a001c07f0b4e15840088003000f006c83a80cb0b2e166c2e685f500da00c4167821f02d1000e01185a70ca60004008800300fe001c00e80bb0ac2169c04881051e0232240f1800c803b032c00f85cd1ce202ec0828020800f01fc00180110196007c2d380070046173473886530176008407e81b50139001e0118003002200042b086530b4e001c05580911e02078c05d8b810069001e00180110002194c0da80910ac2169c78081e30176026c01a4003800601fc00880070ca6008c0e185612416007c2d38f01211602ec03a8c6f00920192003c01f004600aa001c011003601fc067801f007a008c2b08c69000e31940f1800301da00746318049018d00462b085a7004a03fc033807f004601640e1905700b6004401f81c3003e03ac086405b8ac203fc03f806720ae008c0e1802501de016c037812d01ee04246848da10092167a037c0ff00ce01fc01180ef00b6169c2b090570386016401fc03f000d016e037809500b501be024811c80cf01fc07f8025003e158403380230022070c03790571b5101be00f8563007e35f2033c0ff003e169c01180590386019c0318c69205e06c40d989ca80db032c06780ad0b9a039c1c1406781fe008c31f88ab118623cc0388101009223b202dc0491195016603f802501963cdc2e6405181e6277c0948070808f009410e4035991200362b18c6c800f31742b18c648003001c000805e800f000400380231395001e00088c30a6e0b4c30781d3000e016c144400783a60b4c14c81d3019e007c16980010526183c38686930e161e1c3e3871b136648a417d82fd06de13940b8804908fe030c0578eaf0126001a000c5a90b56183c000804700a20b4c01a805903a60032028c00100a20384033405181ae0004036856305d21ddc37e805100d3097413e80610a6e152c772855300d210f487f406d8a6e09f4307806d0ad21e24349829e80db074c0334069a1de03ec078907f017d01863238441087e0c241464053848a4a72028c04900fe0104062404780024a7c2d181b725e500063298001008e008c102827d052603c4064828b0dfa1c1c07e8098808f008c169800104fa2e6c479400184fa169c000800b05a64e5c385871b05f6098406585cc8017008c02b40018002008c064400184fa16ac30782d3008e000400580a31c2e28d438581bb0e361b5c7ef82fa808f0b4c2d485ab0c1e003648486930e161f1c38d8ea905fa003417d40358a6e09f4169860f00a20a6c0e281710e121c3438586ff0f0e1c6c811856905f6016c01a4003834a000a01fc2ab000500f609d8002806304dc001402581ca000a00fc0a50005006e0548002802b0b4c13e8d7e8027036c029400f8006029408c4003810e000a004d1b1000b040410e4003811a01b4236800300da01bc06c8005052e00c2002c003004601b403780d90012003c0088d8f1b1a0454002400f80da01bc06c82cf004a00c2004c00300da0364004803100da01bc06c813d00da01bc00280d9009244c400f80c101c601e40598077003a3cdc8ae80b5040601a2004c003004601b403780d9009200248ae8046801301b406c8030800700240908023000601b403780d900923edc7b1836303223184007801300363152009c06d0092008c06c907f06c5003e83f8010800701b403780d9009201740078063000a042c01180130062064477d8d8f03d600440408002802711b4036400f80da11b403680d9001e042c002400f80da11ac01180090242388402e806d00de0364024803100261ea477d800f1a3233a400a8d6080270024090805d00da0364232812301a2034c01f400980da0364036806f00da11b40368013000a487423584650046018401e800500c205840048c2b00e5034603980d081af012406240b5927a04044c4404580723b4c010402b9f0e011401581c6807302d401c80eb0222322205acc8b1c6e042471e409b813a274201ccc8d021638e2015c02b003a02d408780df005e032c011808d070601dc04d8ed900921b3c01c409b81ae026c07280768073049c01080e900ca00e406e8f5d020500e67248e471bfa35c402d83f7007100860108e391c7a045471a4021804238dc0768e32804300840888e30821f012401580b5011a0e0c0118efb023104366d581091b4d041e01788f680cb03a402080fc803701944bb40138036004a082c0651489040e032907c81ff28ec00940fd80ca2e1207cc065156103c603283e481d3019483b40e780ca4bb2072c2bd0025036e25c801281b3129c00940d78c32004a067c6170025032e33980128193019448040c580ca298a05fc06511f102ee03282ec817301944ee40ab80ca28c2054c0650581029e0328902814b18ec009409b8c7a004a044c065115901f60328ade80cf0194473405f80ca26fa02bc06514d100ce0328a6a800f019c02f80a90a2e001c04e8653000a348c6b58e3f030211ac71e812b10b604ec6458057019e00cc0448d4d02da039403e810501b21ae435e83f3081e104c2058ef701e238dc7208e3b0b562e82044c46b1c7a11e48fc8e37214638ea03ec0e5192a343a003c00509ca02746b6813f000e216a033c065000a194c15482ec80bf004c0328653000a019c02f8f1710b5017e0328005024e0b040548517016e017c07d807f00fa298c465818500c6)) (q (ReplayFast.packedGroup 5 0x26bc03e80f514b500060028001004623ca000c02300160014512800f0022011c0808013000a000430780150e321efc32b84e512ca099458492510181005600786ff052206c481740138046001402b400b80020014007827d03a62bf40054011800a01240118a90800b012400288ed019603340248005018a004400780130c7e01240628a1f12be0094028821c80230014024802f152d00160088025001e001400b4011805e005451580010c1e006c00780110a6e007c067807f008206243c187bf0aca195c1b784e508fe3d7406184e90181005e007801100fe14dc02082f28023003c00e88350202006400b864700fe01048d2877f0eaa00442f0844e802f003c00e8835005e23dc00a807f020200043078537008203bc8c087530e9a1df43c38e550aa615942b381b9007643bc00b8658803b003c01788f70c7e032c00a80250106066c06688a8802b01fc0078041003a0004010863f01960c5c309827d0a6e180401387790dfe1e5c12e8069084e03fc00a80371161009e0008021062e1efc93680cd011100860c48783114900760208537005e23dc0da805280230104227806121dd003e0248011003e01fc00788cb01ba416406040118092007c03f800f119601540209059016e03fc024800f1196004431f80a1114d003e011800e802700040e982d30025003e00789ca803301fc0774013a4da2c9c3e085df0e4d004601789d0801f00bc4e8804900fe023402f800f004a216c03180ff002624fc4fe80112425004e07f807f001e009442d806300be010449b91170023483c014400f81fe01242a58003011a004405b801300be0064936800f1289004e49a809f137900467ae801a801f1f0c4524003811a000c0008aa8800703fc00080030036032c329800d001e02e407c861104fa408c37e87070539003e00082d3001e25142d181d7036624a438c871703ee1de472a86dd0aa1003e1698001204606d411c86fd010a3ecc203870702e208fc06a80270b59003646980a71176168c0db929f00d602149a385190026249a003c08d14b1000e000808d144d000603f8023009200040088003000e006c093801f0ca618fc2d3800d11ba1f6c4718041085a236c8fa800f0042024400e4021817a236a007c5610b4e06440e190a100420814780802d0ac613d40258cfa801b000c003805d001a0644007400d8b4e158400880010006001c0d3805d003e194c08b800f003a0d8c048800d04ea03f405d80448043017490580bb00ea01946e781091ba1007608680eb012d00362d391f50022000c003805d003e194c05d800f00720ccc1b48191013a03a402681b51dca01ec086877f09b6) (ReplayFast.packedGroup 3 0x1fc011808d000600040054003805e000400180050082001c00480ff10a90026004800e800f0014020800f020203fc000800f2362259a002c0011551000e0078001004a000c5a68a5d00820c5c07f89b08007009400780050002000c006892d000e09f497f8ea703d22bf2006c025001e001400681b5016200447ae808a802318fc0078001008603fc4ab400d804a000447280ff01960032005c0491525001e0008006800b0234019800181fe0124002800f0002041c0058025005e008c4d788a3152201f4047810104ca0a443818f1f00fe013a005c001020e00140078023005e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27903 : (runProg 6 (evenMask 217) (s27903,get4 s27903 0) p27903).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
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
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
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
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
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
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 30] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6583 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6687 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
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
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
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
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h64 h75 h78 h80 h84 h90 h93 h104 h107 h110 h116 h117 h118 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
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
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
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
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s27903 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4377 u29 29) u93 93),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u117 Z1062 117),(R Z5381 u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1993 7),Z6522,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7714,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4839,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1245 57),(R (R Z5532 u29 29) u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2242,(R (R Z6843 u28 28) u104 104),Z2242,Z2242⟩,Z3319⟩,⟨⟨Z456,(R Z5121 u84 84),Z456,Z456⟩,⟨Z1637,Z5710,Z1637,Z1637⟩,⟨(R u107 Z2434 107),Z7056,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3566⟩,⟨⟨(R u75 (R u71 Z749 71) 75),Z5250,(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨(R u107 Z1808 107),Z6074,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7508,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4485,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1107,(R (R Z5423 u29 29) u93 93),Z1107,Z1107⟩,⟨(R Z2054 u56 56),(R Z6583 u104 104),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7751 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z296,Z4888,Z296,Z296⟩,⟨(R (R Z1366 u11 11) u28 28),(R (R Z5566 u29 29) u93 93),(R (R Z1366 u11 11) u28 28),(R (R Z1366 u11 11) u28 28)⟩,⟨(R u107 Z2273 107),Z6888,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3359⟩,⟨⟨(R u107 (R u75 Z535 75) 107),(R Z5167 u84 84),(R u107 (R u75 Z535 75) 107),(R u107 (R u75 Z535 75) 107)⟩,⟨(R u65 Z1692 65),Z5761,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2472,Z7138,Z2472,Z2472⟩,Z3633⟩,⟨⟨(R u65 Z847 65),Z5287,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 Z1847 116),(R Z6274 u104 104),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u62 Z2789 62),Z7539,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4766 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1141 7),Z5462,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2143,(R Z6674 u104 104),Z2143,Z2143⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7790 u104 104),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z5073 u84 84) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5601,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2316,Z6926,Z2316,Z2316⟩,Z3439⟩,⟨⟨Z586,(R Z5200 u90 90),Z586,Z586⟩,⟨Z1729,Z5838,Z1729,Z1729⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7349,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3689⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5328 u29 29) u90 90) u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u117 Z1900 117),Z6374,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2862 117),(R Z7593 u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩,Z3883⟩⟩,⟨⟨⟨Z160,(R Z4792 u90 90),Z160,Z160⟩,⟨Z1182,(R (R Z5510 u29 29) u93 93),Z1182,Z1182⟩,⟨(R Z2188 u110 110),(R Z6796 u28 28),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3257⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z5095 u84 84),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1586,Z5652,Z1586,Z1586⟩,⟨(R u62 Z2362 62),Z6983,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3506⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),(R (R Z5227 u29 29) u93 93),(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨Z1758,Z6002,Z1758,Z1758⟩,⟨Z2613,(R (R Z7446 u28 28) u80 80),Z2613,Z2613⟩,Z3737⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5352 u90 90),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1937,Z6434,Z1937,Z1937⟩,⟨(R u57 Z2947 57),(R (R Z7647 u28 28) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4168 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4391 u29 29) u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1079,(R Z5397 u90 90),Z1079,Z1079⟩,⟨(R u71 Z2016 71),(R Z6547 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3019 57),(R Z7735 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4848,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1296,(R (R Z5540 u29 29) u93 93),Z1296,Z1296⟩,⟨Z2256,Z6849,Z2256,Z2256⟩,Z3325⟩,⟨⟨(R Z466 u14 14),(R Z5136 u84 84),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1654,Z5725,Z1654,Z1654⟩,⟨(R u107 Z2439 107),Z7088,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3574⟩,⟨⟨(R Z779 u14 14),Z5258,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1820,Z6090,Z1820,Z1820⟩,⟨(R u120 (R u116 Z2704 116) 120),Z7518,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3792⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4523,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,(R (R Z5429 u29 29) u93 93),Z1114,Z1114⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6602,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R Z7762 u28 28) u104 104),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R Z5058 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u75 Z1373 75),(R (R Z5572 u29 29) u93 93),(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨(R u107 Z2277 107),Z6892,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3378⟩,⟨⟨Z557,(R Z5176 u84 84),Z557,Z557⟩,⟨(R u65 Z1700 65),Z5768,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2480 u64 64),(R Z7295 u80 80),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3644⟩,⟨⟨(R u65 Z854 65),Z5296,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u116 Z1854 116),(R (R Z6310 u28 28) u80 80),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2842,Z7548,Z2842,Z2842⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4772,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1148 7),Z5471,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2154,(R Z6687 u104 104),Z2154,Z2154⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7808 u104 104),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z5077 u84 84) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5612,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2334,(R Z6934 u80 80),Z2334,Z2334⟩,Z3446⟩,⟨⟨(R Z598 u80 80),(R Z5207 u90 90),(R Z598 u80 80),(R Z598 u80 80)⟩,⟨Z1740,Z5852,Z1740,Z1740⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7358 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3694⟩,⟨⟨(R Z915 u90 90),(R (R (R Z5333 u29 29) u90 90) u93 93),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1908,Z6386,Z1908,Z1908⟩,⟨(R u120 Z2913 120),Z7598,(R u120 Z2913 120),(R u120 Z2913 120)⟩,Z3983⟩⟩,⟨⟨⟨Z164,(R (R Z4814 u29 29) u93 93),Z164,Z164⟩,⟨(R Z1207 u56 56),(R (R Z5515 u29 29) u93 93),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u107 Z2221 107),Z6802,(R u107 Z2221 107),(R u107 Z2221 107)⟩,(R Z3261 u125 125)⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R (R (R Z5103 u29 29) u84 84) u93 93),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨Z1598,Z5670,Z1598,Z1598⟩,⟨Z2404,(R Z6994 u28 28),Z2404,Z2404⟩,Z3517⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),(R (R Z5233 u29 29) u93 93),(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨Z1762,Z6015,Z1762,Z1762⟩,⟨(R Z2637 u52 52),(R Z7455 u80 80),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3756⟩,⟨⟨Z971,(R Z5358 u90 90),Z971,Z971⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),(R Z6455 u28 28),(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,⟨(R u121 Z2952 121),(R Z7688 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4200 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4403 u29 29) u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1097 u30 30),(R Z5406 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2022 71),(R Z6554 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3031 57),(R Z7741 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z270,Z4857,Z270,Z270⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5545 u29 29) u93 93),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2260,(R Z6858 u104 104),Z2260,Z2260⟩,Z3337⟩,⟨⟨(R u78 Z479 78),(R Z5146 u84 84),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R Z1658 u80 80),Z5731,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u107 Z2444 107),(R Z7118 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3609⟩,⟨⟨(R Z784 u14 14),Z5269,(R Z784 u14 14),(R Z784 u14 14)⟩,⟨Z1827,(R Z6130 u28 28),Z1827,Z1827⟩,⟨(R u117 Z2758 117),(R (R Z7526 u28 28) u104 104),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4751 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1126 u118 118),Z5437,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6618,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u116 Z3105 116),Z7769,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u71 Z320 71),(R Z5062 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u75 Z1381 75),(R (R Z5580 u29 29) u93 93),(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨Z2281,(R Z6896 u104 104),Z2281,Z2281⟩,Z3385⟩,⟨⟨(R (R Z571 u11 11) u28 28),(R Z5182 u84 84),(R (R Z571 u11 11) u28 28),(R (R Z571 u11 11) u28 28)⟩,⟨Z1706,Z5778,Z1706,Z1706⟩,⟨(R (R (R Z2504 u80 80) u104 104) u110 110),(R Z7322 u28 28),(R (R (R Z2504 u80 80) u104 104) u110 110),(R (R (R Z2504 u80 80) u104 104) u110 110)⟩,Z3651⟩,⟨⟨Z875,Z5306,Z875,Z875⟩,⟨(R u116 Z1864 116),(R Z6338 u80 80),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R Z2851 u53 53),(R Z7578 u28 28),(R Z2851 u53 53),(R Z2851 u53 53)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4777,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1163 71),Z5488,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2161,Z6727,Z2161,Z2161⟩,(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126)⟩,⟨⟨(R u7 Z340 7),(R (R Z5082 u84 84) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1553,Z5626,Z1553,Z1553⟩,⟨(R (R Z2344 u110 110) u125 125),Z6955,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3471⟩,⟨⟨(R u78 Z629 78),Z5212,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1749,Z5958,Z1749,Z1749⟩,⟨(R Z2582 u52 52),(R (R Z7401 u28 28) u80 80),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3710⟩,⟨⟨Z924,(R (R (R Z5339 u29 29) u90 90) u93 93),Z924,Z924⟩,⟨Z1919,Z6406,Z1919,Z1919⟩,⟨(R u57 Z2939 57),Z7608,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3997⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R (R Z4819 u29 29) u93 93),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨Z1222,(R (R Z5521 u29 29) u93 93),Z1222,Z1222⟩,⟨(R u107 Z2226 107),Z6814,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R (R (R Z5108 u29 29) u84 84) u93 93),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R Z1603 u93 93),Z5687,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R Z2426 u43 43),Z7002,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3528⟩,⟨⟨(R u7 Z714 7),Z5237,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1768,Z6030,Z1768,Z1768⟩,⟨(R u116 Z2646 116),(R Z7464 u80 80),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3762⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5366 u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),Z6479,(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,⟨(R u121 Z2957 121),(R Z7693 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4251⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4420 u29 29) u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1102 u30 30),(R (R Z5418 u29 29) u93 93),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2041,Z6570,Z2041,Z2041⟩,⟨(R u121 Z3048 121),(R Z7747 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z289,Z4877,Z289,Z289⟩,⟨(R (R Z1362 u11 11) u28 28),(R (R Z5559 u29 29) u93 93),(R (R Z1362 u11 11) u28 28),(R (R Z1362 u11 11) u28 28)⟩,⟨(R u107 Z2269 107),(R Z6874 u104 104),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3352⟩,⟨⟨(R u107 (R u75 Z523 75) 107),(R Z5151 u84 84),(R u107 (R u75 Z523 75) 107),(R u107 (R u75 Z523 75) 107)⟩,⟨(R u1 Z1672 1),Z5741,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2458,(R Z7130 u28 28),Z2458,Z2458⟩,Z3615⟩,⟨⟨(R u1 Z823 1),Z5275,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1836,Z6158,Z1836,Z1836⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7531,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4757 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1132 7),Z5448,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2128 121),Z6638,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3116,Z7778,Z3116,Z3116⟩⟩,⟨⟨(R u71 Z325 71),(R Z5067 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1426,Z5592,Z1426,Z1426⟩,⟨Z2287,(R Z6917 u80 80),Z2287,Z2287⟩,Z3412⟩,⟨⟨(R u75 Z576 75),(R Z5195 u90 90),(R u75 Z576 75),(R u75 Z576 75)⟩,⟨Z1720,Z5821,Z1720,Z1720⟩,⟨(R u121 Z2535 121),(R Z7338 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3670⟩,⟨⟨Z884,(R Z5317 u90 90),Z884,Z884⟩,⟨(R Z1894 u53 53),(R Z6362 u28 28),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z7589 u28 28),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4783,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1171 71),Z5494,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2177,(R (R Z6788 u80 80) u104 104),Z2177,Z2177⟩,(R Z3233 u64 64)⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5088 u29 29) u84 84) u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1572,Z5633,Z1572,Z1572⟩,⟨(R u62 Z2351 62),Z6973,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3498⟩,⟨⟨(R u78 Z683 78),(R (R Z5222 u29 29) u93 93),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1753,Z5986,Z1753,Z1753⟩,⟨(R u116 Z2589 116),(R Z7430 u80 80),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3725⟩,⟨⟨Z940,(R Z5344 u90 90),Z940,Z940⟩,⟨Z1928,Z6422,Z1928,Z1928⟩,⟨(R u57 Z2943 57),Z7639,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),(R (R Z4825 u29 29) u93 93),(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨(R Z1229 u84 84),(R (R Z5526 u29 29) u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u107 (R u75 Z2233 75) 107),(R Z6839 u28 28),(R u107 (R u75 Z2233 75) 107),(R u107 (R u75 Z2233 75) 107)⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨(R u65 Z431 65),(R Z5116 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1614,Z5697,Z1614,Z1614⟩,⟨Z2430,Z7006,Z2430,Z2430⟩,Z3547⟩,⟨⟨(R u75 (R u71 Z742 71) 75),Z5242,(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R Z1791 u43 43),Z6050,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2665,(R Z7491 u28 28),Z2665,Z2665⟩,Z3776⟩,⟨⟨(R Z1044 u29 29),(R Z5375 u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1986 7),Z6506,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7700 u104 104),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R (R Z4315 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4379 u29 29) u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1070 u93 93),(R Z5390 u90 90),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1995 7),(R Z6534 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7719,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4842,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1276 121),(R (R Z5534 u29 29) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2253,(R Z6844 u28 28),Z2253,Z2253⟩,Z3321⟩,⟨⟨Z460,(R Z5122 u84 84),Z460,Z460⟩,⟨Z1643,Z5711,Z1643,Z1643⟩,⟨Z2435,Z7084,Z2435,Z2435⟩,Z3568⟩,⟨⟨(R u71 Z751 71),Z5251,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1814 u67 67),Z6078,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z7512 u28 28),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4487,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1108,(R (R Z5424 u29 29) u93 93),Z1108,Z1108⟩,⟨(R Z2055 u56 56),Z6586,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z3059 121),(R (R Z7754 u28 28) u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z303 7),Z4893,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1369,(R (R Z5567 u29 29) u93 93),Z1369,Z1369⟩,⟨(R u107 Z2274 107),Z6889,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3372⟩,⟨⟨(R u107 (R u75 Z538 75) 107),(R Z5170 u84 84),(R u107 (R u75 Z538 75) 107),(R u107 (R u75 Z538 75) 107)⟩,⟨(R u65 Z1694 65),Z5763,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2475 u64 64),(R Z7140 u104 104),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3635⟩,⟨⟨(R u65 Z849 65),Z5290,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1848,(R Z6294 u80 80),Z1848,Z1848⟩,⟨(R u62 Z2790 62),(R Z7541 u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4768 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1143 7),Z5463,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2145,(R Z6675 u104 104),Z2145,Z2145⟩,⟨(R u62 Z3181 62),Z7791,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R (R (R Z5074 u29 29) u84 84) u90 90) u93 93),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5606,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2318,(R Z6927 u104 104),Z2318,Z2318⟩,Z3441⟩,⟨⟨Z587,(R Z5201 u90 90),Z587,Z587⟩,⟨Z1732,Z5842,Z1732,Z1732⟩,⟨(R u121 Z2547 121),(R Z7355 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3690⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5329 u29 29) u90 90) u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1902,Z6378,Z1902,Z1902⟩,⟨(R u117 Z2865 117),(R Z7594 u28 28),(R u117 Z2865 117),(R u117 Z2865 117)⟩,Z3884⟩⟩,⟨⟨⟨Z161,(R Z4793 u90 90),Z161,Z161⟩,⟨Z1184,(R (R Z5511 u29 29) u93 93),Z1184,Z1184⟩,⟨(R u107 Z2216 107),Z6798,(R u107 Z2216 107),(R u107 Z2216 107)⟩,(R Z3258 u125 125)⟩,⟨⟨Z387,(R Z5096 u84 84),Z387,Z387⟩,⟨Z1588,Z5653,Z1588,Z1588⟩,⟨(R u62 Z2365 62),Z6988,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3509⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),(R (R Z5228 u29 29) u93 93),(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨Z1759,Z6006,Z1759,Z1759⟩,⟨Z2632,(R (R Z7447 u28 28) u80 80),Z2632,Z2632⟩,Z3750⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5353 u90 90),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1945,Z6438,Z1945,Z1945⟩,⟨(R u57 Z2948 57),(R Z7648 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4172 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4396 u29 29) u93 93),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1082,(R Z5398 u90 90),Z1082,Z1082⟩,⟨(R u71 Z2018 71),(R (R Z6549 u28 28) u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3020 57),(R (R Z7736 u28 28) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z247,Z4849,Z247,Z247⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5541 u29 29) u93 93),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2257,(R Z6851 u104 104),Z2257,Z2257⟩,Z3326⟩,⟨⟨(R u78 Z467 78),(R Z5137 u84 84),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R Z1655 u80 80),Z5726,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u107 Z2440 107),(R Z7097 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3575⟩,⟨⟨(R Z780 u14 14),Z5261,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1822,Z6098,Z1822,Z1822⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z7522 u28 28),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4572,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1116,(R (R Z5430 u29 29) u93 93),Z1116,Z1116⟩,⟨(R u121 Z2115 121),Z6606,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7763 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z5059 u29 29) u84 84) u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u75 Z1375 75),(R (R Z5575 u29 29) u93 93),(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨(R u107 Z2278 107),Z6893,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3380⟩,⟨⟨Z559,(R Z5177 u84 84),Z559,Z559⟩,⟨(R u65 Z1701 65),Z5772,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z7301 u80 80),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,Z3645⟩,⟨⟨(R u65 Z856 65),Z5297,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 Z1858 116),(R Z6318 u80 80),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2843,(R Z7557 u104 104),Z2843,Z2843⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4773,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1149 7),Z5472,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2157,Z6690,Z2157,Z2157⟩,⟨(R u126 Z3200 126),(R Z7823 u104 104),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5078 u84 84) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u126 Z1541 126),Z5615,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2336,Z6948,Z2336,Z2336⟩,Z3449⟩,⟨⟨Z599,(R (R Z5208 u29 29) u93 93),Z599,Z599⟩,⟨Z1743,Z5855,Z1743,Z1743⟩,⟨Z2560,Z7364,Z2560,Z2560⟩,Z3696⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5334 u29 29) u90 90) u93 93),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u117 Z1909 117),Z6387,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z7600 u104 104),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩,(R (R Z3993 u29 29) u93 93)⟩⟩,⟨⟨⟨Z166,(R (R Z4815 u29 29) u93 93),Z166,Z166⟩,⟨Z1210,(R (R Z5516 u29 29) u93 93),Z1210,Z1210⟩,⟨(R u107 (R u75 Z2222 75) 107),(R Z6808 u28 28),(R u107 (R u75 Z2222 75) 107),(R u107 (R u75 Z2222 75) 107)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5104 u29 29) u84 84) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1600 u93 93),Z5671,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2409,(R (R Z6996 u28 28) u104 104),Z2409,Z2409⟩,Z3519⟩,⟨⟨Z705,(R (R Z5234 u29 29) u93 93),Z705,Z705⟩,⟨Z1763,Z6018,Z1763,Z1763⟩,⟨(R u116 Z2642 116),(R (R Z7456 u80 80) u104 104),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3757⟩,⟨⟨Z973,(R Z5361 u90 90),Z973,Z973⟩,⟨(R (R Z1973 u104 104) u118 118),Z6459,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u121 Z2953 121),(R Z7689 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4207⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4415 u29 29) u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1098 u30 30),(R Z5407 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2023 71),(R Z6558 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3033 57),(R (R Z7743 u28 28) u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z271 u14 14),Z4862,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1341,(R (R Z5546 u29 29) u93 93),Z1341,Z1341⟩,⟨Z2261,Z6859,Z2261,Z2261⟩,Z3339⟩,⟨⟨(R u78 Z484 78),(R Z5147 u84 84),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1659,Z5732,Z1659,Z1659⟩,⟨(R u107 Z2446 107),Z7119,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3611⟩,⟨⟨Z811,Z5270,Z811,Z811⟩,⟨Z1829,Z6134,Z1829,Z1829⟩,⟨(R u117 Z2761 117),(R Z7527 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4752 u84 84) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1127 u118 118),Z5442,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6626,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u116 Z3106 116),(R Z7771 u104 104),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 Z321 71),(R Z5063 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u75 Z1384 75),(R (R Z5586 u29 29) u93 93),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨Z2283,Z6897,Z2283,Z2283⟩,Z3386⟩,⟨⟨(R Z572 u28 28),(R Z5192 u84 84),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1712,Z5782,Z1712,Z1712⟩,⟨(R (R (R Z2506 u80 80) u104 104) u110 110),Z7332,(R (R (R Z2506 u80 80) u104 104) u110 110),(R (R (R Z2506 u80 80) u104 104) u110 110)⟩,Z3656⟩,⟨⟨Z877,Z5312,Z877,Z877⟩,⟨(R Z1866 u104 104),Z6350,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u120 (R u117 Z2852 117) 120),Z7581,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4778,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1165 71),Z5489,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2162,(R Z6769 u28 28),Z2162,Z2162⟩,Z3211⟩,⟨⟨(R u7 Z341 7),(R (R Z5083 u84 84) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1560,Z5627,Z1560,Z1560⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6961 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3472⟩,⟨⟨(R u78 Z632 78),Z5214,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1750,(R Z5970 u80 80),Z1750,Z1750⟩,⟨(R Z2584 u52 52),(R Z7407 u80 80),(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3712⟩,⟨⟨Z926,(R Z5340 u90 90),Z926,Z926⟩,⟨Z1924,(R Z6410 u28 28),Z1924,Z1924⟩,⟨(R u57 Z2940 57),(R Z7623 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4024⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z4820 u29 29) u93 93),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u120 Z1223 120),(R (R Z5522 u29 29) u93 93),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u107 (R u75 Z2228 75) 107),(R Z6819 u28 28),(R u107 (R u75 Z2228 75) 107),(R u107 (R u75 Z2228 75) 107)⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R (R (R Z5109 u29 29) u84 84) u93 93),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨Z1604,Z5691,Z1604,Z1604⟩,⟨(R Z2427 u43 43),Z7003,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3531⟩,⟨⟨(R u7 Z719 7),Z5239,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1787 u43 43),Z6031,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u116 Z2647 116),(R (R Z7469 u80 80) u104 104),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3763⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5368 u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1977,(R Z6494 u28 28),Z1977,Z1977⟩,⟨(R u121 Z2961 121),(R Z7694 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R (R Z4259 u29 29) u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4421,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1103,(R (R Z5419 u29 29) u93 93),Z1103,Z1103⟩,⟨Z2048,Z6574,Z2048,Z2048⟩,⟨(R u121 Z3055 121),(R Z7748 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u78 Z290 78),Z4883,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1363 u28 28),(R (R Z5560 u29 29) u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2270 107),Z6885,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3353⟩,⟨⟨(R u75 Z525 75),(R Z5156 u84 84),(R u75 Z525 75),(R u75 Z525 75)⟩,⟨(R u1 Z1674 1),Z5742,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2459,(R (R Z7132 u28 28) u104 104),Z2459,Z2459⟩,Z3616⟩,⟨⟨(R u65 Z840 65),Z5276,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1842 u52 52),Z6238,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7532,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4760 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1135 7),Z5452,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2136,Z6639,Z2136,Z2136⟩,⟨(R u116 Z3117 116),(R Z7782 u104 104),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 Z326 71),(R Z5068 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1427,Z5596,Z1427,Z1427⟩,⟨Z2294,Z6919,Z2294,Z2294⟩,Z3413⟩,⟨⟨(R u75 Z580 75),(R Z5196 u90 90),(R u75 Z580 75),(R u75 Z580 75)⟩,⟨Z1723,Z5822,Z1723,Z1723⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7339,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3672⟩,⟨⟨Z887,(R Z5321 u90 90),Z887,Z887⟩,⟨(R Z1895 u53 53),Z6366,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u120 Z2856 120),(R Z7590 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4785 u29 29) u90 90) u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1172 71),Z5498,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2183 u110 110),(R Z6789 u80 80),(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u71 Z361 71),(R Z5091 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1574 u29 29),Z5636,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u62 Z2354 62),Z6976,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3500⟩,⟨⟨(R u78 Z684 78),(R (R Z5223 u29 29) u93 93),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1755,(R Z5990 u28 28),Z1755,Z1755⟩,⟨(R u116 Z2590 116),(R (R Z7434 u28 28) u80 80),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3729⟩,⟨⟨Z942,(R Z5346 u90 90),Z942,Z942⟩,⟨Z1931,Z6426,Z1931,Z1931⟩,⟨(R u57 Z2944 57),(R Z7643 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4132 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4832,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1235,(R (R Z5527 u29 29) u93 93),Z1235,Z1235⟩,⟨(R u107 (R u75 Z2234 75) 107),(R Z6840 u28 28),(R u107 (R u75 Z2234 75) 107),(R u107 (R u75 Z2234 75) 107)⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨Z440,(R Z5117 u84 84),Z440,Z440⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5701,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2431,Z7009,Z2431,Z2431⟩,Z3550⟩,⟨⟨(R u71 Z745 71),Z5245,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u107 Z1793 107),Z6054,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7494,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3778⟩,⟨⟨(R (R Z1049 u29 29) u53 53),(R Z5376 u90 90),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨(R u7 Z1987 7),Z6510,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7701,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4316 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4383 u29 29) u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1076,(R Z5391 u90 90),Z1076,Z1076⟩,⟨(R u7 Z1996 7),(R Z6538 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7733 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4843,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1277 121),(R (R Z5535 u29 29) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2254,(R Z6845 u28 28),Z2254,Z2254⟩,Z3322⟩,⟨⟨(R Z461 u14 14),(R Z5125 u84 84),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1650,Z5715,Z1650,Z1650⟩,⟨Z2437,(R Z7085 u28 28),Z2437,Z2437⟩,Z3570⟩,⟨⟨Z777,Z5256,Z777,Z777⟩,⟨Z1818,(R Z6082 u104 104),Z1818,Z1818⟩,⟨(R u116 Z2700 116),Z7515,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4511,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1110,(R (R Z5425 u29 29) u93 93),Z1110,Z1110⟩,⟨Z2083,Z6590,Z2083,Z2083⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z7759 u28 28) u104 104),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4896,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u75 Z1370 75),(R (R Z5570 u29 29) u93 93),(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨(R u107 Z2275 107),Z6890,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3373⟩,⟨⟨(R u75 (R Z540 u67 67) 75),(R Z5172 u84 84),(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨(R u65 Z1695 65),Z5766,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2477 u64 64),Z7141,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3641⟩,⟨⟨(R u65 Z851 65),Z5292,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u116 Z1852 116),(R Z6298 u80 80),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u62 Z2792 62),Z7542,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4770 u29 29) u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1145 7),Z5466,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2149,(R Z6678 u104 104),Z2149,Z2149⟩,⟨(R u62 Z3182 62),(R Z7798 u104 104),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z334,(R (R Z5075 u84 84) u90 90),Z334,Z334⟩,⟨(R (R Z1444 u84 84) u90 90),Z5607,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2320,Z6929,Z2320,Z2320⟩,Z3443⟩,⟨⟨Z588,(R Z5203 u90 90),Z588,Z588⟩,⟨Z1734,Z5845,Z1734,Z1734⟩,⟨(R u121 Z2548 121),(R Z7356 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3691⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5330 u29 29) u90 90) u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u117 Z1903 117),(R Z6382 u104 104),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z7596 u28 28),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,Z3885⟩⟩,⟨⟨⟨Z162,(R (R Z4799 u29 29) u93 93),Z162,Z162⟩,⟨Z1193,(R (R Z5513 u29 29) u93 93),Z1193,Z1193⟩,⟨(R u107 (R u75 Z2219 75) 107),Z6799,(R u107 (R u75 Z2219 75) 107),(R u107 (R u75 Z2219 75) 107)⟩,(R Z3259 u125 125)⟩,⟨⟨(R u1 Z392 1),(R Z5097 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1589,Z5664,Z1589,Z1589⟩,⟨Z2401,(R Z6992 u28 28),Z2401,Z2401⟩,Z3512⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),(R (R Z5229 u29 29) u93 93),(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨Z1760,(R Z6010 u104 104),Z1760,Z1760⟩,⟨(R Z2634 u52 52),(R (R (R Z7448 u28 28) u80 80) u104 104),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3753⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z5355 u90 90),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1949,Z6446,Z1949,Z1949⟩,⟨(R u121 Z2949 121),Z7656,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4187 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4399 u29 29) u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1088,(R Z5401 u90 90),Z1088,Z1088⟩,⟨(R u71 Z2019 71),(R (R Z6550 u28 28) u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3022 57),(R Z7737 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z268 u14 14),Z4852,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5543 u29 29) u93 93),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2258,Z6852,Z2258,Z2258⟩,Z3328⟩,⟨⟨(R u78 Z473 78),(R Z5138 u84 84),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R Z1656 u80 80),Z5727,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2441,Z7098,Z2441,Z2441⟩,Z3577⟩,⟨⟨(R Z782 u14 14),Z5266,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1823,(R Z6110 u80 80),Z1823,Z1823⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7523 u28 28),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3823⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4587,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1124 u118 118),Z5433,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2117 121),(R Z6610 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7765 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z5060 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u75 Z1377 75),(R (R Z5576 u29 29) u93 93),(R u75 Z1377 75),(R u75 Z1377 75)⟩,⟨Z2279,Z6894,Z2279,Z2279⟩,Z3382⟩,⟨⟨Z561,(R Z5178 u84 84),Z561,Z561⟩,⟨(R u65 Z1703 65),Z5774,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2502 u80 80) u104 104) u110 110),(R Z7303 u80 80),(R (R (R Z2502 u80 80) u104 104) u110 110),(R (R (R Z2502 u80 80) u104 104) u110 110)⟩,Z3647⟩,⟨⟨Z859,Z5301,Z859,Z859⟩,⟨Z1859,(R (R Z6330 u80 80) u104 104),Z1859,Z1859⟩,⟨(R (R Z2848 u53 53) u56 56),Z7567,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4774,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1158 71),Z5481,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2159,Z6698,Z2159,Z2159⟩,⟨(R u126 Z3203 126),(R Z7845 u104 104),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z5080 u84 84) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5616,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2339,(R Z6949 u28 28),Z2339,Z2339⟩,Z3469⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z5210,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1744,Z5856,Z1744,Z1744⟩,⟨Z2579,(R Z7365 u104 104),Z2579,Z2579⟩,Z3707⟩,⟨⟨Z917,(R (R (R Z5335 u29 29) u90 90) u93 93),Z917,Z917⟩,⟨(R u117 Z1911 117),Z6390,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),Z7601,(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩,(R (R Z3995 u29 29) u93 93)⟩⟩,⟨⟨⟨Z182,(R (R Z4816 u29 29) u93 93),Z182,Z182⟩,⟨(R u120 Z1212 120),(R (R Z5519 u29 29) u93 93),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u107 (R u75 Z2224 75) 107),Z6809,(R u107 (R u75 Z2224 75) 107),(R u107 (R u75 Z2224 75) 107)⟩,(R u126 (R u120 Z3292 120) 126)⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5105 u29 29) u84 84) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1601 u93 93),Z5680,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2411,(R Z6997 u28 28),Z2411,Z2411⟩,Z3524⟩,⟨⟨(R u7 Z707 7),Z5235,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1764,Z6026,Z1764,Z1764⟩,⟨(R u116 Z2643 116),(R Z7457 u80 80),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3759⟩,⟨⟨Z976,(R Z5362 u90 90),Z976,Z976⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z6462,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,⟨(R u121 Z2955 121),(R Z7691 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4227⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4416 u29 29) u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1100 u30 30),(R Z5411 u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2031,(R Z6566 u28 28),Z2031,Z2031⟩,⟨(R u121 Z3045 121),(R Z7744 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u78 Z287 78),Z4866,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1352,(R (R Z5549 u29 29) u93 93),Z1352,Z1352⟩,⟨Z2262,(R Z6864 u104 104),Z2262,Z2262⟩,Z3341⟩,⟨⟨(R Z490 u90 90),(R Z5149 u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u1 Z1663 1),Z5736,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2451,(R Z7128 u28 28),Z2451,Z2451⟩,Z3613⟩,⟨⟨(R u1 Z814 1),Z5271,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1831,(R Z6150 u104 104),Z1831,Z1831⟩,⟨(R u117 Z2764 117),(R Z7528 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4754 u29 29) u84 84) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1128 u118 118),Z5444,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6634 u104 104),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u116 Z3114 116),Z7772,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u71 Z322 71),(R Z5065 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u75 Z1386 75),Z5588,(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨Z2284,Z6898,Z2284,Z2284⟩,Z3388⟩,⟨⟨(R u75 Z574 75),(R Z5193 u90 90),(R u75 Z574 75),(R u75 Z574 75)⟩,⟨Z1714,Z5788,Z1714,Z1714⟩,⟨Z2507,Z7335,Z2507,Z2507⟩,Z3661⟩,⟨⟨Z879,(R (R (R Z5313 u29 29) u90 90) u93 93),Z879,Z879⟩,⟨Z1871,Z6354,Z1871,Z1871⟩,⟨(R u120 (R u117 Z2853 117) 120),Z7584,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩,Z3877⟩⟩,⟨⟨⟨Z87,Z4779,Z87,Z87⟩,⟨(R u71 Z1167 71),Z5492,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2166,(R (R Z6783 u28 28) u80 80),Z2166,Z2166⟩,Z3231⟩,⟨⟨(R u7 Z342 7),(R (R Z5086 u84 84) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1562,Z5630,Z1562,Z1562⟩,⟨(R (R Z2346 u110 110) u125 125),Z6962,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3475⟩,⟨⟨Z638,Z5216,Z638,Z638⟩,⟨Z1751,Z5974,Z1751,Z1751⟩,⟨Z2585,(R (R Z7413 u28 28) u80 80),Z2585,Z2585⟩,Z3713⟩,⟨⟨Z935,(R Z5341 u90 90),Z935,Z935⟩,⟨Z1925,Z6414,Z1925,Z1925⟩,⟨(R u57 Z2941 57),(R Z7633 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z4821 u29 29) u93 93),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u120 Z1224 120),(R (R Z5524 u29 29) u93 93),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u107 (R u75 Z2230 75) 107),(R Z6829 u28 28),(R u107 (R u75 Z2230 75) 107),(R u107 (R u75 Z2230 75) 107)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R (R (R Z5113 u29 29) u84 84) u93 93),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R Z1605 u93 93),Z5692,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u107 Z2428 107),(R Z7004 u104 104),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3534⟩,⟨⟨(R u7 Z720 7),Z5240,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1788,(R Z6042 u80 80),Z1788,Z1788⟩,⟨(R u116 Z2649 116),(R Z7470 u80 80),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3764⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z5372 u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1981 7),Z6498,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2962 121),Z7697,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R (R Z4260 u29 29) u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4473,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1104,(R (R Z5420 u29 29) u93 93),Z1104,Z1104⟩,⟨Z2052,Z6579,Z2052,Z2052⟩,⟨(R u121 (R u107 Z3056 107) 121),(R (R Z7749 u28 28) u104 104),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u78 Z291 78),Z4884,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R (R Z1364 u11 11) u28 28),(R (R Z5564 u29 29) u93 93),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨(R u107 Z2271 107),(R Z6886 u80 80),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3355⟩,⟨⟨(R u107 (R u75 Z526 75) 107),(R Z5165 u84 84),(R u107 (R u75 Z526 75) 107),(R u107 (R u75 Z526 75) 107)⟩,⟨(R u1 Z1675 1),Z5746,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2461,(R Z7133 u28 28),Z2461,Z2461⟩,Z3619⟩,⟨⟨(R u65 Z843 65),Z5285,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1844 u52 52),Z6239,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7534 u104 104),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4761 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1137 7),Z5453,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2140,Z6642,Z2140,Z2140⟩,⟨Z3120,(R Z7787 u104 104),Z3120,Z3120⟩⟩,⟨⟨(R u71 Z330 71),(R Z5071 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1430,Z5598,Z1430,Z1430⟩,⟨Z2295,Z6920,Z2295,Z2295⟩,Z3415⟩,⟨⟨(R u75 Z581 75),(R Z5197 u90 90),(R u75 Z581 75),(R u75 Z581 75)⟩,⟨Z1724,Z5830,Z1724,Z1724⟩,⟨(R u121 Z2541 121),Z7340,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3675⟩,⟨⟨Z897,(R Z5322 u90 90),Z897,Z897⟩,⟨(R Z1897 u53 53),Z6367,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u120 Z2859 120),(R Z7591 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3881⟩⟩,⟨⟨⟨Z141,(R Z4787 u90 90),Z141,Z141⟩,⟨(R u71 Z1174 71),Z5502,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2185 u110 110),Z6793,(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u71 Z363 71),(R Z5092 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1579 u29 29),Z5637,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u62 Z2356 62),Z6978,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3501⟩,⟨⟨(R u78 Z686 78),(R (R Z5224 u29 29) u93 93),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1756,Z5994,Z1756,Z1756⟩,⟨(R u116 Z2602 116),(R Z7435 u80 80),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3733⟩,⟨⟨Z943,(R Z5347 u90 90),Z943,Z943⟩,⟨Z1935,(R Z6430 u104 104),Z1935,Z1935⟩,⟨(R u57 Z2945 57),(R Z7644 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R (R Z4135 u29 29) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4836,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1239 57),(R (R Z5530 u29 29) u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 (R u75 Z2235 75) 107),(R Z6841 u28 28),(R u107 (R u75 Z2235 75) 107),(R u107 (R u75 Z2235 75) 107)⟩,(R u126 Z3306 126)⟩,⟨⟨Z444,(R Z5119 u84 84),Z444,Z444⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5707,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2432 107),Z7018,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3563⟩,⟨⟨(R u71 Z746 71),Z5247,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u107 Z1796 107),(R Z6062 u28 28),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u116 Z2694 116),Z7497,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3780⟩,⟨⟨(R u117 Z1053 117),(R Z5377 u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1990 7),(R Z6514 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7708,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4371 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4384 u29 29) u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1077,(R Z5392 u90 90),Z1077,Z1077⟩,⟨(R u7 Z1997 7),(R Z6542 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7734 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4847,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5536 u29 29) u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2255,Z6848,Z2255,Z2255⟩,Z3323⟩,⟨⟨(R Z462 u14 14),(R Z5131 u84 84),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1653 u80 80),Z5716,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u107 Z2438 107),Z7086,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3572⟩,⟨⟨Z778,Z5257,Z778,Z778⟩,⟨Z1819,Z6086,Z1819,Z1819⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z7517 u104 104),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4521,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1113,(R (R Z5426 u29 29) u93 93),Z1113,Z1113⟩,⟨(R u57 Z2089 57),Z6599,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3071,(R (R Z7760 u28 28) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z5057 u84 84) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1372,(R (R Z5571 u29 29) u93 93),Z1372,Z1372⟩,⟨(R u107 Z2276 107),(R Z6891 u28 28),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3375⟩,⟨⟨Z546,(R Z5173 u84 84),Z546,Z546⟩,⟨(R u65 Z1698 65),Z5767,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2479 u64 64),(R Z7158 u104 104),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3642⟩,⟨⟨(R u65 Z853 65),Z5293,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1853,(R Z6306 u80 80),Z1853,Z1853⟩,⟨Z2825,(R Z7547 u104 104),Z2825,Z2825⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4771,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1146 7),Z5468,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2151,(R Z6686 u104 104),Z2151,Z2151⟩,⟨(R u62 Z3191 62),Z7799,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5076 u84 84) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1445 u84 84),Z5610,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2332,Z6931,Z2332,Z2332⟩,Z3445⟩,⟨⟨Z592,(R Z5206 u90 90),Z592,Z592⟩,⟨Z1739,Z5846,Z1739,Z1739⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7357 u28 28) u104 104),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3692⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5332 u29 29) u90 90) u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u117 Z1905 117),(R Z6383 u104 104),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7597,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,Z3886⟩⟩,⟨⟨⟨Z163,(R (R Z4813 u29 29) u93 93),Z163,Z163⟩,⟨(R Z1205 u56 56),(R (R Z5514 u29 29) u93 93),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u107 Z2220 107),(R Z6801 u104 104),(R u107 Z2220 107),(R u107 Z2220 107)⟩,(R Z3260 u125 125)⟩,⟨⟨(R u1 Z395 1),(R (R (R Z5102 u29 29) u84 84) u93 93),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1597,Z5666,Z1597,Z1597⟩,⟨Z2403,(R Z6993 u28 28),Z2403,Z2403⟩,Z3515⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z5230 u29 29) u93 93),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1761,Z6014,Z1761,Z1761⟩,⟨(R Z2635 u52 52),(R (R Z7449 u28 28) u80 80),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3754⟩,⟨⟨(R Z969 u67 67),(R Z5356 u90 90),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1957,(R Z6454 u28 28),Z1957,Z1957⟩,⟨(R u121 Z2951 121),(R Z7678 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4199 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4400 u29 29) u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1095,(R Z5402 u90 90),Z1095,Z1095⟩,⟨(R u71 Z2021 71),(R (R Z6551 u28 28) u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3029 57),(R Z7738 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z269 u14 14),Z4853,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1312 u28 28),(R (R Z5544 u29 29) u93 93),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2259,Z6856,Z2259,Z2259⟩,Z3333⟩,⟨⟨(R u78 Z477 78),(R Z5142 u84 84),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R Z1657 u80 80),Z5730,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2443,(R Z7108 u28 28),Z2443,Z2443⟩,Z3579⟩,⟨⟨Z783,Z5267,Z783,Z783⟩,⟨Z1825,Z6114,Z1825,Z1825⟩,⟨(R u117 Z2757 117),(R Z7524 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3824⟩⟩,⟨⟨⟨Z35,Z4691,Z35,Z35⟩,⟨(R Z1125 u118 118),Z5435,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2119 121),Z6614,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7767 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z5061 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u75 Z1379 75),(R (R Z5579 u29 29) u93 93),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨Z2280,Z6895,Z2280,Z2280⟩,Z3384⟩,⟨⟨Z564,(R Z5181 u84 84),Z564,Z564⟩,⟨(R u65 Z1704 65),Z5777,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2503 u80 80) u110 110),(R Z7310 u28 28),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,Z3649⟩,⟨⟨Z864,Z5302,Z864,Z864⟩,⟨(R u116 Z1860 116),(R Z6334 u80 80),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z7568 u28 28),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4776,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1161 71),Z5486,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2160,Z6713,Z2160,Z2160⟩,(R u126 Z3206 126)⟩,⟨⟨(R u7 Z339 7),(R (R Z5081 u84 84) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5625,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6950,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3470⟩,⟨⟨(R Z625 u29 29),Z5211,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1746,Z5954,Z1746,Z1746⟩,⟨(R Z2581 u52 52),(R Z7388 u104 104),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3708⟩,⟨⟨Z922,(R (R (R Z5338 u29 29) u90 90) u93 93),Z922,Z922⟩,⟨(R u117 Z1914 117),Z6398,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2938 57),Z7605,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z3996 u29 29) u93 93)⟩⟩,⟨⟨⟨Z185,(R (R Z4818 u29 29) u93 93),Z185,Z185⟩,⟨(R u120 Z1217 120),(R (R Z5520 u29 29) u93 93),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u107 (R u75 Z2225 75) 107),Z6810,(R u107 (R u75 Z2225 75) 107),(R u107 (R u75 Z2225 75) 107)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5107 u29 29) u84 84) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1602 u93 93),Z5685,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R Z2423 u43 43),Z7001,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3525⟩,⟨⟨(R u7 Z713 7),Z5236,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1765,Z6029,Z1765,Z1765⟩,⟨(R u116 Z2645 116),(R Z7458 u80 80),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3760⟩,⟨⟨Z982,(R Z5363 u90 90),Z982,Z982⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6475 u104 104),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u121 Z2956 121),(R (R Z7692 u28 28) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4419 u29 29) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1101 u30 30),(R Z5417 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2035,(R Z6567 u28 28),Z2035,Z2035⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7745 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u78 Z288 78),Z4867,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1359,(R (R Z5550 u29 29) u93 93),Z1359,Z1359⟩,⟨(R Z2264 u43 43),Z6865,(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3351⟩,⟨⟨(R u75 Z522 75),(R Z5150 u84 84),(R u75 Z522 75),(R u75 Z522 75)⟩,⟨(R u1 Z1666 1),Z5737,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2454,(R Z7129 u28 28),Z2454,Z2454⟩,Z3614⟩,⟨⟨(R u1 Z817 1),Z5272,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1833,Z6154,Z1833,Z1833⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7530 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4755 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1129,Z5447,Z1129,Z1129⟩,⟨(R u121 Z2126 121),(R Z6635 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u116 Z3115 116),(R Z7777 u104 104),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u71 Z324 71),(R Z5066 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1389,Z5591,Z1389,Z1389⟩,⟨Z2286,Z6900,Z2286,Z2286⟩,Z3390⟩,⟨⟨(R u75 Z575 75),(R (R (R Z5194 u29 29) u90 90) u93 93),(R u75 Z575 75),(R u75 Z575 75)⟩,⟨Z1717,Z5817,Z1717,Z1717⟩,⟨(R u57 Z2509 57),Z7337,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3663⟩,⟨⟨Z882,(R Z5316 u90 90),Z882,Z882⟩,⟨Z1893,Z6358,Z1893,Z1893⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z7588 u28 28),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4782,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1169 71),Z5493,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2171,(R Z6786 u80 80),Z2171,Z2171⟩,(R Z3232 u64 64)⟩,⟨⟨(R u7 Z343 7),(R (R Z5087 u84 84) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1563,Z5632,Z1563,Z1563⟩,⟨(R Z2347 u125 125),(R Z6972 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3491⟩,⟨⟨(R Z651 u93 93),Z5217,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1752,Z5978,Z1752,Z1752⟩,⟨(R Z2586 u52 52),(R (R Z7424 u28 28) u80 80),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3715⟩,⟨⟨Z938,(R Z5342 u90 90),Z938,Z938⟩,⟨Z1927,Z6418,Z1927,Z1927⟩,⟨(R u57 Z2942 57),Z7637,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R (R Z4824 u29 29) u93 93),(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨(R u120 Z1228 120),(R (R Z5525 u29 29) u93 93),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u107 Z2232 107),Z6835,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5114 u29 29) u84 84) u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1606,Z5696,Z1606,Z1606⟩,⟨Z2429,Z7005,Z2429,Z2429⟩,Z3545⟩,⟨⟨(R u7 Z725 7),Z5241,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1790 u43 43),Z6046,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2658,(R (R Z7479 u80 80) u104 104),Z2658,Z2658⟩,Z3775⟩,⟨⟨Z1023,(R Z5374 u90 90),Z1023,Z1023⟩,⟨(R u7 Z1984 7),Z6502,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2963 121),Z7698,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4292 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4475,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1105,(R (R Z5421 u29 29) u93 93),Z1105,Z1105⟩,⟨(R Z2053 u56 56),(R Z6582 u104 104),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z3057 121),(R Z7750 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u78 Z293 78),Z4887,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R Z1365 u11 11) u28 28),(R (R Z5565 u29 29) u93 93),(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨(R u107 Z2272 107),Z6887,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3357⟩,⟨⟨(R u107 (R u75 Z529 75) 107),(R Z5166 u84 84),(R u107 (R u75 Z529 75) 107),(R u107 (R u75 Z529 75) 107)⟩,⟨(R u65 Z1689 65),Z5752,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2463,Z7137,Z2463,Z2463⟩,Z3620⟩,⟨⟨(R u65 Z845 65),Z5286,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1846,Z6247,Z1846,Z1846⟩,⟨(R (R u117 Z2771 117) u125 125),Z7535,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4762 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1139 7),Z5454,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2141,(R Z6654 u104 104),Z2141,Z2141⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7788 u104 104),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),(R Z5072 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1439,Z5600,Z1439,Z1439⟩,⟨Z2310,Z6925,Z2310,Z2310⟩,Z3437⟩,⟨⟨(R u75 Z582 75),(R Z5198 u90 90),(R u75 Z582 75),(R u75 Z582 75)⟩,⟨Z1726,Z5837,Z1726,Z1726⟩,⟨(R u121 Z2542 121),Z7346,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3677⟩,⟨⟨Z909,(R (R (R Z5327 u29 29) u90 90) u93 93),Z909,Z909⟩,⟨Z1899,Z6370,Z1899,Z1899⟩,⟨(R u120 Z2860 120),(R (R Z7592 u28 28) u104 104),(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z3882⟩⟩,⟨⟨⟨Z158,(R Z4789 u90 90),Z158,Z158⟩,⟨(R u71 Z1175 71),(R (R Z5509 u29 29) u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2187 u110 110),Z6795,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3255⟩,⟨⟨(R u71 Z366 71),(R Z5094 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1585,Z5642,Z1585,Z1585⟩,⟨(R u62 Z2360 62),(R Z6982 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3505⟩,⟨⟨(R u78 Z695 78),(R (R Z5225 u29 29) u93 93),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1757,Z5998,Z1757,Z1757⟩,⟨(R Z2611 u118 118),(R (R Z7444 u28 28) u80 80),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3735⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5350 u90 90),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1936,(R Z6431 u104 104),Z1936,Z1936⟩,⟨(R u57 Z2946 57),(R Z7646 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4143 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4838,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1244 57),(R (R Z5531 u29 29) u93 93),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u107 Z2236 107),(R Z6842 u28 28),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3318⟩,⟨⟨Z450,(R Z5120 u84 84),Z450,Z450⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5709,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2433 107),(R Z7027 u104 104),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3564⟩,⟨⟨(R u75 (R u71 Z748 71) 75),Z5248,(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨(R u107 Z1799 107),Z6070,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u116 Z2695 116),(R Z7502 u28 28),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3782⟩,⟨⟨(R u117 Z1056 117),(R Z5380 u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1992 7),Z6518,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7712,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4372 u29 29) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27903 ok27903)
