import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s40555 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391835) (lf 909823886718533640) (lf 57349)) (node (lf 125355399856260) (lf 13423018008) (lf 125355399856260) (lf 125355399856260)) (node (lf 1679437) (lf 1144037459110920244) (lf 1679437) (lf 1679437)) (node (lf 59930564976683) (lf 134706147213320) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 614411) (lf 864774700667502616) (lf 8191048005539336503318) (lf 614411)) (node (lf 4228259887) (lf 109963377033256) (lf 4228259887) (lf 4228259887)) (node (lf 1745107) (lf 16644636792) (lf 1745107) (lf 1745107)) (node (lf 2007157) (lf 137998776188950) (lf 2007157) (lf 2007157))) (node (node (lf 14161191059) (lf 12214919222) (lf 972878685991010346) (lf 14161191059)) (node (lf 101717107859607) (lf 954857684640104492) (lf 101717107859607) (lf 101717107859607)) (node (lf 136903762026649) (lf 9371981922920320254016) (lf 136903762026649) (lf 136903762026649)) (node (lf 140203773386943) (lf 1103512761730449446) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12684845197) (lf 112159515033676) (lf 12684845197) (lf 12684845197)) (node (lf 5033730115) (lf 9150611975841031946284) (lf 5033730115) (lf 5033730115)) (node (lf 17114587295) (lf 1035944469642133588) (lf 17114587295) (lf 17114587295)) (node (lf 3195173) (lf 1130517868833275972) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335429) (lf 3408231) (lf 6493920523659648335884) (lf 1335429)) (node (lf 819750800901554310) (lf 1008916277895102488) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912724033677) (lf 12214681654) (lf 114912724033677) (lf 114912724033677)) (node (lf 61030076833871) (lf 1130507969470382092) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 139275) (lf 9328558120) (lf 7969930271034297679894) (lf 139275)) (node (lf 16040452263) (lf 16643981352) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726248130400632900) (lf 139652204838996) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2040055) (lf 1130511268944838682) (lf 2040055) (lf 2040055))) (node (node (lf 1237015) (lf 12886007872) (lf 972881985465417790) (lf 1237015)) (node (lf 136902151184537) (lf 13423181868) (lf 136902151184537) (lf 136902151184537)) (node (lf 122610379350219) (lf 119860190068826) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195139) (lf 134702523875376) (lf 3195139) (lf 3195139))) (node (node (lf 6375858207) (lf 1026943869671735392) (lf 6375858207) (lf 6375858207)) (node (lf 11953940565910645915652) (lf 1638452) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 17248821457) (lf 1026943867457142880) (lf 17248821457) (lf 17248821457)) (node (lf 3326251) (lf 1130525565817438282) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630585349) (lf 3252619) (lf 828755799320117260) (lf 4630585349)) (node (lf 10994736874783047434250) (lf 8486529178191163850776) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7449862223) (lf 918834386655871030) (lf 7449862223) (lf 7449862223)) (node (lf 2105553) (lf 1130488178797658132) (lf 2105553) (lf 2105553))) (node (node (lf 1433739) (lf 139646432772107) (lf 828759099465662500) (lf 1433739)) (node (lf 106114751783085) (lf 1008918473160097832) (lf 106114751783085) (lf 106114751783085)) (node (lf 14967054547) (lf 136354877866086) (lf 14967054547) (lf 14967054547)) (node (lf 17249018041) (lf 1103486373316771876) (lf 17249018041) (lf 17249018041))) (node (node (lf 13745439023113) (lf 15436144742) (lf 1071971072872398928) (lf 13745439023113)) (node (lf 106115691372719) (lf 8486367059599694495788) (lf 106115691372719) (lf 106115691372719)) (node (lf 6510321741) (lf 8412670172889455689804) (lf 6510321741) (lf 6510321741)) (node (lf 3260681) (lf 1130534360165761072) (lf 3260681) (lf 3260681))) (node (node (lf 1843353) (lf 918817891967893528) (lf 1843353) (lf 1843353)) (node (lf 7822338331541218279556) (lf 1116998268757737524) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13134604257418382426180) (lf 138003608412254) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3350935) (lf 747678904554258440) (lf 3350935) (lf 3350935)))) (node (node (node (lf 188423) (lf 3539325) (lf 6125057704176870785044) (lf 188423)) (node (lf 11068532859376786243596) (lf 1116987273641295912) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 123709085573321) (lf 112163071557696) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023669) (lf 1130517865612050452) (lf 2023669) (lf 2023669))) (node (node (lf 1187981) (lf 1138740) (lf 828759099599880230) (lf 1187981)) (node (lf 1387172460461703188) (lf 1026943867054456872) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 66526426865689) (lf 9150503900445091135552) (lf 66526426865689) (lf 66526426865689)) (node (lf 2105589) (lf 1130500274633703462) (lf 2105589) (lf 2105589))) (node (node (lf 1269787) (lf 112163608944716) (lf 1269787) (lf 1269787)) (node (lf 21475369008) (lf 9150503889449974857772) (lf 21475369008) (lf 21475369008)) (node (lf 69825364451359) (lf 9371981929517390020684) (lf 69825364451359) (lf 69825364451359)) (node (lf 3227925) (lf 134706147819630) (lf 3227925) (lf 3227925))) (node (node (lf 15235080355) (lf 109961363750936) (lf 15235080355) (lf 15235080355)) (node (lf 50033081294923) (lf 1144026463994478644) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577847527) (lf 16443179016) (lf 16577847527) (lf 16577847527)) (node (lf 3195211) (lf 101166075904008) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548869) (lf 3318163) (lf 118759604551688) (lf 548869)) (node (lf 30239321546787) (lf 123155503644696) (lf 30239321546787) (lf 30239321546787)) (node (lf 44535388921869) (lf 1117019159478976564) (lf 44535388921869) (lf 44535388921869)) (node (lf 109412288176133265261609034) (lf 1130484879725854732) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1663115) (lf 954846692946640920) (lf 7969732112650693017622) (lf 1663115)) (node (lf 7449468971) (lf 1008906378532012072) (lf 7449468971) (lf 7449468971)) (node (lf 1794259) (lf 123158993305676) (lf 1794259) (lf 1794259)) (node (lf 958517) (lf 1103500666028621846) (lf 958517) (lf 958517))) (node (node (lf 12013756563) (lf 109963377696822) (lf 8781623050071129653290) (lf 12013756563)) (node (lf 105015642742935) (lf 94565113954348) (lf 105015642742935) (lf 105015642742935)) (node (lf 1794139) (lf 1026932878649098316) (lf 1794139) (lf 1794139)) (node (lf 17249067257) (lf 134702523826218) (lf 17249067257) (lf 17249067257))) (node (node (lf 1810581) (lf 981901276328181844) (lf 1810581) (lf 1810581)) (node (lf 14161584323) (lf 1116987273641803820) (lf 14161584323) (lf 14161584323)) (node (lf 53332690018385) (lf 1144030862041235540) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227943) (lf 1103512763743715396) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597575) (lf 3441003) (lf 666609715362562060) (lf 1597575)) (node (lf 8486322024707295297670) (lf 1144024266716463128) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 990904631520952460) (lf 7822284278442500816950) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13503584176538449985582) (lf 1103492968776024076) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 385035) (lf 1138728) (lf 855785094605422618) (lf 385035)) (node (lf 26941189365801) (lf 954868679756480552) (lf 26941189365801) (lf 26941189365801)) (node (lf 119311307530437) (lf 14630600794) (lf 119311307530437) (lf 119311307530437)) (node (lf 17114783927) (lf 1130522264061280282) (lf 17114783927) (lf 17114783927))) (node (node (lf 10256524826167014998022) (lf 13691314252) (lf 936856486981271620) (lf 10256524826167014998022)) (node (lf 136351858475160) (lf 123156845821996) (lf 136351858475160) (lf 136351858475160)) (node (lf 122610245001371) (lf 1035951073020133472) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260675) (lf 1103489672657010736) (lf 3260675) (lf 3260675))) (node (node (lf 1826975) (lf 125351439925259) (lf 1826975) (lf 1826975)) (node (lf 125907840311491) (lf 15033172020) (lf 125907840311491) (lf 125907840311491)) (node (lf 7181475939) (lf 9372063005305799114848) (lf 7181475939) (lf 7181475939)) (node (lf 3211569) (lf 1103503968455868496) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483200005) (lf 3449251) (lf 882806691430170636) (lf 2483200005)) (node (lf 94569476931722) (lf 94561490010152) (lf 94569476931722) (lf 94569476931722)) (node (lf 14966972619) (lf 8486457137089800208438) (lf 14966972619) (lf 14966972619)) (node (lf 140753461969072) (lf 1130494775867523092) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 1695879) (lf 11543863340) (lf 855785095276511268) (lf 1695879)) (node (lf 12953460909) (lf 1144026463994478632) (lf 12953460909) (lf 12953460909)) (node (lf 16577667223) (lf 139654620758136) (lf 16577667223) (lf 16577667223)) (node (lf 2056315) (lf 137999715713060) (lf 2056315) (lf 2056315))) (node (node (lf 1261056275853262868) (lf 1106026) (lf 999917870841004102) (lf 1261056275853262868)) (node (lf 140200686117023) (lf 918844286689706028) (lf 140200686117023) (lf 140200686117023)) (node (lf 14832853197) (lf 8265123241897275113548) (lf 14832853197) (lf 14832853197)) (node (lf 3195149) (lf 138001864130628) (lf 3195149) (lf 3195149))) (node (node (lf 12953264273) (lf 774702702281457688) (lf 12953264273) (lf 12953264273)) (node (lf 8412670172896167501956) (lf 123158724870196) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13134604257418382180388) (lf 137998641561608) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3547567) (lf 738672804676943880) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1368199) (lf 3441023) (lf 828753600833699860) (lf 1368199)) (node (lf 103915460059301) (lf 105557411659816) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027432137) (lf 125357211287616) (lf 14027432137) (lf 14027432137)) (node (lf 2007219) (lf 1103472078725873686) (lf 2007219) (lf 2007219))) (node (node (lf 1712273) (lf 116557292929076) (lf 882806693175001126) (lf 1712273)) (node (lf 34638307680295) (lf 125351439925288) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101272277) (lf 954868681233039424) (lf 15101272277) (lf 15101272277)) (node (lf 2007229) (lf 1130507971215212582) (lf 2007229) (lf 2007229))) (node (node (lf 1270064574955216906) (lf 123158725222496) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 141300197744825) (lf 8412670155297269645356) (lf 141300197744825) (lf 141300197744825)) (node (lf 123710025195727) (lf 8265123246295321624660) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211543) (lf 134702925660222) (lf 3211543) (lf 3211543))) (node (node (lf 1351717) (lf 1035911484024455192) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 1035944469373550644) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1892581) (lf 134703328296968) (lf 1892581) (lf 1892581)) (node (lf 3391821) (lf 972867685371379720) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 548875) (lf 3490145) (lf 972885277557686280) (lf 548875)) (node (lf 88858040197222780681601030) (lf 139648178307096) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 59928820162629) (lf 105565330604086) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742821) (lf 1103473177566429196) (lf 7315742821) (lf 7315742821))) (node (node (lf 81000834017446539126980612) (lf 1026904286984699928) (lf 6494019608349008805910) (lf 81000834017446539126980612)) (node (lf 11879702699) (lf 1638440) (lf 11879702699) (lf 11879702699)) (node (lf 14698569875) (lf 136353133035596) (lf 14698569875) (lf 14698569875)) (node (lf 2023543) (lf 1103472078994309146) (lf 2023543) (lf 2023543))) (node (node (lf 46732801155093) (lf 981884783385329718) (lf 1071957878195994672) (lf 46732801155093)) (node (lf 9076653869361651925158) (lf 7527091331768779194412) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398212635) (lf 1144026468960944204) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105593) (lf 1130511270018580522) (lf 2105593) (lf 2105593))) (node (node (lf 14832279693) (lf 1117009264881107028) (lf 14832279693) (lf 14832279693)) (node (lf 1017928978064244931) (lf 109963377033268) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1585320401323098192) (lf 1026940568922259546) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3408169) (lf 138002668585030) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1335443) (lf 3211631) (lf 8191020978444014092300) (lf 1335443)) (node (lf 26940786647049) (lf 9150503878454858579992) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436465223) (lf 1008916279908368438) (lf 5436465223) (lf 5436465223)) (node (lf 16040911023) (lf 1103500665357533196) (lf 16040911023) (lf 16040911023))) (node (node (lf 647215) (lf 116553870016523) (lf 8191210137324945391642) (lf 647215)) (node (lf 26941055115281) (lf 105560230330408) (lf 26941055115281) (lf 26941055115281)) (node (lf 121510599237781) (lf 126458870415456) (lf 121510599237781) (lf 121510599237781)) (node (lf 2039929) (lf 1130494776941264932) (lf 2039929) (lf 2039929))) (node (node (lf 100615582834835) (lf 14228217940) (lf 122058139484230) (lf 100615582834835)) (node (lf 1581245) (lf 136350985551916) (lf 1581245) (lf 1581245)) (node (lf 9224371956933029609626) (lf 125357748207716) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3350935) (lf 1103492971191943216) (lf 3350935) (lf 3350935))) (node (node (lf 12819095703) (lf 1144040757645852683) (lf 12819095703) (lf 12819095703)) (node (lf 112713432342661) (lf 16643981364) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369789603) (lf 1144039658134257764) (lf 15369789603) (lf 15369789603)) (node (lf 3391797) (lf 1130534363252768862) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074117765) (lf 3187075) (lf 7453340366678639755276) (lf 11074117765)) (node (lf 26941055131661) (lf 109962705862696) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 8486511180285328752694) (lf 1712209) (lf 1712209)) (node (lf 974931) (lf 134702523645972) (lf 974931) (lf 974931))) (node (node (lf 7600842271574581133446) (lf 981879286095626284) (lf 999900283352629284) (lf 7600842271574581133446)) (node (lf 1466419) (lf 1035944469373550632) (lf 1466419) (lf 1466419)) (node (lf 122060287918230) (lf 1026930679088971840) (lf 122060287918230) (lf 122060287918230)) (node (lf 2089211) (lf 1103500666968145956) (lf 2089211) (lf 2089211))) (node (node (lf 12416393367) (lf 16643981323) (lf 12416393367) (lf 12416393367)) (node (lf 1144019871287656622) (lf 109962706370604) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1843421) (lf 9371927886321861476428) (lf 1843421) (lf 1843421)) (node (lf 3162383) (lf 138002266783818) (lf 3162383) (lf 3162383))) (node (node (lf 2885984291) (lf 7822194189957278826520) (lf 2885984291) (lf 2885984291)) (node (lf 1468229558850871302) (lf 139651399532596) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 1099004218327990436) (lf 134701180551176) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3342661) (lf 972859988789870600) (lf 3342661) (lf 3342661)))) (node (node (node (lf 79790579942186610048679940) (lf 83571943735320) (lf 855785094202769428) (lf 79790579942186610048679940)) (node (lf 846773498580123812) (lf 119852807651368) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 15101206729) (lf 139650862661696) (lf 15101206729) (lf 15101206729)) (node (lf 2023603) (lf 1130496975025029142) (lf 2023603) (lf 2023603))) (node (node (lf 1812111379) (lf 125353386082356) (lf 972878685722574886) (lf 1812111379)) (node (lf 65425170161687) (lf 136347495776296) (lf 65425170161687) (lf 65425170161687)) (node (lf 15101272265) (lf 9150566950839874437184) (lf 15101272265) (lf 15101272265)) (node (lf 69826975096895) (lf 137999849930790) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 14698111123) (lf 13422911594) (lf 14698111123) (lf 14698111123)) (node (lf 12953559217) (lf 8265123224305089069100) (lf 12953559217) (lf 12953559217)) (node (lf 140202833862863) (lf 9371927890719907987540) (lf 140202833862863) (lf 140202833862863)) (node (lf 3326231) (lf 1130517868430622782) (lf 3326231) (lf 3326231))) (node (node (lf 55528894308389) (lf 7527091320773662916632) (lf 55528894308389) (lf 55528894308389)) (node (lf 120410416455883) (lf 1026940568519524404) (lf 120410416455883) (lf 120410416455883)) (node (lf 1892553) (lf 134703730999304) (lf 1892553) (lf 1892553)) (node (lf 3342673) (lf 91264163037192) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424613) (lf 5682263784414951669772) (lf 77978150488493595035746308)) (node (lf 100617059360931) (lf 8412580072309605793816) (lf 100617059360931) (lf 100617059360931)) (node (lf 114912724082829) (lf 119858981978166) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315693613) (lf 1103478675124649996) (lf 7315693613) (lf 7315693613))) (node (node (lf 11610988677) (lf 1143997877296545816) (lf 972878684648833046) (lf 11610988677)) (node (lf 11745452199) (lf 15033172008) (lf 11745452199) (lf 11745452199)) (node (lf 46734814781461) (lf 125358553464916) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523800679) (lf 1130500273828397082) (lf 8523800679) (lf 8523800679))) (node (node (lf 14295408787) (lf 1035927978913873974) (lf 882809992917844030) (lf 14295408787)) (node (lf 9076653868811560468630) (lf 819749697295401004) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357961290) (lf 116561655185492) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2105537) (lf 1103500667370799146) (lf 2105537) (lf 2105537))) (node (node (lf 4228112411) (lf 1026940571136852058) (lf 4228112411) (lf 4228112411)) (node (lf 55531042086981) (lf 1026920777309929524) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101321425) (lf 1117012562409242714) (lf 15101321425) (lf 15101321425)) (node (lf 3195179) (lf 134706147213382) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1089541) (lf 3342703) (lf 6493929530858903093260) (lf 1089541)) (node (lf 58827026571307) (lf 954846691000483864) (lf 58827026571307) (lf 58827026571307)) (node (lf 6375989323) (lf 1144024268729729078) (lf 6375989323) (lf 6375989323)) (node (lf 2105583) (lf 1130534357749841932) (lf 2105583) (lf 2105583))) (node (node (lf 1302673) (lf 126450682626059) (lf 7674593222366639472676) (lf 1302673)) (node (lf 11215841098488869093392) (lf 13422641192) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9003002018649834406036) (lf 15301689444) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1693419988264583256) (lf 1130500274499485732) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12282159251) (lf 15033491552) (lf 999910180299456586) (lf 12282159251)) (node (lf 69823350956063) (lf 7822284272944942678060) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510321755) (lf 139651399532650) (lf 6510321755) (lf 6510321755)) (node (lf 3383707) (lf 1103500667773452336) (lf 3383707) (lf 3383707))) (node (node (lf 1581215) (lf 83566373699608) (lf 1581215) (lf 1581215)) (node (lf 117111747289221) (lf 954868679756480564) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 1144050653250650218) (lf 1876069) (lf 1876069)) (node (lf 3359031) (lf 765688905285599240) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221798021) (lf 3416479) (lf 6124994653782087483412) (lf 13221798021)) (node (lf 26941055082509) (lf 1008900880973791272) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513262256791076880) (lf 1035927976967716918) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 811091) (lf 1103489670777962516) (lf 811091) (lf 811091))) (node (node (lf 5435957261) (lf 1144008871808172043) (lf 7969930278730879074340) (lf 5435957261)) (node (lf 12282388627) (lf 1008926169741606952) (lf 12282388627) (lf 12282388627)) (node (lf 135254830104726) (lf 8043699256020504772672) (lf 135254830104726) (lf 135254830104726)) (node (lf 1711434936395595868) (lf 1130534359360454692) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 14563877013) (lf 17046790270) (lf 14563877013) (lf 14563877013)) (node (lf 1144019320927797406) (lf 8043699245025388494892) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1826911) (lf 9371954907919625748556) (lf 1826911) (lf 1826911)) (node (lf 3293455) (lf 118759604838488) (lf 3293455) (lf 3293455))) (node (node (lf 12013838499) (lf 9150359763266782461976) (lf 12013838499) (lf 12013838499)) (node (lf 14564270277) (lf 1026932871938015284) (lf 14564270277) (lf 14564270277)) (node (lf 61029808136231) (lf 134701583253512) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260743) (lf 972862187813158920) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1138699) (lf 819738704393715736) (lf 999900282278887444) (lf 1138699)) (node (lf 846773498580074636) (lf 7113965608) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1728595) (lf 15034024032) (lf 1728595) (lf 1728595)) (node (lf 1859795) (lf 138001058545686) (lf 1859795) (lf 1859795))) (node (node (lf 5570256915) (lf 136348502523956) (lf 8191327237512327004198) (lf 5570256915)) (node (lf 101717107957927) (lf 11543150636) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564270233) (lf 9150593972437638709312) (lf 14564270233) (lf 14564270233)) (node (lf 14093884496544902398014) (lf 1130517866820010022) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1548443) (lf 981896878281670732) (lf 1548443) (lf 1548443)) (node (lf 17248559281) (lf 8412724198492798189612) (lf 17248559281) (lf 17248559281)) (node (lf 14967070879) (lf 9371954912317672259668) (lf 14967070879) (lf 14967070879)) (node (lf 3195163) (lf 134703328313412) (lf 3195163) (lf 3195163))) (node (node (lf 125905692565637) (lf 8412535036313332006936) (lf 125905692565637) (lf 125905692565637)) (node (lf 927853687049044106) (lf 1144034160575987764) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16711983305) (lf 134704670638088) (lf 16711983305) (lf 16711983305)) (node (lf 3490133) (lf 792726996127137800) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 90117) (lf 3440987) (lf 972874282441244680) (lf 90117)) (node (lf 1026915284114751620) (lf 112160387203096) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388921925) (lf 1035953265466703924) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030076801067) (lf 138004682096648) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1155211) (lf 109961364430872) (lf 6125057705276382412822) (lf 1155211)) (node (lf 7449485359) (lf 918834384642424872) (lf 7449485359) (lf 7449485359)) (node (lf 14698586323) (lf 17047289982) (lf 14698586323) (lf 14698586323)) (node (lf 991349) (lf 1130514567211335702) (lf 991349) (lf 991349))) (node (node (lf 10403111059) (lf 12214255627) (lf 1071957877793341482) (lf 10403111059)) (node (lf 135802102669479) (lf 981879282806980652) (lf 135802102669479) (lf 135802102669479)) (node (lf 136904298930377) (lf 1116998268758081600) (lf 136904298930377) (lf 136904298930377)) (node (lf 9445881521099734106334) (lf 1130534359494672422) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 14832328845) (lf 1117004866834595916) (lf 14832328845) (lf 14832328845)) (node (lf 5570601027) (lf 9371972904725949218860) (lf 5570601027) (lf 5570601027)) (node (lf 9371954918371161129118) (lf 9150621005030519259220) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3227941) (lf 1103500669115629636) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597573) (lf 3457383) (lf 828743704692031500) (lf 1597573)) (node (lf 1035923583015338118) (lf 1026930676404617240) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 990906280989769924) (lf 136351656640566) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 69826438324303) (lf 1103489670241091596) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 253969) (lf 100059182333963) (lf 828752501724708890) (lf 253969)) (node (lf 16040583343) (lf 17046683688) (lf 16040583343) (lf 16040583343)) (node (lf 102762974726248130400632852) (lf 123159932829786) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130743) (lf 137999044624410) (lf 16712130743) (lf 16712130743))) (node (node (lf 30238247673875) (lf 12885426187) (lf 999903583229689918) (lf 30238247673875)) (node (lf 105565532897432) (lf 112161729380396) (lf 105565532897432) (lf 105565532897432)) (node (lf 121510733373595) (lf 1117012567778066522) (lf 121510733373595) (lf 121510733373595)) (node (lf 3219847) (lf 138001058758704) (lf 3219847) (lf 3219847))) (node (node (lf 1302683) (lf 1035951068658057312) (lf 1302683) (lf 1302683)) (node (lf 112713432342723) (lf 13690830900) (lf 112713432342723) (lf 112713432342723)) (node (lf 9445746397716005191888) (lf 9371972933313251541088) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3391789) (lf 1103512764146368586) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1409392645) (lf 3375481) (lf 7969759128750899150860) (lf 1409392645)) (node (lf 783720904639398026) (lf 9371972893730832941080) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14027448523) (lf 8043735279319965663286) (lf 14027448523) (lf 14027448523)) (node (lf 2105521) (lf 1103472078591655956) (lf 2105521) (lf 2105521))) (node (node (lf 1695883) (lf 94567328546860) (lf 7453277329477995986980) (lf 1695883)) (node (lf 11879702701) (lf 1026932871938015272) (lf 11879702701) (lf 11879702701)) (node (lf 14564352151) (lf 139653412798566) (lf 14564352151) (lf 14564352151)) (node (lf 141303956054201) (lf 1130507971080994852) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 48929945346069) (lf 15435874315) (lf 999917876880851032) (lf 48929945346069)) (node (lf 106115691372703) (lf 864785693569187884) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241820749) (lf 954875278302806092) (lf 6241820749) (lf 6241820749)) (node (lf 3293449) (lf 134702926594110) (lf 3293449) (lf 3293449))) (node (node (lf 1581201) (lf 981868287690604568) (lf 1581201) (lf 1581201)) (node (lf 8412634141899923931268) (lf 112163608428596) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13134604257418382426148) (lf 134699569741832) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3408193) (lf 792714901499052040) (lf 3408193) (lf 3408193)))) (node (node (node (lf 319495) (lf 3359103) (lf 828752501322055700) (lf 319495)) (node (lf 97318390292645) (lf 1144008871808172072) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448521) (lf 116561118134336) (lf 14027448521) (lf 14027448521)) (node (lf 2056437) (lf 1130525562193559572) (lf 2056437) (lf 2056437))) (node (node (lf 11879456909) (lf 13422878772) (lf 7674638259462424887334) (lf 11879456909)) (node (lf 11363716796102272647188) (lf 123152416636968) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 66526963769369) (lf 8043735284817523802176) (lf 66526963769369) (lf 66526963769369)) (node (lf 2105565) (lf 134702523793446) (lf 2105565) (lf 2105565))) (node (node (lf 50029859659795) (lf 116561655423060) (lf 50029859659795) (lf 50029859659795)) (node (lf 12953575613) (lf 9371864818334892130348) (lf 12953575613) (lf 12953575613)) (node (lf 12913288357932668928030) (lf 1117004865827848268) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3277077) (lf 138004682702958) (lf 3277077) (lf 3277077))) (node (node (lf 12013887651) (lf 954846689523826712) (lf 12013887651) (lf 12013887651)) (node (lf 50032947060803) (lf 981901273039798324) (lf 50032947060803) (lf 50032947060803)) (node (lf 16040911015) (lf 16845832200) (lf 16040911015) (lf 16040911015)) (node (lf 3244363) (lf 90164651393032) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 548871) (lf 3375457) (lf 122058139484168) (lf 548871)) (node (lf 30239724216359) (lf 125354526933016) (lf 30239724216359) (lf 30239724216359)) (node (lf 42336231399437) (lf 136347495776308) (lf 42336231399437) (lf 42336231399437)) (node (lf 109412288176133265261609002) (lf 1130488178260787212) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1155085) (lf 981868290710913048) (lf 6494001593950499291158) (lf 1155085)) (node (lf 4228243495) (lf 1026920777309929512) (lf 4228243495) (lf 4228243495)) (node (lf 1728707) (lf 125358016593996) (lf 1728707) (lf 1728707)) (node (lf 2040053) (lf 1130525562327777302) (lf 2040053) (lf 2040053))) (node (node (lf 14161240211) (lf 918834388602028086) (lf 855785096081817648) (lf 14161240211)) (node (lf 135802505322663) (lf 1116987273641361452) (lf 135802505322663) (lf 135802505322663)) (node (lf 52233044189259) (lf 1035940077903855692) (lf 52233044189259) (lf 52233044189259)) (node (lf 2105599) (lf 138001058709546) (lf 2105599) (lf 2105599))) (node (node (lf 1548429) (lf 1035944471588290644) (lf 1548429) (lf 1548429)) (node (lf 15235326147) (lf 1144008871808679980) (lf 15235326147) (lf 15235326147)) (node (lf 12986944728738600517712) (lf 9372062998708729348180) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260711) (lf 1130534361507938372) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1204363) (lf 3457387) (lf 7453151215494289850380) (lf 1204363)) (node (lf 26940786663461) (lf 7822338305145354944536) (lf 26940786663461) (lf 26940786663461)) (node (lf 990906280989720716) (lf 8265006136212335362102) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 13503584176538181550126) (lf 1130514566540247052) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 647179) (lf 13422878760) (lf 972878684917268506) (lf 647179)) (node (lf 35737416622125) (lf 981890277923356712) (lf 35737416622125) (lf 35737416622125)) (node (lf 119311307530389) (lf 136354072559706) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023655) (lf 1130525562596212762) (lf 2023655) (lf 2023655))) (node (node (lf 10256632912558071889926) (lf 13691347020) (lf 999906881764573252) (lf 10256632912558071889926)) (node (lf 1116998273120780440) (lf 125355869110316) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 120410684874907) (lf 123158724952160) (lf 120410684874907) (lf 120410684874907)) (node (lf 3285391) (lf 1130511270421233712) (lf 3285391) (lf 3285391))) (node (node (lf 10671579287) (lf 1117018060974129252) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182403) (lf 15301640244) (lf 125908377182403) (lf 125908377182403)) (node (lf 6778806339) (lf 9150621013826612281444) (lf 6778806339) (lf 6778806339)) (node (lf 3244337) (lf 1130525566220091472) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630683653) (lf 3473785) (lf 909828289194442764) (lf 4630683653)) (node (lf 95668988559498) (lf 819749693805658152) (lf 95668988559498) (lf 95668988559498)) (node (lf 16040714443) (lf 954863183674900534) (lf 16040714443) (lf 16040714443)) (node (lf 958547) (lf 1130496974890811412) (lf 958547) (lf 958547))) (node (node (lf 1433759) (lf 109962706608172) (lf 101166076182564) (lf 1433759)) (node (lf 11879686289) (lf 981901273039798312) (lf 11879686289) (lf 11879686289)) (node (lf 14967005335) (lf 954873085050912832) (lf 14967005335) (lf 14967005335)) (node (lf 1040507) (lf 1103492970386636836) (lf 1040507) (lf 1040507))) (node (node (lf 10268893333) (lf 868363) (lf 8191327257303536304202) (lf 10268893333)) (node (lf 140200551833775) (lf 954873083708735532) (lf 140200551833775) (lf 140200551833775)) (node (lf 1810651) (lf 8412697194487219961932) (lf 1810651) (lf 1810651)) (node (lf 3244301) (lf 16443179078) (lf 3244301) (lf 3244301))) (node (node (lf 1008911880251703440) (lf 6715389545532692463640) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 1468216364241534982) (lf 125357748158516) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 15369789637) (lf 134700240912392) (lf 15369789637) (lf 15369789637)) (node (lf 3178821) (lf 747680004065902600) (lf 3178821) (lf 3178821)))) (node (node (node (lf 22541129293829) (lf 3539327) (lf 747678906701889556) (lf 22541129293829)) (node (lf 95119232770189) (lf 13422198824) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724066449) (lf 126456722931776) (lf 114912724066449) (lf 114912724066449)) (node (lf 2056439) (lf 1130493676490096662) (lf 2056439) (lf 2056439))) (node (node (lf 14027202705) (lf 119855827861556) (lf 101166210400294) (lf 14027202705)) (node (lf 34638307680279) (lf 1117018059967332392) (lf 34638307680279) (lf 34638307680279)) (node (lf 14564368585) (lf 8265123235300205346880) (lf 14564368585) (lf 14564368585)) (node (lf 1810621) (lf 1103489671985922086) (lf 1810621) (lf 1810621))) (node (node (lf 10404368998033136959498) (lf 125357748445284) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12953575601) (lf 954857686116761644) (lf 12953575601) (lf 12953575601)) (node (lf 140202833862875) (lf 8412697198885266473044) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227927) (lf 138001460543550) (lf 3227927) (lf 3227927))) (node (node (lf 55528894275619) (lf 1143997876691959832) (lf 55528894275619) (lf 55528894275619)) (node (lf 99740291179273090748661770) (lf 1117009263874179124) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16711999717) (lf 138001863180296) (lf 16711999717) (lf 16711999717)) (node (lf 3178833) (lf 999889283538255880) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 286739) (lf 3514795) (lf 972891874627551240) (lf 286739)) (node (lf 88859811084653856798556166) (lf 900825488791437336) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 13423263798) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742797) (lf 1130494775330652172) (lf 7315742797) (lf 7315742797))) (node (node (lf 9887797121270329483274) (lf 1035911486239457304) (lf 7969759134248457289750) (lf 9887797121270329483274)) (node (lf 11879702695) (lf 13690830888) (lf 11879702695) (lf 11879702695)) (node (lf 1744981) (lf 139651667968076) (lf 1744981) (lf 1744981)) (node (lf 8523817079) (lf 1130493676758532122) (lf 8523817079) (lf 8523817079))) (node (node (lf 10182981044251920580612) (lf 1008906381149601846) (lf 7969849220534656024624) (lf 10182981044251920580612)) (node (lf 9076653869361651925142) (lf 7822239236948668891180) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909905947) (lf 981901280421822548) (lf 52232909905947) (lf 52232909905947)) (node (lf 17249018081) (lf 138000118366250) (lf 17249018081) (lf 17249018081))) (node (node (lf 990895282450497676) (lf 1144030862645379156) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1613893) (lf 918834384642424884) (lf 1613893) (lf 1613893)) (node (lf 123710025212121) (lf 9150612001129799385178) (lf 123710025212121) (lf 123710025212121)) (node (lf 3457321) (lf 134704670638150) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1597587) (lf 3244399) (lf 8781316788803793485836) (lf 1597587)) (node (lf 1333091880732508196) (lf 8265096191712208519192) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 6376005711) (lf 1026930678417883190) (lf 6376005711) (lf 6376005711)) (node (lf 17114718415) (lf 1103503963892465676) (lf 17114718415) (lf 17114718415))) (node (node (lf 81605370723245044590002182) (lf 119856096297000) (lf 6494001601647080685604) (lf 81605370723245044590002182)) (node (lf 35737416605713) (lf 116561655005224) (lf 35737416605713) (lf 35737416605713)) (node (lf 119311307415701) (lf 15033253984) (lf 119311307415701) (lf 119311307415701)) (node (lf 1693419988264583256) (lf 1103475378200330276) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10268893331) (lf 14630838362) (lf 130854232637510) (lf 10268893331)) (node (lf 1548461) (lf 139649520484396) (lf 1548461) (lf 1548461)) (node (lf 9224362949183415074970) (lf 1117018065336205412) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3416479) (lf 1130514568956166192) (lf 3416479) (lf 3416479))) (node (node (lf 14966579351) (lf 139646433312779) (lf 14966579351) (lf 14966579351)) (node (lf 125908377215173) (lf 17046683700) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504007363) (lf 9372063007504822370404) (lf 15504007363) (lf 15504007363)) (node (lf 3424565) (lf 666609712007053320) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221601413) (lf 3219847) (lf 8191327223218675843084) (lf 13221601413)) (node (lf 59926672416811) (lf 918828887084204072) (lf 59926672416811) (lf 59926672416811)) (node (lf 12396644407632502292496) (lf 1008906379203444790) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 974899) (lf 138001058529300) (lf 974899) (lf 974899))) (node (node (lf 1187857) (lf 1026915282100977708) (lf 1071957877390688292) (lf 1187857)) (node (lf 3691421747) (lf 116555346772008) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568621060246) (lf 1117002671636545600) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 2056411) (lf 1103503965503078436) (lf 2056411) (lf 2056411))) (node (node (lf 14563877015) (lf 16644137080) (lf 14563877015) (lf 14563877015)) (node (lf 1144019871287656606) (lf 1117002670294368300) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 14832804045) (lf 8412724216084984234060) (lf 14832804045) (lf 14832804045)) (node (lf 3211535) (lf 134704134553680) (lf 3211535) (lf 3211535))) (node (node (lf 2886000675) (lf 8264916047727113371672) (lf 2886000675) (lf 2886000675)) (node (lf 12027736546106338197510) (lf 954875276826345524) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1892455) (lf 137999715434504) (lf 1892455) (lf 1892455)) (node (lf 3162439) (lf 738675003700232200) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9739988966106397196292) (lf 774702708119928856) (lf 101165002440724) (lf 9739988966106397196292)) (node (lf 792728653582860428) (lf 123151745187880) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123709085524113) (lf 13691846732) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056419) (lf 1103478675795738646) (lf 2056419) (lf 2056419))) (node (node (lf 5570207763) (lf 125353654517812) (lf 999900283486847014) (lf 5570207763)) (node (lf 11437512784544503578662) (lf 139646433312808) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711950553) (lf 8412724209487914467392) (lf 16711950553) (lf 16711950553)) (node (lf 69826438225983) (lf 1103492970520854566) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 981871590588432522) (lf 136352864723064) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12953526449) (lf 981879283881033772) (lf 12953526449) (lf 12953526449)) (node (lf 140202833862815) (lf 8412724220483030745172) (lf 140202833862815) (lf 140202833862815)) (node (lf 3490073) (lf 1103500668712976446) (lf 3490073) (lf 3490073))) (node (node (lf 55528894341157) (lf 7822239225953552613400) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410282221763) (lf 1035947767908483124) (lf 120410282221763) (lf 120410282221763)) (node (lf 16711999689) (lf 138002265882632) (lf 16711999689) (lf 16711999689)) (node (lf 3277139) (lf 936839987327189000) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1106053) (lf 3457381) (lf 6051198665889813790732) (lf 1106053)) (node (lf 127005338427555) (lf 864774698452910104) (lf 127005338427555) (lf 127005338427555)) (node (lf 121509793849541) (lf 123157516910646) (lf 121509793849541) (lf 121509793849541)) (node (lf 7315497005) (lf 1130500272888872972) (lf 7315497005) (lf 7315497005))) (node (node (lf 13758472325) (lf 94560953106443) (lf 999900282413105174) (lf 13758472325)) (node (lf 12819226795) (lf 15301640232) (lf 12819226795) (lf 12819226795)) (node (lf 51133264076869) (lf 126458065109076) (lf 51133264076869) (lf 51133264076869)) (node (lf 8523800631) (lf 134702523695130) (lf 8523800631) (lf 8523800631))) (node (node (lf 14295441557) (lf 1116992772206690358) (lf 104465953243198) (lf 14295441557)) (node (lf 106115288719513) (lf 9150404810258172526636) (lf 106115288719513) (lf 106115288719513)) (node (lf 104576584825608357357961242) (lf 1117009269243183188) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17248821441) (lf 1130525563669954602) (lf 17248821441) (lf 17248821441))) (node (node (lf 6375596059) (lf 119856096428122) (lf 6375596059) (lf 6375596059)) (node (lf 55531042021381) (lf 1116992771199516724) (lf 55531042021381) (lf 55531042021381)) (node (lf 15101305041) (lf 1144034160576118874) (lf 15101305041) (lf 15101305041)) (node (lf 3244331) (lf 138004682096710) (lf 3244331) (lf 3244331)))) (node (node (node (lf 872488965) (lf 3482023) (lf 828752500785184780) (lf 872488965)) (node (lf 10994466657705893576714) (lf 8412724187497681911832) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449731147) (lf 7822338321638029361206) (lf 7449731147) (lf 7449731147)) (node (lf 1958097) (lf 1103464382010146836) (lf 1958097) (lf 1958097))) (node (node (lf 1433745) (lf 9329000488) (lf 7969741127546529169444) (lf 1433745)) (node (lf 11215908654132681342992) (lf 136352864600104) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9002984002601856041108) (lf 136354743648356) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 206716307144792) (lf 134702523777060) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 12282224791) (lf 15033524320) (lf 1071967774337515594) (lf 12282224791)) (node (lf 11732417495893667069982) (lf 8043645201829859950636) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6241869909) (lf 1144050658216755320) (lf 6241869909) (lf 6241869909)) (node (lf 3178761) (lf 1103503966308384816) (lf 3178761) (lf 3178761))) (node (node (lf 1843359) (lf 10200875032) (lf 1843359) (lf 1843359)) (node (lf 125907840311429) (lf 981890277923356724) (lf 125907840311429) (lf 125907840311429)) (node (lf 59930162520133) (lf 137999045009434) (lf 59930162520133) (lf 59930162520133)) (node (lf 3211583) (lf 792710503452475400) (lf 3211583) (lf 3211583)))) (node (node (node (lf 882795696851353733) (lf 3441021) (lf 6493929535256949604372) (lf 882795696851353733)) (node (lf 59926672416805) (lf 1026915279751708712) (lf 59926672416805) (lf 59926672416805)) (node (lf 1513262256791060496) (lf 9371981917422762115126) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 811059) (lf 134700107087892) (lf 811059) (lf 811059))) (node (node (lf 3288473609) (lf 100064618266676) (lf 8191327236412815376420) (lf 3288473609)) (node (lf 100067571941522) (lf 1026940568519524392) (lf 100067571941522) (lf 100067571941522)) (node (lf 1777753) (lf 8265060184905422045248) (lf 1777753) (lf 1777753)) (node (lf 2105595) (lf 1103475378334548006) (lf 2105595) (lf 2105595))) (node (node (lf 119309428007061) (lf 109964048785472) (lf 119309428007061) (lf 119309428007061)) (node (lf 1581121) (lf 8265060173910305767468) (lf 1581121) (lf 1581121)) (node (lf 69825498701915) (lf 1026932872340865100) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326223) (lf 138003206307928) (lf 3326223) (lf 3326223))) (node (node (lf 15235063971) (lf 9371720692151699734552) (lf 15235063971) (lf 15235063971)) (node (lf 14564335817) (lf 1035940071326974004) (lf 14564335817) (lf 14564335817)) (node (lf 13208400242012121219110) (lf 138000118136840) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3293511) (lf 747687700647411720) (lf 3293511) (lf 3293511)))) (node (node (node (lf 106507) (lf 10201653272) (lf 1071957876316946452) (lf 106507)) (node (lf 1433647) (lf 136347495333928) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 15302459492) (lf 6107603027) (lf 6107603027)) (node (lf 1859763) (lf 1130507970141470742) (lf 1859763) (lf 1859763))) (node (node (lf 10134659219) (lf 136348770959412) (lf 828759099868315690) (lf 10134659219)) (node (lf 101717107957911) (lf 864785690750517292) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711884953) (lf 1026926275271098432) (lf 16711884953) (lf 16711884953)) (node (lf 141304358756543) (lf 1103500667102363686) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1810587) (lf 1008918476045942860) (lf 1810587) (lf 1810587)) (node (lf 9445602264933595545776) (lf 1008900881645305900) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 140202699612367) (lf 8486529211176512684116) (lf 140202699612367) (lf 140202699612367)) (node (lf 3244315) (lf 138001863196740) (lf 3244315) (lf 3244315))) (node (node (lf 94569074278532) (lf 819738702179123224) (lf 94569074278532) (lf 94569074278532)) (node (lf 981897982156300426) (lf 1026943867054456884) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2040009) (lf 138003205521416) (lf 2040009) (lf 2040009)) (node (lf 3539285) (lf 101166881308680) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 155653) (lf 3490139) (lf 104465953177608) (lf 155653)) (node (lf 125355869642884) (lf 116558433779736) (lf 125355869642884) (lf 125355869642884)) (node (lf 51132727140427) (lf 1117018059967332404) (lf 51132727140427) (lf 51132727140427)) (node (lf 61030076604459) (lf 666609718516678668) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1269899) (lf 109961364463640) (lf 6272631657866327261206) (lf 1269899)) (node (lf 3154468903) (lf 954863182198259752) (lf 3154468903) (lf 3154468903)) (node (lf 14295916739) (lf 116561923440716) (lf 14295916739) (lf 14295916739)) (node (lf 958565) (lf 1103496267982045206) (lf 958565) (lf 958565))) (node (node (lf 12013723795) (lf 12214951990) (lf 7969849217236121141290) (lf 12013723795)) (node (lf 105015642841255) (lf 1008900880973856812) (lf 105015642841255) (lf 105015642841255)) (node (lf 136904298930329) (lf 1144019866924957760) (lf 136904298930329) (lf 136904298930329)) (node (lf 9445881521099734106302) (lf 1103478677137915946) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1220749) (lf 1144026463994478603) (lf 1220749) (lf 1220749)) (node (lf 5033746499) (lf 1035922479409578028) (lf 5033746499) (lf 5033746499)) (node (lf 1843297) (lf 9371981933915436531796) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 1103503967650562116) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1204359) (lf 3359083) (lf 7010429357724455305228) (lf 1204359)) (node (lf 1035927981061849222) (lf 109961364193304) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 936861435992506508) (lf 139650191573046) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 69826438291535) (lf 134699570216972) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 647185) (lf 1105960) (lf 7969732114849716273178) (lf 647185)) (node (lf 8781505959783715651750) (lf 109964048203816) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 102762974726246480931749908) (lf 125358956118106) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114783975) (lf 1130514567479771162) (lf 17114783975) (lf 17114783975))) (node (node (lf 30238650343447) (lf 1638535) (lf 1071961177267748926) (lf 30238650343447)) (node (lf 136352328261814) (lf 116559775957036) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245066955) (lf 1144034165542338650) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227907) (lf 1103486374122078256) (lf 3227907) (lf 3227907))) (node (node (lf 1302679) (lf 1144037459715145824) (lf 1302679) (lf 1302679)) (node (lf 117111478853827) (lf 14227767348) (lf 117111478853827) (lf 117111478853827)) (node (lf 1859683) (lf 9371981940512506298464) (lf 1859683) (lf 1859683)) (node (lf 3457325) (lf 1130534361910591562) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483134469) (lf 3408249) (lf 7969786150348663422988) (lf 2483134469)) (node (lf 783720904639398026) (lf 9371981900930087698456) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966989007) (lf 8265096208204882935862) (lf 14966989007) (lf 14966989007)) (node (lf 1712305) (lf 1130493676355878932) (lf 1712305) (lf 1712305))) (node (node (lf 1302663) (lf 11543085063) (lf 7674638258362913259556) (lf 1302663)) (node (lf 12953460911) (lf 112157300195368) (lf 12953460911) (lf 12953460911)) (node (lf 16577716441) (lf 16643981418) (lf 16577716441) (lf 16577716441)) (node (lf 16711884985) (lf 1103489671851704356) (lf 16711884985) (lf 16711884985))) (node (node (lf 48929945346057) (lf 15436177510) (lf 1071975470918910040) (lf 48929945346057)) (node (lf 140200686117047) (lf 9150449846254446313516) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101305051) (lf 9150539935839179931724) (lf 15101305051) (lf 15101305051)) (node (lf 3326217) (lf 138001461477438) (lf 3326217) (lf 3326217))) (node (node (lf 1843345) (lf 1026904284635398168) (lf 1843345) (lf 1843345)) (node (lf 8412670170696942895236) (lf 116561655005236) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13134604253569890156580) (lf 137998104625160) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3440961) (lf 101165002031112) (lf 3440961) (lf 3440961)))) (node (node (node (lf 581639) (lf 3383707) (lf 7010501419716539875348) (lf 581639)) (node (lf 103915728511147) (lf 100059182432296) (lf 103915728511147) (lf 103915728511147)) (node (lf 15101206735) (lf 119859653066816) (lf 15101206735) (lf 15101206735)) (node (lf 2007267) (lf 1130534358286712852) (lf 2007267) (lf 2007267))) (node (node (lf 14026940557) (lf 112159246352436) (lf 7969786164642314584102) (lf 14026940557)) (node (lf 1387172460461588500) (lf 1117015860944044072) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1549291054346960920) (lf 8265096213702441074752) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 2105533) (lf 138001058676774) (lf 2105533) (lf 2105533))) (node (node (lf 1270031589404983306) (lf 119860190306394) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 106115691389105) (lf 8043735273822407524396) (lf 106115691389105) (lf 106115691389105)) (node (lf 12913288357382577569822) (lf 1144026463994724428) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3326229) (lf 1103489673596534846) (lf 3326229) (lf 3326229))) (node (node (lf 15235113123) (lf 1008889885857579032) (lf 15235113123) (lf 15235113123)) (node (lf 58829979623499) (lf 1008922871206674484) (lf 58829979623499) (lf 58829979623499)) (node (lf 16577781927) (lf 134702925594632) (lf 16577781927) (lf 16577781927)) (node (lf 3260747) (lf 909817289648668680) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 155659) (lf 3408225) (lf 130854232637448) (lf 155659)) (node (lf 56628540153895) (lf 10201415704) (lf 56628540153895) (lf 56628540153895)) (node (lf 59928551710733) (lf 139646433312820) (lf 59928551710733) (lf 59928551710733)) (node (lf 109412288167125515646877738) (lf 1103472078054785036) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 9887652990688889487364) (lf 981868290979348504) (lf 828753600967917590) (lf 9887652990688889487364)) (node (lf 7449468967) (lf 1116992771199516712) (lf 7449468967) (lf 7449468967)) (node (lf 1728659) (lf 126457528238156) (lf 1728659) (lf 1728659)) (node (lf 2007269) (lf 1103512760656707606) (lf 2007269) (lf 2007269))) (node (node (lf 7748434236364146507923) (lf 954863185621057590) (lf 972878686393663536) (lf 7748434236364146507923)) (node (lf 135802505322647) (lf 1144008871808237612) (lf 135802505322647) (lf 135802505322647)) (node (lf 52233044189211) (lf 112163608674380) (lf 52233044189211) (lf 52233044189211)) (node (lf 17249067233) (lf 1130507971483648042) (lf 17249067233) (lf 17249067233))) (node (node (lf 1810573) (lf 116555346771979) (lf 1810573) (lf 1810573)) (node (lf 14161633475) (lf 9372062976718496792620) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401457348696) (lf 9150593986731289870426) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3309863) (lf 138002265882694) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335435) (lf 3506539) (lf 7674512144379207122956) (lf 1335435)) (node (lf 22542605918217) (lf 8265060162915189489688) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695823) (lf 8412580088802280210486) (lf 1695823) (lf 1695823)) (node (lf 17114718439) (lf 1103496267310956556) (lf 17114718439) (lf 17114718439))) (node (node (lf 385055) (lf 13422911528) (lf 999900282681540634) (lf 385055)) (node (lf 35737416622121) (lf 1008911876090232872) (lf 35737416622121) (lf 35737416622121)) (node (lf 117112149942421) (lf 139652607492186) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781943) (lf 1130534358689366042) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256632915856673923078) (lf 14228185172) (lf 1071964475802632260) (lf 10256632915856673923078)) (node (lf 136352328261784) (lf 126455380754476) (lf 136352328261784) (lf 136352328261784)) (node (lf 9224371956933029675210) (lf 1117015866312949856) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293443) (lf 134701986136112) (lf 3293443) (lf 3293443))) (node (node (lf 12819095707) (lf 1144039658134208523) (lf 12819095707) (lf 12819095707)) (node (lf 117111747322053) (lf 15435874356) (lf 117111747322053) (lf 117111747322053)) (node (lf 7181492323) (lf 9371981942711529554020) (lf 7181492323) (lf 7181492323)) (node (lf 3309873) (lf 1130534362313244752) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630814725) (lf 3506553) (lf 936849886958714892) (lf 4630814725)) (node (lf 1417261) (lf 11543085096) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 9371900852629469298742) (lf 16040845519) (lf 16040845519)) (node (lf 1007735) (lf 1103478675661520916) (lf 1007735) (lf 1007735))) (node (node (lf 1695903) (lf 918828891312324652) (lf 936849888569327652) (lf 1695903)) (node (lf 12953460881) (lf 1008922871206674472) (lf 12953460881) (lf 12953460881)) (node (lf 16577716375) (lf 981894682815184960) (lf 16577716375) (lf 16577716375)) (node (lf 1007723) (lf 1130514568150859812) (lf 1007723) (lf 1007723))) (node (node (lf 101715094462613) (lf 1138794) (lf 8781650096957661364312) (lf 101715094462613)) (node (lf 140200551833759) (lf 1008916279237279788) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101305045) (lf 981896876067078220) (lf 15101305045) (lf 15101305045)) (node (lf 3293453) (lf 16845832262) (lf 3293453) (lf 3293453))) (node (node (lf 1335331) (lf 94568200896536) (lf 1335331) (lf 1335331)) (node (lf 12027736546106338197510) (lf 126457259802676) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15369789605) (lf 137998775795720) (lf 15369789605) (lf 15369789605)) (node (lf 3195205) (lf 792716001010696200) (lf 3195205) (lf 3195205)))) (node (node (node (lf 22541666164741) (lf 9060024331) (lf 7969741118750436147220) (lf 22541666164741)) (node (lf 103915728511141) (lf 112155286732840) (lf 103915728511141) (lf 103915728511141)) (node (lf 15101206733) (lf 12885770304) (lf 15101206733) (lf 15101206733)) (node (lf 2023651) (lf 1103473178237517846) (lf 2023651) (lf 2023651))) (node (node (lf 1204243) (lf 119856096297012) (lf 909828290939273254) (lf 1204243)) (node (lf 34638307581975) (lf 1144039658134208552) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711885013) (lf 8412697187890150195264) (lf 16711885013) (lf 16711885013)) (node (lf 1153058959936684220) (lf 1130511269750145062) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 10671579283) (lf 126457260073062) (lf 10671579283) (lf 10671579283)) (node (lf 17248559295) (lf 9150539918246993887276) (lf 17248559295) (lf 17248559295)) (node (lf 15101321423) (lf 8486484175180238897236) (lf 15101321423) (lf 15101321423)) (node (lf 3277079) (lf 1130514569895690302) (lf 3277079) (lf 3277079))) (node (node (lf 29140078370853) (lf 100065759117336) (lf 29140078370853) (lf 29140078370853)) (node (lf 99740291233317385788735498) (lf 1144030862041055284) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15504023753) (lf 16442245128) (lf 15504023753) (lf 15504023753)) (node (lf 3211601) (lf 792724797103849480) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548883) (lf 3375461) (lf 999917870841004040) (lf 548883)) (node (lf 88859811120685952419553286) (lf 7822284261949826400280) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 100344827939107644646129676) (lf 112162400469046) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315742765) (lf 1103475376589717516) (lf 7315742765) (lf 7315742765))) (node (node (lf 11611021453) (lf 83571944275992) (lf 7969786155846221561878) (lf 11611021453)) (node (lf 12819243183) (lf 14227767336) (lf 12819243183) (lf 12819243183)) (node (lf 48933972369429) (lf 119860995244116) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147495) (lf 1130494776270176282) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182981059645284720644) (lf 1026920779659116598) (lf 8191327243009885143088) (lf 10182981059645284720644)) (node (lf 9076626847213796245654) (lf 8264961094718503436332) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909840411) (lf 1026937276695609428) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249018049) (lf 1130514568553513002) (lf 17249018049) (lf 17249018049))) (node (node (lf 1302559) (lf 1144030862041055243) (lf 1302559) (lf 1302559)) (node (lf 55530505150531) (lf 954863182198259764) (lf 55530505150531) (lf 55530505150531)) (node (lf 123710025179345) (lf 1035947768177016922) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522857) (lf 134705073340486) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1597603) (lf 3285391) (lf 6051207673089068548108) (lf 1597603)) (node (lf 1333091880732491784) (lf 8412670144302153367576) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 7449747535) (lf 109963377459254) (lf 7449747535) (lf 7449747535)) (node (lf 17114718383) (lf 1130525561656688652) (lf 17114718383) (lf 17114718383))) (node (node (lf 1187979) (lf 123154362794024) (lf 828753601907441700) (lf 1187979)) (node (lf 35737416572945) (lf 119860189937704) (lf 35737416572945) (lf 35737416572945)) (node (lf 121510330671253) (lf 136354475212896) (lf 121510330671253) (lf 121510330671253)) (node (lf 206716307161204) (lf 1130496975964553252) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 12282175639) (lf 14630469643) (lf 936859785516154954) (lf 12282175639)) (node (lf 1564735) (lf 900825490133614636) (lf 1564735) (lf 1564735)) (node (lf 9224371956382669815962) (lf 126457259835494) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3449251) (lf 1103496269726875696) (lf 3449251) (lf 3449251))) (node (node (lf 14966841503) (lf 1144050653854679160) (lf 14966841503) (lf 14966841503)) (node (lf 117111478853765) (lf 109964048203828) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504007331) (lf 1117019159479009382) (lf 15504007331) (lf 15504007331)) (node (lf 3473717) (lf 738667307118723080) (lf 3473717) (lf 3473717)))) (node (node (node (lf 11074183301) (lf 3375485) (lf 8781623033578455236620) (lf 11074183301)) (node (lf 24741897609229) (lf 954857684640038952) (lf 24741897609229) (lf 24741897609229)) (node (lf 1513254010252525584) (lf 1026920777712959542) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 1007715) (lf 1103486372243030036) (lf 1007715) (lf 1007715))) (node (node (lf 1140957193) (lf 94567328989228) (lf 7969849213937586257956) (lf 1140957193)) (node (lf 3557187603) (lf 1117009263874179112) (lf 3557187603) (lf 3557187603)) (node (lf 135254427451542) (lf 1144024269400817728) (lf 135254427451542) (lf 135254427451542)) (node (lf 1007725) (lf 1130525563267301412) (lf 1007725) (lf 1007725))) (node (node (lf 119309428007063) (lf 17046757502) (lf 119309428007063) (lf 119309428007063)) (node (lf 1144019871287591070) (lf 1144024268058640428) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1810645) (lf 1008918473831350348) (lf 1810645) (lf 1810645)) (node (lf 3244303) (lf 138002669437008) (lf 3244303) (lf 3244303))) (node (node (lf 11208532131) (lf 8412490000317058220056) (lf 11208532131) (lf 11208532131)) (node (lf 119311039013061) (lf 981896874993221684) (lf 119311039013061) (lf 119311039013061)) (node (lf 61029808365607) (lf 134701314785288) (lf 61029808365607) (lf 61029808365607)) (node (lf 3211591) (lf 747682203089190920) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9740061023700435124228) (lf 83571943833624) (lf 909828289731313684) (lf 9740061023700435124228)) (node (lf 846773498580123788) (lf 125351036878888) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14027399313) (lf 14228717652) (lf 14027399313) (lf 14027399313)) (node (lf 2056403) (lf 1130500273559961622) (lf 2056403) (lf 2056403))) (node (node (lf 1812127763) (lf 126452897726516) (lf 1071957877524906022) (lf 1812127763)) (node (lf 11437512784544503578646) (lf 1144050653250650152) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101272217) (lf 8486511185782886891584) (lf 15101272217) (lf 15101272217)) (node (lf 14093884496544902529118) (lf 1130514568285077542) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1269909) (lf 139651399606398) (lf 1269909) (lf 1269909)) (node (lf 141300197695665) (lf 9150566939844758159404) (lf 141300197695665) (lf 141300197695665)) (node (lf 14967070927) (lf 8486511196778003169364) (lf 14967070927) (lf 14967070927)) (node (lf 3522841) (lf 1130525565012131902) (lf 3522841) (lf 3522841))) (node (node (lf 88255274378863047984037892) (lf 8043600154838469885976) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 120410416439491) (lf 119853881704500) (lf 120410416439491) (lf 120410416439491)) (node (lf 2040037) (lf 134704133701640) (lf 2040037) (lf 2040037)) (node (lf 3391829) (lf 972868784883023880) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1138821) (lf 3506533) (lf 6124985642184786214924) (lf 1138821)) (node (lf 127005875298467) (lf 918844285347528728) (lf 127005875298467) (lf 127005875298467)) (node (lf 112713566560397) (lf 125356540198966) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 134702523580428) (lf 1957999) (lf 1957999))) (node (node (lf 13758734477) (lf 94567328481320) (lf 1071957876451164182) (lf 13758734477)) (node (lf 16040452267) (lf 15435874344) (lf 16040452267) (lf 16040452267)) (node (lf 51133264076821) (lf 14227947604) (lf 51133264076821) (lf 51133264076821)) (node (lf 7986798647) (lf 138001058578458) (lf 7986798647) (lf 7986798647))) (node (node (lf 14295408773) (lf 1116992772475125814) (lf 909831590682116158) (lf 14295408773)) (node (lf 136902151184567) (lf 9371765739143089799212) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584825608357357895706) (lf 1144030867007455316) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3162371) (lf 1103512761998884906) (lf 3162371) (lf 3162371))) (node (node (lf 4228112407) (lf 1117012563415990362) (lf 4228112407) (lf 4228112407)) (node (lf 11953868503918561476612) (lf 1144014369366392884) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15101272273) (lf 9372063002007264231514) (lf 15101272273) (lf 15101272273)) (node (lf 3260715) (lf 1103496271471706186) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1409359877) (lf 3359091) (lf 7969732107153134878732) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 8486511163792654336024) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989319) (lf 8265060179407863906358) (lf 6375989319) (lf 6375989319)) (node (lf 1958065) (lf 1130485979774369812) (lf 1958065) (lf 1958065))) (node (node (lf 1695889) (lf 136348502523944) (lf 828755800930730020) (lf 1695889)) (node (lf 11215908654132681310224) (lf 954875276826345512) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 9003002017000365523092) (lf 139653278580836) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130777) (lf 101166076616740) (lf 16712130777) (lf 16712130777))) (node (node (lf 6715326495144419672198) (lf 15301640203) (lf 972891881070067792) (lf 6715326495144419672198)) (node (lf 11732696719620923834398) (lf 8265006130714777223212) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 6241869901) (lf 8043735291414593568844) (lf 6241869901) (lf 6241869901)) (node (lf 3211529) (lf 1130525564072607792) (lf 3211529) (lf 3211529))) (node (node (lf 1253521) (lf 864774695634141208) (lf 1253521) (lf 1253521)) (node (lf 125908377182341) (lf 1008911876090232884) (lf 125908377182341) (lf 125908377182341)) (node (lf 55531981545509) (lf 16845283398) (lf 55531981545509) (lf 55531981545509)) (node (lf 3277119) (lf 972854491231649800) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1105927) (lf 3473789) (lf 828744804740546580) (lf 1105927)) (node (lf 11068532859376786292772) (lf 1035922479140667432) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 114912858317001) (lf 9372062982216054931510) (lf 114912858317001) (lf 114912858317001)) (node (lf 679987) (lf 137998641971220) (lf 679987) (lf 679987))) (node (node (lf 5435957257) (lf 1105972) (lf 8781623046772594769956) (lf 5435957257)) (node (lf 29140480991253) (lf 119853881704488) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526963769429) (lf 8412634137495366893632) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056413) (lf 1130496976098770982) (lf 2056413) (lf 2056413))) (node (node (lf 14564139161) (lf 954868683179196480) (lf 14564139161) (lf 14564139161)) (node (lf 175926223028272) (lf 8412634126500250615852) (lf 175926223028272) (lf 175926223028272)) (node (lf 69825498701903) (lf 9150611993433217990732) (lf 69825498701903) (lf 69825498701903)) (node (lf 3178773) (lf 134705074077790) (lf 3178773) (lf 3178773))) (node (node (lf 11476983971) (lf 819738698689445912) (lf 11476983971) (lf 11476983971)) (node (lf 118761216090308) (lf 112157300195380) (lf 118761216090308) (lf 118761216090308)) (node (lf 16040911075) (lf 134701985955848) (lf 16040911075) (lf 16040911075)) (node (lf 3342663) (lf 765702099425329160) (lf 3342663) (lf 3342663)))) (node (node (node (lf 221195) (lf 10201686040) (lf 7969930269934786052116) (lf 221195)) (node (lf 3288719403) (lf 139646432870440) (lf 3288719403) (lf 3288719403)) (node (lf 5704933395) (lf 15436677222) (lf 5704933395) (lf 5704933395)) (node (lf 1728691) (lf 1103489670912180246) (lf 1728691) (lf 1728691))) (node (node (lf 10403094675) (lf 139647037456436) (lf 7969786166841337839658) (lf 10403094675)) (node (lf 105015777091751) (lf 109962705928236) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709622493385) (lf 1035933474525855808) (lf 123709622493385) (lf 123709622493385)) (node (lf 140204310388959) (lf 1103503965637296166) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10403094669) (lf 1035940073541779532) (lf 10403094669) (lf 10403094669)) (node (lf 1597507) (lf 9150593961442522431532) (lf 1597507) (lf 1597507)) (node (lf 140202699612319) (lf 1026937270387376212) (lf 140202699612319) (lf 140202699612319)) (node (lf 3277083) (lf 1103492972534120516) (lf 3277083) (lf 3277083))) (node (node (lf 125355869642914) (lf 9371765728147973521432) (lf 125355869642914) (lf 125355869642914)) (node (lf 981896882577490058) (lf 1035951066443415604) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 136354878750920) (lf 134705073340424) (lf 136354878750920) (lf 136354878750920)) (node (lf 3277145) (lf 855780690384781320) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 286725) (lf 3277151) (lf 114361557975048) (lf 286725)) (node (lf 1368103) (lf 119856968712216) (lf 1368103) (lf 1368103)) (node (lf 59928820162635) (lf 1144039658134208564) (lf 59928820162635) (lf 59928820162635)) (node (lf 58830516477995) (lf 1103463281961631756) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1400971) (lf 918817895927611416) (lf 6493992586751244533782) (lf 1400971)) (node (lf 4228243499) (lf 981884780365135912) (lf 4228243499) (lf 4228243499)) (node (lf 14295916691) (lf 119860458373196) (lf 14295916691) (lf 14295916691)) (node (lf 958549) (lf 1130517865746268182) (lf 958549) (lf 958549))) (node (node (lf 14161207443) (lf 864791193341919286) (lf 8191327239711350259754) (lf 14161207443)) (node (lf 105015642841239) (lf 1026915279751774252) (lf 105015642841239) (lf 105015642841239)) (node (lf 9150593986187708924056) (lf 9372062987713613070400) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 9445881521099733975230) (lf 1130500274902138922) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1548437) (lf 981901276059746388) (lf 1548437) (lf 1548437)) (node (lf 13624713411) (lf 9371981911925203976236) (lf 13624713411) (lf 13624713411)) (node (lf 53332690051161) (lf 1117009263874359380) (lf 53332690051161) (lf 53332690051161)) (node (lf 3211559) (lf 1130525565414785092) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335431) (lf 3391851) (lf 7231790286609372577804) (lf 1335431)) (node (lf 1035927981531652230) (lf 1117002668952191000) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 990906280989769868) (lf 900825490804703286) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 13503516619794991923246) (lf 137998105100300) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 253963) (lf 327691) (lf 828753601236353050) (lf 253963)) (node (lf 1450033) (lf 918839882200645672) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400518164) (lf 126458467762266) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2089207) (lf 1130517866014703642) (lf 2089207) (lf 2089207))) (node (node (lf 84022336846697872777953286) (lf 1638411) (lf 909834889216999492) (lf 84022336846697872777953286)) (node (lf 1116998273120780440) (lf 119858310889516) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 122610245066907) (lf 1026943873765376096) (lf 122610245066907) (lf 122610245066907)) (node (lf 3252619) (lf 1130507971886301232) (lf 3252619) (lf 3252619))) (node (node (lf 1564831) (lf 1035953267681312868) (lf 1564831) (lf 1564831)) (node (lf 117111747289283) (lf 14630469684) (lf 117111747289283) (lf 117111747289283)) (node (lf 6913040483) (lf 1117015860944126048) (lf 6913040483) (lf 6913040483)) (node (lf 3178801) (lf 1103500669920936016) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630618117) (lf 3424633) (lf 855785093665898508) (lf 4630618117)) (node (lf 95669055742090) (lf 1143997876692402200) (lf 95669055742090) (lf 95669055742090)) (node (lf 16040730831) (lf 8412670160794827784246) (lf 16040730831) (lf 16040730831)) (node (lf 17248690353) (lf 1103473178103300116) (lf 17248690353) (lf 17248690353))) (node (node (lf 1433735) (lf 11543085067) (lf 7969786163542802956324) (lf 1433735)) (node (lf 106114751766673) (lf 1117004865827602472) (lf 106114751766673) (lf 106114751766673)) (node (lf 14967054487) (lf 17046683754) (lf 14967054487) (lf 14967054487)) (node (lf 9445854497302812229816) (lf 134701180829732) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 48929945329673) (lf 868359) (lf 1071978769453793374) (lf 48929945329673)) (node (lf 140200686117039) (lf 9371810775139363586092) (lf 140200686117039) (lf 140200686117039)) (node (lf 14832853205) (lf 9371900864724097204300) (lf 14832853205) (lf 14832853205)) (node (lf 3178765) (lf 134703329247300) (lf 3178765) (lf 3178765))) (node (node (lf 1843393) (lf 1143997876691861528) (lf 1843393) (lf 1843393)) (node (lf 8412670172895966150788) (lf 119860189937716) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 107598678076771388835266596) (lf 134700106678280) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522881) (lf 972858889278226440) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1237127) (lf 3408255) (lf 7969732111551181389844) (lf 1237127)) (node (lf 97318390292621) (lf 426024) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085556937) (lf 123158187999296) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007251) (lf 1130488178931875862) (lf 2007251) (lf 2007251))) (node (node (lf 1450129) (lf 112159514787892) (lf 855785095410728998) (lf 1450129)) (node (lf 1499191) (lf 1144037459110920232) (lf 1499191) (lf 1499191)) (node (lf 1549304248486494232) (lf 8412670166292385923136) (lf 1549304248486494232) (lf 1549304248486494232)) (node (lf 2007261) (lf 1103486373450989606) (lf 2007261) (lf 2007261))) (node (node (lf 10404368998033136959498) (lf 123158725189728) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12953575609) (lf 8265096202707324796972) (lf 12953575609) (lf 12953575609)) (node (lf 15101321435) (lf 9372062994310682837068) (lf 15101321435) (lf 15101321435)) (node (lf 3162391) (lf 1130511271360757822) (lf 3162391) (lf 3162391))) (node (node (lf 8338730055520019054755) (lf 1026904284635496472) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979607107) (lf 1026937269984591924) (lf 58829979607107) (lf 58829979607107)) (node (lf 1108016365720846502) (lf 138001460477960) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3293515) (lf 936838887815544840) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 286731) (lf 3440993) (lf 972881979022753800) (lf 286731)) (node (lf 56628540203047) (lf 136349643374616) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132727140421) (lf 1144050653250650164) (lf 51132727140421) (lf 51132727140421)) (node (lf 109412288176132714901618730) (lf 1130493675819008012) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 9887797105876965343236) (lf 1008889888475185176) (lf 7969741119849947774998) (lf 9887797105876965343236)) (node (lf 7449600047) (lf 12885426216) (lf 7449600047) (lf 7449600047)) (node (lf 14698569923) (lf 13691076684) (lf 14698569923) (lf 14698569923)) (node (lf 2007253) (lf 1130534358420930582) (lf 2007253) (lf 2007253))) (node (node (lf 1220629) (lf 954863185889493046) (lf 999900284157935664) (lf 1220629)) (node (lf 7010591510958326464662) (lf 100067101294636) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398278219) (lf 1117004871196672076) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249067201) (lf 1103489672254357546) (lf 17249067201) (lf 17249067201))) (node (node (lf 12684796045) (lf 116557561544788) (lf 12684796045) (lf 12684796045)) (node (lf 15235375299) (lf 12214255668) (lf 15235375299) (lf 15235375299)) (node (lf 1585320401457315920) (lf 9371954915616207143002) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326247) (lf 134704133701702) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597579) (lf 3162479) (lf 7969660049559096819724) (lf 1597579)) (node (lf 26940786663433) (lf 8412634115505134338072) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436465227) (lf 954873084379824182) (lf 5436465227) (lf 5436465227)) (node (lf 16040911055) (lf 1130517865075179532) (lf 16040911055) (lf 16040911055))) (node (node (lf 647199) (lf 116557292929064) (lf 1071957876719599642) (lf 647199)) (node (lf 35737416605737) (lf 1026926274868150312) (lf 35737416605737) (lf 35737416605737)) (node (lf 121510599237829) (lf 125359358771296) (lf 121510599237829) (lf 121510599237829)) (node (lf 2023607) (lf 1103473179177041956) (lf 2023607) (lf 2023607))) (node (node (lf 10256632915856606773254) (lf 14227767307) (lf 118759604551750) (lf 10256632915856606773254)) (node (lf 12953559213) (lf 11543593004) (lf 12953559213) (lf 12953559213)) (node (lf 9224371956933029675162) (lf 1144037464077221984) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3318163) (lf 138000521019440) (lf 3318163) (lf 3318163))) (node (node (lf 14966579355) (lf 1144040758250029158) (lf 14966579355) (lf 14966579355)) (node (lf 125907840344261) (lf 868404) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369789635) (lf 1117018059967381604) (lf 15369789635) (lf 15369789635)) (node (lf 3375413) (lf 1103512765488545886) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10000375941) (lf 3539321) (lf 972878683977744396) (lf 10000375941)) (node (lf 26941055131685) (lf 864785690750451752) (lf 26941055131685) (lf 26941055131685)) (node (lf 1071978771065200842) (lf 8412724203990356328502) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 974947) (lf 1130500273425743892) (lf 974947) (lf 974947))) (node (node (lf 1695919) (lf 954857688062918700) (lf 972878685588357156) (lf 1695919)) (node (lf 864788446912544912) (lf 1026937269984591912) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 135254830153938) (lf 1008916280579457088) (lf 135254830153938) (lf 135254830153938)) (node (lf 1007707) (lf 1103496268921569316) (lf 1007707) (lf 1007707))) (node (node (lf 119307280507029) (lf 16644104312) (lf 119307280507029) (lf 119307280507029)) (node (lf 864796144030826654) (lf 1026930677746794540) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101305037) (lf 9150566957436944203852) (lf 15101305037) (lf 15101305037)) (node (lf 3326221) (lf 134703731900490) (lf 3326221) (lf 3326221))) (node (node (lf 2617548835) (lf 900814493674995736) (lf 2617548835) (lf 2617548835)) (node (lf 1468229558381068294) (lf 136352864600116) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 15369543845) (lf 137999044263944) (lf 15369543845) (lf 15369543845)) (node (lf 3227973) (lf 101165136265224) (lf 3227973) (lf 3227973)))) (node (node (node (lf 22541666230281) (lf 1105931) (lf 7969786154746709934100) (lf 22541666230281)) (node (lf 97318390243469) (lf 116553870114856) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432081) (lf 136352327729216) (lf 14027432081) (lf 14027432081)) (node (lf 2023635) (lf 1130494776001740822) (lf 2023635) (lf 2023635))) (node (node (lf 1543675923) (lf 123154631229492) (lf 936849888703545382) (lf 1543675923)) (node (lf 65425170161703) (lf 1144040757645852712) (lf 65425170161703) (lf 65425170161703)) (node (lf 14564368537) (lf 981890278997311552) (lf 14564368537) (lf 14564368537)) (node (lf 2089087) (lf 134701315047462) (lf 2089087) (lf 2089087))) (node (node (lf 14698143899) (lf 13422878826) (lf 14698143899) (lf 14698143899)) (node (lf 106115557171377) (lf 9371900847131911159852) (lf 106115557171377) (lf 106115557171377)) (node (lf 17114603743) (lf 981901274113589332) (lf 17114603743) (lf 17114603743)) (node (lf 3293463) (lf 1103496270666399806) (lf 3293463) (lf 3293463))) (node (node (lf 55528357437477) (lf 900819991233216536) (lf 55528357437477) (lf 55528357437477)) (node (lf 113813212455107) (lf 1008926169741606964) (lf 113813212455107) (lf 113813212455107)) (node (lf 2040039) (lf 16844898312) (lf 2040039) (lf 2040039)) (node (lf 3244369) (lf 101166210138120) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548899) (lf 3391845) (lf 5534689831825006821388) (lf 548899)) (node (lf 88859811120685952352403462) (lf 8265006119719660945432) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724082885) (lf 116560447045686) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315693645) (lf 1130496974353940492) (lf 7315693645) (lf 7315693645))) (node (node (lf 13758505101) (lf 1116976279532273688) (lf 855785094336987158) (lf 13758505101)) (node (lf 16040468655) (lf 14630469672) (lf 16040468655) (lf 16040468655)) (node (lf 51132995625029) (lf 123159530176596) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147447) (lf 1130496975293464602) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268876947) (lf 1026920777309929483) (lf 8781623053369664536624) (lf 10268876947)) (node (lf 9076653869361651826838) (lf 8412535047308448284716) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 50033349713947) (lf 1035944475950366804) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105569) (lf 1130517867088445482) (lf 2105569) (lf 2105569))) (node (node (lf 2080595991) (lf 1008926172627337306) (lf 2080595991) (lf 2080595991)) (node (lf 55531042021443) (lf 1008906378532012084) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101321433) (lf 9371981937213971415130) (lf 15101321433) (lf 15101321433)) (node (lf 3162411) (lf 138003608223814) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7158066364012550996100) (lf 3309935) (lf 6272568601973985820684) (lf 7158066364012550996100)) (node (lf 1400875) (lf 8486457120597125791768) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 1117002670965456950) (lf 5302214727) (lf 5302214727)) (node (lf 1144045712428351662) (lf 1103512759985618956) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1187975) (lf 125353654517800) (lf 7231871364596804927524) (lf 1187975)) (node (lf 91880723694654925561987088) (lf 123158724870184) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9003002018649834406084) (lf 139653010145376) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1693419988264583256) (lf 1103478676735262756) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10671546515) (lf 14630871130) (lf 972888582535184458) (lf 10671546515)) (node (lf 69823350956087) (lf 7527136367765052981292) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810525) (lf 1144040762612105318) (lf 1810525) (lf 1810525)) (node (lf 3514795) (lf 1130517867491098672) (lf 3514795) (lf 3514795))) (node (node (lf 1302681) (lf 774702701744554008) (lf 1302681) (lf 1302681)) (node (lf 125908377247941) (lf 918839882200645684) (lf 125908377247941) (lf 125908377247941)) (node (lf 1035953273856082082) (lf 1144040757645885542) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3522869) (lf 747674506507681800) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221666949) (lf 3391869) (lf 6051207677487115059220) (lf 13221666949)) (node (lf 59926403964941) (lf 981879282806915112) (lf 59926403964941) (lf 59926403964941)) (node (lf 12396644407632502292496) (lf 9371972910223507357750) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1007667) (lf 1130507970007253012) (lf 1007667) (lf 1007667))) (node (node (lf 3288473613) (lf 1116987274916986924) (lf 7969903257133114802212) (lf 3288473613)) (node (lf 12282388643) (lf 1144030862041055272) (lf 12282388643) (lf 12282388643)) (node (lf 135254830153878) (lf 7822338327135587500096) (lf 135254830153878) (lf 135254830153878)) (node (lf 893021) (lf 1103512761596231716) (lf 893021) (lf 893021))) (node (node (lf 12416393365) (lf 17046683659) (lf 12416393365) (lf 12416393365)) (node (lf 9371810785588483047582) (lf 7822338316140471222316) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1810637) (lf 9150593979034708475980) (lf 1810637) (lf 1810637)) (node (lf 3260687) (lf 134704671424600) (lf 3260687) (lf 3260687))) (node (node (lf 11476967587) (lf 8486276976612030644248) (lf 11476967587) (lf 11476967587)) (node (lf 14027399365) (lf 1008918473160097844) (lf 14027399365) (lf 14027399365)) (node (lf 65428391780391) (lf 137999849668616) (lf 65428391780391) (lf 65428391780391)) (node (lf 3227975) (lf 792718200033984520) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9740061028098951421958) (lf 819738704125280280) (lf 972878684514615316) (lf 9740061028098951421958)) (node (lf 846771849111306380) (lf 126450682724392) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8265082710607389065360) (lf 14631370842) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056371) (lf 134702523662358) (lf 2056371) (lf 2056371))) (node (node (lf 3422773267) (lf 9329000500) (lf 882796791127900198) (lf 3422773267)) (node (lf 11437512780695877238806) (lf 819749693805723692) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16711885001) (lf 1008911876761583680) (lf 16711885001) (lf 16711885001)) (node (lf 14093884496544902529086) (lf 1103496269055787046) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1269901) (lf 954875280517398604) (lf 1269901) (lf 1269901)) (node (lf 17248559289) (lf 9371927868729675431980) (lf 17248559289) (lf 17248559289)) (node (lf 17114587355) (lf 1008922871877861460) (lf 17114587355) (lf 17114587355)) (node (lf 3162395) (lf 1130534361105285182) (lf 3162395) (lf 3162395))) (node (node (lf 125905692565667) (lf 8264961083723387158552) (lf 125905692565667) (lf 125905692565667)) (node (lf 8043708269824413548682) (lf 1117012562409111604) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1876169) (lf 138002668584968) (lf 1876169) (lf 1876169)) (node (lf 3424597) (lf 999890383049900040) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204357) (lf 3539301) (lf 6272559594774731063308) (lf 1204357)) (node (lf 127005875364007) (lf 981894680130830360) (lf 127005875364007) (lf 127005875364007)) (node (lf 121510062301381) (lf 126456051843126) (lf 121510062301381) (lf 121510062301381)) (node (lf 69826438324327) (lf 138001058463756) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7527046280383705464964) (lf 9060122664) (lf 8191210135125922136086) (lf 7527046280383705464964)) (node (lf 12819226791) (lf 868392) (lf 12819226791) (lf 12819226791)) (node (lf 48933972254741) (lf 136353669906516) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114800375) (lf 1130507970409906202) (lf 17114800375) (lf 17114800375))) (node (node (lf 954846693886673028) (lf 1144014369970962486) (lf 936853188446388286) (lf 954846693886673028)) (node (lf 136901614297241) (lf 105564659515436) (lf 136901614297241) (lf 136901614297241)) (node (lf 104576584816600607743361050) (lf 1026940575230492762) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3187075) (lf 1130534359763107882) (lf 3187075) (lf 3187075))) (node (node (lf 6375596055) (lf 1144034160575987723) (lf 6375596055) (lf 6375596055)) (node (lf 11953940561512599404548) (lf 12885426228) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 17248821465) (lf 8486529217773582450784) (lf 17248821465) (lf 17248821465)) (node (lf 3309867) (lf 1130517869235929162) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483101701) (lf 3391859) (lf 828753600296828940) (lf 2483101701)) (node (lf 10994736874783114616842) (lf 1008889886529028120) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 7449731143) (lf 8412634131997808754742) (lf 7449731143) (lf 7449731143)) (node (lf 16040730801) (lf 1103466581033435156) (lf 16040730801) (lf 16040730801))) (node (node (lf 1302667) (lf 136348770959400) (lf 7969759141945038684196) (lf 1302667)) (node (lf 11215908654132547092496) (lf 981896874993221672) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 9003002018649834291348) (lf 15435907174) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16712130745) (lf 138001058660388) (lf 16712130745) (lf 16712130745))) (node (node (lf 1253401) (lf 15301959780) (lf 999913478834339920) (lf 1253401)) (node (lf 11732696719070564040734) (lf 8412580083304722071596) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 6510321749) (lf 8265096220299510841420) (lf 6510321749) (lf 6510321749)) (node (lf 3227913) (lf 1103512762401538096) (lf 3227913) (lf 3227913))) (node (node (lf 1581209) (lf 109961363652632) (lf 1581209) (lf 1581209)) (node (lf 8412670172896167502018) (lf 1026926274868150324) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 59930162274341) (lf 138002266234954) (lf 59930162274341) (lf 59930162274341)) (node (lf 3309887) (lf 738671705165299720) (lf 3309887) (lf 3309887)))) (node (node (node (lf 73735) (lf 3506557) (lf 828747003763834900) (lf 73735)) (node (lf 11068532857727317475340) (lf 94565113888808) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14027448525) (lf 13423345728) (lf 14027448525) (lf 14027448525)) (node (lf 111830139851395718072385586) (lf 1130514567077117972) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5436219409) (lf 425995) (lf 828755801064947750) (lf 5436219409)) (node (lf 1387172460461703204) (lf 1144034160575987752) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 53332287332377) (lf 918839884214009920) (lf 53332287332377) (lf 53332287332377)) (node (lf 2056381) (lf 1103478676869480486) (lf 2056381) (lf 2056381))) (node (node (lf 972878684850667668) (lf 112163608911948) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 21475369022) (lf 918828889097732140) (lf 21475369022) (lf 21475369022)) (node (lf 69825498701855) (lf 9371972922318135263308) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195157) (lf 138003608961118) (lf 3195157) (lf 3195157))) (node (node (lf 12013854883) (lf 10200973336) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 1117004865827602484) (lf 1663051) (lf 1663051)) (node (lf 15504007335) (lf 138000520839176) (lf 15504007335) (lf 15504007335)) (node (lf 3162443) (lf 792723697592205320) (lf 3162443) (lf 3162443)))) (node (node (node (lf 352267) (lf 864774700399067160) (lf 7010456384819777716246) (lf 352267)) (node (lf 3288719399) (lf 12214255656) (lf 3288719399) (lf 3288719399)) (node (lf 12470404363979179180050) (lf 1638506) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 9224480056518695862450) (lf 134700241305622) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013707411) (lf 139646432870411) (lf 855785095679164458) (lf 12013707411)) (node (lf 105015777091735) (lf 918828887084269612) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311307448473) (lf 9150620994035402981440) (lf 119311307448473) (lf 119311307448473)) (node (lf 140204310388927) (lf 1130525563401519142) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12684845205) (lf 112157300195339) (lf 12684845205) (lf 12684845205)) (node (lf 4765294659) (lf 1026915280154820652) (lf 4765294659) (lf 4765294659)) (node (lf 17114587343) (lf 9371972926716181774420) (lf 17114587343) (lf 17114587343)) (node (lf 3293467) (lf 1103496271069052996) (lf 3293467) (lf 3293467))) (node (node (lf 1026915284114751620) (lf 105563317338136) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 981897982089117834) (lf 1117015860944044084) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 61030211084331) (lf 138003608223752) (lf 61030211084331) (lf 61030211084331)) (node (lf 3359067) (lf 96761721257992) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p40555 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49a923ce7904a20a2403f8069248e065c07a806101ae0944144807f24ee49e4068842d24d549e636d80e90c9149de04488d50c0a3d42923c35b1d3a477c00f803103f63afc06b8045248e023415b92758e9249ce42987a8a4e34924791524d8112110c0685249853e4882920c29f00d249240ea924d034e4902932d265016549be420876aa4db1dac934c8410ea949963ab9255a332049a920c29f01c24924041924100d2476c368835506b203441ad830902ee4954126925b24ca3c8c9348e78a4d702cc3aa87270ed604ba934c061085a19d43359269088a1362934c28324b2499e059875905761eb639787aca4cb39e40cb8e9ca4c745dc3245261a4be3aac0cf8e66a4bf065c0cd8e8aa4bb00241e6525b80fa01fc74b525981be036c6fb525583aa01440fd5249853e020c920806923b61b440d3835506b20d6c17e830901c203440bb924924aa3c2c73c8f231d3a0a240cb807d085a01848fb80db1bc5495e74b81971ce149567918ebf049e3c2a929c8510ecd494603880b323e747cc39d524f853e01a4926c2fd0441492e41a877ca4930a7c368835905fa3afc923cf230462378a922c1f315d1490e3688aa30c3e2a7252ec6d114be298c30f8a5ca4830774125523f8da20d9417e8350a3cf0b9c1ad923ca3b7476c9138f40a3b7479c8ed86df054e09c414d92211ec548e613f80630da202cc8fb875506b61c9c1a8878905ce08428f3c1a723cd484e9098784a3d3065c09351e7a3d20b9c91c91db04de3d0470180db00be09ac78f827d0da2479c1aa829f030a3c0c732822f23f600f43c2871f0e7601c47b1814105fe3a3a91ec2b7233e084291dc8510f0948e68ed9237a44e48ca91ac8530ef148ce36f827504f2021c14d923183ae092a8bec4010da61b4420e84191f363e2c7d6806508620dfc9168fb10892160c2c2917ca45f21443e9522d886201940cd922b81661d54914c7270fae0f2a3f2c7790e57214c3a9400b82ce1de43be87230e561d4c3f280b300160fa2913c1a70da20a54912c36b06a9476e8ed8f62a417482c3ac51ef8cee19ac0338069062a47ba8edd1db2441488e05c82cea4431b440d3836706a9487e059921d8eaa1c9c3b58128a43706b48ef51db8da2476c8ff521781f604f28edd2031e3e476c14a8f41049e3b641288e39053e3c0c06582e705fe3a3c02881fb0062477c0c29216a4331db441a878aa42f3ab407a819700c639947018141007a08bc06d9215824e01c43b3921390a21cea908c8530ebd476e9098f6306ca3d040d38a4d23b61b440fe8ed904563c0c90882fd06b1484e0d386d106aa484652691db053e0a547818f41045607f476c520f90ca20f2901c0872405483620c83faa31f02248c7520b84224826397878ca40f219c413c859104d48163c680b30e5e1d628fcc6d323f1480e14d8246840b45dc7d841fd83fa008410252018da20bfc8ffc36706a147f604291f8a3f7074c10851f9820605ca8fbc2b723eb02cc3d391f390a21d428f8c43d1f3547be36880c5018e0d628f6c069053e47ae0ea8220a3b7476c8f4c6d106a2479e1b38f62a3b7479c8ed86c51ec5479e2fb8b53066a1b248ed84db23ca1b442fb8b54a3cb1a4c8e486f6a3c7008c01a81faa3c31a6437b873990c61ce442ac8550db1476e8ed8352a3bf1b4c8eec08502e5455e3499156a3b70bfc7b143538cea19ac26a435186a6032c1a851d98da20a8c31b80cd06a9475e385862d0e09475634783ad0aa612da8e9c68f09da1b1a8e8c1df03c219fa39bc1c301a11ade25187f90d6e1cdc42651c990c61ce48e451cf826a0c528e6c09708551cce36c873310ad46ee34991baa39721143d8c8590f611cd642387350f8a0d728e4c8430d65471e2288648a38b0b5c01b51c38d461a2c38a831d0d8d1cce399880d0b1947060ed8036a37f075c02881fe8df31a6c37c47b990ca1ee28dec68f090213bc2aa811b097146ee36586f8a373218c43287aea36f1554376519185c21ece36c91910f6546d6169820d05e51fde42487f6a3671b4434f87048ee71cdc3b947ff90ca1ffa8d8c0e7059d46be42487b2a35b0b3416280d0a35700c401985b6a2d719cc332916aa3530cc437642438536090a8d3c299048946962c591a3908e212440751a1803e00cc1e0426983ae09a4121519f8f0a21443d3519d8da21c3c19786eca32f465c26a4001801200140008431079604a48cdc7d9233320d43b6519783521a9c2c151958186032401b51938db220648c8c84910b5076e0ec81db0cfd463e22483fea31b1b140ae8506a317113406851898a9e109a8c3c42f08ad461628486d122ee45e20acc1590a0d460e2a7842aa3031a2c34f86c6a2ff1b44663517d8796114c8bdc7d310a21faa2d0c66b09a5135e26b866f09a1166e2d0859b0dd945e66f985151bfd45d6044838722e945de0d48599088a160a8bac41708860fda8b9c6d906ba215c42c87c2a2e31a5c27186b6a2df155c19986eca2db19d4333916b866245a62ab86eca2cf14f436783e50c26146436c87ff22cb219442a5163853a091a8b0c6830d6a170c8afc845102f216440b515d8cea199c8adc54f0dd911ce29c851a88c3118423980d0a2b31a0c34986cb0bce18748abc6b50dee4556421915390ca218a8a8c6830d2e1ada243c485090e00da8a7c1dd053208a2359c6830d65) (ReplayFast.packedGroup 6 0x4bac6368a9f0b423a7474a837325e23a6415082211b9e07541188e928b4305d42d08e49129225343698ca922fe1b440d181730062071c1108cb3019e156c2c18e628b432ebc50686dd0cc619d408781410222327425c84ed0652378a1a9ca9f10c64bdc74f8f4506a60c8c1b991fe86a704841a986d3129a3d1409081a302e600c44a48ca922fe1b442d08cb30ab63dd42c184fb019e0c9411091ba8b432ebc34485050b420c928ffcbaf0dbe3c9c97e81771d8609e40f68b2ea3773d1477491bb06e63c9a8ddd2fd04563b0a431ca9f0da20d4497d81ad06b20a7c14a886326023b94791822b1d7d218e36891fe8b431b4c654917f0cea0c8466293031086219443191bb0ab2156c2d084f519654c0e34986b4a6033a7497fd227243605dc018801f246607ea97ec0850dbe1b4c15381a302e605dc018801f03f609d46f3824b045e0a64774527fa4fe3b82400c85910014bee1b38e9c908f212442352f98eb202ca97bce9f23f239ea97ace7925e747e474e47f590b21fd2975d2eb22fd4bc675686d30da21b6c8bf86f324c63aaa977ce951d3e19dc3358e6706320bb461052ed86ca3a72975c33718414b9e04292e6a5d306b41ac52e78492091c01880cb23bd47e60d591f8a5cb00ec01e8e2102fa395a971c86510c646ea3afc75f10a61cf2055c0ab14994b8674b86051d4902ae15392e11c3e02ac97152e181564b8452692e39dca08bc6f15179a2f2373a970c2a30da2069c1ac80ab23de480c18485e30c6e088c2168447089a00c490d925b24c21b441ac830906aa0d6c73c80611e163d5413e80df24cd4b7e22380d0a5a309f413f8edca56f11342c1524780c23c6c923819f025d49ce36881b105fe0d62938c2311d61495607e921a81570a9c055925524fd495e2f18636815702ac92ac2a32441297603381b114b948e63688637085a499a8c2c4430c91297617f813c81572cbc05580a70146476c9019201244203040678a5d24ae376c117927294bb081c339866b0c0a46141178a5ca30b06543698dcd1be6065c1ff8dcf0066477a055c2a7015533be92a8cee9d6b049c07a80ef1c8133be03187570f1602cc312821694bb179c52e4add81661cac3cc479790a21e5a393ceb5256e385a38fc6db238d1886031828301661d5439387890ea21c7c3d38620815749fc05591da8e47021c14d8247049609340e692388c431b448fd82e706a20d6c15e40aba4020a0c36986d124420d9c06080cf05360d4417380ab0e4648cc04e817707f6188493880db24b2376c6e791850c0a33bc15a8adca4e3496c9684621a4b63a947418df301ea036c93540ab8da61b4405280ab086a10ec220843f24e237bc310871f0e8e4b6496ecf9f22ee3e8296cc6d307f64af4200803b011d1c8e368836706a20b9c910829b019e030403182830da61c8c1ff92c30066486c92d80b30eaa1c9c3c492d9045e376c6f792db83a6176410b52d980c647ec10a85d91e251c8e368836706a20b9c910829b00c60a0c3918df31e2a036c117807f257702cc934d26923f54ae642087888e471b441b3835105ce488414d920100c60a0c040872302ee4ae430292bb25a34b441178dcd1b9e03d493552bb8da6036c92c8dcf230a2b741588b72a57339c492392b925751c8e040806305064b4c05987530eaa1c8c39387990ed61e2496c8e71248e4aec0ba92d6a5b30204031828303a647ec302822f047a09446e252d79ce2392c6ed92d58282049a969c0db01ae3712968d25b00c602cc3aa87270f1247ec738924725763c52967c22b045e374a75ac25904a23ad2960c8410e7d188603182830da21d443c280b3087e37bc11792850c42189457952b580c608bc95a527fa402387c93f92cf0db61b4c3688e6f2582067c9318efea4ff01e403e807f1d2a3b740d6927ea59f036c6eb52c19c3e39bc96091db25920a0c368836706a20b9c93552cd80c204a2965c6051de94b2621f8ef0a4d7018493552c181da03d496052c781be02ca962c0e90b3a072a961c0db01ae49649068dc4a583486c74a52bf819a0d6295ec6d301120fec71384191f214aee040925724d54ae690180db1bb549ce90181ad23be03f4725828302ee385c021808d0e9249cc15c52b7849e383a95ac03d00e14ace36886770cd6069c910831506b14ac677a85d91f1949d693a8090a55f214c3a451f5a3ea0ae2956cef9241a384a955c2e723f54aa674a85d91d45459632f86d922ca20f2907c5c30cbe483c40a52a78f0e4a964298798a4d349a43c452a380c64a12950c75110a21d1a94fc053013d4a7606b825905714a6e01d872f00ea084c39d80170e3e1f4c1e6520d8886483292ec43b087e3e32398c7dd01661cc43ad472f8f0a1e3438f872f0e761f6c92e52998e4e4a5e3aa80b2a52b02cc3a887550e3e1c9c39d87d724bb497403a529386fe4a4605983cd0eaa4a3e42087d6a51b160c267528b8f1a20243ed528980c601947785287a4023d7a942c1d304254a0e2ec9280a41b020c369920ca5030e141e9527fa3be0a6c93ec031049549ee031821123f6073478392498536092a920c43f1e5d47e604291f89c3f490491992032492387c78552798ed6049a938c6d30da210d42208f1722ee3c6a923c0ed01ea486c74b4e1fa4e2476c920924924660a7c36881a706aa0d641738309248e387a93bc071000a)) (q (ReplayFast.packedGroup 6 0x48527b1c05f0e861dbc93b4f49888247c2791c6d318313ad641a87bc9cf302cc3a888510f4e0af2729c24d059d1ae6368829525d1157607a819700fe0bb40b28eb524de1dea160c6d30cee19ac09f806f00da1ae4117822d0aba3afc7918f2b1e163d2406080c70196033c14a82971e8a0c447b18e531cf204f4018801f00660ffc7a881fb0c0a0b049758c6c9ca70a140e9805f1ca53d267958f0b050a074c09f805f0cee19ac91380e71e8a0c449908e791ca70bb40a081451ca63d6c7a481751d393d260ce807f01ea304c1ec83db1e923d547a6837f08621cae00c80b30e561c82990c07f0242019c0d292f5027a0664018802b003e034421681fb016609343ac823b263f20243cf455d8d7208b4117855d04f60a2c1428eb9263e489c761531f9e564c669138f0c9d733ae47839231810e48c22aec6b90d621572795c1d726311576116822f00da01bc09f9323027e3ae42ae8f2706ce0cb22aec13f00be157472781411cea47e474c80f1027e0cb4194835b05ce3caa900c0f11e57066403e93288abb0cd436f86dd0cc619dc33586d10cea0154196832906b6061417383191c36019c8fc80fb00f63a6408f81c70332124c795827503fa0cec2e787bf096e202427584c70eb2320c63c8f3d0aba02ca795c07b00aa021c0eb81fb040200dc12685b90b9e0df40468f2b0e960e843e7c8410f9d1ae609f86b10dbe1b7433186751dca4c84900931f01f61ae49918ee104623ac402a811f030a12dc2e7933183fa0804995c1d704e91ae677292011dd21ae414782811e0618f47705201a44e4884151927e8eeb03ec52e46b9a656384c03d93211dca4804087806f0d62017c98f812109b61a0c0a48775098e1f247788eff109e10f435c80b30d2a1d6c1e8932f8f821f7298fc13f0cee19ac18c8328a40348047748199033a4c7a900d2551d2a065c9008e6ea65b020c1338246a6570614990cee5027e1ac47249321028239bc8fc92011d2a3ba403e8199065a0ca41ad837305ce3b841409329867605943df88090efd4a8695080b2a64f014413581d703f54c963a980b28fcb02cc3f28164a6470dcc196532181e203bc98fce9523f239ba98ec087260d4c6e9848360a633021c1318248a6230b2413a524f83aa493a982c15706594bc602f80d525e14c0e0a08e52a5e30234039917fa5821d2a75ac0f5024d39ae3688e6a9cc701a47314e6b835a391614a83548f2b01fc11d414f829e39ac1a99305153e3ad48bf8e4523f2021436f86770cd6068c8ef8177004a48dc18c8207260e09d41538293044617bc11987950f92213c66292ef8d064c0a735ce45029e02140d191df02ee00c47544e45829e47e475a92f11cd64b9c54f83530cee19ac0bb81751c8a050475f8a0d037e06f49888319165e1c9c9778eb8a623489c17e8eb9045e3ac2978c14f06a64bc40fd9305a3f219dc335803103aa486c18c5301855e0d82978c0850da6007c0d18172a5df0a4c1674eb5953e07a40a780850346477c0bb8031175e07b45978ea98dbe09e413b8e678522092a720c8350f39053e6e792ef029e3a641a98a9f045e3a7474a83011cce390475481451419390674e92ef0d8a0cb41ad8a9f06a6053c74c8e9d26023a7c1178e950602399c0ce82311d263ad4720805503aa07ec126828101b6017c4a592f10bc60a8491c52ef9d6a39040ab8e9c829f373c0a792ed029e0d4c33b866b25de0dcc18952ef829e0d4c33b866b26220dcc188414f86a64c14913814f027e4bbc98886770cd60c4498bc6c506594c461a983011d394bbe54f9305244e053c036806f027e3ad472092ef0526039c167824d2622072c2c2859d0b2e06147538eab1c1610cc22c807b011a4c563f893138f821d3a988c66b0cea4c3e0d484d8829f3ad472083530cee19ac506815b029e0c4a982d3050cd61b4433a829506aa06c40da84d2a60b3aa475a8e4106a62a7c36e86630cee19ac33a8e9f01ce4c141888e9525de08b414580fb029a3a4c02a811f096e173c0fe8201049a09bc13181cd1c163a5c92d80d5007608f4046930d8f3e20243a6530580be0d4c1499305261e4c3403981451d3a0c04733530d8e762144417829300d23ad472086df059e191431e8ea71d5a0a3c21a86270ba6088c0ea81dd030a09da982c03b007e382c74980e304de0b3a75ac35305ce2a7c0879305027e3a740a88e671b9e018401e93011d3e067475a876710a21cec9868e9900e64c3e06e86451d4d4c3606d8072a6030bf49139300a617489c74c5309908e1f12982ce9d1b9e4c141968a0d028e1b147545305a60a373a983c1dd0532092a982c3531d3a2a7c50681411cce0c041b993019d2a08bc74c52fd80a2064a97dc293044147fe35a91f38db2211442c88568f2720ec3c951eb8cd619d40a8815d09a546ee3358675129313640a984ce8b4302cc8f9807286a725242d091bb1cce0d4c07d814b034a04f21a9c5a12376399c1a992eb18da1b74331866b0db619d48f58eab038e32cc26384b91d52327426f84dd141a33140a886c6a3d71b4c654917f06a64bac636855b038e32ca8ddc1750b421b743318675237612e427691bd06524bd28ddd1f90b4238f41a992eb18da32745d78111037e28322d0c35325d631b40df85a08d6f1a0c23d84e10a761ada731c29323d5218e8d1858c8b4330841a982ed1292) (q (ReplayFast.packedGroup 6 0x3bd49a38f6d06b20d54173917aa68f3bd40e982891b7e066c03e86c90de608ec120833f0c2a180c9a34ecd80be021c983824b1dea07340eb828d1d9a08b49589204a693058c227517b80be47ec1178f5106ca3cca7c3c19b05124d220b1c07d261e017c369938b02c6022422583fb271a0ffc7cb84011e360df41c38f87008245ec7d5920d1c6a035495d827b052e0a8479e8eff04a2074c117823b00ea4b043cd52bb8112112c3699392a2f701f402f80dd0862094c13d829705420a8c79e8eff1eea08bc0cc938484a710c406e86d10c6e174c22a917b2765058e31d938b1f42144428b8dc100fa017c3648fab01ba10bc0b1827b052e0a84151829d1e7a3bfc7ba8f1b045e074c0cc80b30ea61d5442988410f321e248fa824123f6094c303934682c74e2c7d580dd261e017c368816327623c6c95d80ad0332497c7ba835906aa489c173830906b63cf477f93b5845e467a95dc6d10c6e174c9c58fa1276a3dd495d8f97276f10bc02f9280a76b1b4431b85d3085e037403e805f050e02cc3a9875510a621043bc87990fae4d7c7cb93b380be0f329d8d30f0dbe021c123824b004e075c06882cb2737025413c4163a7163e847d580c3017a3e5c1c293b31eea058c78d93b12736497a8cfd19f23f54ec698786d106aa4e2c7d080dd00fa017c9d8827d1e7a3d7e1b28f5ea76310bc9d852bb9f4210bc06e807d00be1f5c4208755016609f49cc4163a61e1b441ac82e71f56037403e805f260e092c77f81cd03ae3b54116803f00ea1cec428871d0032058c95d53b3a71602f4061842f01ba01f402f8199270e3c6c14393b181661d443a9885110a61fac3cc845508020f942018409047e3e1c71a929f849a4a7a9c3c05f260e092c77f81d705164e1c76a538b8c764e2a9d7c05f087a4a649ca53ad81b6035470d539580be1f5c1e6538f833601f402f93791e0e3c4c76e80d5007610f41179384a7174e3c151827b019e030428a86d327163dac7b68f7107fe0df4916538ba71e0a8414b827b019e030428685130a2a066c03e805f0da64e2c9ca83fb07fe10041c393ab1df23cdc7c88f81045e036c21e8041270b4e1405953ab833601f402f80dd08664e8e0598751272f21443f58454a72b017c3648dbf1f3e3ccc77a80dd0866074c11780b3240a1d443a9875510a2214c42087a70f321e2415c8241042218542d69346a7174e3c14e80c703364e2a9c7c63b271d4e463699396a71f4c3c36e86d327464e3c0449394a71f1b449d18637271e14547b693910bc64aca9d2d1ad06ca47ba9d1d38f0a2a19ac33a844b272213629d0d2271e654e3e31d938ea72f02249c9c3ff00524e4a9c7d30f0dba1b4c9c7808908964e561fd83ff00524e529c7d397050e4e3c28a819b00fa017c9b98f9f01ea037421987e4a72f14540cd807d0da64e849d18089089600a41ff538f8a2a4c3c36f8067272e111c31f938f27263c5479980e901a2020c715827504a223229c9c6d301124e4c1fd538f8dbe021c123824b01a2075c9c7539780ce4c3c36e86d327460a1c9cb93a4a75310cc9d3c05f07a14e9603e85151f3e03740cd805f086602cc3aa88410fae1d4c42987791f1a059400a83caa74714540cd807d27424e349c5d38b1e254e867cf843327114e7e01480d0a73b093c055539ba4e63d7a95dcfab00fa10bc9cd8f1b050a4aea9cdcfab085e01f43919399a44e3cf29cbc08908960fec1ff939581a20e1c8e653919eda0a8c9c8520ba41602ca9c9c46f01a14e469398f50a71f039413c538d810e0a7412580350da6112c1ff538b887a145403e930f0dba1b4c9c4808908960fec1ff803506fa0e1c215938b01c248b4068829d1e2d4e2602f8f151f3e021c983829d01ba4e22916c07d01ba48b29c5c27b0502034412580e31e0d4e261258ef503ae0a2c7669387816608b401f93858eaa4b0403a53839e5e18fc7c853818c8a3cca9bfce35241a3eaa9bece39241a3eb29bdd3651f414d5e7ba8f711c4214549ab53799e36385c78b8515241a3c529bbc0b30ea6214c3bc8168a6eb48fc785475b8eb602ca9b9ce8b0a2a3a0a9b8d2771e1a0a247bb536f8de615929b6c40107f54dae0a08128a6d3053c9708eaca6cf18141f65277850e49da9b2c559264548563aa88410fae0df401a805f242a0f329b1c2e704414d8691f8f5ea6bf0a1c00a801702d60f9c120529580be4a529aec73107a10bc61be83ca85d70bc41759164a61f19ac33a81a5261d4d6e120801302c949e64209278a4bb49747cd84371f494d663a880b2a6af48347b65355a6420a047865353a4b63a5c0e99204a6a34d44146828f1dd14d46781828b1eed4d3e12682b8a69b1b4c3688f0d1e2a1bcc28a8d969ddb01f47768e130082023a9a5c5d907994d2636986c90da21bcc656833f198e1454289850d0c0617fc77a8dbf268f0bbc1749164a40b48141094167802a059a9a0c195268108568cf8214a68b1814786519fa33e0af29a1c6c5064d20fe42c883f0cbd4d063c688090ede04ba99fc1d3049a08ea791c6d30da23c8c19b8caca67b1b4c632533b80be08b401f8070a6734b043d55337849a4cd601d808ca667174c31b5329811a384a991c66b0cea1362990c28704fa3c9a975c03b007a384c0be8e48a4ef0a3c78f52158ba6088a8f8c09d04ed3d8e02f8f6310121e341088013000e) (ReplayFast.packedGroup 6 0x19cc2f382371e92066c03e805f0da20cd415285130166035406e92bd26fa1bcc66185d92559144e13d866b0ce6179c0cd86d10eae20d43de85130de60cfc66193ab154608343228ef88a271d5442087d71e92017c1e58f9a867b0bac19e851301b6035406e9357244e4852289c09302c60cf42b182890da60bac0448f49033601f402f80b30ea21d5442888410e8e1e24289929926f648b4906917508860fec1ff840106fa4e542ec8eeca6f73d2403e819b0ac60a2402f80b30eaa21043eb937b0bb24ea29bdcee924ff49fc77252998ac63dac77886211e5d144e0b18f4901260cf42b1807d03360a2402f80b30a264a629bccf6b06aa0d947a645138a263c4294cd30f0da23dde7748f7706a9144e3aa88410fae144a923c0890da64a62916c289261e017c3688ef91ee2074c2ec835905ce085a788d2271ed50cf60b1866b05d619cc2f38093033601f498786d1050e491c3798cc326e60cf406e8f10867b1bcc36d930f26e619247a4805f01661d443ab8851106a1fac3de833f067a0d6c916537388864e42916c6f30da21b4c4aa8089261e1b7491683fb07fe03449c89349870e038c215522d8de61b4433586730bce330c7a480bd088648b42ec93491df148b6368922d1de14d2698784590b0a46ec0e55247a48e035406e937ca48f3c0c0e982870cd61b4c33985e701123d2402f80b30ea21d4c3aa875710a2214c42088350e761fac3cc87d70f7a08ec9238f411f0e09441c38e39083a0ff2923c6d31f3602247a4930f248e14347d69299888603ac939d39f07fd143602f850ca48f1b44661833f245b0834551450d81121b4c2ad83cb08a60df420083fc81274c3c33586d10cea024c286931d1e1a0a7c2ffc35906121362286c1630126158c7a4819b00fa14342ff827b05360a447b58ee91e4e176406d822f252917fe28681630126158c175930f0da225642ff935105060a341aa8ee11eef0d9477245ff8da60224125803507fa10041ff844303ae091c1268f49033601f402f86db01661d4442887470bfd3c4677c85d91f21158e8ed8f768a1b024c17581631e92066c03e805f1e3e3b74786828d0ac6256494c850c8ac7058c78f8edd051a024c7868f1305d6022436980cf052a0ffc1be922d271d14363b5930f0da20d6417392471ce249cc785409385d602240b18f49033601f402f86df0da61434067827b07f60ffc200803500460df41c38093263a0a4c7898f111e0e48b402080db26f202cc045875104ea21443a387cb01220e7c39385b903fd024e17580890da6143406783ff006a09ec2b182910492024c9a3c0db01ba48569d6920d1e6d024e12681630da60bac04483ff070e3d240cd807d00be02cc3a888510e763e1c379917d08a2483403e805f01661d44428874701121b4c1fd840101264b6470985d91d9945f636d86489f0f017c7818f411f1608bc02080748ac70bac04486d30a1a033c1ff837d04f6058c7898f1f245a158c06a93788a1b0bac04481631e92066c03e805f0da625642868069263a3c4c93b80b31f0e110c90a83fe9f0f4c7478b8f4900fa066c02f927701661d5442087d70ea221443f593a70ba601a404486d3044600d476cc3fd1b7f100422a495981124c3c06980db01aa03749bc824b004e03442218f37265a38ba286c163066a4d4436982eb01123d240cd807d00be1b6c059875110a21d1c2868563048e092c126803503ae0ffc1fe8443080217fe324932d0bfe180e01d80908bff384c7138e0f0bb208b494a456382c63d2403e819b066a4d4402f80b30eaa21043eb8f131dba144e2ec93a68a1b022403e930f0da63c7c123824b049a00d40eb83fd1db210048be803f012238e2175c51502c63d240cd807d1f4a25647c38f1505d63db414f829527024ee2175c5151f0e3c544ac827b0176058c7d28dbf0a1a144c7a4819b00fa4c3c02f86c90da21bcc66385ff0c064d1c1498f3301b602cc3ab88350f7a201c19f833d06b63d44175937302a2072c2c28562a68f058c28a8fa50de64d227c3c95904f6031c06081630a2a3e947a4819b00fa4c3c02f829b260e0a447b68ef51e661bcc06d80b30ea61d5c42988350ef21ef419f82e705da4dcc7a88151027a03b40b24ecd81661d6440488370c5525667c381630a2a3e9428685131e92066c03e930f00be3b3478a828926f625647b6938101661d4c3aa875710a6210441a87990f121ef49c99346a703036c9d049598da21bcc4ac895501d203429bdc1630a2a3e947668f1505123e1c7a4819b00fa017c9bd80b301b64e029bdc1630a2a3e947668f1505123e1c98786d10eaa21043c4937b1eda0d641aa82e722f64e4c77a537b8eae20d43de80bd1f4a0a240cd866b0cea1bcc19e937b06b63d440a881cb0b3a133a9a4cfa50ce619ac36893b09d9b058c28a8fa51e92066c03e8ecd01b60354799932d1c553e1e0b185151f4a3d240cd807d00be3e7c06e934904f602cc3ab88350f7a4e2c78a8f871eda0a7c14a93b99dea3ccc310c22f0c413e1e36d8f87052619227c3c5151f0e3e929d8c5e72562330a9c5c6db052219229a4c5151f3e03740b18fa50a1a144c7a4819b00fa4c3c02f93491d9a3c5414480b30ea61d543ab8853108220d43cc87890f7a4d1c034938b1eda4e4e9138e1ea7173e9436886db0de6256406880e70c914d1e144930f0da2)))) (q (q (ReplayFast.packedGroup 6 0x66403e825a9f1711347cd4f878bae0a1c03e819900be02cc3aa88410fae1d4c42983cb0ef201f47c342eb850e066403e82ea9f0f00540b24e0f888a11347d645d78332024c03e86d30bae022422483fb07fe100401a83871c1e3e84983938d04960924148824d1f0e3e6c7788f2f1ef610d41178041257a49d49a34f87887e10c47c5937d1f0e01048bf80909f431b4c3688f13086245dc78b4e0f8da6112404483ff070e0df40148035066a017c7079307271a092c9a8829101661d443aa885110821cec3eb8f871e224d2c7784e0f8da61b4498784490b06161404483ff06fa0fec200805f1e263c443e987d710a221043f5875508a602cc78b827b257649da2ebc0930da61b442eb8e0f086a10ec8bb8f9e9c1f175c147819900fa017c059875510821f5c707931d1e2a3d7c7894e0f8bae0a3c0cc8fa11c1e4ca40cc807d1de20a3c02f80b3266a031c9a5c0870eaa21043c4875110a21e9c39d828f261e017c797822f268e09341248031039a075c1088ec905ce0bb499d8e81027e04f29a3c28f05714cd60438247049a4cd299bc0e101a14cd63a888510f4e0a3c797932d845e0ae2994c28f00fa066402f80b30eaa21043c487d7255a3bd49588f33045e084c00b83d2a55b01f402f929981661d5442087d70a254a0e1c2805f01661d5442087d72695383e043807d00be02cc1488f2b0baa091c125824d039a383c941528781ce0342941c75110a21d1c03e8ec91c4e00fc0464e0f80fa017c059875110a21d1c707803f2652495e02f85d9045a4812707c75110a21d1c03e93351c1d3e86147807d0332017c059875510821f5c78a8edd1e26017c94145d78126175c36986d11f4a3e84217922da2ee3eb27d0cf1f010e4c1c19a9351033201f402f80b30eaa21043eb8f9b1ebf0e14788c05f0795175e368844d0bae3bb615092568baf18f43de8e350bad3b661768f629c6b38d47c6842f1dab18ec7c84e35886e10c44acc63b1f3d1ef6140828b1dc1175e31e844d033201f402f86d101661d5442087d70f12175c78987bd053a4cca3dec05f1de23c4c7978087053a092c11781cd0425175e02f833d0a270e141e5433d8c764e2212dc0f502c70bb4935409382c6024c12d8f97067a1ef42898f750a1a4a1c92f450d9f62175c144843f00fa017c0e9850d0bb23bb490245138f7a01f40cc85128f7b035406e937e8a273ec414486d31f2e10fc044805f01661d4442887470f7a3cf438f8fab241a110c2898e348f7b3ec47cb843f0512017c059875110a21d5442087d712b201a43ab88350f7a1d4c42987990fd64c3c14992471f563b549d985d30446089c0e682e70482187c19f4ed581121b4c1be8ed892b33ec47cb843f00be3bfc2ec83d0867b058c0498fb104b63e5c21f808900fa3c6c9838eff051a17644ac833d1eea066476a495981263c6c12d80db12b20a4479e4ed581124c1c77f8f971daa4a54776c22f1e793b560448291270d096e049825b01b63cf406e86451f5537062f387598bb232fa2eac2912659096e0b180931f623e8412d8f75067a3c6c30285d50baf3bfc9b08e1e8bab024c2868f3d045e2a7a286d30f0da20a547af8354867b4c3c02f86d1010e4c1c14d92031dfe092c1ac8355049a0a340e681d705ce0d6c76a822d04221e1442887a7056e4e6212dc16301263ec421d807d00be066414780b30ea6214c3bc879904b64c7478d82eb8c0a4d6a12dc16301263ec421d807d0332017c14780b30ea6214c3cc8eff04b63c6c30281d30481096e0498eff02c63ec421d807d0332017c14780b30a22145c1758f3d045e021c14780b30eaa21043c48dc10d9247d41268249039a075c90282111daa175c2ea82e904b64592175c0870ea221443a3809300fa0a449968247266e38d2049c16305d6024c19e850d0eb2035406e939326ad1d66049816305d60cf42868563051202247a4819b00fa017c36980b30ea21d5442888410e8e1fac3eb8f111c3e3c9c7b587591ee23bb49ab451384a2144a788c1631e92024c175833d0a1a3c442b147598112017c3ac4f11a61e0a4c923807d03360a247888f71247e3d52788cf1100be4856059875110a21fac3aa88410fae02243acc6d308aa10041e5837d07f914360cd807d0a1a0a4c9a380890da6143406783ff006a0a4c1438f4900be02cc90a87570eb21bcc41a88090f7a20dc19f862b05ce01a42e982248a1b0a1c03480891e924c3c28680d301aa0374068937d08861bcc7c89299245a1f5c42088330c554a6606e80d5261e022403480d301a2110c71786d30da2174c1118aa3006a01bc1fe8a11190610741ee815d1ea948b67a493a68a1b0a1c987850d26e645f290acf49050e017c059875110a21d1c36d8f41238e0224369937d1f5a3bb612884430a274db4301450d9e92017c0598759101220dc3ab88350f7a01a428686f3067e0b9c776862a8a1b4c3c9238f4900be02cc3ab88350f7a1d5442087d70ea221443f580691f363eb4286833f05ce144c776c5d3044d144e02f80b30eaa21043eb93a8867b024c1758163067a144c77680db01aa03749ab829524293bb60b182eb01260cf4289856301121b4c06783ff06fa09ec7a4819b00fa017c059875510821f5c776829525324ebc2ec927e9ddb058c2b1805f1ed64d2c774451381121b4c06783ff06fa0fec200827b0cd6) (q (ReplayFast.packedGroup 6 0x3e6a65fc33d1d9218f49a88cbe9ebf021c14880d0997f1b4c368930f0c7a01f40cc805f01661d5442087d70fba1d4c42987e10f321de43a888510fd61cec2c185851de23e6c2298401197e3e34713c08907f532fe049807d197e10249b38e270baa3c4a3eec05f0fb93b260cc833d00fa017c226844926a202cc3aa88410fae3b247788f5f1de93b2603e819900be02cc3a988530fc21e643bc875110a21cec224809326c23e347648cbf07d14d8603e819900be059e059875510821f5c3a988530ef2024c0b3433d867a4d7495d8f6aa6bb10cc7cb52bb8c7a4d4403e819900be4aea9adc05f01661d44428873b00ea001c902533f85960342202c40522c94c4e9b383e91e1a10242ea8e20a57702cc3a988530ef20664049807d02d14ac636986d11f2e3e6c7bdc6f319593b2614580bd018601f4200840308123dec71385d500a63c4c99f809e997f066403e805f00124d7c03a8f13045a3cac764433d80fa017c218833d0c7a4d449588f75033632fa958c33d0c7a4d44218807d00be066465fc0b30eaa21043eb87dd87960f441be8385266a4ac47d2433d886201f402f833d1eea3ba40cd863d0ac64d442ec935c867b10c403e805f03320cf49a880b30eaa21043eb875310a61de40cc8431012601f402f816782ce0f2a19ec44b0332033c061843100fa017c38f80b3050e0a2c19e8edd070a175412383cb1c2609343ee84092626180a38fc05f0ea61d5442988410ef21f5c1e580a58332024c03e81668127024c052871f01b603749a592271f011c7e65f871f0da64aec0494f518c76158a65fccbf1ea2461c9b08e1f26b54d86913935a9ea3114436d8f5126b6489c324535b8e3e02947b54f518e3e18f47a88f2f245309fc7784f51814a32fc31e871f1ed60856987805f0da20a8c1aa83590c6e0d6c17385d31e5e3bc411782148e3f024c65f80a51ea21c7c91491871c3e4d2a9abc0b30ea21d5442888410e761f5c0398009079548a67a880930da61b44914917722f94d2e36986d1269548a638f8f51197e029404986d30da23e0491482a3269745dc7b852298da218dc2f8863b152208bc77c471f9ea21b4c04986d1261e32fc2c18585014a1c7c7c3c43100be3e1c1518ed507960df41c293351ed93d4604980a51ea24d1a7bbc30906b1165698e86d30da2160c33586751e2e3c342ca8359061213527a8d229261e1b4c04986d1197e160c96c80a51eee017c65f80930da61b4498785830b0a10c47a84f8788621b4431b85d31f0d48a6052809324524d1e36986d122ee489c7b84f11887e017c788837d070a4cd495883d0a66b1b4c98cc08907fd49d68f780d09e2310fc7885229814a18f42b192290bb2489c774522980be32fc04986d30da24c3c2c18585014a18f42b1843f1f0f3b541e84f51870a0f2c76ac7d310a21fac22c4cbf81261b6c222844d0c924c3c36880cf014a4de4049844d088a1b6c324930f0da2033c0528093088a32fc7b8835506ca3d5265fc093089a111436d8649014a024c2248cbf1daa3db491f8f509dab32fc0528093089a158c76a8289085a033c064807d00be0e143028f870446073412092290f353e1e2f88c7e9eef489c7b64cbf814a024c76a8449019e4c3c3688cbf1eda0d541b28f50997f024c226866b0ce6179c0528563019e4c3c3688605197e17647bb4ed58126113422286db0c92029476a931d26ea3c3276ac0a5012611342b18449088a033c061930f0ce619ac2f38f871daa49d42ea9318a4eb02949138e209dab1b740458409084e3b527c3c6d11e2a3db412382c906a93b563688c8f1926175e30f8c8c814b024c36986d10bae0374052927492b311147c840a58126175c06a80dd1f0e020c06d8f811daa034c98786d30ce619ac36880a50b064ca431e895926fa179c90683fb1df210742cb85d907ba31f2994c06905260342052c093089202927c3c6d30da245dc71749598da61b4431e91771f3e3eb430289589f031b4c36891771e6d3b5636986d122ee370671785d51e2d02962eb80dd01aa036c052809300be11147078f9f1e6e38bc1c285d51e2e0bac42987d507950bae3bc879905d52566339866b1b823be22ebc09312b2112476a85d71f024af4776c6d1086a3bb47cd4f8181121b4c049844907fe0e1c7bd86d1261e160c2c283fb08023bc47c0863d1e5e49d4117804100be01d439f88410fde116a7c0c0890da611241fd8f9b086a3e1a2ebced501261b444ac84490bae10fc21893291dda1e1604486d308920ffc1c3837d006600a4368930f0b060fec31e846d050e01f4987805f1df23cdc7c081d3045e010403a873b10a21c743c2801923f603c407a82e71cc23a1c09e814d1ea94ca636980930da248b296cc0890da60ffc1c3802907f60a4c92380d101c6460a76ac95901121b4c049844907fe1b44987858307f610041be85d7050e01f40cc805f01661d4442887eb0eaa21043eb8f110e8e161422992d892b33b544ac8f8d01263b544ac842f257b1b4c95dc6d124eb45dc7c84f8788da3e424acc4370862256492e4ed58bae0a1c0cc807d00be02cc3a988530ef21e647c38ed505d63e3276acf8701263e2c7cd91871daa3e328c3c6d11dd93b5636980930da24c3c7c585830b0a175c143807d0332017c059875310a61e643a888510fd63bc40e9824107ca3e6c8c38ed484b7) (ReplayFast.packedGroup 6 0x59c286827d261e1b44160860185460d64173835506b6017c9da450d85820a8c0b380a50c764c3c368835905ce0d541ad805f1e2e021c983920304963be412681cd045e09fc91e42c1814a143403e805f02ce0cf4160931d26aa32fa2ffd2cb1e050b06052850d00fa017c1609351197d14360cc934b25750b0631d8167014a024c36980f981f23be20b3c33d0126059c16084059e5e387c7708f410da619cc335937482cf0cf4797833d1e4e066403e805f05823d0414780b30eaa21043eb80a50126101498e81671e0d10167a08f370a1a111478842c1867a029431d8f36814b0cf4052842d08623bb4797843101261b4c07c8ef0842b0bb460c40f9845e2a5a052c451067a1b6c052864881ef08bc93f40a5814a4c3c36880f705460d6407c82fd1e9903e619e8f2f01f248a410a40f9a61e1b44151835905ce01f402f844d1de23e5c117827f03361c8c05992691e2503de052833d012601f402f86d30d921b442ff82c1263a461c9aa844d08964aec6de8f8d1f2e3dac78980b30ea632a465688530c02181c37887790f321f849af816b07d203e407b84048583029473d80a50bfe024c03e805f05823ba413f9376858302942ff807d00be0a0405987510ea62144429873b0ef20b022ffc33d1e5d0296228833d0db6029432445138eaa21043eb87dc8a1b19ac33985e70da61b447938ee11e823cf415fc6f30bb2365a052c2bf01261b4c36486d10c3a029419a82a30c6e17c42f485ef1a4a347c691868522ad029615f9187261e1b4c36880a503324aec2c185851f0d02960b380a48583024c03e805f0da631dc0b5800500ea01cc2fd82c11955059e03e805f067a4c840b340a5867a143405287bd04fe3ba2052c50d057e01f402f86d10166144c9c6829d26660292289c07d00be02cc3a988530ef21d44428873b01263b741178075000a05aa286c33d0a1a3c9a15fc451067a1b6c32482bf019e4c3c368844d0a264aec7bb925e8a27113415f80cf261e19ac36886750bfe112c19e807d00be1f8c99080b30eaa21043eb805f0e3e144c7b647e3857e4c743f142bf88a20cf436d82bf0c9139e67938f551e810afe067833d261e017c368844d057e02b40cd92bb1dfe3cf41aa8359045e0d6c173899b233e3c6a4cdc0cf0186092c12381cd049a48f215fc33d057e08dc4cd92d1050a3b824cdc2bf261e1b44067899b06b20b9c1aa844b00fa017c059875510821e24956917b1de90afe067930f0da2266c1aa835b0896030c19e807d00be39e4125824703ae09347618eb904fe3ac401f823100ea1cfc42087ab057d3ae6067833d00be3b847998eb9070a00fc1168f7b80ea3d9e39d88510fa60f2a761c0cf01864c3c368835506b639e4123824d0896017c059875510821f5c3c48ec3247247dc2e9822f276e3bd2761d30f0da2033c1ac82e701863b8475c822d24f539e602f8f071dba09fc1178e789337033c061833d00fa017c4cd87e30496075c2868ee91e4e3b0c13f822f007e4e12286c33d00fa017c3de850c9337112c05e80c3067a01f402f932101661d4442887eb08aa1c7c2008ee91eda3c9c2048403045e47d4710929f1ecd1f8e19e807d00be3c1c78682810a1b1c7c059433da61e0a9c19e850d0fc6266c9c18f49257a3e5a4cdc7e3085a0a4c21b843d12b2491c31f925c92b31b4c3688fab1f3e4b642c147e3885a1b4c3688431085e4d742c192d91f1914363f1850d0332489c9a392ba8a1b489c28687e3067a0a4c03482a701264c3c4ac938313364de49a2499b9ee2158c0759247133603424acc9590b2a3dac7cb8f558da61b447bd45959f36111c7c8450d8fc60cf4149931d00fa4c3c368937b066a0d6491f82e706124df47aa91db26fe03d49b2850d0b2a0a24935537da6f60cf498786d105260d6418487e3263a024c03e805f1d92476c9b2850d088a112478b8f9f05124df29bfd37b067a4c3c368829306b20c243f1931d012601f402f8e871ce2491c1448e8326fb02cc78593610ea53b2633586751d914dee19e931d00fa017c31e937102cd4de636986d1195a24dc37980d101d63eb24cdc99b1ed94d1698e8093261e1b4c3688f970b063e6c96c8f1319524c4e3028f8c8fc71f8c19e829300d2024c98786d301ce24dc06847e3a44e1f8a785c38526cd14362868f1a9d93113426c47e38fc63b2473dc1991ed51f8e785833d012601f402f8ec90332065c95d85631cf611247b6838526261f8c42087d726893b2619e931d1e164dc476453459e8a0a4c0348301044e174c1e84f0b867a4c74049807d00be113495d8f0b1ed63c4c1439376a57706640cd8f749e1701f402f934501664aec78582871e893c2e19e931d25763c2a9a2d2bb0e3e3d1295dc44d067a0a4c034866b0cea18bc113830109b102963aa88410fae1d4c4298779276e4ecc0528f6c9eab18fc7aa433da44e0cf2958c28523f5266e3698087268a266a19ec33d256219147b852b1867a024c95d92b10c7a4af4369842d0da24c3c2c18093087e49747d6808907f6119c63b52b18c7a3d247d8843f25614dd62f385d9194d3b2603e805f197f02cc3a988530ef2024c0b4433d9d9232fc774833d261e1b4c36893750b0618f42c28f6b1daa1f729bac09300fa11342248f6b0ac63db42ec8385276e4c4c9b6c7d526c3214c3f04cbf997e3b2621884350c7a))) (q (ReplayFast.packedGroup 6 0x395c0a083cd00fe0a243028f6d07fe10b422184490a1a3dd40cf85a0879b0b0407c82911e190b0631e930f0dba1b4c16083cd263a0a4c37887310b2a114404483fb07fe4d2499443cd8582024c98786d3079a144c04483ff1d4600cc0b94513879a18f49a882c10126053c9878dbd0de20a447cd931323f23c54738819d08fb1b4c042930f02e603f407691f90126053c02f80810876181476e8e4b1ce2050417681270eda20d43ab80b301aa05dc70b43cd8c7a4d441608093261e017c36983cd01120fec1ff8401006a00cc1be838723be3a847568e952552010421f83d30fa61f543ed885110a620243e587210f1a0e7c1ce8e670126053c30885a91b76017c364925b1d2e074c94292db003208b417782e908fa483a1e6c2c10da61b4498783cd0b0618f49a8866b0cea144c8fc871f8b2e1352289d25d0126017c7568e951d4a16542ec83851e560f4c74987db039e08b4404878d04250f36335863d0ce6179c9a882c101264c3c02f86d30da203dc289808907fe00cc1be91df1d5a3aac954843f0de60f344d887d710821d5405980d50a1a483470545138cd618f416086750a261c7c33586730bce024c98786d11d4e3ab474a8eab0b2a03ac37985d9010e0a444d780d08a2718f492e809301ee4d44160930f00be19dc33580dd19de47e437883190522266c03f8513016533be06e925d01263ab474a8ea50bb20292378c6d30de116560499368858318f404982c112b203dc2ca931d24ee033c064863d263a1cc48fc86d301864c3c0b9803101da256421692fb05ce33bc923850d1d0e3c5c707c07f24d533be322844e8e63024c0a7930f1d4e3ab492392e08b2b024c1608959019e030c0a7930f0da61cc42ca8ea302e600c41258f130c0a3e349238f9092b3033c0618093029e4c3c36984451c1e11247538f9f02e61814018824b1e2d1cc633582c1019e024c987867512b2491c3984959812603dc31e9351019e030c0a7930f0da619dc335895923f205cc18c803101da03f41258dc101aa266c677860502ee38aa4cdc66b0ce6179c78d8a071335256621680cf0186024c0a78ead1d2a3a9497080811e5617541258e931c16073406a9256858310b406480c30c7a024c987805f0da603744ac82c101ee38bc98e92771b7a47e40b9803101da03f47898e811cba01fc0a080b325f61d5417392789c5f024c4ac82c101ee18f49a88e2e8583033c0618093029e3e2c2249313058138be06e842d019e030c987805f0da636f48fc8173006203b407e824b1e263bc47408e5d00fe0bb40a092649b8310b4049814f00be370403f80b30eaa21043b58e2f0c0a3bd47418d251cbd38be02f8e8f1cca34947814dc1885a033c061805f040a3b74738808105da02cc93692d69b7b024c7514959819e0324061863d0126053c98786d312b247e40b9803101fa092c93b85ff0446174c6de84491b2e037421680cf0186017c05282051d06397c03f803d028216826dec63d1a3e25622ffc0cf01861b4c98781730062092c07e80ed23f2024c0a786770cd60c6468f84490bfe365e0ce8e8f1d0632fe3028e708bff49dc06e842d0126053c02f8cbf140e01fc059875510821dac2ff805f0bb23a3c7328d2585da4b5265fc66b0ce6179c06e842d019e030c02f86d1014a3e9477a82051d06397c0e9807f197d347e8fc932299df05dc71c4cbf85da05046778c5a940f3c7c2ec8edc93371b4478f8edd1ce21bcc1768c5a92b303742168093029e017c756828f12b24c7492d92e1089203dc90a495981263ab414780dd085a053c74a85d913364b8422489589337024c02f8f2b0baa3a4c705822d253525660498ead1d2a176433586730bce0a3c06e842d00be1b4407b8eab0de626c43f1c0b30eaa21043eb93a68e633a9c38fd1f909b11bc60428173004a4a1a286c09301aa037471781771d4d10169b58e6087cf024c74b91f91ce21b4c042930f02e603f47258141007a053c02f844b040a0b041f38f6700e50cf6917873a81f3024c98786d31d3e3c3404280f88583024c98786d31d4603e4789420581264c3c3698ea51e2a03e693e817281ef06740d08e8b23f23aaa052c05f01021cc49db4093a61e024c05280d301b6037407b80f9275a3cdc04184050546111c910927481f3489c07bc0a501ba036c04980f701f23e0473c8f3c81f34c3c04980a501b6035406e80f70c8a1b4c339866b0da23cdc7b88fad1b823d546548cad1f56181430f8f9f194e11244ac85e681ef03e431f86d301262a5c05280db01ba3e0407b40f9814a037406a80db01a6024c98786d31e6e38bc14b8083126603442268a97014a03de04986d300de46ec50340a581260cf407b8205014a476c70f850d259208bc37840a58c760cf405280f7085a024c3698f37230e03e2102c0f701261b4c36882c11e921c7c6548cad0c460812160c63b05811e161288b2685830b040528f711f2203dc2169187014a10dc21e8f9f0f0a3eaa3f0cf2326790b0607b86d30da20b047a4871f0fba10fc8bb8f968fbb1b4c36882048e3f03dc7a480a51f5a3eac21f92bc8a1b49047a042c181ee059c789843d1f423c6a0b3d38d1c6903de19e809302ce0b042868e1f01ee1bc63698a968c0f017c117899a8a1b0b040b380a5261e1b4415183590a1a09f4303863b05ce01f477c83091d0e03d40cb926a8c0f) (q (ReplayFast.packedGroup 6 0x1dac23e9303024d11f6057930f0da20a7c1ac82fd01264bd2202d227015d0bc605780fd261e1b4414f835905fa024c74e40fd815e19dc33580fd04a647e43988e6b0d720d9418a425381b602bc049930a81fb02bc07e827b04a647e49594253815e4c3c368827b06aa024c74a827f25da3a6207ec0af261e1b4c07e808502e600c4924825301f202bc049814f0da20bc48ed85ff2592188c1178aa285e303f4160c0af23f20a8c959425381fa02bc094829b04a601fc0408f1484a7024c0a780f9015e03f4094829b054617fc8ed805f01661d44428873b0a1a18143108ef4825347e495980ae81fb03e4057833501263a647528e9501fa10ec2178f511d4d03f611780931d4a0204057930f00be1b4405987230eaa165474b884105461e24955835881f302bc049930f0cee19ac368829506aa0d641b292f3062902be049930f00be1b4c16080af1d3e4bdc04291f902e61cc4018803301da03f40948f6d07fe0ff4067842d0896110c224840101f2092c9b88f7500fe067c20280b28253024c05792f71d3e1b4c042930f02e603f472b814101da009401882c10e62053c04081291dd24c7478685130c0a158c15082f104a6067c7ba83fb889a461a129c05f04a602ca178c4371ed5094e02f875510821dac9b181268253020404980af25ee3a7c3698085261e05cc07e8e5702820b0439892e51e4e4ad439e88530e9204a40cf8f75269605dc7108409011d04a616080af1e4e024c97b8e9f0da60214987817301fa395c0a08731256a1cec428876701da017c09440af8582024c987805f0da61b44129808908fa4c7428986c905e2028c05780f70892160c99a83fb0eda0df420091f91d4616641e58ea7272e1f4a178c6d30112024c987866b0cea0bc438f8ea285e31b4c044930f0cd619d43c685a105e1101602f87510eaa214442087eb0ed611542028e8685e3024c02f82f08f1b024c02f91f905e33a6492d8ead01b610fc059875510821f5c3c682f126691e3636d91848d93112c8c3447d84a60b04049805f08fa028c05780f708924cd43b6837d070e47e47508e991d463a54020822f1ef511f616087bd0da6094c0448093261e11f47978ea31de2036c8fc8173045e03f4364447d8582094c3698089261e19ac33a847d0e3f47e42d0c17300660ffc22484d888fb1ef41e6809300be3ab474c8e95255210fc06d822f26b61cbc0078212879b024c987805f08964e3499a8033070e477c7508e991d463a5492d804101b608bc03a873b10a21d4405984310c763a9a129c093029e094c23e931d0b2a47e46cb825308fa4c742ca86d3010a4c3c0b980fd01da0b0439891f924ee0f3402f86d10b423a0c72f8f15028201fc38f80b3085a3bb47a492dc8e3f017c90e45a184a611f498e85950da60214987817301fa03b4160873123f249dc02f86d1010216840598439087610bc9168fb08b43024c0a7931d0f1a017c3aa88410ed6168430289588b431d54420876b00be2ad223ec2530582024c36986d10db616841608253079a4d446de86d3010a4c3c0b980fd0e6247e423e89b11e5d11f6129935105820f346de847d0e3e10e421d842f0fba3eb238fd2e7049a02043698085261e05cc07e80ed0e6247e402f80b30ea21d5442888410e8e1cec3b5871f13364bac7378e49011a0504709807104d649c24cdc08100be02cc3a888510f4e0934996471f80be39d47278d251dc111f623e8f9a879b094c1608093029e0f3498e859523f21cc46cb92770b2a1b4c042930f02e603f407691f924ba024c0a7805f0e3e0204059875510821dac3c6899b0c0a2ad69b58e649337017c4acd36b1c951e3665f8e8e8e3f017c78a8e831cbe01fc0a0921e8bff3ccc78386051e810f3612982c101264d441e691f90e3e03dc3b685ff12b11c7e160825326a20f343698085261e05cc07e80ed006219ac8fc87310da219d43c6871f04a60b049a88d1f07991e36067824b1b810f3692e80930da61b4436d8ead1d4a3a541e685a1a4c603da1e6c08101263a6406d928284a70f348c382c1079a094c6de808523f24c3c39886d302e603f42d046c99d021e3472e45a18f7a3cbc778876d1d02266c72e4253879a461c1e6825323f21db416087310da60214987817301fa1ef42d0829d0d923ccc4d8cef51d06397c4cdc22f0f1b0bb40a08f628edb024c98786d30cd61b4433a80f70e3f1c7c2c1473182ee4eb2364c385086e02043de86d3010a4c3c0b980fd01da47e402f80b30ea21d4c3aa885110a6210439d87210ed61e2428686c91cde4dac72446c98da60214987817301fa03b48fc805f03a6006401e8e4f1c7a08bc17691fa8a1b1b4c042930f02e603f48fc8f071c9639c42868edc8b431b4c042930f02e600948fc86d101a24c8c0e2858284a70f340498ea5230e0e1421b82c101263a6406d82530da61b4498785830b0a024c02f83cb1daa45dc753425381263a541178253053a3a5c0e9843701020a0406d814f00be1b4c36880f701661d443aa885110821e9c3f587890c760af41088ea7066e11541f28cac84a70e14049814f0da61b4431b85f10c763a9c12983e51569144e99093551e0d14360a092b4879b0b042268d1f0126113407b84470a1a10b402f8e991d4a3a8c140808125310b06049814f261e017c369863d05823a7c97b8563010a05cc972803301fa) (ReplayFast.packedGroup 6 0x694033814b242d165639f88410f560af228bc83b0f49144e19782708a1b18e437643cd8b06122429943539c821df210ac8090f7d05ce91380a882d321443bb40b380f6035c12c8045011902a60b480a9012637cc6f3808102ea05dc8fc80930da61b446ef8dcd25a637146e4828100c206740218173011a1d244298753079a02cc6fb843922ee37fa0b9c093049a09449738dda82d30854149931d00d202a48fc808501261b4c33b866b034605dc073820502e61bc40ba8031085a4bec111831306e60b3c2f18645049a4dc46f78df31b9a37dc6e28dc900ca02040ce80d9008610240b442158152021436981a302e600c473380a923f219dc33583190126379c0bb816106a647e410a43fb8126378a10ac0930dba375c6f98dcd1bb60bb430282151c0618fc21342eb83e2458211fc5fb064902a616080a9040903e603481a5060204f2054c513047e02a498e80930dbe1b4c6ef80f905d60fec54b8c65055e2c9c138840583aa10121fdc09307f645e2175c2eb015103e604986d30da21b6c701926301f10bae98e82eb01c2020c0498ddf00d21b7c36982a1080a07546e98271049e2c9c0dc918b22f1101615082f180d2178c11142eb8126377c6f986df0dba1b4c36882751b8a10141289177165e2c9c21382f0847f02a431e931d26e2144c0cc931d24b6024c36986d11be6380c07c917705d6214c6f7875310620e1428680931bee03646e28e030c0a10ec073829300d21b7433186750a2e0b3c126823f0c4e1e7c2e9880904461f9c010803507d610042018c7f1bd606142fb83d909720f1a2b1c1a501a1157601a83c68a2f024c1b98de28a2702a4288d31d015d143692e80b300ca251c3028f9a88fb2b7412040a981520b060498dce857f093c5264129810e458a054c0a9040902c614e8636815302c409486db0da61b4493180a88477145c288916481f3024c8bc8f551bfd02a60498df3025202c404980a91bae059c1ff806301f2024c8bc8dff0de61b4c3688adf264e4b3a07cc43b07fe1ef40cc807d012645e46ff92d301661d5c41a880726dd02a605880f90151059e0498e02829f111432440b1829e04a40588087053a092c0eb81cd0f7a1b4406686370ba60ffc0d280931bae4b3c6e68063042603d41769340829f1b7c09480b1010e0a74123824b03ae09e407080270f7a066403e816701a2111c94483ff053a021c12581d7048e09340498dd724b24b3c8fa40b1816206940d4814e8163024c6f98129057e02bc1ff86d30da245dc09487bd033201f40498dd7029e45e46ff806303a60b0421c80b102a2214c3a987870f7602cc11d87e118ca0b9c15a91fa8477019c0cc807d0da60d6c19d82e7027a03b40b5877d106a1e7411d82b1152d101604986d322f21e146e243ff8126377a1f3c75701650afe09482be879b10bc96342f187ca2c8a160c6df0cee19ac36d831106f61f8215fc7bd033201f40498dd71bee376c6ef806301be10bc0e980b30ea6214c3bc8799047609446e281851b9203c40b242a980c6157210ac6d3184230641f28c14825304a40d49323034a04a2054c0a91e3504a60498dcf025208160498de6825301f40cc863d24ba4a2409480870522092c0138247049a17547958215040a094e0758239888a034210ac63d0cd619cc2f380930da61b446eb8e031bde45e415f8dfe840b024c6f980931bae37dc6e98dc50516011420480d902d34a84048414f8cee19ac18c80930da6375c6e68de722f20852094c0af0c7a03e604986730cd6375c6f98e030c0a179c3ac8dee81631de428a8168815f024c6ed40a99e3e19cc3358f130bce281c9a64093815e489c0548093025202ba054c0af01264c74058840502ee48cc05480ab25fe1c9a054c093015e101470f930f0162021414f80690da20d541ac81c301a2113418480a91cea067c79e40b1815e024c98786d1053e0d64184931d015249841fd8594812702bc98786d30162022404991f902e600cc1ff80cf2565024e058808901f202a405180ad015e024c98786d30da23a5474c814f1d2e0a6c1aa835904960d6c17380350c0e0ffa0a7c0f901263a6474a822f015e053c339866b040a476c2f39242840b02a405180ad015e4c3c3688600816302bc98786d3016202140b9803124921b4c0588085261e05cc00f803101f202bc049814f058217fc0bb9233015607ec39340fd906a1d8a058c0f90152028c05680af01264c3c02f86d11d2a3a6411780b1010e480c14d824b049a0d541ac81cd23cd02c604980a9014602b4057930f0da216543008e96815302bc05480b101fa1014094c6c91c3d02c605880ae81fb02a4044930f0da603f40b9803307fe033c09440fd815203e4057809300be19cc3358e951d463a64117827f079a476c2f3843f0bb24d4c45c8722815302bc05480b184a6489c39840a9815e03f498786d1053e0d641848355263a01a4369820501620bc40429255080a387c0bb81c3037e48cc068847d015209f40558e4b07ce0aa40a089c2815302a4049814f1c9e3c1c70d803d028208e4978447d9cea09f473842f1815e4c3c36883550126053c2ca8e9704fa08e474c8ec9274a0b244644205815e03f498786d1053e0d54034805f0da60bc4042817324aa03b40e180d1085a11f4059807f0102081223ec0af261e1b4414f835905fa0b9c02f87551082))))) (q (q (q (ReplayFast.packedGroup 6 0x1c643764f13901a203c3fa8847094619443594f11823a12f2786c5b10b5e00da785c4dd09420e4c21584510b213c1e244852e9e070b0c99f4eff9dfe1c0a758c53b1d613bfe31a863303753be631a80d09deb4c241af41bb838a06ec0684ef18d4e1c1a776c33506bd09a614d82689dd31b6432686b29dc3075c1224edd810201fc75c4ec9a3e61aca761c8470d653ae62d4860c9d6311ec28f4eab85364ba2753c0630fb64a3c9049297001e084a750c083266d3a7e00f81fa801714540054e9d8a9214ca74cce2726320e1c8c14e9380aa0802747ce93032e3a3a749ce9320fe067c8584e93833a06640d090809d1f066c0cc909e9d174abc3ea4e8787a63a0e19e8074847306a407482388fc301843f0919b025d3a0692987469cf71a341004e7981ae102c02380909ceb01041e98e71867a01ca737c575091214b2735c6a70e09399e0a6813c9ccb12242a285670a5939860c4818710bd397e0c586ec9cbb01f4031828b0332482a72bc1a506d6072a727c03f00e9392e35487029c931c4c3764e418ade168a71ed32f07951f9603f82870fc911f603f828708f938e62a784229c6b20941e0437186f20dc43764e2f831a062c3234e2b890212da710c6330e05386e14a8e1381ce384a70bc1cf2676484c1084e1386d60b3a705c06703620342701c59903950dbe1b786ec9bff1a9c386856f0e0d37ee01d84131bef01cc6f9d17f011d37be0398deb8e8a379e3c284589bc7062c6ed4ddf836604f26edc6430dd9375e1b2834e9ba706c414a836505fe0d3a6e7c5390e59158e03385629b9b033c23b4dc98e1e1c126e2c5530dd937060cc81648c8f191c3764dbd852a06d41294d1f836a347a3c1c1d1047a1e0c0fa4dbb89d612048ea4d9786fe0f2a692c33304ed17fe0d880670bfd0c3618683070cfd347e151918a99df173433f4831807603544184cbf8826023a56ec2df0f621f0c1ae4ab58322063c4ac436986d20cb2526c0350785281e3e4875b0e764cbc03a89c380120f2a4d8c49f02251bee37d86ec90b321641a740fd81fa1ca24cdc02703f5256632086ec928f063437648b985ce0d3a432c18d03160db43764861a58201d242fc59f0dd9217632f87ae90b71c041aa485985461c0a42bc37f07a5214e1b3832290a31a9c38148498362210607d813c907b065c07a92cc9077464c2e348398ffe146241bc35b069d20d60728421013d20c6046930d047920be93792cc90571efc1af482587160e2433f48238e12460240dc70d0d4e15bc38148198f721eba3c1c7830f35204e0c486ec902303a423b478b8f16466409748098d5e0c6218bc6af06210c3e1878671062d201e94583d2900b00ec04647fd81ea04ba005c08100151fe60319204814b10dc052472f80ca1cba3f9c08126cd1fc60408f0a8fd311049b7425b8516096a3f3c06525b51f8621c92808fbf01ec97847dd8d96455a3ebc4312765180e03d86028fa71b2c8f246f98d961be203ac05f00e901c602f807080e7017c039407780be01da307c6cd0c1d1836366860c8c171b3430546098d9a182228ec6cf0a39146636785188b8b1a142e245c78d0a171a0b2c07d02c908460318210812301ec048423d80fe08f20b5c07d02d50f3e03283ce811b01ec04643eb81020faa1e5c06507950f4e03283d287a301941e8421780c6085a109c063042504be030812e82570184095412d80c204b2093c061024d0fa604083e8811f01ec04742e38d120b8a170c68905c10b9634482e4894f1a1c25344a58d0e1292251c68709450b7e34482de848301fc12043ed81020fb235ac6830d691bd636586f48a3f1b3c28f451b8d9e146a239c6cf08e51aee34186ba89431a1c25046f78d961bda2e4c6850b91170634285c08b871a142e140f982a203e23e8c84910311d9e42c87668f9b21643f447a390b21e8a392c8410e491e0e42087828ec321043b047c990a24d6238ec8510e391f1e428882e8f8321443ef47bf8f921f1a3dbc7c90f6d1ef640988108f77204c40247a590261fe23cfc83b10551e7641d88228f3320ec40d465f90ca197a3c6c86510491e263e088388f0b1f043f847818f821f423bec809106d11fe41a847e8ef320d44034777906a1ff2390c8530e411dd642987cc8edb214c3c046d990c21b623b5c85f0db11d9e42b86d88ec7217436c472d90b61b6232fc83d0cbd11fe3f9847e80331cb400c47298e520062392c72500311c8639080188e3b1c7400c433b83320a1c19d475980c64ac23abc0f500c247a23aac6a123a51d4e36891d68ea3021c8d34243810e090a134c08704d10fde04483f6813f020c04f422180d208821fcc08907f10ff604483fc845301a4114422580d20892111c0690445089e03482268497021c1254245810e0912123c087048d092604382488e0b1b4438247038da21c0a383c6d10e0d12e634784b88a5f1b4c29745318da614c2299c6d30a6514b6369852c827b019c09e45d18d1a174225fc68f097d12ee34784ba896f1a3c25b44bd8d1e12f2363c68b0d8d14d636985348e9310c49ae40f7833203da39fc14d0ee91cc6034914e8127024c6ff4727812637ea391c0931bed1c7e0498df28de3024c6f746c9812637aa35cc0931bad18fe0498dd28c47024c6e6462181263722303c0931b89180638686ec8bff0a8c96f45d580ce06940a8813c8b43) (q (ReplayFast.packedGroup 6 0x220a9b3c3370df20d74435c7bf10d54d963d882e0a00f1b148035363841a224a9afc263059d43362a586eca00f13dc27d80690036009c2fa820126be43bc80390cd045a22aa9afc69f0e121a2c31d91b30e0613049af834526b94d7e06480b708ee009c368802526be0b6c8b5867ea6bf031c062834ea6bb031405b81caa6b708bc11690c0a6b32424106896ca6ab01a40338345061d4a063749280a6a71d043ec83cb26a30024039534d84fe1fe2397c72f04254d2e33c867d03cd4d2614682129e673ccc08f486190c21fba710c70b1c414d1e1c383f6a68b03c40b553418d521c1299fc28301ae4a5a293c52723b94cf628a816aa3ab09f48ea47fd832e1ff299bc285042d4cce0ce812ea64715241f88e6e87c701942ec80810c0a074c1f1821326461e3a1f1c3e3265b08f43d093238f12189a1f1c2b107c6189a990cef50d75118627885a3241e1182989c44b071e0fe2988c56f09d24c3e24084cea61b1d8c3cf8608a61701a4111802d01a14c2642288170b814c1e31686a50e054c0e24092ff8d5e19fa97dc65b05c54bde2d485c0a5eb04d435792f2a557194432992aaa5071aa41a29282a5e7122426c4761834e1d82973c6af099d3dee29c855b0a3124fe199809d04e924ee19b835e920b1cb48d782de91e724fc4a98683120a232447981c712763dec97388450ece4bc6366894ca5cf14fc29c8931253e24da49fc8c9120a21f400e802d25ce17bc4a285f5127e07fc45481ef041a42d2976c3350ea71a943a9504184b24102975c4f724d94ba604480850a9614c2973c0c1005a0882279c4f324d923862a788e0a5cb1e9425052e3810600ac00e8085023e064a96dc55506624b6a970c557084d223630d888c9167151445952dd8826100c82552db8d1e3c5296cc2e10f6e213c35952d79e26163296ac61311a94b4630e8704a597020c00e8087005a080413b52c98106021c13a52c789fa12da95ec5c324f31e643da5065865e49e2830c2d305c13dee34b86b493031aac26a48f38c2a253245bc54d1ef50f8e3be92f887c30f841f1872a90fb21f494d48a1914207b40f988b6914322840f788f291c30224041846d084d23462d485c291670224042856b0a61223630a898090fb095c060802d04422414470808906420cc41b380a9038e0dcc38a868b236e020c015801d010e00b4042811f032614dc2a5827503f621f44598989111a234408881ed20ae4184176906490fb0b4c43e89311276044417087fb256b137c958c47b09454a7e04480850a8e4a7a956c5410e594aae25192a985c21fee3db87faa53f120c299529b837e0ca2945c083010e09da942c01d005a07ea941c70f0e0d17762ee867ea50339ec13b527f864249b293ec7630f32170293dc01d005a080293cc083010e4c4229ac089010a12242bb853491ef230c30a88f6a4c31edc930451b8ab6146a93ac089010a49c62448532881b00ec039917f0c05095e2d0802b017e04f40a991bd12621a1c4828083010e17540e0893b0a7e10343728333119249b44a984dd22a2413c8808f59108a095c3b3440d810602140c986e30aae152c49589370d9e10344a9926d8d421b1a206c53f0d0e022404184dd22a2413c89b8845081a1d9a7c6cf8d094149a634186b3108a205c3b386550b85498e35084fb0e2a1b1a930c84f0d69497e14c81dd044549761499254a4b7014c04f51e18d96185430f91e0a4b31b8436d81e583c6079433f525780fe09f497c525583aa088a924c33301c90fb621b838507a64db41f6471d80c6073c38e524781ce0dcc167524388760e142ec83d2a48317641e8523f87f24c642a48f06a47b0a2c0d09296a18b036c06e90c4a0a3100c2099050a4731a6437b522d81ce48a60d380d0a43f039c90ec1a901a1485e0d3829506d60d3a90ad2e31085484e8af86b4a41f019c26b520b8b52171a902c4090806409a8fad1f5065547ee34191f322a147d635081a723e939c673883caa3f340bc0a29016a3eb072c279871323d30c8c36351e781d203848164e8388623a0c1e851d584a247528f2c0f1028205928edc055023d475e3a3808ca3ab02349868794a3a70a5416751bba55e023a3b5c7bd0ed5469e06e842f22f126c602589b0a33f18143144761810e0a6c06841138ec2044a8c5c18d1cbd1d7e24f875f00e5461e07780f520311d7e3af8112a30b04248ee518186ce0d3a8bdc0bb069d45e6030921e905f01642e7820082cb065c417877b02c9459602c8036a2c716cc356867ea2af09f40e8824f0479453e0d6829b069d42c6071809ea13f46bc3e25081841a439a83fc5a70b853ec638a86ec9f5b15343764fab8a9a12da7d2c483096d3e6e3458f9a9f431f444144f9f813a09e21e4c65b0b8d0efe1df802307913e6e38886ec81cb039404f4f9780a610741c383c09f230b4c3db82de9f1b1e943b54f8b8ab63e1e29c858c9f03151c24184b89dbb184476e46598fea205c2e0865909413dee24084e909713dde24184bc9eeb04d47b8c6af09b13db635783128977120425d4f6b85a60cdc17a4f678ec61e7c3064f55890212e27a8c3b70ba13d3638b86ec9e93200c7a0c8470d693cf6357813506253cde2408f338aaa12da761c55b0a39203e761880e9e5f1e9442686b29e4f200c3fb84a29e471a4c3594f1f875e10aa78dc29b06a93c5e42286b29e2b) (ReplayFast.packedGroup 6 0x7c1004e71a6ae000c0088e709b931a9c6e4540b83aa0892a04c0db0e5d501e33e8314a3eb0d9c8fa540586e64fb2457c37f079d1cbe457872ea80711340da87010b054cde0e99336a8031a9c2448577099d4ffe2bb8f068a4f042c29353fd839e0a2c10853fb84c64fe62e781d703fd4fde241852ea7eb16d401b51c98d2647229f9c7190c911d460ee87509c970d54725834ea7e311242948582a7df040c52e53ed81ce072c16793eb8aa20ccc7a653e980460e1c7994e6781f60bec73353e783620d5a9f2c1d504514f8e33686650ce619e48e893e18526088a229c413008e0364218837f1b2e1f5494787750fde0e7426f84528e5701f407a81970e554f7e30b85c0a6131a542d393090d694f7630b9160a7b7169c35a8845102e20fc36a85c0911f223c03384dd112e135c2ac85eaa69317649a453d9a74a141a9ebc55509794f5629d847b09414f2629d847b279147268e486f4a69b073c9a653d3821e22da3b5c76b0b214f46333866109b14f3e0fd85d0a79b155c21453cb85ce453a9d8c62b06ca4ec29e4c7f509414e469c885eaa78f019c26b80c9018a3e047ed8582a78b05ec37653c38e161bb29e0c67d06314efe0c58958a77b03bc96653bb833e4b329d2c55527494ee62a48426a76b006c0138e7b1d8d266e00d899aa76701fc0e98720a7631bbc1ab53af8aaa3d529d6c67909794eae28393a98aa64e9624084bc825b0b9c09653a18aae12f29cfc6ab09b14e76353889881230964048437590961aea1b7c37506dd4e661999082a72f1d6c3c28456a72b019c33c866d09b14e4e33884d8a7231564907538f8d6a472e8e582e0a703036c117827f0f9245e439d800500e1488691080a8a6fb074c3fc52a3850a4a8a70bc22d1c2d4dee90a92eea69b08ac9a6537989023eaa9bad26120c14dae9ce80aea6c7009400d868f023d4ac629d92b0a6b3194c170533b8d66197c421527f8fb24a3c8cc9297001a4b328f7c5a90c22170a87bc6790cda1352871c32f1e293b661458ed8a16f1aac4d150a18f620b92841c68d0dd941ae98486baa0271a4c37a500f813a10aa1f4c38507d1401e33e84d89fb71a9c4d14fc7908a3a2e3d882de90bb07cc30c85c88d7b1c648d445eb8bd6217435e8913818a02dc09f81ca915f005c0038e86913f0cdc891485d89f617ac27b88828d7b17ac27b86bd037e220a35ec7150bd61a2c06480c500d2019c09f86c50d7a21749aa830f062a47bc33e84d90b064dd4866485d8bd613b442e85eb09ee242448988aa90bb17ac362885d00d204fc0338025003642340a0811f20d121c639d922f079521760348fee8be73a2c04745eb9fb617cc44185f50bd517ce43891c31fb621742fc85f30bd64d8c85045eba71621c42f5885d00d2006c013936b0402227c85d83730462439244fc22d045e0dcc86348719fb64d722f5cfdb10ba031405b901526f21a840e58025003617ac438889f1346047c45781111f8d17ae8e180691fea019c7e8801b004e17ac1008fe90456400c1b2900f05da236c0f889149fb721749079379063e3f6c9c5420fa6761cec10787c89fb717d4034801b004e08049ac90bb0bf6238c0f8896a916b14fc250485da716217438a927f0d42470c841937f1169217642e86a31fb617ec9c04fdb8d46031c062806900ce0c7c363830f0e120d5242ec5fb10b92b761698adc90bb21744848913841a17bc4b6485da00e01a4014801b2026124c7ed885d21d60c8c2fd815720d6127c87b85f5078921762fd843101ba1a1c24980671212244c35084d5091211e42fa88e300d200a400d8027040225ac1e2885d03e242dc73ac37f1ce93f6e034801b004e17ec2fa88e3040225ac0f88fdaa02717ec9bf8962a00f401c9bd937d0d42404c18f938f0bf6268c4b150b980ce13527f9c0691fe642e411890e2a71f1a8403384d50d424ddc9c585fb0bde17d4484896d0aee11e42fd868710bb1a74471896b12ca0b4c0f885a70d9e217416f538b8bf622aa9acc5ef0bf64d622f5c5eb0bf24d629c4c22b045a400a9c3d27905bd4e0e99c82b8a703220c4d18912a6ef0324062806726ee160a809d01326b93efe7df81431f913f0e7e681431f854dfe35089a2a0271a849bd900700d2019c012801b0642404c8418ff5211e17d4850814120da268c08f50a190ea21c4034801b004e080444881f12175420e012801b1346047c7e090598bf6220a7e0c06900ce3f047e5814720b13f06034814502863f0283ec06900ce3f6c0a29082a027401c350937b063a0c8480988b51347019c24084d4916b22d42f988831227258c26f8966916b4d8c45a891309be262c106890c9227244c10689a2916b22d426f88aea0274dec9be900720fa404c03387150192031435084d50912160c1b3863b236541f69bd831d0642401c033802500364dfc85086a109aa120408f907d02824e029bfd00726fd4e062f79362a6ff1c5406480b700ce17ec23b86a122da13529bed007241d4d8e438936310ed4dee803920f26f30324062806724da1c242c186a126ef122426a536b827e031405b81cb26d31c549365007a00e4da409f936b26ea4dda3c5c78b042d4dde06480c50b061b4c09f868b016e072c38a90cca6eb031405b936f8662072a9b5c09309ee4da409f868b0d8a44fc06280b703960cc406484770aae25629b4c4f709f6))) (q (ReplayFast.packedGroup 6 0x136c7155527a2be1acaa73c1ef14d950f691c872d0ca650f26b0c6930d2a3582a6bc1ed15c13a96a6b8ea490d71844a7346f989fe12e22c3c337291e161c1af886b0df154966d185411abd548e02c80550979548619b937a9ab71a246ad5173855e45caa8fcd710a7a351aa8ec6130c223502a8dce2707fa110c225943729652d965b2853916cd540e3089502aa331a243b347358e6a1ad2903c615240d545e3099206aa2b18741538648aa270e4c909c61124264bdaa88c2a706c1481ea5d920729f94b9630c8766903b4b9440e4a4f83e607c452751cd8aae4732a87c53b0a86352a8c9d19325ed543629d854317a9542e3be87daaa1308842f344a38222128aa83c3df1e91354629d85431aa154163e887c4aa0716a40f885c2aa0301641e24f419e8252eaa7fc695247153f630f86990de953ee23d8f8ca6770b4c99d54f987321962a7bc1ef22c153d60f49160a9e7184ca6a54f188d23ab2a77c53b0a7e2fba6a4c53b0a8614fc6a44d8f8a7614fc6c754ed82224aaaa75c09d1e1553a626e8c4ea9cf185459f54cd8a9e5332a72d38720fd24163448904a9c707b456754e183e2298aa6fc5a70d2a4582a6ec2d30d3a197a583c6110c2a2c1aa6dd40f14f5536626e8bfca9af49e417254d58d961a4c91c54d38d5a0c52a68c7bf2601533e24492e69f1b1a1c7c64fc79f8e4542a66c46d0b45532e34f8702a98f52cca6354c98d2a1ad2a63d4b507f15316228861d0c9147fe34191fea987137491c54c183e652fe16982dea97b1d8c3cf94baa96f1844a5b54b3806a008ca5954b5819e02f4a5a54bb8b5a187c30454b98c2a184c57f4f918e5a1f449ef4d5b9f221b625afcd5b0c32185c5af4d5b96fe186c6ad54b78c2a184c5ae54b5859e52aaa59c38f070e4f3aa58c5d10bee0f02a11c4dd25574aaca1154af8c2618446a954ad8c2618446ae54ab8886112c32454a983e241faa53c44307f1507630b9308894b507425252398d123b2253bca7714fa29e430f92389887310c19b8d70a8c311eca3054a58d9a16a430894a3a326170a7e3c2d31f8d52861518648a61b1b342d486112619527e2a98417088612dc242848326315056a0a84d6a93b022424384b709720e1c08c8036a937138c5115499a632117c2155497819a0d5a407c80f0b193c462a983b91e2152561978fb0a92720a43e892f6a9231a0c3428c049de31c2c77854298e1250a2a47c33720f15236341868911f1522e066813ca91300c4019824b019e4c62a1fc0cb019a50faa43c1ad06a952160198023023d520e393918d07f551ce346809d0666155ca3986ed285f190ca175481a3b647740c9547f821e0b82171c2d305c50ebe1d78eaca8fb11ac068547b82220b82a3ac02928e939263458e489d73184475c4f0b89ba3c2c35d5479865a3aea37bc69b066e1bdaa3bc1b701a151d60649318a8e71a3404e83330aae202aa38c38f26313c2e2ab8845109a1fd43de8f0aa8df1c3c381546d8d56179aa30c6cd0b5a1a5441f94608f4b1e9440e546b88960a74a1fc24b006a4c62434d43f10d151a626e8d2aa8471acc42287b10fea508aa33c65d094551961c985d0a8c73f1c35d54338d9650caa30c8450d693d063498f411051517e42286baa6b31d9c3968845235e4d6435a545d8f5e0b7a7bdd0a110893d2623d8f7b0d263d22a2dc48d0cfd516626c84cf0266141aa2bc4db09ad515624681391ee1514e09c9451891a0432a27c0590401202e4ac842a8fff1ffc405544d80460802a25c6610dd9129e26e84a6a893009c063824aa88f0b1c13c4fb18d163ec2a22c0cb0395468e8d186baa42b485435954438b5a183e30f860ea69b176406f934ca8830ec4215507b8f6e0b8283ccef522a141c6838907b0de641e2a1fc84725dd50f68d782e0a8771a0c3438beaa873068c068543785924fcaa1ac3bb085550ce3b3884525dd50c626e8d32a85f173c13c542da46209e2a15c4a70ff60b927b3c6851ecd50a634f8706a84f075c10054259962187c65b4f678d9a18447b354238946507632e82e09ecf16a47b354138d964fee3498ec8a3e747cc35d53f1864a3d5a9a9c4dd179d0f8e13e83e28fcb06643f2447d833211f299fc0dd26a5475606b91d4a47b01ec99f4e8380c648f272bc0dd1d051f860cf87e0867f0a1c19f40a581ba0292048c0e71cad01160228090a767018c9d952b58a764ad299ec19b26794c0e3479302a48310fc9204cbf81b232fa916c2952459059607a81649d8714e47614dfb81b237ea9e3c2870f291fce21d87f28fe310dc3f847e983421fa23f3c2890fcd1f7e01d87de8fbb1a0c3ee52c78a9a4b1a988c05927f5482e0d793f0a01f22dc9e34ead8aae403a752c61124153a8e35393109d2f0cdc37c460381aa180a74ac07d01023a94751807f1d2e4c7474a938d1d5a19cc335941ca567031c03380290da6032498c8069256602a28b8c68322e14f8e38794128a4f06bc293537f8bbe4f8a389c4ed26fd13ce38984f2a5ab186c96a53078e164c1a931c32124c546ce38491b2a843033c123541f8bb21cba861c4eb1c55400601a83f89fcb40047f2822f21854006115822d200150762ec85e71285506e27e85a2a833075411054178ace13c42d15415a5ce16827d5c4fd09063eaaa09c3452681504627c84d6a81f07bc30c907ea81b0a4c11353578062) (q (ReplayFast.packedGroup 6 0x580ab15c6f7183658a62ad8c18a39f1abc8e75627a8c62f42b12c09d25c13feeb098ffaac4704d418756219eea141ab0fccd319961374667561d89ba34bab09d1232a3e219c64f87f52c25547e37b8c22a247547c791510f8fea434665693d519413feeb0a961918cb318c79188450fea4f546324e5da1c24d6c7fd489f913e3972805c057023d3976805912321e642b488790d101b64d6c0e78e5ca27f0cdc6114e57a1a2402c8799131227e00fc9ad8e56ac3704ec7b8561999e2156c67c561798ca14f4630561590d2334aa8fd51f108a1fd460b93d51831584e9ea8caaac2302f406681ca9e3f155c78f5477837a51dab07c1a706a958362a5852cac17122c1c8560985a6306a612d4bf1849581e31e8270ac0b04d426c560397a221a45e756018ab6348aaffc6b5108a1ec4a5f8c1b183230947a48c16abfb319c6328c631e9231c27a6c5511e9957ee03380c506aa0c3aafcc4910a5d57de8708bad14ce08345c7486990d2404aa8fc3370fa50b1e1998095058e09d26a8cd512a3d57d634986852426126ca1943ef87de4622af9c42707df3a641f7918eabe32d2c27089ce944b34642708a24abdf13546ef84ceabdb15441d68467097e06142154bf997c214f45fc55eb846e0f7c30655e9865a0c52af3d0bf21ae181486e55e58b521822af1c44b24e5578633486ecabbf17c45ed55dd866e0d72aedc393261157662b793069c831c3472051178aa23e6a82ad11720aa096486e55d7838247d277fc70d1dfd57562aa84b8aba7156c2c6460b8b5a182aae8c6152865572616995c92a89573e19a837aab9b156c43155cb874e0e42a45d5952915572626d95c909712c7658e8b6eab93043c8c85387a70e170aae3c6ab0cfe4fd62d993f4ab871864ae155b98d0a56e2a7bc5a90c2253da90ac693242957161ba85c2959714fc5655079866e138c83c553f8d2618640f9953eab871a140f9872d0b8f1f448d782e505be043c32d85c7097956ce30895b2ab83136c7aa55bf89d63d5258ecb7708f61a0c586933b163956f6234842a971318643088b88ab77037c22a55b983e63ba23d2c7a527a956de385870486eb1e641ba55b58e164d02a49d4932b45234646886baa6771a5c99d55b38d6623468af88d0ab6318d439b4839907220526c7cd8f1af156be560853d15b149ce0449272a8f70b4ca3d54e183e6538252bc1f114ad35c629f85391ae156b62768f54a9c3538458654678b4e20fa3fbc4df02221cb48c887f728cd56ae0a090948b8f0e4c2e355a98a7e2d928dcce97237252faad3c11b0a0212e2ad2c61f1681568e2d4860a8d8f0c7c36351938d9a464a689c53f0a72344aad0c53f0a722f8a4dcc1ef137149e693c88d0ab3f14e4acb509f86be427c170547d841a176a22ec45d28f92d7ea5b8b5eab3b1a14a52542b822250aa954c2d32551566e0668476a99718742ac94caab331a0ca095597a9a21b62acac4491c4d554eaa98f40ab270f7c1c98422ab2348443ea52b580a6064a954c11125524ad2ac7c5571f3556362a0853f17a5562e36586cd1b71562622483f8ab0f1504a19558590961e742ed558382224ad23cdc1d10e4a1e6c3ca558196f6504aa5cc4e129d93cbe2ac87069a932d6ca194d3d9a9234f25eec69717b92c46588861b0c262c62588cc410c2a2c425eecf2f27a92dae8d286b296af2d5c30d861316d52d5e6a1861516ad2c26a5c8bdd161155fe0c9955981c2027a6b4c135101134fe3b386cf0d9a348269ecd3f0a8214e469e4d3f9a7e14f46b453c9a7922deaaa4c6cd2a913ba677487b705be195c3298ec896f75564309861516b1146e23d851a96b72dec309861516b52dee6aa861b16f550d62ad8b3a87c744dc8a2843b07c534b66968a26a3ab1a5c34a8c48a183155c04d94349a5b137c69642f385a61a5c179503ba18242f481d8fe1007647526c6c53f0a763632abec2af06b94d4e5e49353178933ae29d8ceaaaf70fc421155798c2a48e2abbc0971f2e108422780d0894f14fc25353cf88de109a1f1d143228a426489790f1221a440489b819f07c5316e34986970d2a316a606c035004616bc9e74bf5981a156c5fa55758aaa046c0de925b032555ce062858327292f7630d8bdcaae3150429c8bd4aadf02d405f81caaadb02140418192a3231a248c8548b9c4e522c26c556b832603840e555698042027a6ccc6cf0d9a3662774c84f1dd15266a4c8428aacf0e4401b55658d1a4f0aab1c3b72ac30e1c1fc555faabe184c30a8b62aabf2e2c30d8d64aabb138c8de8a28aab7556c309861516c1556e5c4861b1ac555665b9861b1a9951fe23c865d28fd555e0f682deaaab15546abc4811aad554e97794331086454caa8c50b29f9553e30d9432a8ff51fc25e554d83b607ea28fc1610a3d552e0f88a5eaa931b2c3678d9aaa8f07b4a5f55458d2e48e2a7dc6cf29f52e169848b84aa870e1c1fe54cb8e12532a66dccdb0c9a195c96c55418d2a54aaa9fd2ef2a7b4584422865b1d154e1e32993869ef73dec35d553b89b654e60878f54aa6f49e483f55358a8214e46a5553383e607c452c4d5789da12da6a7cd4f0a7a14e46ab4d4f9b1a15046a755318d5a16d433f552f83e607c4530552d97ae14f45f7543d8d0647ca66dc6832879336666c8cdb0a7a33aa66cc5390a82336252bc1f314ad54ae3418ec8aa53) (ReplayFast.packedGroup 6 0x35b61c980831b1e18740db9576916b35bc30f8d6c88e71bcc7fd84731169363e35d88450fea47246c78c9727aa328a6c7c55b116b22d464a44a1aa9235c42508db92c2a362a250c6830d7612844224d719ae2363a250c7f509421d9c30a8d88a3b300d41d482230176496a888d1110106014c0ef85cb0b9e0934ad2809f075210848ec868d049a24949019392a3b31b6c8ec8648ab4b02ec05c8354a223014cad291110752020c357963d065a2e2c74e8310ac7b35a433e8b8cac2b18547c65607849a581aafdd10d219e093c88055a58a0e0574b115461898213140ed46259ad2141a0efc62500a6077c071809f083a05cc2ab868d1bc54e4e74e81e7006e4e06357945aa38b1a0ca3041df8c4a077c8d3c41d2c0d44ee92d80b700a6020c881ce9d2605428e74791c8a13b4274b0f961d202a2d4a84ecb3319c22d4a806c68318b63b2274ec2d72c792e2e03480c72bf52c7631c96150dd9077e31284211716192438b81de906b51548e293028843014c41a41df9716189485185cf0b961a342dc911108423d441d486490db6077c84e8e9d2c8a580c1a88325163a587cb0e8b53202a447c2c48b28963b403458e50af85f619fa84ec32d2c7e4404804910d219e44dc8a28289007e08c43028782a01b3a3c8a24e9d8ab22ccc5a98e8f10d12e36357813509a9077e46580530a0e2e340bb81de9d1f2cb430f8b2e83bf141c0ae9645027e1084465805301063a74abb9381006e077c1a8829f05ae473a0efc27b09b60a9410c81df163a3a3c26484c30cfd3a3e747909b223e10cc85686f32206427489d900d215e01fc07a91a6a15b442c802911b01be39c602f8e70a13742b40b2909aa703045c099848d2726043274ec1b70a0d2e3604184c50982131c33f81770ab204fc26d85571d3a05740db83cd019e0d549c091d105ae2e329c0c03704460b645c6d381163a2e3483890152192397453051118c4a581a5c6d5a516852e2e312868d0c72014c888809f0aae2e3406780cd06aa2e2a5c6c0532222027c2ab863705462e2e0548e5e963b55245c68b8b170e16b458e5111817602f431b50a38b9e172c3128053048e02ec14e809f08423d4432487170b9e091c05d829b053a09ec06780cb049251243a88053013e10842ab80312c8659148ee96470396135c09f815121f2452cb0e911f222216248518e5d14b1591e283815d21f24524599564589125832b21c0a92c8305dc1e6563fabe234b25bacb7d0ab62dd2b03c0e124b53976b038e5c8c4b173c312563d85b200dab1dc44508ed58e619b8a8eac6b0a841115615a3b202a2a12c44523414e06857910321ea4494154909ca69b11341e680cb0c6d496668e8d2f1a7234ec6888bd10d0e14fc3098ee8a28f1bd434c8cc0a273018c9c04625813a18947cb83870aaa558c1fe844909062b7e0bb852e8c4b0ccc346862515be44c67a68ed9865a0fea56fcadf284a189419985550d1a0cb46edc3fb1bb5392e0d4956a95bf50943128053013a2b7c04a868d0b9651141998555012a027476c864112b211dc05480cd088a392a76cc33304e2192476c8c82913f44e48a3843b113d3b6636d824b03c6512492f8555012a020c981848106a20cac92c8ed9030a3d52838d015227d3b6625984c5099241c422790f901a2447c0ca84331db21bcc9a6808122393b6676c900d0282427287cd0f3226243e48a354258c4a014c04e83330d1a0f0401a818d2c2609c4a12824b1e9a0a6c05456138c8605cc376542580a602741e08035066609c412580cb012a072a8d0d2e7027a135a8a6c5592c1934b66968d1aa29744f489b90f1224244bc804914521560a342ec819901491896199862504e21a344a3c64302e6251a67bd01526ce30da67accf70c3e33d2312c053013a1894067824b006a46f41e04625a37a18928a4c13f02ba054c3b08e8f223e3b6421996349eeb06c41aa4ce1a392175c7fd85411ee9189692f826700a6027456f809506660e4c34683c1234200d41c4824b019609ec14d80a91e9a11dc32486e3190618940bb85328e731b2c8a08d03178233e467f8ce10d1253f42a086130e7145068e4913398da187c6355015a5de4dec421833722a63084a7e8c1e9ff750946594f758d961a4ca9585d70c2631fa2ebc5d7191d395e662861f198118968ee85830c4a587c80a8f75064a395c7fd5015ac3e585480a815d2291189609f86252296136cb018325222242a437990aea223447c219807d03364d3487a9133201a444403180db1ce1447e8a086f3223d452e7ba9613064a395e37984412192446c88590e72c724012312d14b09b6580c1928e57228e189444f514ba02a58840ae9613229343cc89890f98bb2395a80ad14d21b644548a5914921f2405421d96398bb208aca044d478a7e15046a356378d763322b1ac6f3269a01f48544ed9a1ea434c806909d2222449411580db1db14d3637990c92236447c885934d21cd581e118822b1fdd2bbe068816f035214ba56fc3332c0e1a3414e80b10496033422580351e3602a4b1a83c08d6f2bd456b8aef15be29f44e381110d2a1ada4d2c993136a13744d2562bac561bd2543ca870ab62a22b1ac5550a1958ce2aa8487006e046425c563189ba31e2b17c193036e4772b0ecd3b2c3a3472b16d6271a75580e09a84d69013500c2c181b310112fde5ff8bf70ab6)))) (q (q (ReplayFast.packedGroup 6 0x21144138b1f18d631b4588c5ad0c2a1822512c337162230847a08c1e92df34145a38d071a021854aa04947aba2289216dcb452c32340c9038cfe84331a4c97791552c55060e07185e90d1a0934199809d05b6060c2a88f4d0ce61b4c2e883fd04d609bc58e871f015202bc1ff816706a2387c13e860505ce1ae437881d30fce4a9c11e4183843216c4336867b0cf20b6c04c809d0106251c26d961f1b36060c2508bef26ee00da0c1d61d09b616c4336867b0cf2026404e808307fa30244b3824b0b9a0ccc34692ef109e1efc13882a72c2657740c88183021a04e460949678196033c9464947843216c416d8099013a020c4a384a1006e25d44b7896311c625cc4af89670c2614fca6a4947843217344a34c09a32a55cc01b4947813a0b6c10c83fd0b6219b433c83330d1a30244a3827098130264041824b2892032c06780370aeb160ca2c44a18a9615d210cc0e30ba207dc0f482db013202742f4868d0432587cb0e84a11b36302436984890cfe2fbc3578559202930262508d9b26a6587c26d808307fa302c6044d9b810625cc6968037026605dc08b9450981719d433583fb0152135417f832498134bbc42287b1297e0b7c40c9381124a00da40cd6092c524052250d35309b6020c16882df0f6e213c97789731a5a00dc74e8133022e0c940af421981c61744135826f03ee0b6c04c8095013a0ccc2f480830d1a2064250821897eb44848a186f322891286369854b0dda18e42504575892205c45f78561ab1214ca250c54b0da6122433f8bef0d5e15d44928aee843309bc1358099012a02741998d3d07fa07a4041925918be0864246803712de238c4b994f312bd0866041818d163a12844b98037043251549c0963b22f908661a88325227e086489044a1810633842ac84a10cd64acc2b044a18cfe1abc1a8832528161284379900521fe442c88e90e70c0a08bc55c481981c617440fb81e905b6026404e85e910312fbe2a5960d0a5e0fe40b8919490330b44b168083190219c4168867d19c2518c2ac88e30ac3516401b42db86661a3416d8f4d07230fec0e0832c85b70b6c2d780e30ba209ac1378095013a0ccc2f480830d1a15849a9848b03d200a41c88db910321b4c1fa86ed0cfe18e45f7481987be587cb0e84db1c4e112426792e709ae1a44aff8121186e52fc40c8f6a8ac31a3407185e90b5e17440f4826b04de0b6c0c68029012a0ccc04185610da6123c376867f072218e41fa8bef8d5e2bbe1a8940b054a2bba415c16f0a5d158604a809d1056122c01a839107be389c06780cd085a112c22194ab04460d540e586db027e19fc2b0925918be1abc192913f1cae44922b0c6530d76210c8a98c0918be338435783252bfe58ac88f95f717ea0a0c37990ad0ac22fba604c6530d5e57fc5d9482b89160274b168c5f0722389c06780cd089652ac1aa8e5d0db60c9433f8691181244fc4159124981358b462f86bb1086454c415962a85b716bc07185d103d200cc01a8095013a0ccc2f4868d0cfa19dc168867105b63d346cd8e5d1812136c97384d50af204d40e54c09813a2ab41ef85591cbe58b47c68c0b1812545c5ef4f8d85be1ebc8a98e57228d397e670962c9cbb389c2248aac9b731b8c2a58d9da956389a6cdc67d072120ae72b92ef19c2213c379882a97eb2fd42ad861f17e536366b688aa9a5f30bc61884dd186d2ab6b1092e695572ab42ad8aaa81c717a407147cd8d5a3a7433f464b97a23f1c61c44a18d261acc8e488430ab2454cb22962a884300f403942198a0e04cc08b81770219077e68e8d391a6e34bc5e8853f0d9a1854a7f8d3a81c7077c12680530d1a08640718643013e155c20e81731cbd1056b0e8d710942192c32884151b1611ec6ce4415aa921aec76488450c2a1fd46c493d51b3508660ef824d234e077c126842104321c5c32485510d1a062c58e42198b9e172c0ef824d0726022c10c83df1f2e0e1c20e925b017602f499a8d8d064a089c6b68aa315764bbc42287cd08293636126913a882b2a4c54c861b0a8210521c4d63914fd08660ef8219076e581a10cc219064a0d442e781df072636341c483c118cb319469fd13f18dd319626084c50ab21bccb228c64898b40548a043c1a1fe4324127910a87130c942e7961d2bf63324126835101520c94029839307120f042ab8db918b61ad4422961d221d0e2662d86b5108a1a0c2e785cb0d1a00d401983a90712476416d955f0cfe35b42628ad715ce591429f8d3e9b1b086419285cf03be093421080530726497c6b68249006a0f042ab8097154209341248031064a497c6b688ab154613046c68db982ee49c26c6c35118ca187412380cb019e47742c181cb2296452487c4c65a24631926b6ce5d1fc24d6c85a42198432020c02981df049a0edc92d80b70b960eacad280a9220511ce241960c8433444410c829f2c1d0866054805303be093488891d9010601a474e85cf0b960e4c10c8472846707b4119447381521a34357867f08f21224239875199021306b188c7488e7552412687512bf612841968301027e13046b68d8d0d76363c42287f5100211ca6b6d11321aa093c882447382ca11ca260d0892126093c84a42198106014c034824d23b23a741e085cb07261a3426d85070d5e4e0433f803708f2130424482192a9212846b68d8d993e36347c686151989) (q (ReplayFast.packedGroup 6 0x2dd605d80cf168f11dc324494780623a7a005c7190662038c3468c0b00161bb40df85070e4e181c31f963f04b209541ff80af058a091a21cc387006d0ac632484510b222d6cacc400b82f606240e181bf0aae152c29b80e30662302c3128947181655243128d011816002c15887190c7a573c68142b1aa36141caa486250e32340c19a837b058a091c15884392ab62d4c55d8bcf03da4374379873288733c8c42687bd19e21632158cb5b2b322d1a005c62506e60ca4173951b00160aaeb0e8d2d1ae23522005c6250a0e146c155861d0c762dd467c95490c4a1dacaad8b5315762fdc0f690c721ae40f486c90a520ce1ccc158828108721024078819900151dae8e4855b16f650ca155c71906b61924228917708ee5084155451baa92189468042abaa92189467c8cff0556146caad876a9a0f0ff42d783870ba1340e3128d032c3a341c6cd4d038c4a340c67cc62516ea189467c8c809b372d6ca198cb49ae31894683cc811a0b13745ab94329a075524680d55f23e634ea67fccb516b61894a094cf9a6f633c62ad9580981b008401a94b096eb2dd465a4c0b859209e2310ca0902b7137450240e381c61c64346833102b6155437686d30ce618847a8951b181302a41b383fa8c43038c0ad8555030a18825a3cda71812579a0adc0e302b606345a34b098536092a4a3d61d2c7e251c696451baa922dd458492ef108a200434982871d922d5c5bd92ab2402146a604cb7d15ca07b45ff4b099612504a5e0ce8f164e156c4344b7596b6504a5a3c71906621a34376867307f617447cb881895bf480c9b5415b81c6071c0ad423d8c0a08f20adc0e30e320cc43468adf03221bb433a866b07f6056c28391db01f613520adc66b0cea056c5a2c15109a92b7e071818d0c4125be23b94368c434c9c028871906621a3437686d307f602bc31081fb013a546c40cc36701511886310835b03aa1ae41428819058206fc1b38329040a0b9c9004819806a00c436991dd243603343c1d335015104de1c683f681c7038c09b85550902061425e4137826e1a340e0818b22611896344943a83070a1c90041818622055418c4137826e060424484db0a961b4c5a380e30306174433685b10c4a1e0c2968e6f0af259023c1d589099d189633d809b0982366a0c1c5e90306249409b84890a961b4c346805103f64c9c0ed818b0dda18e432195590d5e12242a58083012e4c8c5774181826e152c369818301c61a343128783030210646f1805103f62064244896e95570a8c31b4a77a5de3dec421884f22a61efcabe8a76950f0cb45fa496f8a962b7a40cc6d30a4a14a40ed81d50d5e1334a308351064a426489e9121225e42ac804910d21e210c406d825a830312240c0478380a25562312c0e30bd2060c4928137168e020c2e885b10c4a1e0a0c0c54b0da614cc211818112b11e0e0ef86790a961e0c56f4625812e026c01b86790a9605c429785790c4a43dc09981ca8c4b19ec33c8507098e045c08641df83be2cca155d1090de6441a0b6c16d034a043209bc6250aae04dc5a3818301c617a4346896f05560b6c1ef842315560cd43208b4519e22f0467c8d0319fe14e434491e08c8344cc3ee42dbabfa0b6a155c96f00a207ec0ea81d90062025c2ab81e90556190420c8aab06a20f8c40c84db2c061a6a40cc1a70316072c40c86ec913f3bd4977481987f60574393469b898234b2155c55708460f7c98c918f019e033421682cf06aa47740e582ab26a6515c6b481210d3652fc16f8819186d1a6e3d787b70f72213c9778c3705671a6c7b542ab827e35a41928c6b113e44fc5ba910b2152401488d82b30556066c738496f80a207ec0ea81d9012e155c0f495492c3a35c44b78c0d066a2a1c20c8aab81524efa543d5491ae258744b78c0d066a155c21183df2632033c06682cf039635a45438c5b19912a1e1928a872bfe3322543cc0b2bed227e09f914302a6426a312c13700a2060caac4575ac3a340209bc13718bd0f0655581ed286a2cf209bc18d026e1a3407185d10ce6026c2d88b4701060f044ac845f0302063c2ba866d0cf2516460445758cf619e42c18c09036604321e0c66d0cf2108ca38918f28b2465209bc0e30ba20634339868d1bc616e407185e903062d1c2e885b1026e063433d86730cf21a342ba93bf0cda19e432486e507820d44ad283e3034e58140e543e3836a160c067835487830924336867b0cf206140bb83e309b6259c11184cf0ab2392c26a8d6902a2427483883c087c706140bb957f0072006c1fe82490f060f8c0679611044635a4192889f1ada2a1c19b862522490f8e1fe824907c62ab411243e3854a3a840db81a5065a141c1f147838ab2338464045759a7a15d2312d11d21fe35b41e090c90c0a0a243c145758c3a58d431280cf019a11341aa85748c4b187431b80cb0546160c2bad5490c4a556c5fb868910aa454c2ba951e8c4b08642bac62525cd04de07185d10b622d1c0c1868d0ce619ec336961d1a02155c4ba8083013600dc33c81370846463ca2c413792ea020cb0e8d01013600dc2ab895908be06040c7810d026e15d2680cd712a92557ca1e8cc898d74bbc42787bf18d6523c9808a7e98d72ca45938f4916493036b0e9637109e1efc1ae8aa3055e2cca605ca7d055e2c325a3c18301c6303258ec4c50ab258341ef913325de) (ReplayFast.packedGroup 6 0x1ce66a786418d9633145d88c9119561a241f28854887352cc1fe43c18872016c4b783c1253e120c25e810f023204743208739144a11cc2ac91c90d061b2c3e94a25924a1a341ef94b3006e16c42e8876b03d2289453b473992de10e402d800b0782120c25e811d02324a7c36989250e7252ccac48037163a16c441a473988e6156439c464192de10e402d800b0782120c25e811d0232043c94f89250d1a428c2ac8473296600dc2d885d10ed607a458e86411b7110e6640805b08720f04239855919c11f4e2eb8ffb0c3615049fd43c18fa60f02543c683153e2a7454b86152aa51f4e67086830fa62d6c6598ca32aa632c23e9ca8f0ab6321a262c61b0c2a337a21cc00b1e46213c3df892500b60ef41d580e30d1a0f7c044956307fa562406781830da6120c5f78247039a16c42e78c5f0fa6131474e81e70cfe0c0c21c8361049e40ea3e9ca871d1e1f4a547c6830c36561a543c6411d3a4c0c32048b58d56516a44fc1a72b4a072a42accc50c2a21543c694bb198110e687d90412179016e02d8c80882b446489586f32259077e8238dfb200905be6a38d790a8635620acc0890871016e4b780e30d1a1aec42287f503be016c0ac86d302de109c4ac817924e105be35d88450f621fd40ef805b02b221343de892512de038c20a8c2502de32da3b5c6d31a09105635d88450f62016c3fa81df082a05622c7ca8721fa411412a90c6882b12245568c2485b715642c6415992de038c0ac8429072610545b7415992de038ca5994990726434202dc1df0d7621343de85e9124a25bc07182db00b615648e490a3202a3fec0ac816f084e11442c5853f1936187c64e416f8ab20224a59816f08a2163a0b7c6d30d1a10ac86085cb1a0905668e4868302b2504c2c5861508a232746549507084d056629c853f1169016e0ac964502b21b4c16d81df001617a44928c7112de038c34683df29660fc444f842b0c7611bc4ac805b0ed60ac497484891e0e2ab40b7835128160a94068476b8d76213c3df85d1098a19e42d8962104921dac82a86f306ba2a1e543824f04b2410a543d03d04a242fa02dc6bb108a1ec4492805b03d212245568d7080b7340c97485d10cf216c4297803702fe016a44fc1df02b217a4a5983df25d21b4c16d800b124a31c4071868d0776172c2e7889f1a0a13123b5d0db20a6096488a44c58d7621144138351098a0c943b583370de630845888c1e913f1b4c68293210c830cdc587415985b6077c00585e912de038c0ac8429084e0e4c31d889f066a31943209603150d190635785072c4204d433e918d06250f065e08b2882b30b6c0ef800b18e225bc071868d07be52cc98c9499019e0334a55844b0b960d5436d86e502b24774084938118d50b6e00585e922821564071800b12de077c16d8489155a366c58f8a8f03da2e7a16dc6bb108a1fd43d885e905b60f7c21484270726114456f83c12282190416f86f30cba363a1e0c6bb109a1ef41e091c9214633d40f6858b0a7e2aa256fcbb927aa2eea154c3ff01522b7c31f41df8bd2077c5fa82a90bd2341a5fac00b055217a4a598cf1197e077a0acc19302b24c145fa4cbfab1232fc1ef8da69b731f4c53b8e8e9b4f1aec42787bf2c220d7c97a8a2496ef4c140c94b6f96de4f545bb4d9b973e3f1c6084d7195f252fc5874d49816a03041674d2d816e031c1674d018d1a191432186ed0da64cd471383a9085533e61888d69065931c663882a726361aea612cbb316662a8c0f68c2498e317a40058c7119f234b40718d010c8a4ee2680c00b19f2256c6968d010306146c4b780e3011252cc07393290da61a3432286430856430437685cf02f23524681852f269600da6a4c559228133e667c8d2d8016060c67885e90552077c683cce10ab25912682ce9d19fd340e0b895f89a030a441234cff89124bfa67cc00b030625bc07187330c8a109a298c3cd0a6133c6a5983f88307033c0c14cbf997e12245564cbf89122c72154cd3d055125be2aa855112de155c29b8c8117ef1a0cb0e8d051a9125be2a885570aaa152c29b82a98bd20aa22bac0b92b350aa62ba862519f2320467086f305511dae885904704b2432228dc0cb2445060e05e82ce8017071c38c833106b6038c346800b0aaa1bb43698183049a0b24605923304ea07dc054931d04964e34a44943f29564a2413d816723ba0ffc10286f10b0610fc74a92d301ee499a0c1c7190d1a0cc42aa86ed0da6070c0dc86070306146c1ff80ab015252ac399d4b3263102ae90180ab04a202ba28dc07b0da60b14795922701520814af1927326e649dc378842d08921c8c03280f701b2173c99286c9255e0aae0238cbe83071b4c339863f1ea2341c054836b15be0ffa005c7190662038c346800b03061bb436982ab059248cc13a80a9287e52240df9480855706fc0dc850705561c9c1ff86072c7e094405782b183ae0922155c6d30cd619d416682c5244e02a49398449099d060e005833101c6155c0e18183059207dc13a824b019e0a744b74183837e155c2a585370306189438c82ab2a92189428d82b12ab632d4b00873285633c8c42687bd05621874154c76b1a91060e0df800b02f606240dc837306d61a6c1ad89471e56141c15482e72156440483b818322410aa6731813d201242ac878910120ee448484c814105512dee0d581030279))) (q (ReplayFast.packedGroup 6 0x53ea0efc96909c622120bfc6af09a905262a581de81c721149e48b5680b758342998e6f035e0342005c05b0016038c0bf8149076e192c1fd8333076e15541e041498bd205fc02d833300161a341f1864b02920fec7a6414981c6002c02d833302fe0f8c32584d103ee07e40f485550d1a13d43208b8b090e12f425b811b07f61bb4321827524be05240d38f1a8293136c087830f0242052469d8f7b17a105266408f231ef621344f087730291192e2aa832d0236057425f4641924a016c071833307c613440fb800b02fe13d40fc81e90aaa121c25e84b7021e046c26d86410c963322320cc811ef627845c88bc920f22ed21f1c05b066605fc071855507560f8a27ac5552ada046cab743e38d1a173ca1782790dda1b4c1fe817282ff17a40bf4219a46e02a20bfc05b0666002c071817f065a08642ab84f507f60ccc2ab83e289eb1a346ed82788433002c0bf832d00b60ccc071868d09ea08640fb83fb1e9a1bb432182750496183e05d94448baf476c0c985cd8346477227ac00b02fe0cb402d8333049a038c371854b0aa217340fb875104c649742eb85070c7a1a6c27a45d7ac22389a2e6c333101513d6880913721e2413c8049145050a074c302883087c7173c1e041dfa4ea128401b417f9902077c2ab805b0666038c346817f07c610ac4ac84c129050f8e0ef85cf07c505fe2ab84f502fd0f8e2ab805b0666002c071868d04ee09e492f82c30872078c1f18dda882b389c05443e3864a1adc5bb41df80b6038c19981df043207dc0fc81e9001617342e783e303820ccc13a824b053a0a6c06780cb0176512492f8087046e11dc3209623082a12242eb927102e2559a2ebc4c10c960f7c35d8845104e2e84a3182d30cb630843078c1e882b316c26086bb1086454c71385831906105462f8ce12c56447c37990510bad1906260832516ee35a416882d923ba4bd42ac8ce12c4d0f8e199868d0c86584c3768d0107f611248f5421989a209dc04382790d1a172c3218c0d1d521bb20efc641001615442a586e3027e016c19980e3106a07dc6418c5f0ea249742e781df239e1abcb11867d07c658120efc00b01c60d4410c861d054e191467b8559223e1bcc0ef8414906b016c19980e3101710e43e9c5b1181919063208c828ea309d412580bb019e0a745a346418016154419284c10c811adea438d688c8304d42a88ce10ab215448c684d689a309dc13c85d1058616c4125443984ee09e4161824a80b717a402d417f8e2e3d3423686d32be6168a02dc17f0e2e016c26d896f01c6134421c8cc90d1a05fc4b787510c8210e60bf871700b6136c4b780e30872134623685a30ace57ca21cc00b00b610e4346817f12de136c40581871ea910e6005843902fe1c5c02d8cd5152e531c732955f0d0635443b387c303820d84af882af0d6d10e60bf871700b6136c4b7800b01c610e423691890b4652d42b38732887305fc02d84db12de002c3468439101613440c38f8089a3002c26887d315dd202e4058f4c89a32c4426286832c2e50ca21cc68d02fe25bc3a8817f00b6002c21c84d10fa72a1c97747518da63d340bc87398ace3c1a28dd50d17c614f45e944d1838257c221cc683199a2c4426294330a7614f466b417f82fe25bc02d8c8109b613041db8e2a82ff016c0bf961d1992557465b417f80b6136c4b7817f08723e943a844398d96002c3e9817f00b6136c4b784c109063e0408d843902ea14ca21cc3bd0756120c94f86d32b12172c297920b241e134441a8b7a82ff016c26d896f02fe38ac39c417f80b62c7421c87390dbe1b9402d896f02fe172c02d84db12de12048de8f5502320ef41d5800b00b6136c4b785cf124a2c7c28d8b6f0c9202c431b80c112ce0a84b19867103cd2dbe2ba8477079a02d45b7451b8a3635241e68b6f89ae20d409e4b1f819a060c58f8649269a468258fc0cd284905fe26d817f1ea92c76005805b12de038c39c8b1d09b6064caba84ad2c2250542c181b3232d2c761de83ab010a136c4929633006247740d581af09ad202e33a84b9260a0fea39ccd3d17ee1ce459843c18d1a202a02dc5e90d1a016c38b800b01c60f04236918323120ea4a5a8e99266a3d342b38179247d0f0602d83c1152e557c38b800b298e33247328683163a2fe48f94b1d9926330c656853d29fd19063208b3095bf120c299817f09790f06005805b0e2e531c1e08b311cca19066558c910a7a19021e0c00b00b61c5ca6383c1163a399456f8683098a585ca094b1da14615642398aef8d062cbc5938b2315de2cb2588c68316822cec5a18b3715df184caa943c180b61c5c00583c1298e3992055c3ff0156181a1e0c00b1902189459083c115bf1a4c3598a87909e1efc9808a86878313141e0941290ab11b48c143c198c6150c630405b8bd2002c1e0897500b625bc0718aef15be10a421580892966110c2379499090612f4788811910a92b7e56f8cc895df0f0402d8cc9076e2b7eaaf8a970d06324c8f98541196d2a5e3668cc6951f1b3c65643c18bd20f0253bc61b0c2a323a512c5390a82321a1e0c05b12de002c07183c1076e10a421580892966110c2379499090612f4788811902360cb442a802700d234b40fd8d8c90ab1a3401b85b10ba21dac322863b05622bba1e0c6cb00160f043e9cb312ab631bc65a8aa11762324434485412b2d) (q (ReplayFast.packedGroup 6 0x4445ff4d758cc2199c0d481a509a511862b68460946f35d42718a36947b13742708a3ca113043c37386e92ad941e633086672171256e025895aa0ef1a74a3e50718d1e0ccc8db506783de47ba82ac38d0a4a4c62829c1f31b71196632c8f16a0a319fc2f391d120a129360108a4ca0a30a7c18282209ff73fec7aa504f83e236e2823c553076e12da4b4c44d12d1411635385810e0d1b0e244813686d31b0c1b4504383aa3a4a15bcef504620ada820c481171940f634786d30a8e1bb2809c55b202540ee375827498e3155463850158f060e1c0544bdd89ba2f7241cc53b08f616a41cc93df07ca20e2807c8b70a9a13a47fdc057096d38e62368e389fc310fca0f4fa5853a092a7c6c70f12ce1c1a7bdc37f03a610fc4034a6195d629ec0f98a609ed707b40f78c0495ef2bdc5cc81ed162d2bde0f881ef15ed25c630289709deb00fc77a4f4d807e01ca7a0c22704460c0c8e84f2f805e0f0a78dc449268d3c1e0ee82f0856f4ce415b4ef98bbe19fa77ac23100e13aa675487409d930a2c3e44ea98eee139274fc03b00e53a6622195608a5b0f7c2964e8f803e3a3a101c059006e0eac1014e8f80660f0a738c7810e9d39be19991169b57077414c82209b3f0694ab54d7b9b3e35ec26e8daa8ff3004400b87f89cbf4dfc92e85d09cbb0e1cac44e2baa16189a6fbc06100c60bda6f1c2a1044d376e2a393fe9b7336e432793869b7354f435a4da781b64e0c03a4d9b8d124cea6c7c42f08a9080e02c82029af31534238871728352d9e34292690c9e1934a5146f58d2a187c37a438f8cf214bc299838f2b11274e22483f693a32d9c4e984dd13a12df65b68b7d09be27625b3c4e309c22d9a638c487096d1e7e2d487990f3e31c42e14d7188d23c0c49f8ead013a0ccc1d8827903ae00da6b1d18f099d356602c81589aa315dcb224d4984fe50226a3cdaf0c2e358a696c239099d341e0d392249a0b017c9c24d03a3a20892680c087010609cc44e4cf7833e4ef24dac43d1b2d26be2188d96934f021c14c80d0934b10dc4c5c385079525f62058df68ebf00f43af436386da0d8c376495d833e04ba4adc37f093e0e7248cc54727ed245687882ed2241242e19a8f2e9123036c03a42db8f7a0b6a43fc5d1112121be2a086172a55218e29f942286c31a8449c8361129e138c26e886310fe1a9c437487f92ba46f443f486f92720d844a784e309ba136c357920f0ab221bca90890d237a21da437c9a5237a22621b0c3610d42253a1b0c86306c221bc489887e90df218c1b089190ab2019ca08895a86c3246449c8361121625f42ac806710de504448a497d9116156c9ce490b90c6244a1b0c54b123224e41b0853f0a8225f4357890b121a36ec484497d923224e41b0853f0ab2523c353920f12ea13ac4c9486f80ce1a9ca08897486c31a4449c86b3109e1efc1b0884d0f7a164406f805d06be0a040d084330cde1564437852d019200a49d1840107f1257e2a087669233218c49086af0d4e1a44359884322a6240474b895491eb10fc0e788068df3155408d86f891e3507444848dd8aaa46a2431c6a111ba218c47c86a10d5e246c16989390d4e26d436580c9018a25cc2758dbb241e403c4c18583021e15045fa83b31356185c8c8486391ba1a9c35586af0cde24e406480c510c623c44d7891912da1b2c2758dbb241e25f42c1854117ea151c1d989a70c2e5722478c66f0d5e1aac35388dd10c61a44478890905a623d44af93a90aa6043c25b84db25b1257e46e86a10d5e1aac3538863291a23c44ba89390cc24acc06480b708ee257c2a0954f11960cbc38c94370dda18742a38869122b156c4b248f58d4e23c4350866111ea00a400d800b078523d61c992b3076e154c4b593090c32438c46548f18d4e1abc06480c509d636ec907900f0b06043c5fa8393076623c416991cb299123c6485941d1229218e49c80c9018a23d443184ef241e160c5fa839311c636ec1d988e5283a23c2431c8db10ea138c8b888e309d636ec90788e50ab21504431480f8a7e137440748dd81921a9c06288dd241e33dc2c148dd8d42253c46e893909b61abc4c58909121a13e429f94ed10ed262e34884db12721acc42286a1291a1a9c35582d3131633dc49986cf1a0213e44b1800b08f6519c4b54d01908a1fd468089932b062262680c5392b9933de19886612566152c78a498b89b61acc42287b1131625b427c947b112533d6353806719bf122466f4ce189d6268a66fc57709b1335e034806719ab19ec3368314999b13dc9074cbf8c22205c413907f18e330340f4823704e131ae9d685d098cb10c499f433f83320cfa630c09d2799309630895e4983f1554ad34c0d8c22568a5fcc6d12ac92fde30892f6808b035c02247398a8a1ce254bc6cb152d2fd62a38fa497df1a24a484bd3871a4fa2107c063041d0f8604083e084771b3c11d4bc18d0a4f6a5ddc06124c9204e198881296ef018493f48078bb2201c9a44b6f808201ca5a3c68525c92c7e29e872c963b3d5c3764b1181d24b7a577cef50d692a1e3198ef892df0fc429645718ae238824b4c297243d259e1a4834701a120d627c815e906351a468c480ba0ee40240a090988ee70254a2347518106022421446b7810a0224299464b82721352320c67d1ed91346ab8952c87c714ec2a1897880b7152c02d43c18a76) (ReplayFast.packedGroup 6 0xcb488891131eae19147a980dd00be03b4012802b0dce198437482cb0586050473b81030ac6069474d842d2c22094e2cb8eff0326099c784835503eb1f947a14133834a4b12098c1310cd2199c0b64131826603b43469357025604c4161802500563c0c1298f73085a04fc019801f0d1e07d47678e431cd200f4039873b0e8a494c3c293bb08aa3b4c2008449078e3b2c2018ec483eb03b4346812b02620b0c012802b1e06094c7b9813f222600cc00f80310d1e1c74056c1f5078a10b4346868b054e18f42fe8257015a1cec7a640ad8d161a342fe842d24a61f1c1ca85d30cca1984a8482e7024e02b40cf819d0c564854346868b1a662aec0f88bce872b174c7c48e751f31095e2e9825683eb04ac01f842d01da00cc00f80310d1a1a3c16182a7049a01cc39d873d0e8a494c91d878508aa10041e3863d0be2088c0fa8e8d1cfe39b42ec825683eb07d477593bb08063bf42248ef283eb1db401f805f0d1e08b40e781f51d0a3de41cc839511621c82742d3bb26923e247d7840308923e8a38ec12b007e03b409882c3004a00ac78182531ee604fc019801f00623a1488b873b24a644647c793bb1f5211242f88f9d044602041c2871d1ded4466216868d0d161a3c1e28f7f0bfa174c73a8f8ea22f3d340954f7381ba05747a94253804a00ac330866704a604cc26c4131827e444c095868d26ae03b41648ed1007e4454173813102be3a2470b812723321d0403980dd0c8a3e9a70bc2e7015a028c0ce8e171ee60bf477d51158d164fc2889c6610cce0b2426d8115222204cc26a51118d160cb47284def81ba37ba885c1151ca1391e77d81151c8d396e08a8e5a825704ac3228df482570b2400f8495221204c401980310d1a1984334868f058604ac1e285f107b2088c6fc831502ae442a095c2c9058637a424a9109026200c433086690c7a380421a812b0be2088c18a910f82ba055c886cdf9221704546e3412b892a44240988dcb05ce04fc076868d0d1617f42e98ded06fe0f4c3ec91990255442634583251bc1441e98a8454a20b1a34374868f04ee4404a805103a4be497413b44958d161252880c03500464a0287fc289233d43f68bc8b7721f700541e550f9972e2c540f98c4e9e4f11ec7938518a1c7160c29880d0a1bb0cdc60950db94d2293c55750d98c2e2d22290c41b0a423c6a86bc6110c32235286ac01d005a08044bb49a18a7e4aaa473c8ed11ce14e447088ee933323844cb89a10a7226624cbc553076e1d424c4c5510c0125ee367893692f326244bd853912f1262629e8541132d239e476853d11cd25de04180871a490f8e1f189890a7a25da868c3b3218514c636980c3017e02240428530a1831a149864fbb8aa22f7a7dcc74b251e26927dacfb921823ed41278fbaa183094412a8fdea15b030405f88f3069d3fe62e983d29fbb12cc1e24fb99f723f7412c8ff8a15715541988bf8a153154c1db93ad1ea141ee5fb9213103e194c83d5095aa4e2fda849c6d7209d18063688600a1131b4c6544ea98aee2142745c39917ed2ace5598bea9cfb457c2e24bdf89e2390255bc6e9010e020c13a88f295670e645ef425784ae39fc73e80dd1ce91a0640b8e8b0cb6171222dc6171b710b7606e80db1e69045608a84db0d01095e74286451ce5071676786451d6d04560e2813504ae07140a88de1007a06940339089027e043c55b82dd1ea6037408a8f472152116a16ec1c502a2378455b81a500ce422426d9095019e0b7408a80db1d5104560e281511bc200f409f875f00e60054078873d0e823a6c3ba92110eee05dc1ce83a1022a139c70e861720a61f7a16ec68d0d161a3c7a383d726a6345416e8ab2956f07140a88de1007a06940339089027e043c24f90ad08b73d1c55b8f5301ba01cc3a2878508b210b422c845b086610bc20090ab1eb92ade7a384db0d161a3c84a83d7019e4d4c55b82dd212542b60a88f47034a019c26d868d0d161a3c26e90a91ea642541eb80cf26a650c455d82dd83e20b72854c13302a2378409f80dd0b1201cc7ae873b245e3d2c4d28f4f215242b2844c1c103893aa63228f209c571a5c93094be9aeb29cc5fd81ef160935c6a9994d716f12ffe2e28b118cb60b7a4e3cea900e51a06330866709a907160e2868109c2138c0a3868b0d1e378419681c7192d1a060a3868117fe1a3c3458c9e8d031a2c0e38495865a37820e2c1c50d16283a16ec68d0d1e3d1c75d81fd26ae01641008035078e35c41e241c593be07143478a04838b28046ba81c5092a127c16e85f11479071626d908920f22c4424e8d750d0207144e381f1294a291a0e2c4db211241e40e2827b093e2f0424a8d7505ba1a4c2ac868b038e1664196921310d23d4c7a584311c560f426bac68d14152f063308667099d0cf619e89a488c3186482941c59aea07142304b118dce37fc40d8e41054635d458842dd8b4e1a5435a8bc1108a0b7440b85c488c31b9c370846101a142fe91787caa17b10741e350a98892107485450b981b2269420485f2a15b1ba437381930a5258ba855cf4f21531b9c34686e90d1e0e1c9a383c70a524ad2852c5a724f9428e06e8b6e9e1f18448c94db58d163c3c7758f7d1ef23e2430285d91b694276543881a95df1a5c577509b8afe388284ad0790cc2199c69650938d1a1a2c3478d27286234525ffc68b09be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26948154e3fa04208c406f828324be0ae4127901e9c774edc815844b0f4240ca71bd1e71f6608c4719c03f1c2138c61b290229c5b069c9f64e1786e6408a708c0dd00e9379e5b7901d03aa037c419928f0efa10fc03287a10ba6497c92a901f053e495c812819d202e08943d4c30120451e8621f83d08673181413e807f22ae093c3d092a50f121ea499290ff06720aea6e0d4192035330e144932c871b0a4498e901d0cf219bc1c680cd0896112481990290bce40c471085d906aa40943798cc2871b0e3424493189b1f112482a4d3f85fa408a683c07f26f92df61178fb296df25f47d94b638bb210fc94792b913a30f4c00b934892fb037c146822f1fc122c620b8e9890c3065443090250332067480c90170a5247f2430c1951c12381c380836306a920ae218882b10661f1c94787eb07a656ec1be84012b1120ae224808900d2065414180df086218ac377882b07a64a3c3f795bb08b210042c29589241600cc80c8199032e409480b829f061203449f381c9027920ae0ca8e091c0e0df4ac4918f0a9214a480c8199032e409480b829f06c60c241ab4807a0461f9e0ca85d502a2040c80c8199204a0d9c8bd91f480d710fc2ec81d300fe0a34031880707a608bc3ea87db251e408490487e705ce01ac94b8151105501ae03593b301da1752415cb7b2032066481280e72bae02423f6c5d906fe10fc1e945e18666090a2eec5e10bb91d5e38580d1150e053c71041c58d9a07123a7c6190c2e2d8a38ec4e109c635ca2bccc69066e30722aecd3f199110368a88c5687d715e41334395886637ba1a9c35304aa093c81c4353a06a0944843431593a22df2133c54b105507d63859044838b1b3c65441658aae108a099c0dd10c2094a056c2c9015a125488780ad1bc1045e8858f56815b04cc34582c9065a05440ab813f022e02b471d817702ca38fa056c1330d160b24196815102ba0c94173813f022e099c056803f00be045478c8e8900fe07440778e17024e1da4390837d0d1a1a3c04c809d078e3e0c1bf8f928267045c13382cb05860b240c281332222071473b817723ca3a6a0e2cf090106017c0338563034a10b4b08846502ee42747a98e9b06aa037407881f4826704fc08b818504ce020c05682cb05860b241268f0903a239440bb81b71d3604540788f5702a604cc7a193c706a63702099ce771d363c243308669069e0d5417383150dde1d5c03493290ede2a1c2168e210efa3d8422490ff1e9d045e16481171c3a0e540ae81331c0e045471841338d164c1208bc71d022e037437480ad007e1a2c164824d027e0cb41ca808d0e964a3c9608075045a3b8c31e91031ec2174c7a5843507a1045e34582c9022e04fc19686451ea5045e1268116826311043e441178fbe1572056c13301ba045c098826322021a3493d82c3059202b41ca813f038a0fac7118b6f0e8a1e1422a842d086610c471993b5243d0fae08b813104c6440409980ad05920e540e2813f01ba1a3402c820103aa384431e8e37086a115471287ef0bb24a3c96093510fad0716346868f08020714189c059078d071609f80dd1c462dbc39d863d245e38dc21a8d971c4902b609981170262098c880868d24f602b416582c3059209343f683130826071434583ea86270374345868f081a180c09f874f065a476c18947ed81ba1a34345868f00b20f1c200840d0c0604fc3a7832d20160c4e88887850282115473b842d0ac504ce08b813104c64404056868d0d1e0b2412681330626441402c83c7080211a4716876d81aa103238ec24d0fbd0c4e08b855d059202b40988133049a0354189840c82671a2c347813f065a476c8888f53028e05047ab81331ced0c4e08b83130abb191471643958d160cb470e43138802045c098826322021a2c164824d06260e5420587df027e0fae1968f46872b0714345832d1e9d0c4e34594a70fbe04fc1968f528263045c164824d026238320e2c13f0fbd05b63459478822f18f40e2826f1d8e10c418982671d660b0c76b816d04ae3b2c3028385022e10041ca8454822f1a3434783bf022e0f642f88177030a3b441118e911c86051c757803d01e201cc9d9873c84af014c346868f04ad05b613782671d663b5c14481c51d8e10c4228831300fe020c16182c91d8a01041bf83eb1d9605b401480c91d5a0fe20b6c16d0892487a1f5c40304a618141cac7ed26c20faa0b6c6610dc21c0c769816d1a0e3b020b6c05f0d1606843e4873b02d9071613782a703890c4e13782a701ba0712098c1310fbd095e1c390bc82631a2c09842538806363a0b6c073026304fca3c412b808225f208bc68d0d1e00842ae40ad8d160b24056812b022e0cb2095c0ad025604c406a81851c3904c6012802b02623c0c056812b0d1a4d5c75d803f05960b241268117085a06140e58e1d0b0a11940468f531bce1d3a098c12b0d1a4d5c75d803f015a03ec73b8025005600c4330866905860934066922d030a0c4c7a18e1d044203540468ee30e9608b417692b927f902b6012802b0cd2199c16582c3015a05b406840ad84a6095c09582c90d1604c4196868d26ae3aec88986451ea603740768033003e00c434782c30159094e08181a5004a00ac781842d05921a2c098832d1d3604ac8898f570c8a3d4c06e805f01da1b9c33086e905960b0c12981ca84af04ac164868b0262) (q (ReplayFast.packedGroup 6 0x5ac3bf924b263e0f9c9e3843d049a40c40ff84cd19dd0e7e11d83f920660a8480e829720420bc47d9806321fe0ba4081901900fa14241cf873d264a10dc218902b205a22448ba9054873f142411d83f920660a5c151829d204a407c00f9021054240745be827303a60bc47d980cf006600c49528775278e090412681ff263216e42e7902b204e0e141f28041073d15960b584370ac90fe6174823b0206406403e82f107f2408414985dd20524074031843f264a441474445dd8206406411d83f920420a4480f8293203a074c17480cf05e203b401992a5246a09040b586050acb142498c902a87f30fe480e9023020a041c01883011df208921fccb7d213a43fc17480630206406403e82f1252e2d8c81442e98476033c05d810320320bc4012802b0146066c0cc9031204a347c916829f20663ecc810901d045e3f84814423ba0520fe4819823b0056009415f82e901a21e2480e82f101a60cfe7f08fb2847708ec8128789067e40721fcc0330206041408382e90056009415f80d11c12381c3c4901d0bba445c069823b204a018c80c807d05e217fc380903103360f9c3bc856507f240aa2ffc2bf06b20bfc81145658336145455586ef0ac90ba611d90250f124074174833f96fa408c6e9902085d340a419f902d0f12407417790fb203e10b40318103203201f417882e92066113422590312056066c94c42e983a610b4081901905e24d242ec878f1a0e4cbc0cd82e920620e1423ec44920550cfe17790fb203e10b405e823b204a1e2480e810320320bc401585ff088a40a481990310bb2066c68342efa20a40b47468fb285d31f5c7d9423b8206406407687e9223e492c11d844d08964484818423b8fd2041c0828e091c0e177488f924b020640640cc80ed0066448c11d902b231e14240b5423b8fd2448c85e8103203201f417881990f1240740318105020e00ac01282bf01a2445c97c931f223e3ad492580ed006238247028e07049618dc80f86ef0dfa074c19f93c70cfe11f40b582ef05d2169430a823aa247040c80c8033020e447c92580ed20620fe4890d33d20550fe698c83f90a9214ba88bd121222e40c2890ce091c0e40a4218902d224210dc815512188de4c4c266867ea23f1fa485e8103203206643c4901d00c601f417883e71d321fa40819019033201f41788789203a018c85e83e70056009415f842d2237479c0685117887a40a285ec02500560afc069910501a2111c81647e9820640643c4901d004a00ac15f9033222e034c88280d1205a11142219029206240ac28a9243217a1fa288bd033020640640cc8789203a018c03e82f1213a4a5c947924120511e263d487889df3381c70486ab1df11e26018822085e3445c13d80310442445c1789033051e1e2288cc12f23362692178d11704f600c41785117a03a0a1480f827b21f700c412543958b120e527c1c605203d3dce21a828f252d3b5681281a12062039c812819d202e066480c8103057e05441b981cb0ace4772448c22f11211f9e3f3901d0c8a38c65be90208fcf01041bf843f0ba60f4c9978745251e019426d86452042036c1188073203647e49278301204a36ac3f38e85203d1f8e21f87e30342067c8129017052a38c47b985d31da93dce14a843f1ee63b5688282bf1c12381c9f68153205e162476a4f738bb24074184940c8fc7441421f8065051201fc1f387c90eb6466439d932f1f061f8c2ec901d24ba503480d82e7007e01d47b9901721f625723f1c07f051210fc03291050fc53e0e03291050eb64cbc7c15113a4be088c80f81cd047b0a2411e5111a4be40725bbcb770795443e9049336a20b03747d942bf857e40a282ac041204d0afe15f91049dab3b541e842bfa0aa40b421882bf203a068c0d38fb32032409406e825aa0ab3ecc82a910b8c7640ca746c0db1d1944060f2824aa1ff036c7d94f4d81b63bd215fc1a5057d1e2669f9024857f0afc81990170f123eca15fd10103aa07747a6863d04e7407c80d902104e60afa7a6cfb321fe405c06590552066408c7a68301283143fe065910b05ce3ecc82a90331e9a068c0d49255230e40c42e9902912ba10f487f510b819608840ea8fb320aa3d348195105834a405a880c0cb05e13d3680d82311e9943fe3b8932f07a142f63bc87d8a0ab42740d281a3034e405c80c90250f12407482a825aa13b10fc814478980c21e2482ac0db01ba3a248104789834e409414781a920621bcc22081a3203201f40ca80cb07ce1d6c75a87890c56174c113925f05ce0cfc80f50398022407c1e985d324bd40d66d5807f203d3ebe17382209f3b03746824f9981ce40827c1c5d3274d3dce149925d044e39fc80d4f4d8c7a408210bc19d00c20bb43c5929724d64ae400982168f170034007878a9e330a7c5b7901c9e1309ec1498295203a40940e982ed042e48643fe4f0784e6093c1188a509daf405c18490249da709f412782b89d3310c48144837827a405a15bc27d049e20dc15b4e3b9c763eca6ebcdd720453a46811924f20353a3632290209d1319148164e8580fe0a1c94b4e7f845a408c180901c9cef20948b24e51833a408c18090169c7f09ec13e827f0506407c80e8f07206538ee81080df046200fc03a873b245e38ec80e897d1ca138ee81080df046200fc03a87430f5a1cec9178e3b0ba638fc728d0330896) (ReplayFast.packedGroup 6 0x34c15f82fd0e620adc80f4297807e034c03a827384623e6211dc2e70279085e21f828321fe085c80f807f047240745be8fe08473493ca0590250602405c8fc819d21f9085e14190ff042e497c5be901c842f3f848884215810240aa0b1c155027a130c26490ae82170a842f1930a820f017c39893e5203e406c03f8287007e4942081c107203e040c81441078876497c91785d30bba40a2081c29f070a48bc3cb843b0c0a040c8ab901b1ff24952081c43b070a48bc8108ff9053e1e5c889824d1c2503ae17c9022814300cc814810720320284216843d086e40c481585292631028610b80eb02c640cc17480a120620854085901d2052040c80b806105e2009401589691f66408450382390fb64cbc904874507ce049403b4239a052058c81980a12062085c7d98103202e0bc403080eb042a0ba4503844d020e406401989a5079640ac1bf852907ee409c20d8860842f058c819810b203a02848188025005625a47184163847203ac0509031004a058c8108103202e042c80e821505e240a42ec8217204a00ac90f836b1f6611240c19241045a40ac3ed901b0efa098c7c18626847303ac05090312052042c80e821505e20cfa0b1d02902164074050903101d6009401582391f6625f481640eb821640748148103202e0bc40b180eb047640cc2ec8217204a0a5414d9021203e2df478c92a3205a1e3c99792430fda40ac8ba902681d7033c085901d014240c48148103202e03b4051910521fe40b481080eb052e0a440979033203e1dbc2ec910e8477042c80e8103202e0bc407682a3053a409480f819d05da383a0b1c10b203a028481881072032040c80b82f101da14a48158081047609cc81982a3204a06740b142738476041c80c80a1206214a48158509021640748148103202e0bc42ec821707da4094302829b203d08ee06780a12062040c80b80ed0146441487f902d204203ac14b8291025e40cc80f876926c209ca085c23b020e406408581091df109ce08390192052142429487f1205508ee11d8293204243fc0819017053e40940ce8299203e01fc139423b820e40640858033003e009401580311c12381c11082230bbe1f3210ac02500560afc069910501a2111481640a18062028480e8215053e3ebc050901d042a0a7c0819017033e0bc4076823b24d601fc98e901e847700c411d421581424074018821505de43fc8108293047708ec19dc5d304450bbe81282ef205203b40819017042a25743b8932f24de028480e819f020e4064084806105e200c49358e850022407c1e982990ba63db411442efa05203b40819017042a25743b8932f24de028480e819f00c20bc4177926b1d0a40e2177c1072032042c7048e0721fe40841498f410ba608ea10ac0a1203a0b9c0818559020e40640858031273e0892050c215204240a41fc90330bb20cec0819017033e0bc415f82ef01421e2c10b82e70ef10bbe10a902120520fe481985d90676040c80b82bf0aca0bbc11d433b8206405c0768291052a407c81282ed067625722b2d02907f240cc2ec82152042040c80b819f05e203b415f8e091c0e085c8bc9025204604fc1b293ec87f308548108103202e067c17880ed057e0a5c85e82e924d60bbe173877a85d300c403f824b203d08567d990ff0206405c0cf902905e200c411782150bb240cc174807f1f4a407a174c103202e0bc40cf902301da45e4935813f23f20b9c176902506ce4d0a10acea70ff20f4a083c10705d240cc012802b057e0a5c85e928705d240cc0819017032e01f4814806105e210b4225875b20564cbc4c54107a042040c80b8215203a0bbc81182ed204a0b9c08382bf23010bbe81081072052009401582bf05de408487f85fe85df10b4218911a820f43fc1749033042a40740819017032e40a417880ed0066033c151829d204a407c17681070aca17fa174c215203a040c80b819720520bc42ec843f05d21bf481090ff05de3ecc17683f920491bf61749029042a40742ec8103202e0a44784901e85d340a410a901d0bb2040c80b82bf05d21bf487f823b20421dee17687799bae409237ed029087e085480e85d90206405c0cb807d00c20bc497c875b24124cbc37e902116fa274237ec103202e085480e82ef20460bb48129029087e065c178807d00c24be43be82e90bb20afc9d842ef8dfa40a2174d029087e085480e85d90206405c0cb807d05e203b4173926b047740a4081901701da009401582bf01a64414068902d088a110c81887e12055085601882e9042a43fc9f09020842b05841748215006208ec2ff4215a052040c018843f20660a8410a822885d30bbc2e985e305d240a481986fd887e17fe081901700fa065c07682f124d50ba68149033087e040c80b819700fa018417880ed006600c417382e9204243fc11093250eb6033c91a932f02d6142498c902b0bbb0e141e943f9852a0a6c810901f21fe08bc68340eb8206405c012802b057e36f4075902526520bb480e439f873e01d21f3c22f11220e7e00382108677486499b42e9852600c47d7427385e203b4018926b04770b9c112421585b25142083c77f042a4c7c3bd92b903a60bb49e38211055e0cea081d02904760fe481982a1203a0a7480f81d305e2007c14b902116fa018c08190190546409487f810505d201f408380ed006238247038273073e))) (q (ReplayFast.packedGroup 6 0x38441f380091c7a1e3a083c0a1057e041c3d4813c820f40a409a813f204201ac06980bb1f66041c39d8ef51b81041e09a813f204201ac06980bb1f6648bc8119419203608c477a81070ba60f4421f85e3206501ae035902882c70104708413381420afc09f813d05f6408a081c2e701420afc09f8125106d02962ec910a80d7040c816806b014a407413f8fb3045e43fc7f0910a820701ac052901d04fe3ecc11790ff057e25f411d84312066040c80f8087053a0344033901702c621b40964103814a40747d9806b045e09fc21890ff0e5e174c4be90330476040c81282a30266058c80b8e0b010a40640cd9031039b1c0455541639c12381c0cb90190c7205e49e24133814a407403f84311f6601ac13f822f21fe04b602f8a068207029480e81d300fe10c47d9806b04fe08bc87f805f140e10c47d9806b014a407413f822f020608443c7923b0e7622440048e3c8207067413240a580d643fc7d9805f014a09ec1508299053e40cc80f902500fe040c8168435205204b480d81d51bce04cc2e9862b0c4e1bcc3029031205620bc4159293204d04ce7d9806b21fe029413d82a120660a6480f8103205a40a4096901b054e10d403f82bf204608e40ae93f30c92167c0e54103814a0a6480f82a1206601ac87f8fb3020604b480d813320460f6c1eb9029205e409c3f38216826709ec15090330532407c14f90250266033c87f8fb301420afc0b181cd0e761e9c03b82bd027e408c1ad92c501f247e20e6c07f21fe3ecc02f82bf0f2e1f043e387c90c5206840cc86ef206240642cc85830482482c28480170fe640aa0b1c2a1213a40ca099cfb321fe01fc02f80a10c0a40ac4589027008201d439d902301f2405c0ce909d0f9104b601f823100ea1d0c3d68ed2820740a4081812d116240aa096c0a50532407c1509033020610fc14f902500d643fc7d9805f025a0ce480d412d83aa20ba081cfb30206029414c901f00d60a9c096940b1e0e406a096cfb3204e010408180a5054240cc21f8299203e01fc14f902504f6033c035812d0462406c81182170d8a16740ae93ab08ed04b687f8fb31ca23412081c0a5054240cc21f8299203e01fc14f902504f601ac87f8fb30ba6177c10d812d205622c4813804106fe040c743412da066407c03f8605070a2ae4081c5d3087e43fc7d9805f01420afc7048e070462406c811882f204e1f9c1e9902f251e058c94b819d202d0296034806b21fe3ecc02f82bf014a40b4926902b010240a40818437070a08c431d901b204640cc92a924f28320c0414185d3204a405c0ce9290820702948168069057e040c8188445134e034480f863b2066181445d4103886e0204052902d00d643fc7d9863b20660a0c08192951a0a174c01f92552035040e7d980a1057e04b40d0819f204a405c081813d0e76042e09f8076814b01ac7d982bf1c12381c81484310216174c2f185e50bbe40cc1418133039a08c480d90231bce493ca0c83010c56409417c90170de619fc0ce9031014a40ac224852524e5073687f8fb31c2200e40048041007e1f5c813901b0fb6173c0ea87ad269e07fa099c73b245e1e82085d02900d60afc11182e9261501ae035902081d70104099406b8c8a03ac81481cd1f660afc8169105086201ac81593b7251e1fbc085901f010e4ca480e863d08aa40cc902828d08364c44116901a821740a40e68fb3205a01ac81593b70fb6482411e810b203a0a1499b8263014a09961738807202d042e035902b01d60afc085423d80d640ac814902d01d60afc11e901d02170a4c985810b265217c44b89032847b07347d993b70faa4a940e98285014a18f481190331daa08f414a8e5284c710c47d9910500be408c1b290251daa0bb474292b9266d01ae07582bf01124ca480e902d20523ecc31e9033051a106c116901b00d60b244cd91ac80d73ecc31e9033205a0a3420d822d2036190c7048e0704c6407c3f1903100d61bb413681fd23c6173c215958880d73ecc146841b045a406c131901f0fc640c48118431220a073415f8521204e0dfc73a806b027e47e42c981ca84c70a449af40eba05207347d98e091c0e10b413286eb067e0fe431e8645206640b4131901d26fe440c1cf85e50be217a41b7902b089240c43f1901f071a03ac33f436f9f6644149db928f0fde094c22a9027080215541df4263849a10b47d9828d083608b480d8263203e1f8c0e9836e88373ecc8828fe087f30b2419f439f9b56398c13b433f9c2e060a132d0291c12381c132833f0305099612681cd085a3ecc7048e070c7a1914819902d0c861bb4132826d203e406c0e887e306df330c818860508f90cfe1b79022839b18f481981cd203a1764814433d8b1237ac70842f1867a01d20e6ce890ba6497c80f82bf0c7a40cc1448293261640a47d9842d220a1f8c818844920560e1430281cd03060ccc88141cd9f66497480d803f0526088c0e6940d00be382470382c905e239fc80b90230e563d04293901885e32ae453c8a5f0bee4912177c43110ad08ee814901d04fe0194882842d16de40cc225844d205640c404083852456028415f819f202e3ecc4d287db265e48243a28077073e04fc11d42e9854e075471d901a825b067c0d08ed6820f028408380f9202d041e39d82e9204a494c0ce812d01a602ec0838e9923cd0ba605d92552036) (q (ReplayFast.packedGroup 6 0x1786350857727fe50a49f792f28a03140436342a38e1e0a8a2eec62d27c517060eb8fa48b3f15ec710459585924cc460545938aaa430a2b2c34506f514ae19887192079149e1998f9a8a4b18744344523a81e5414980452186663e7a27dc21d03cd13262a194f888fb1aac98744558d0650ca21dc447001d106e3538efe842b1a3c10a43f986964d02083c32f0e32041a1f3c6110c322d0a1eac6850d0e34521e8c5f700150f3e2a984b687731674408435380ae3f7214cc29906a640da1cfc0e703950e3626a80fb2bdd0e2e36990cc86df0a7c11442a385461c1a0a6c4811eaa12dc02b83c300660e2c1c384cf09aa06cc0a68a5d027a399c0549302867f1a5c8ff430383e20c0a19dc43108a90ce6023839d1ce2023a181c6890ec61b643cc87b706050c2e30c81f3102e1ec4181cb110b850bee29f94c285f314fc34487f685df0c7c27d926c85d3413c54842bf92ce07d454342b78bc6378a151c70f06f625a4382419f8892067a14cc08b06a6421412c9090852f2f0c1cc8bc4851b2164383427381e21d7a134ce11086221c2132c05525f9098e39686550b81096e38887548487185c3098db084830cbc81e423d89f2135211dc6a72b6d08e62c687ff0a31088626e952a8437205c3d892fb0b85085e38b915a842b1c5c7d642138c2e18446a6421187324f7a107c3b92741077632a916083a710ac213819f870e4c620b1c4430832389a09bca3d146d04ce04484492439049e405812720ba051c7e74127828a050c7e2410b945628b426e8a30820f0b241bd410389061a4c7c084bd09b60e4c84a40a78902411a052c7b32a8d02861c994f080e312e41ea93d680d70e9c9eb40178cf619b41884013886606843e4400f854648a2006c6bd059d002620e9542800f27b4508833713fd001602981588007000c03580e71c7e4082001c003205201ac21891e68007004c003901d000634fc0358fb323da09cc80d4003800e40740098003027e408c17e88528007058c3a187ad0e7648bc0098007203a02948108003060a0c2c81480052036002480f81dd0486178413c400980d6034c769400580d6479c05d80b7016a02847048e0703aa041c813833b05dd000e03580030012405c0cb90190026001c80e80a52042034c05d8fb3057e001480f82b71d2100160e1914e8007004c003901d0006002480b806b01a63ecc02f9251000a00fc5dd901b05ce04da001c009202e01ac06980bb1f66028415f8e091c0e020403e80a700060034815901900e21cec8ee92530a46049c1b188b8800f004c81183671f660afc003901b039e01ac06980bb0026005c099873b24760844173800f014a408415b901f0426002480b810b229e083c0cb9018801f001c80d81cf002e04cc39d923b0422408c009806b01a63ecc02f81030f920d9c0074133800e406c7d9803f002e01ac70891e6800f005c0cf873b000e1e3c9978fb300d6479c81489c31c21001e00b806b00123ecc09991e7033e1cec003801320460d9c8fc813f04220b9c9a140079f66001c708419f80263ecc00490170266408c1b3801700d6034c02f8e091c0e48ec00787c90206065c0cf8759203240c480f826902f61becad2400f80fe01f4007901f20324f2c1084133802e01ac06980a5204204cc1ad8595002e058a099c0a52042005c0098009202e01ac05d8fb3057e042c099819f2062479c814897d10b640ca0b1c06b01a601dc7d94133814a4084004901722723eca085c009202e01ac0698fb300fe01f4053901f20324f2c7b1401780d63ecc1178f98802701ac7cc80171f66004c118822f02c6406c0ea901c802701ac0698fb300be002480b9025033a042c94b92b924de04cc80e82ed03a6004c999413783aa01ac05d82208267005c0049017204a06747d9805f00d6034c08587c90e7602eca0c81372035042e00b90250012405c03580bb016e028403f8081001e407c815810b2036075c6ac902702c604cc39d923b03a6506480e41d385da08420b1c06b01763ecc1178221203904ce0358fb302c6479a085c0170012405c8128fb30462042c80e82ed1145042e81a8017a04a005c80e810b0266409c050807f203e0774040902b00d602dc6ac901b001a0b9c0049017014a408409b873b24a64cca09bce3700d504ce0358f99021601f480c8081205601fc80f806b23ce04cc91781d324bd04ce03580bd1c12381c3f5925f2046177c35682f90cfe56ec2958401026d042e0049017033a01ac06980bb1f66017c3e492970e764a3c09980a50216408481381630462406c92a81d3a052174c1774133a3ce01aa085c009202e06747d9805f00d6034c3e4873b016e02d40508e091c0e0294810902305f20c0c0838e372035041e0ea8e76814b039c035401780d6002480b8207204a067406980a1057e1abc12d8319203219f48ee8fb300d6039c810822f0012034c8148f71025a14a410a400980d6039c8149021020e407413f8fb3045e002439d922f2476042c0528213002e0f3a085c0090e7648bc8108107203a09fc7d9822f2476028481684310796005c10882e70baa408a004cfb32042041c80e822f00d6034c05082bf0012042c09e40099f664084083901d045e01ac06980b7016a02847048e0705ce1abc004903109960a5c03a80772036010409981db1cee409a004c27f1f6608bc035843d23ce) (ReplayFast.packedGroup 6 0x232c06382cf05de019c013899b0cb2062c1228fb50b1e051414c46598aa2057c0b292b31f360cb2177c2ef02ca41622fcc5f905dd170e21883ca863f01a47fb843d1fe10bbe0b2832d02bd08fe11f938b117908fe0af86b1065a05960b284f912490596452823f02be0c7c0b285bb135623e42e182ee82cb0bbc013801b047e16ec10089251242031c034806729921a5442787bf0cb21abc0b2867d06320cd4abe873511a60a9c199824b04e119661778695124a08fc03394110f5215640e089390b86203c47442ef85de25022ffc069046208ac7fa45c3847e24940af831f0b4e07c42ff89a70b860e4c30b83dd08d224a22ffc799109653244a745bb8bee2492292c61323fd0bbe2f88924847f248406380b70036009c11f89091156238c17788cb03f60b3c0f682af0b750bbe11f890905de25cc4718525115516ee0348067210e2b7417690b28a4b057c36086bf0d8a2484033802900361c4c19990f7241e13542ac85eb0ade45744ba91b903d207c4a58896a8a071b3c58f43578c2e17fa11fc23f02bd0bbe3ff815e82ff185c2d38f9082cb019c27c817e82bf2494177835702be059444b88890a06153427e8dbb26f242dc8688887072623c4449450386ae057c0b28889124a13fe27587e882cb07040b284ff02be2494034806709f22aac08788e906c2135432c890d0d2e4dd227fc15f05de26440b2c92509fe046c555415f85de057c47c815f06ae21d40b281c1127105960af835710ea249426e853f00ce13e4a088aab0ab2043c96b415f86ae2494177892100ce057c0878525106a0d8449c806900ce225c3b885bb0ab2059434986970d2a226443b8893061e335c380946c82cb14fc5b586b3108a210c42687f51002454c3de8503113233d444586cf08f64f54a9583930822059444345bb8a7e1a1c033850509b24e5443b847909121a5c1698fc722a2222c0f488450d9e2f743b3883f072616ec43f4525821e13c4292450380d2019c90a8e97066a140a292c06900ce2aac44b920f0ade156444c937b066a0cdc281c30f10ed057e177892506ae140c959806720f2483c292889702be06240c381c127861f9a292d20f0ab2019c87b849310c624e42b781c100d2009400d811f113241cc834852511261764434450389b613e42788897134224e21abc92500ce009400d813f06ae124c2814357827e2494033802500360d5c281c11f024e13c4489435786ae24942758fda86af0bbc4a78921104604fc49280c7018a02dc0348067039613f448082e706ae140c48a90988a07031c062890105ce0d5c49080690a06051480282ed1fdd24065c58900904704fc0348067004a006c08f8993024e1a4c26d86b3291e213c48687bf1dda0c3a282c06900ce19647b8450380ce425c19b895489ef12cc80542ef8a0a2e2c41184f70a0614145c5870905de220a281c50311c601a428188ab0036009c2f785f512da08044b58b7703e218f45b745038a0a2e2c41185031225141649080c7018a17ec282835716fa17bc5c4833712e92e26034896d210222aa5bec5fb12112dde0348d8c8a0b208c384869f018a2ddc28285eb0ab20a325bbc5fb1106244c384869f104603142cb828c96df432c85a85d921a52d8e38b84710c912d86a6485a72b092c362a6941a95bf08c47fa452580d21494a364aab80ce057a546c29b0fc11406351850083eb0d340fa42bf857e259c11d4a798812180a51ecbf7146f3e846124a319ae235d2516c33304e128ae0429438940f387c3c14359866609e21a7c34f28de0d62008d0fd00222dda25fc4fd0a9a12fa3f8d36d0fe10e8624f804b07411246369867f091f1244247803693a3135c244858288b310d422c45a38352168a21dc70d0875270e0288200934f169c0f885c493471a3c6e2498b9ed62a824bed4e112e329f44aec1ef03e22c32485c70512d21c1a45dc07f04fa4a5a45cca89151a137454243e987d24db44d248a3813a5262447c88f1aba186c5c0488f8c32185c5b0486d97122e0430a8dae90c327845e484df1789216e3428f0e83a71bac0e948598d064d6242bc65326c9214e86e8c82906f0074797482b8b4a5192405c80d0f860d7c485858c90131a9c2b78707034e0a32403c355052a5282402c611209d1ffe35883248ff3190414f865888771c1c21d8e408fc71f8c45b47f7990a137464447ed8dd60e3c2e8428b8ace18aa0d6c5771bb61a9c38381ad05190a1e145828721bd1fa61b089a28af315e465e47e786c24dda3f1c1750e711f8633886690cee19f488044c98c2e132221dc0e9087508f6355823c8fb714ec79347d78352380a3e3c4352b75128601884a08ee70cc43b947c189fa57b21f4c43707d1090638c824084d709ac8df40aba46602aa3d9c0d51d3d144e16485128f5313bc82047a7828633da3d0c069134d1e5e353909a8f1f1204807478b835647f23c4c6112be9016e244805a8eff1c448f4477d889a20223bdc6891dd1128600f84a08ef31554a4e477189b6223a3b7c54b15bd1d8e3698cfe8eb30cbc605472f8b0a56a2395c61129251bf616b95308df701548e046c784a22012337c053070e10741e1466d853a3b8232cc66f280d19560d086f31d9918e608e811927e918ae38b94cc8c530a7c11345ff8a820e6426e86588a334cc413c41658b16146422883df02c91796276814d0ea9)))) (q (q (ReplayFast.packedGroup 6 0x1cb43e8940f15210ba663d8c81164218641748ba0816f02dc68a8d1b071e2d2c2308bc4878316fca31438f847e0d8638586d122de19840568521127e0a6e0eb824b84963e9414d870485df0ccc04e8c6103260f7c28f42ad8c3218445a840b7847e31ec63b8c810a7602dc5908619055a130417742ad98f608fc05b8b210c3231dc29d846d0a9e0ab4177d5b9174102de63b853b08f602dca758c78816f31dc29d80b717410ab626d8e40847f31cc63a82ad07aa31ec11f82db1a4108fe1cc86170a860bbc11f85ef1a690ab61568c72863f48c413a42ad98f6320463b8c750732150c30b8c7f07ca0f0415690c085df0e641f28839299628f2176c4dd28790b6e1cc85431e1d0ab630e82ac856b1324a2f42ad9036130211fc067214908e634a91fe82cb151c1c7415f85d62a42092c69f0e12099c14640b7a97201a60e08a0080cf1b3463f4029874e0f3a013c36b1c59009600d809d0a420b0c1658557032628ac22f962507e210e401885cc803702dc0e380290bd6156466680670b7600a401380b7004a006c47188ab12d607c43899263023e258c441811120c5019e0348028804f00a4033802700d31c4c0af406780d20594156812503d200a403384f30e261a8449c85eb0ab2136423c84891106258c48488e31a26044425187fb05c501a601484f3005201a42f54165816e00a438a92ea824b00a426d9391004f00a4959801b004e39bc0fd412386fe0e72064c37f11e90316169810f271d00a601488a480df185c281406d8e32268a034c5590a09017638c9070805324941568069005205941b0948d047e14dc49c8329112e338402e888911161dc42ab888700da22642ad86931e9256642038b6a80db11ec05b92830ab2459c44a4069805205941b0823f0a6e24e405b813f0652338402e806911f223a447584e308f6155c472806d2506156411c83e5175d01b606480c500d901a60b2836119c208fc29b893900d224b2036c583056901a60889423129d01762a5823e805305941b0823f0dce14dc37586e312724acc064806900ce0174014802500360bbc09f8ce1023e05ec8c585570a960fdc17682db123623e44c88983133a04447e2906920ba41d4037806d04160824091812507c10b6e064802907ee338418f88e911b6239416d88ea863f04fc064802907ee019c00d802519c2047c09384db016e0c7c8a88845109a1ec43fa87bd2a8e16342ac84d908f2128c46785f70b290c7e033812709b6243448881111e2641d482f85150b190bbe0b28361047e1b9c29b86e3019200a467082ad1112225c2ab854b110e0fdc17742ed816e032406282ec85df222c49c80b725660324062918b05b621dc176c2b526aa160a16dc4dd22a2211442687f50f7a4f5496e8590855b06fc05b423f847e059427f42998456375211fc0b7037e21ec49681651272253c11f8067055a0bb4349880f0ab2156c16d829912210ad605b806900ce0ad2176c9390a7e138c48f82db0b1a3c4c08888fc85b702dc03480670ab20ad628286af1ee20d9c9e042ad82ca24e44a7823f0d2e203c4aa816512721564033855b12660a66244836109b108fe0b289390532264415a80b7037e225c29f84df0e1e1a9c67a899d047e0dac1568706847f02dc19892b300d2006c013823f1ad90ad614c81651272264429f80b7037e225c26f870f06ce1a9c67a8707133a0ab62ac858d101a1fd4ac188f8853302dc0df833102ca0a641b382b51272137429f80b70e1e1a9c15642cfa346163215ac0b70e1e4acc0348067056a243435495e106310ad649c888909c6454442687bd016e1c3c3538cf50e0e261c2ac8f86853302dc38781bf12724acc03393550532222448684e322a221343de86a719ea261c29c858d0ab21364383866706c50a6649c84dd0a7e02dc387806906c20a646b6836b055b1aec38382db10990a6600d802703f602dc19792b30036009c11fce7b0dd905960e380b682bf02dc190831d00ce24e42f583610ab2333426c89631212238c44184892552259205bc15f02ca4c5c05b412f8a8e3dda05bc5f9016d031ead5906e816f02dc11f816502be4acc06380c5025e12547f485ff280a400a097c12f047e05940af92b3018e0314117822d059e05b4a02412f816e08fc0b292b3018e03140348efb21764fb42ff90e4816f0bbc11f81652566031c06285f90d0e4d8c9f680b7059e08bc118907c816f031c0b292b3047e03142fc868726c64fb40348067016e3f347e5822b1f9102de0638165256608fc06285f90d0e4d8c9f6818502ea1964177892100d2017405b8fed1fe23f547db907d056a0ab403e819701661d1c3e48431063e16647f940b7818e0594959823f018a17e4343936327da02dc0ba815f053208ac7eb812f05ce0bb48fa8ffc825f03d40cb8fff047e04bc88c87691fca48d40b5850928e90a660638165256608fc06285f90d0e4d8c9f6815f02ea196414c89211fc63f7c7e982b5055a01f40cb80f50bf60cac173926b087a10c47f585991fcd1a1e177823f02ca4acc06380c500ce3f04360849527da1a1c1158fbe8d83051c0a2822d20ad1afe0a3814520b51a1e0338fc28bf3009c14c801b0bf2080232cc16526b90a660b280c5016e072c14c816502be4acc737832c859f0bbc11f8069059e0514863822d21c90b3e0348067210e08b48454299816e) (q (ReplayFast.packedGroup 6 0x15fc3844179872605e258cc4fd26f127de4df89f7172e53b46224b178a9a266a486c90d159a150455e4b0797fa14fc5f44add97b6150c5f44aab8dca09c2137c26f21612a1e278843a937f26fc26e84e313e5111e5cb84dd17290d3e2228447069d29c613f8da690a316044284a4597f613745f34a3da95e368251dc1c3057d28ae38590450d8208ea511d50f1a8214f46b54a1d9932150c64549cf99e614fc67349c387d60a362bb828c937f27dc2708c449223233c4888d52935736142708a44934f361426e8da4934353645f4492998a21374624471d8e3a24a24cec555237a266e35584eb09020e34adf46bd8d1a1af24c9d58d17ca150c5eb4991932230f42a18c449323150429f8c3a8cab110432a486b90d62c5c3088b1890d7185430c8c5487cf0f9c4358cfa930f3a8c005498397f2002a4baccfd0c2a2d024b9c9731692184c5a849738c2a186c686496d978614f45e3496b8a82551244cc68f113125a62a993ce92cf32bc2a08c8a92cb1a5c169811109c24b624b1c6cd165d1cbe3978b650a762dc24a7d25f129d25562aa90d086970d2c31a95b48e37154438d91a88a5b52ec2ac852c82030404805494f84460a4c13841b5836a160a325c6af0c9525062f59302927313bc05349338d62002a237c46f08be03422b9c6a9069a15cc383492d8c260f94a5e49299476137451a4925874a17fa437c6930d9621ba490c61712bd247e2a286ec923711c47dd4915806a008c0ff491389021362488c5431ae50fae24483ea921b14fc2a18ac09217295c5384595865e165223ec4eb08f92426347867f0dba12e2480c68f0da6120c33f40ab82e602aa475c46308ea034224ac8eb092a34c247ec5550cf218e425c48f984e2270c13a48f58a7614fc65148f1960e2eba475c4950c263422474c5551ff5239627089e091c71a4c29c855b16d523763c784e907864de246dd283089a4f8a21dc56f0875159e2b394ce88771c3421d48d3823200da468c53f2971233e2a0853f1a81232e7ac9238917b1b2c3668db091571b3465c434386860342429c6f72a2a57723f3c48b0fcd1e7e04c83c282bf057c640469f87261406274937882bf140463d8c7f0b521844349815e8bc318443cf4501816e320a248cc790a8231ca177cc2f09c227ba0bcc55705dd04964298c5e816f02dc2aa870b02f21b44092838f0d3e179212dc68524f905e6092870b016e22ac28081790a8e178412d4179892231ec0bc8c5f055a1a140338c7915222c84acf8c76915702dc092825b0902307c19148758e1620720afc15f1741207634788dc824b049438580b70d1e1b4446e4125824a3202405c7530bf9083e368870b20e1049640e812482f31c2c05b86d120e10496092870b016e1b4451189e102f2273c1078617143a0ccc4d1420fa09e26fa0bcc9e108c2288a092c491024a02dc63d8c810e161b448388b210dae414c38586d110ea20e46ed817913450496248870b016e1b4483888bd10161b4405b870b20e2155409f88cb041e120409288aa91971b4405b870b20e22fbc03388cb0db21d9c3db884522a22d4ca608bce9197019c8fd8d3290171b4405b870b20e2202c45ec2ad18f5202e36880b70e1641c42aa813f1016083c24088ab09c631e2455c06716a6570c5e7480b816e2fbc45586d10e1641c42aa80670d4e120445e880b2b8650f45e748bd80ce2cd4ae18bb49017019c4058b4c91571c2c0338cd11866349c354880a914b20543c68c0c913312043f3443b88761c0a107cd332936349a086c10d041e00da44bc57f01a1225628a83e891271c3c1b587fa9117222c449840908064122449d1270826412a445d04d226a102c894487b90f629aa444c3930975221ea5f887783d221da441c39310ff51fc6cd480b8ece202a43dc1f314a121dea88852090eb2f2429c8bc690732f242a08bc2906b23445d7482386660274b17481da37a02da407c33323e106c60d884d8901b076ca2747ff96f6367a248cea3016d0afe3cb82be8037006c248448f8036123a21dc01b08751bee00d86fa8ff7006c4854639803618e2151c01b054504ce00d81328fd3006c9fa47e78036571a15fc01b057d1f3600d924c800b006c002477980363562007c01b001d1d5e00d87568e6f006c39b477180361f323b5c01b1e191d8600d90e28407006c1014713803631c2384c01b12cd1b1600d8d2c8d83006c5434687803625a20a4c01b0291196600d947680b7006c02d415980360562328c01b0ed517fe00d96328bf3006c77f45eb80363a722dfc01b2b61117600d845c8b77006c3bc458d80361d8228fc01b1ebd141600d921e89ff006c91644f380363c0a243c01b1d4106ee00d81ba81a3006c0684037803600da23cc01b090d0f8619a823a824b019c19f40b788f202dc1f086d108f202dc2a581252b1e05e49ff41258da21a7c345870b091215dc7548d5128520494989830d25e511e600d8479016e1a9c2bb85350f2e070c7c644a38c32436224ac6170c22343223cc70b016e11e424486a70aee099c556828c88f3101c05b441b80361aa477f4407803622cc2b5841a87c30cc4368854b1f610f562a1839906ae193c328881d27bd0f3e2648f16856b138415a438f8662563a11fc1f10b4e0b4ca6e945c816f31d405b868b047e1c2c1ea86d122de019c63d8c77164217bc29d861918fa) (ReplayFast.packedGroup 6 0x1ec409386b128f613242fb88531a31132634b86b3108a1ec4264947b024e1ac419587351afa0bdc56947358d2e1acc42287b1109e1efc443833310861ee41078c0b10de1cd417b83371b6121be5798ae315d221bc56244c98d2e1acc42287b1024e2ac42648b432a8e2eba264c1270d2e1acc42287b10d62132467d8853175e51ec67444c9824e2ac434b86b3108a1ec45d782f783e252fa093c12713da0bdc09384c88b2318545874519a9a2213a264cc1114fe1aec42787bf26022c3a17bc4c90d7621343de81270d620cac17b8853121a146430989f70b2211441d78b93297230ea1d7c3330aae0ebc4c145198d62049c264832b05ee214c28c890d866614dc4c8898308d20eba264c6b10656049c2648b8f121a3072264c6bb108a209c40b86cd0d062a2c30885a92b8a2fdc0f483930ece2d4c541854109922a045448a8509fa2a9a486c5a90c2207c4ae247358d2e52fc39a822b05e52346aa38aa8835b1a7c5fb41278d6206b4195812705ee17dc0058797103637fc31a90ad0375233e2fb89868dbf50346f1864885ef1a340fdc3fb27d5049e0d686b1065625ac17b81e9128e38ac4ef81fb23b617dc2838127034a04f20fdc68d0d6217dc00586d10aaa120435381db2a4607ea17bc96b035a1ac419585e90dbe17dc28390cf119e155c4c182f711a243c411380bb01964dba17bc6b10656141c0d685e90d2e1acc42187b9108a1ec454e8a6705a64184486900905ee05044dd490da25e17648a2863d025257ec52848cf8d620cac28390cf035a17a436687d3044a43c4468890d23f6233c5ab49bd823a04643b546df835a17dc358855513061b7c00585e9137a1a3434b86b3109e1efc19584810d4e340c5488d6d07c30a9c31e83e106b926f634b86b3108a1ec44de81e9297e2e7a4dec6970d6621143d881ad0d620cac2f48a710bee002c28390cf137a234487882271bc60a7c11d49bd955226f4a3d8a6894e325ac0d686b10bee002c53890a91ea2047408c89970ed529c63668bd7287a2f4c66c496b835a1ac4195885314e207a47158a670bee141c4b54a7186661a342fb800b0da21c2c1b089c18fa6462c21c496b8bd2502c878820d179923461169008919f1b348fd8613158229b446889c090a70ccc3cac5550e5317dc4c1447f845e29c2175cead02b258920d6c47f175606b423f82eb0d2e1acc42787bf1086454c42287b10d6252fc39487950e2e233c236885312d62a1c6bf496b91c2576428785fc919f1a5c36694b7143a48e23caca311416234464c47298d9a221c50e95450c265474a3d8a2e8b7b233c6b941ad88fe2eac23f82eb0d2e1acc42787bf108a1ec43669061021e22dc0d6820f110e16f4aa286131276357a2ded48f2a4911fe34b86b3108a205c8f7861105d6213c3df884322a61b342de80190e5250f423f83cf0a7e2e8c5188b3508da1c5c533885312b91ca62de80190d2e1acc422882717162e941e78ba28b7b1a5c3598845102e2fdc1c9861105d61ec436685bd0b2606b4107948f17a1006634b86b3108a205c8f78bf7104e184442187b90f621b3491c94c10f2a006228cc6cd28790bae34b86b3108a205c3d88aaf0d620cac175872919ce146466e861312d514662408333013a3c441fd90710c8614624b5c6b106560bac34b86b3108a205c3d88aaf06662fe46798bbf0d9a25aa175c6970d66211440b87b1155e209c30885a923de2fdc0f4839316a60bac55384f115492a9e88a8f5b27d50bae5fb83930b52184434b8aa50b262a9c1758bbd176e0d5c5dc4aa795520f3c5534aa58b52184455282eb17692abe57d8aaf167e551c5df4afba3de293e52790db03de2bea605c3fb04292ff629f90f897f308542748f5a97af185459bc613166d2f4e35384a107d615dc09e8912967b54ac1108cea966b1a5c3ca86cd044220245d44a87980e51ec5214883977a530459e47958c22454442186cd0d2e0b4c24b92388e531a5c35988450f622864a3d8bbe8a1f1544543447f8d9a0cfc34b86b310861ee442288270f62205c5fb91ef174a530400c41ad8d2e1acc42787bf108a1ec423f8bab0d9a1a5c830810f116e06b4abc8b2a835b2cd41af81ad0af111fe2aa86970d66211440b86cd0c222fdc441833f072614045d485390b0e2ecc5d381ad8e1606b200cc04d1dba16a4366869705a641840f58d9b1bee0e0c07980190e524c7c23f850f184a3ae41448794912f160444b4b8b8c222e2a5ddcb95188e11845894b97816e34725c5d5b30b5242545c4c1e907262d4a5bec541067d16f619f85370b7921fe53b8b2e8b7b3f1c1c985bd10fd1b1606786c4825703540954a878d4e2a1a21dc6a708750f5626e83d4804b0ccc012445981be1162363c0d50d8d077632681dc820312b408047d781d21f5a250c033094115ce386857280d712140354b778dbe10e25b8c53f1e15098e342826296df00cc5e945e58d421792110c53f04410cf606e833c8d8b030c36241dd8daa0772139c14704e5266694f899896d71a24a6e475f828e1d7a5b2c22f1a912d4e40795eb18c1220e35d88450f62205c36685a911062fda5a8cccb09c2284a5a6c1c51a7a50f232fc9792879125e34185a92426125c32f4b4b9afe14fc6d14b498152067c26c4b41988e14fc6274b35995e14e46524b1f91ea325429c8c9690131c34404457f9b92))) (q (ReplayFast.packedGroup 6 0x50c00c80fd8d62142a00cc5bd00321844050c6151655006600381c1237a1a5c366833f01420884657869701fa006407940a1800e07048de80a1192e161c29c8ca10e16158464a45bd8286028434b86b5109e1efc42287b1110e2eac30886b5108a209c40b850f8b52484c5c491ee8143001c0a1850f1272028435885f703821324005961f0dca17a42b0890d0d9a1a5c2de8b3d0c2a25d48e28b3a8b7b1b3459c8ce519c6185429c833e8ac31a9c4e1450f81420f9c3668697000e46f40e086b5121a47fc42189cf092e318a050c6b10142050c285c3330993155c39440a18286001c34b91bd0382132435a8845014233cc6768ce708f60312050c827102e1ac45c58bf70142587a264c33325961a5c1f5932309e614840f486b5108a205c3d891ef297e2efa0a1c143075f07040034143875e001c8de84c9192e050c3fb44c98fee1b343098b7c875f001c8de83af0d9a1ac4264850b0a1e0cfc5a68537051b0fac2fb898300161b94353828c8a1f1854591450b8d9a184c0a1833f0a82325a264cb5f0a1613221d7c007075e0ccc8a888430d9a1a5c35885f7130614dc2a5952b0c262e8c2f491bd0d9a32146468c870b5a11ec5b543af800e46f426483af0a17050c3668697067e08844c980191aa5050e366814289931b34a8e833f132600642de449d8a8247fa24dc97709e64e6c06843b3a37a001a07ec6cd0c2203f490943af8c220e0e3098c8a85133b746128eb905121e6a193c6711f4a2a3438242ef8c262c8a159c6eb18d507ae94f89788287184c2a1833e824f03740394125960214fc582410b8a82321207ec49b23fd03ce5d2853f1751031604e8b708093120c2b08918800f049c003804913f613842718c351896314c6dd854d0a022c5c62090d107263164a0e8c548093001c0938697018a286c35a884f0f7e012451c84dd147e03cc49d8a4681e737fc19a8aee818b049c27184e1000e01246748d19131e35dc2878d89066e2bba024c127000e1a5c26d84810aaa12e40628bae800f049c003804901e603f44fc89f313de26fc43c850f13fa042c22a89ef137e1ac430a86131396050c4f8410b8a76150c4fa89f10e72119c0bb8f1e81fb0124003812701e627cc4f789bf10f2143c3c489fc81e7001c02480f30aaa43444f740f3800e012409384db13f212042aa8f55096e03f44ee4049824e138c27080070d62012407989bf05de042c09286150c262c4c61d814388e20eba092c90f0a1e313422a81250bda3122092d2ef1086454c42288270c3e52eca7e87dd07be142c7328c428217001c09389bf121e143c6268c470c2211546238b9521262a12079c0070aaa03cc8688c1281e7049c26d8555000e138c0798f55021e14041c98ea3183a484c83d8693173903f6087839320f503ce6278c310c22266c86195db18a101264838c27185230ac287899d0b26316c1c983b3242630b2003c10b01fa03cc34b8127024a1ad4421884f22a61efc310804902862024003957d1375050eaf888730a1e276c37b861f0bda275a024c12701e603f408586210d2e1ad442288170d9a01240a18615067e126c5fb8a0a828757c443989d50a1e1e244ed4049824e03f40858a350092278a092c9ff021703f4085812709c2138c64b86970d6a210c3dc88450f6213840a1410b824e138407e80f30d2e2ce435a88450f6223445dc40fd81fa0acc09340fd81e6049c35884e301fa233c36684db014e2d6c63c90d10a6e0cfa07ec69702161ad44219153108a1ec440b80fd0a023a8c45b8393021e2fdc8308bcb180e2c5c37b861f180503f607e81268217049c27180f30d2e1ad4422810b0d2e1ad442287b1102e140445b8393021e2fdc8308bbe82171ec44418cf280931a5c35a88450f62418471588430f720b4c6fb804881fb138c36684c90a6e154ca57833e81e70ccc34b812709b60c9c35a884322a60494159810b0aa24b8c07989e3087623944f586f70c3e17c44f440f3824e0c9c09282b302161a5c35a884f0f7e210c3dc88450f620ccc16994bf20c2221c6fb804901e61a344c48a051406284424e861308a903ce3668a35145e1274309833e8093012435a8845104e1b3434185a91dba484c0f5883f01e60e0c07e89b08217042c3e0c9e309ba2792085c6970d6a213c3df88450f621b343589061110e042c309833f093a150451942b38aaa1a5c35a8845102e136c159848113c212dc1d9839317ee279a159c6970d6a21143d884db10dd049634b83270d6a210c3dc88450f62049c27081250286138c2708c9682872e94270906102860acc4048ca0824b049c34b83270d6a21143d883330d1e15543e08881131225540928aee9103138c26d90d1179221bea9c90608f83155409386b109921f040af44c989c61a5c35a88450f62205c26d84811eaa12dc087839320c22fdc5fd43278d620c9c09384c9110221bc50a8b5109ba285c2878351000e3d0c7a293ea90df1a5c2aa8a1321a2164ca898a188993049c2708c63024e138c358855510de13242aa83330f82260a437c6b102be1f04437490d85a62e7a3e0c7c10d1e083c9f58d7906a21b4caca80a890df049c2718c66899343446674127824e308409384c9141920ae23d8bdd1056366a264c4c90d2e1acc42287b1024e2ebc429ca9f2a8e2cba264c12709922eba39ac3511e89132634b86b3108a) (q (ReplayFast.packedGroup 6 0x19e409a8d6921ee3dc438084db0ab20f8669e870b0d762d34426884f16b613143de87bf0b160f848e3401d8ae6003449982ef0d1a0e4c071834b0d521b4426d8b8d0f2e19f400e8e3481c71aec0718b4c803b007432c457392660bbc354859f19e23542006c00d0aa222d44c3400d85de261c11c86b103821aa42b8834b0aa21b4438693990ae61a3420d80b52616003419688ac8ad722cc2b585f8915b35b4456498990b247fc34a8bcc898b131459b8b4292eb19e44de93d6847317dc17786b10472136c49986d1037e25d434d81df0aaa54a47aa81190f11192e240864b0f130ef41d584c884730bbc49982390c7a4f8a11cc5e90471197e94f92f10cbd13ee16b84fa8acb401c3c442398d62262417786b113360cc411c827913221a3418d85070e321c9c8c542398d620bbc11c83310e321594005423993360bbc358831b0a0e1f4c005824906961aa49418223038606a411c875693371ac44bac33112e926461998795020e144c3e98b0892bf257c536498fa37a27824c4c3310f2925e642c953b2879221e2a0845485df001c177868d130e46740c6875885df001c17783310d621e52177c5e9131225e469e81c505de221a4c4c54b000e1b4c35e49878d620f424bcc6b112ea0cc400349778aaa17444de8c6a92eb1a344c483d092d706bc06849418d5e19fc26a82ff015124ee68e84e1145124e692f86d49253172c981491f8c2e1864529461b9916186c595487f8d261b2c97791ff108a24645a3861714a50bbe43f8a7705dd246652d861b1585243e52c853f14a9243626f8ad4826f04dca1e458f866a56d211cc0830daa08e200dc76b003508e62c78d00826f08e409b490799220f9465545b7805a00bc2db48f588d20f72452c6d1278509be45291ee80a30144137415b89c6056a41dc83b2b5d239654a8a9906ae2a4a443c88728792346a568d46912f11a42fe41c98392225a443c88723fd233e2708a08919707bc41548b998aa312c62983d5188105fe1cc817e91470d1c1a488eb286d20ee29c8541157d1fb62ab88a28e071a1441d457d853e28aa1b7c7ed0ba202143b5422988961c0a07ec22906de03f2094c12924061c12133c57d04cd22d62388bde90ef1a54520474f8e9e21da446c64f1055176e2d385da910f1a5434b8928910714fc657488198ce14fc63148798a86325a433d4fd0c3e32fc43348779abe186c5c148738d0a4292297cb7b098e2462247d2e9091e14ba437c0cf292d21ae6c38d830c3e362a19fce571991098e19f82628947128c684861b169d214e19f8c56907f223496a88cc90631b4c48f482b8d0a528a404c8490ade06d426c43f587d60fd402d47f7943e28a42ad8a208fcf57bc0198d628f37522c01983fc8f1322d43f380368e5300cc1e246f7a59e1ae2375c5b10ba10fd61fa80d08853154c2144145a1e2051484646d58daa4e247f4822f218d1b568728adf2175031e36a822f018d1b568368141211d188685a903f04aa437a2dec3470ead164651b91ee800700f401d80028adf033c95f441b8ade106a2c3c6d30a96420a264c76b1281111e1de811d025d0fbe40b882717ee564c61243b388da0fbc3154049890601241c38532875f458c3f48770867b148440782912201006636b94bb29fa0f7c8a640078032001c610417988660cf207ec2a10e09001e00381c1075e03f40bc80190766305c29f8c1a8767006400383b7023604bc60c853918350ebe07e86d70032001c1d783b3237a2d042238bbb17fa36e21d9c3af01fa1b5c00c8007237a2d045dd85a917fa57121d7c0fd0dae05e400c80070d620ebc8de8b41088e413c45c43afa37a1aec4228827102e1b5c5a085a92b8a0a365c48bf681fb0a341d9817900321b3435883af01fa2c5430a943d23fe34bc34a85ed12510ebe1d9828d00321b3435883af099250f48ff8d2f09ba17b48ea44c9803216421d7c333051a05e435884c8851b0ecc00c86cd0d620a3413184470c220c0c45c428d876605e400c86cd0d061aec422884f0f621d9c3df861110d630b46278b99188e031432e887705bd05e600c8007075e05e436680190766161c1468613003247fc34a85e91251161e00c86cd287a184c60a41798032001c0bc83afa37a2642146cc3b09ba30f2131d4e9188d05e600c81790d9a1ac434183b30e5a211c35a943d0d2a34bc2f8892882f318443098c3e803300640bc8baf0d2e1ad442287b110a5088635a8845108e205c131417980321a5c11086b5108a213c3d887bf02f2221c5d74179875e006464780191966188436a85bd000e00643588baf1c5607a42c381791952152c14646218032001c8de86eb1aee150c2de86210bee20c2375c007237a00642a08c9d09ba188634b8019000e1ac45d7954500ce13e419288ca8b7b00646478007237a006434b86b5108a205c42385bd1b4235dc30b83990a86098a2dec0190b7a185c65c45bd800e46f400c85bd09ba32722dec541000e006434b858706ae22ac91c8bae8b0f46f464e4221803231b20bcc4dd1055050e95893d5021e05e200cc587000e050c00c86970d9a1ac40e084c90bee16f4372800b0ac217a411088f523fe185459442218d2e1b34110861515f20b4c59691c5164d16f62c380070286006449c81c10d2e325c36686b1099217dc372800b0ac216f48ff8615164916f629c8c948b0f) (ReplayFast.packedGroup 6 0xa6c2b7836706d6003c324846905c50a6e38c8071037e071c2ab83310d620ca411c82c5053617c4171c5071eb62c7214dc1b900e2071c47982e30c22070c54b85570d6216e462d86b3108a205c5fb83930bfa0a6c58f900c85c72ebc2308b2e8537034422e957a845719aca25420b8d620c5423082098f8213842718be482b700d4a2640ef82b6233c64b4005949a3a3c00240718d6216e438c807100b612fc93d82c904720d1c1a480ef0d4a1bfc45185fc81df0b2438c875705360b1a038c7190d6216e4038855500b612fc93d82c920e208e40e18675038e15bc007943708ee0f5c1ed84b680e31c6435885870592016c11c81e9066a071c03885b90d264bbc3ee937b108a210c22088170f621ee48f7822b175e22e422382d305e60b8ca6f91610b9237dc17a820b0412012c07785ab0c4e20cc93787250f4e26341e7897e80e301c41ea45878b7212fa2b9c461164912fe0fe805a88cf186446543ad88ce0eb458692c7097e363c0c284248a8f1154429428987be0a222a2ce810ff913ee30b839904431a0c110864f0c9a49f2262d59912e22d9a1eacc0117da0f545f0448fab3253845b343f5805e0fd2193c54b091d078e0f183268093151c0244027a44e009a00ec717003912763688874890b16d427d4029890a00a21f2c6cd12590436035810c87c3155c411436f851e1952081c54702050bb631985be84c71a9c66f4027852a009a11fc689047d086e240941482df1a9ca37405b80b60cc410d88db069605bc0dc849a82df003402d821b11b64f8c30e85dd037e071c13182ed02de07d42df416f96be05bc82788a882df230c5d788a102dd0bb60e2800d16be32bca9a943d23fe138c43b4263866206e42a585bf253e4b8a10dc00d00b61c3c358821b059241943b9823906920d1c360875711461a942fe421b80b623cc51d41df84c650f20b7c59117460f945d3405b8436003402d81c702de077c1768ac9100a3592176c243152e413c5738af30a822164a1e885b021e0ace26d888883bf15546af88bd2a4a090c4bc416f838e016c10d807100b6071c0b7800d1abe22f46d18d7f04860bb2038cc9300e22b5c1ea8ae680e3185c827405b83be003435887190592144c3ac809900b6155483882410cea19ac339931d1b3a02a419a8b090fba00c430e864922b217f437c807107b60f5c799405b80b6086c0e392ef108a205c34982b307c22392159d2ef108a0acc34986cb0c2e1272159c8170d960acc64483578a860dba159cd772a062b3202dc1df038e00340df805b06ae0904570883b138a2b0c57484e30c26566202dc1df037e1dcc0e390650a260b2438c92ef1086454c00686b10e3a32bc1778a9b194a4c7436a8507056617c414e80b12956016a223c6110c2e2b1417b8c4087c307c41ded1ef191d0dbe30b95188437086c0ef800d180e29f45f081c718020f545f683578e320b242899071263a1bdc1ff422b95c62b141ea8ad2835b06b45d7421b83be086c9778845102e212c19782c9175e2fdc11585e10c3e15142f88bc31d162f12177d013298a238a159c6490be20f6c49c422ba5de2114413884b065e0b2428982410bc208dc30f8eb904562f6c2f88bc284570f945e385f117e5086e0ef800d17b2086c5d78719059209048388bf11b3a0f9438f421b801a2f649778845104e1fd45f381c717f6291410d8bf114ea1c641648513046e2f2c0718baf263a184c11583db0be250dc601861d0c15086e7a488e308064f520efc00d098a077c10d874f08c2413c531421b801a13140ef874f14fa2f844ae81c7180215040ee888d23fd077e26281df05de54fc591800d038e54fc10d82b314b1086e0068b5f25de211440b81f104361724087839327490bbe2628357038e186497788450d961a0c17792ef108a205c8338bae86af4bbc42386cb0d062bfc30b81c7255a2c120efd2ef108a1b2c262800d06ae54fc1b781df088d0dbea9f836f0c2e2c8a1abc357077a0f822a2cbdb07322fa21ded2ef108a205c30c81ef077a503c3658b470be22b721abd2ef108a205c3498aff1602185c0e38356898b0034262874f180e2bb45c181ed038e368ca92877b09c606fc52144c5801a1b2c34984c50c36161c8ff8967001a151497788450f62211c00686830ae62b0c28187e315b5161e30d81c717b2221c5fd457383da4f4c17245458c36287422a44c596ba071c5bc854116be11521abc357073228c42e443e183be1b2c9778845102e0f84223953f14de29b47458bae888f294c5248a550a8654621f0cac3159e150c43f43bd902e0c2c14b85c886df413c22a8b010a862bfa177c95f14e50ace2a0887e84730cc494d837a84573bec79c822b1da1077e48f891881c70cc41c5401d88e21514a0b40178666161a006c5e90bee24cc368868d0e16003419990711381003617789330d52003435880170f2a00740e280e30ba20acc4ba810f03d620fc4c440e385de24cc00b800d0da208e407184db03be192a071c3bd075624cc00682ef01c617ac3688928847346f400b40e3907e197a00ec4a1253e111c3b5836f12020eac2f54017801a08e449982ef06961ac43e9801d0d36141c26280e30ba2088c1968679002e4b9c2ac870107c1038e358869b0726038a262c6b1001a00742839401126500763e9800d047224cc177834b0ae600742e882230cf6))))) (q (q (q (ReplayFast.packedGroup 6 0x477a0ebc4150dd904a638c931d0696078c46d9283049604a418c81b303ae121c3ac42eb8bea02da171c69d0d323172170c52913a50ace25483c485531a545b0429b84121c742308314843b298410e8f6b2a5e2c2a10ecaeb1ed62e020ffc3310d1a1b44387916883f715542f2419f85a60cdc84f41718bea0f420b3c6b525de1a5469b415983f207dc01b414986461a8c1964003800601ca08dc6510279042633f81db02121de2081cef10aee5652060d315067502ae22e90db177e07b459f409396d2538c5f3408785ea1ab48de8008805301640298438801300242dc80ab0052016c02c815b0be20f0a014c0870d620cb4014868f03f500a60148087012602ac1c9820f00120304369808705ea1ac419683330aaa1a3c2dc86ed09021bf4286864311f2110498e867b28d9030635d8845102e2fdc42687bd09a2088430b82131aaa574c6b240ab80524e92049c5552b81021e2dc800916be00a404380ab0b72024c36680c10a8214f451885ff020615ac4be40c184420acca1e40ab8156539c57f40ab88c2413c5294093975e413c2f04087801216e45af80290be2021c1c985c90f32212c0498db909c21aea049c029116d021e25d84db00d500a60c3802880d736e441a40298236046408e810f00120bd42aa868f0b721ac40358393095a00a4196808707f61bf40ac85f112b202ac22784950442024c41c856912d902ae03582f50b72002404384b30726043c2f8883711fa179c10f84950442024c0dd88388127413c83d8ab8810f046c35885b905ea002403584ad00520cb4347855507f61432014c119023a1a3c04986310c5e00a2035cf370236002417a85b90d62021c049832d00d617c4055406b823600bc06080c32ade01ac2cb93068157047417a811b010e1ac42dc80090956024c19683fb02321a3c1d782d10c72136c08785e7060a1d4c54b84950d7650f442288170f620b8441c8baf14d64fac31391ee8127047402d927b040218e410e85e6810f1a3c17a811d023212ac00485b90d6218c4317802902360cb4316862f0c6204742dc806b006a16cc04395a50126131cb058e2702ea0c9a049c5e3061d021e3178631023a16cc01a81491c4e582a035c4ab023601acab784fd11b901ae08c811d0d1e18e42f580370ee208743c18f7529a500a602d927b03fa0b8c0ad85950f0602541a140098d1e002436984830a564a7c788800700521dc41f995ca8053002494f852b000e120c78887e90c7205c43254009801219e42d2829b005223f431c84db27420e4c035802503d239f435d406b89b601ac30c906a80d7136c1ba8bf70b8a552c5d740298aaa23843a884f507260ccc86b81c50b0e096a004c5550b72174c240800908da00a403595cb0126021c3a8839324f6203c39440939e221a3c3b882f480d71a3c24085d30b720024014845f08da0224458949f26324f5c26d8033021e0b8c19e868f0cfe0b442dc863b20a21d4c049402988be100431d864502ce0ffc01488b1241a4c6496186f10d92181c1be843f008e17cc1e94029815202ac04e81fd055100262408f110b720bd42428029001258940ff8173055100a62aa874f09023c442dc82f5090a00a426d868f0cfe1dc416882d9074e01ac175842b021e063c10b88a501271aec42288170f620b845d788f123de123c2ff8539146100262e986db0ef6087c98e85e30c9202bc39183fb02ce01fc17e820500123ab492340098de201940cf80090126181c06c836e8ef716e42f385f128d618bc31e9319127e245431f876b8c4e21ea242c68f006a1bf410e848526321d5e31785e6890b02a4b12920303fa12123a7c0830112109a394d0d70442161e2c38461209e2272268c4d1212620ea392c5d916c90f9629e83e48e3f2434572438987122a8a32ac6550325007e00f87288e2702ec6e646ff8c52378c8d946f781aa46ec3c346b3a1d610f487946a5a4ba09d232fc48b2c16136422485828b6316c40fb85d086ab1fe41aa465583460e7a325c2d928a5191e72e83dc877711bc21543a987520eec2f546418d0a2482313c1f103de2bf230dc60b159a14ec56c460b8a722b2a2fcc1f12b3904962dc8a310a7e04940f785f8824b243c0f881248bff242c52b81ef160517e60f98a6e8bc32ebc0f98a5e8af715ec4db81f1139116f609d81a90c823dc21e7c4eb079e0ed608e83b527ad05fe342854302fd16d63658ca08b57121c13a458b9a160e6468b458791de14e4476457b83e626e2270c98f09c62f22262c135068a19045c6423d8d624d4c11e89a0891f123c262446b980214fc5f6445d8b72293a223c647084d0fd685f812282930fd40a4434d869a11ba220cb09263a0c421aac3550c810f3e492871286db0ccc998852085eb01c400342f38d6216e42fe409b8aae026ca2042a3a9de56845f2422988d64732014c0290bfd03be241857b12dd01c607780710aae0cc41518719134614ac115916d04520fec1b38373015252ac80a42298aae4e840c285a1085645dc4894133826608a2151c0ef0d1e01c41988557114903be077870f00e2155c19886b1037206fc0e192e3065208ac44985bd054503be0388557066203bc04e82f306da0dac91b893f0a4245bc75581d704ca39ea179c1bf01de1ac4194810685c7056c37d429b8e3245aa077c1c7037e03bc0e188f300e2155c19886b10e32) (q (ReplayFast.packedGroup 6 0x3b94409402ba07e069409f80b9108241a402180b3027a00ac07980d921d6019404890b921d902460d2813f108241a40218b7b214e04f407680310022024487381990fca437c14880d28123069409e802b052a0dac27f809110de1a9c3868132817340fc02290e9016602e4834804301b201ec09f8ee31fde017c0a390f10986131c87590f30d6642e48768089070e049401390e7062a068414380590f9218848eb4125a07e41a402186af034a04fc0088ee31dca0a4428f81e5089604941b580911036583a092d0e70342034a05cc0b3008a43a481f813f1dc604240808089017243b2086c9a521d504267f7803b070e0422080c057004e0c52059d03f027e3fbc01d80b321e2051c834810102172dbc084d0ed217243aa080c13f008a43a47f780b321e2051c83481450b421abc07d903f007643ac85c90ed020203fe0448ee31dca133c37d812508023972059d03f1fde00ec87080ff216a35b4059917f1c2103fe02290e901fe43b41c3805907b2173c0fe83c3284e24fa07fd03f01733fbc01d8409085e024e06c9107011d011681f841307261144022809301e6104c06c91070555024e0448425125501167f790e1207e02e4209874b0fde180c02287c7049a094485a809321e902e694780b881e710d421990f50d0e43ca070c4130671034e03d82451f4a093487a808d051e4a82008c01103ed02f691780b9935e43aa008c01121d203a487790eb017a02e405d8487207e104c11e401181d243bc00880b5886243aa008c0f301d243bc05c8011016a43c426390eb211a034c7f78c652332165c41e90a7230a06f40e18577113d034e09f80f31fde050483480ff09ed02d600880f309b63fbc05a8145028e0c1c2d09068816b00447f780f3017a02e405d8487207e1ecc39d9253016a423441e90a7230a070c2bb9486816b03cc1838105037a377a008c0f30cf619c433e80e921de02f405d80b51dc63b9487380e1207e14147f790e10502004487880d30332429c875810b0f661cec91785c3134a0df487682e102121004092410b828e05d483440d39fde00ec03d80f301a634146b681d9105d004687380b5017a02ec28290e10502038481f8fef0076017c03d80f301a6131c875908d033a00443ad8d0502824cbc6b69069134a076407f877921d903ce079810d21e203a4877822b21d2042c22990ea8217082405a80bd03ee02ec28290e11fde042c3b6422b841202d405e81f7017614148708fef045608d43b6422b841202d405e81f7017614147f7810d21e203a48778ee31dca05140a3906901f6133426588250df60492104c1f701d243bc2008208821b038481f80e921de43ac0fb80bd017202ec05a8ee31dca165c282822b024a08f487483d9021a173c87680b70b0614241f4423d81d243bc069833b0fde4a3c4d74125a1c242d4092917f008904361c383d90b2e01642e7950106a602dc15983c32416131ca30810c845710040fb80e1207e03a48778209881243b42098e5d21d107de87580b9017602f48798487207e082487681f7045508d6126825904a242d486f805927f108ae05c80bb017a121c81f80e721c2042c05c80bb017a03a48778487207e3fbc21980d3220e180a104c0e921de039c87080b9017602f4243903f1fde08247dc8a78841302ec085c24d04b2094408590b483ef03a487780bd0802104cab090e8824b3fbc6b68e332169042e77090de81e7038481f40938cda437a035c09305ce04940038b1f06ea1c442b0806a8127024c035c0f307a208f4104806b021614fc650410b996e01ae03583750d2653dc0fb40f38bde17d411e806b024a2204151852303ed024e08580930bea0dd2049c0f3024a01ac36b809303ee41fc40f888129a208f2079c0f303ee0a8c035830b0f8604940358881047a4bb4abe410b847a03cc0858401024a01ac44081ed0dae0abc28c86b52992194caab87b50f26145c119823504ba098499b803b0ded0496092833d163e1b4c03585370d7a24442308992824b0cf43588b1f066201ac126822b07a60f1438c838b03fa024c75d85f106360a6c2838ed0812701ac1268125146214fc04943d38e320cf40388b1f0da60cc40fb83378d1a45a2115c23d078a2c7c19e83310a6e1c64115916d0d6e0f4c1f583371696424c2354337868a0cda1f5c33d00e207da1e9c71922da2c7c1e2833d25de2114421882722a60f4c5d78327160d0f4e36b904f03ed0f1658f86d30a6e1af219ec53706622c7c3698fb106e90cde38c859f0e0a099c2df42a3993614fc658423d953214fc54a4209993a14fc65941f791063262035c10b067a0dd41e2833703ee027418283330a6e0bd4965820900d607a429080ad05461b4c11e42a38dae0f4a104c6d704120a8c827860a84130ccc18292cb013a14dc369820903d21484056823d888e0fc41f584f284131b5c6dc94df047a08221e2c33d078a0dd21e9c2a3209e186a1e2c33703ee1b5c079904f153101ae36b806a847b122409a823c83ef07dc1828cae83ef14fc0fb4375993e14fc65a436f869603420fcc5ed001507de1828c98803707dc0fc801a8217042c43c8c88821714fc08543498a42170449f433d8d1614dc388833d0692149c3698b1e86930e2c397433d86660cde592853f16510c9e29b86d70a5a1bd218bc34920890c562f58316860b17d428541e3a87e) (ReplayFast.packedGroup 6 0x43a2013ce2f21c100560008011207e005420e90e920d2004c85380f1080200ac87889b10eca1e044ad90ea802b00548748449000241a400990a701e243c401589b10eba05a4713850902d6028c3af8fee802b0044002903e8027027c008d0f101120004834802b1fde03543d98011214e09cc048800300ae43a2008cfef005643c487587b30e821ddc39e87750e7648bc1ef801121e600048348529000645d4874849f06fe365c45784e7074210fc15440119fde035487890ed000241a47f7803d005600441ca90ee802300048348fef007a00ac00884430026005423b80730e7648bc1eb90e9136a43aa00ac00120d200f401584010832008c81f40139fde004c2c290f1000241a401e802b21d2127c4e340139fde004c85a802b00221914236863b21c235b487a80db05063d343a187ad253a0ae481f824d24b5004e1eb8001002201642e7846508da004c1df8837149a11e41dc84b88027107c23b854d077d000e87780d9000241a4021802b002643c400190e9093e0aac070874b002a044a001c01321de036400090690086022c01590eb0862024c200840921da02241c3802705c23c6c85385091fde02440014027a1de43ac21890f1005643cc2c48def1fdd004e877800120d2010c0158fef1bf643a40118409001e43b2002c00500024ebc00080b300a610741c385f7078d0016008841d24b60ccc1ec8f97000a13b42578982801f0f6400790ef0886105c1dc400f9fde03648758431000241a4021838700563194039924b0e761cf43a2922f255e1e141e58015016a423426390f3001e429c0cd9345011e14242009542801f0e1c87580d900560004834804300e61d143c284310e7648bc1e58015016a42340d584c721e6130c032807b011200440a98b7b004e112c068800f04f6004c8734027a1d610c4015800120d2010c06c80730e76019403d90f5004e439c1478012804f00ac00090690086036403987450f0a4b047718ee5004e0c3487085cb08b248f405b855f145102d60158c65233210c441e93bb214e43cc6df82e081674ebc7cb409f82ee40fa048c00120d203c439d873d02d24abc0b580110336066487990e70892163427f809080af14248ba404f936a56444d840019dca3b8c0008057207e0044027809f00ae40fc000818f1dc63b9410b409fa7d6027a048d0df0d8e438202bcfef0076015c8748001005605d439c809121de0424011840108120ff48764091805645d4876806d21d5015e000805721e200ac7f78dfb0b3a43ba02bc057211a3fbc26d8047000200ac0118dfb0256100487790ed088616642d086af0d86133a02bc00101221f6402b90ea812300ac0794057935e26d4877859921e5008e3d980d51be50006000802b004640fc3228fef21c202cc3ef402380023b8c7728ab48003024487490ef0046015c84680b50001015e02b80fb017100068758001032e03b2000d0ef00560004069873b024e3fba069d22f24a60f2c00a92cc8173052c08f4091a1de3fbc01581851bf640fa022c0110802102c2ba87130f9a43b2011d0eb01720114878802321de124c0158ee30902043407d80d30b1243cc0c2814b0b4213347f7903f110a024401d806d21d2042c876810101fd043601190ef211a3fbc0158c6501e7466441e80ed82ea429a069c04521e2008c8778493005613943bb8c651fdd02e602290f1004643bc249802b1dc612046dd90eb0df2047408c8593074a3fbc63291990eee13942c490f3030a06a40ba903f214e01b441e90ed211a02241fe8165023502464d7804708260fd2022c4eb004643bc04884ed09de0112048c02321de12cc874849300563fbc02090a30e7a1dd409190ea808b12cc87484db021e00ac207841113c2336c5134023805600440228023012211dcb1d90f308e6086c27787970fed0246048802321da43a41c084932186064481f804708160e743e5922f0219008e0228011088611dc01184eb21e1008e02284430122136c5fa83f7006a008c2dd409187ae011400890eb096a015c0158ee31dca15d438987cd21da2564924903f00da3fba022c0451dca061c4d1406d870a10dc43887b2808b154c372804480570044772813f005643bc7f7809121e205140a381a520d2168435780b901a6072c9b791c30d361204362806d1021034e772802b21de02447f790f1028e41a40c38ee30b3502e67728ee3002204fc01590ef1fde02440a281a521e2051c834847103964dbc0c48f148123024481f8fef0076035402f807b005643bc09f863b0c8a43d48708283016602343a3874d0f5a0aec1ad92c50fae065409890f281670934128825921be0ac485a40918316063401590ef008b3b8c7728958805743ac2188065005604fc0088ee31dca06140bb818d20d2429c0788fef01ba05040a3803d211a43c40d28045039602cc04890e906fe131c879886521ce0f2c03e87d5251e48d494b8f7302d609ec87a8515090e112c87640b38336131c87940919fde037403e8ee31dca0d8c1b890e721c21f9414090df1f3a35b42e7826a808b00ac0c290691fde051c878818b031a3b8c772885e80570114874802b0346429c0d490f3019a40fc875809121da0e1c91f409188122252015c02b012205147f74091816600ac846813f1dc63b947f7814120d20244730839e812302cc1bc802b211a3b8c7f7814120d2))) (q (ReplayFast.packedGroup 6 0x3c4065813b0352069c3f0830f01da1a9202bc6e30f5204c4199848100ae03340bb80f183960e7c05d80f0826f1b8c16b87a90666120409b413185b20b5c199837709ea04c401b4137887206140bb805682630ddc37187a9026256b4196413185ae00bc37180a505b219dc3578131074e1e24259814c82631b8c1bb87a91aae0cb2081c18504f103a6279827880af392cb0d956a8057006c09885f70b9e17d40068c80803717d41a5802b01d21aa40fa81230262006c66f8057128e1e5c7138659026d015e3cb870b066613cc2d8809500ad006e2fa802b01d204e43cb8131003604d409b401b8d521a340818cf11c4e0c1c00d4137805617dc09885e90da2354464081c5029205644b9814b00d604da0a5c48127ae047426441498b5e582a074c02b01d21e5c38585f70d5217442fa8679029225d45568701028a19220a4c6a90f2e174433d85f5069617a40a481f50e6e33e20a4c22324aa1baa074c02b01d2048a098c02b0246025c015834b03ea11bc09187970e161b443468337239a172c1d4876303a503c63f082748057253429a893701e204c42f485f5132e01ac97885f7029213044a2893129fe1aec30a8845005623220a4c99700d64bc43689353287a51cc47b41318bea254a078d2f10bea17a4078894512a6253449586950a49041636c87b705ca2a840f68b30818f169c233408d80e21c7202bc24b04e9003e00785fb1521011e0318ec8801f17bc007936906421c542fa85fb011a07ec0e3806b179a280463d8d17008e07c42c5942a808f34a426f8d16801f17ec023808d001e174c38a86a10bea07ec02b84d50cea149c5af806718f6071c035830280af1a2c2fa86a126d20c848e181b9027a123408284a12356015c33f400f8bea4da48e185370a9621f4063800f06ca0b241668a2b2a9231ec2518302801f470c9b4887d0aa2152c3508321037204f4246800f099d031e8e1936910fa15442a584d7018e06e4007c3670386003c51592b727e5031e1b9936881234adcb1d9436811b1c54345838f01c645b402bd369238619ac19087e71031011e2e991c3012217ec023838f0d7208345c84047a6d20c840e385fb0bea174c048871503f62184023833126d20dcc0c48175030a015c36a4047a6d20c844ef85d3012217d438a85fb03f6071c4308727077e470c345837303721b549ab81fd027a0934a4a8131018e3f448c5817b1fea40447de8fd9041a011c06b854501190246350936923861a2c15b86ff044a089ca068021005a00c401a81e10196033c0e38a070baa27440484147a6ae476a0a2c4ff0ff5050e51e94af0c2e35520a0c483025e19bc29941338d82034438282950c9104c60988fc3200504c635f80c6825712041c641298db21c0c3db8b10824f47bc5d7411b97de35746c98daf07ca36ca084c11b0212282c07f800a823704242fb8a0a82271294087802503d22ffa084c1090c222832084ca0f0212277a07fca0f13be044c50580ff023504962a8843a82471e5c0fa836e8237118422d89cd06c2280a089c5f7140104362d382f703e24af2085c3311f35042682789ba820317d463d40ff83e226ea07dc6170a820c0a079c6d303c503360d385bc817b033405e400f81d2003a077c54901dd03c60f5806a81db1aac2b240e18d9a125a06ec68505b5036624584d481a70ccc24d40bd819e0d3a05cc4df04220e643d240b5a08a0bb2059c05118f502be308850e80571fd4400802a814b12041e740a398f2028c2fd8cb48147028c2f88c7881472ea463c80a31652118405740a399621a545d48c79014a17dc0518cae814b1ad442287b1102e2ea463c82df0cb60294057c5f7195d029663c85c527ba0e4ca788c88814707c454c409393b22c2c0888b6c812319fc2f58d0280a302442fa85f70b9e01442a788550316260a028c551038e014431d85f510360f42028c5f507a2014434683330c010146048871700a219242fb85cf0bea1a340b886330c0218d4678818b03820cb444589610375014605280910e2e16142e785f71e5618f42f48e5f00a2028c841826d1c3617d40b887052682024c003888b1a1d029604887170b0a173c795863d0bd2397c02880a3210609b40c18cf081471b4c0b9922726e21b243918205015e181c35c959508261d2407b807f01b2018c9cb409f920e3312049c1c1029102462fa85f70122206c005409187a218d43198091001a23840dd409187a218cc31a89530375023e3578cf881172bdc5328a4b03e62a2a039c97d15da2e0c0f68c0680db087475d40138af6004a02bc2652661014e0f4826e809f484c5d7404b88da0fba022c34b0e1619241a6934080870834000402b88f6050a013c731281a09c2011c2c9065e0d1446d92830d520d2c0d481290b55005634480a4802727544f381ed138900162bf816e80071a5417140019fde00048348005000643b4875802b1dc63b9403689a5207e4cbc3a2842101b6009a002d0ef000a000c87690eb134a4cbc3a2800120d200ac2108fee802311340e6400f8b3258ea002c0dd1fdd000e0088003207e0014221841907b60ee2002d0ef000a43a4015800f0e76428c7f7400f800a02f487440039fde0004834800521d2012c008802b0006167401183db008900160088005001e40fa008c01521e643c4875800120d2004c85380f1002240fc015804f000a) (q (ReplayFast.packedGroup 6 0x17a44a140f5933e3ac44ca40f380e2005c078c9170d2e1ad406640ed8bd201eea648942802f248c00b8845104e24f476e894a802f1a34422880100fa020400b871900a2028c03d802301da255a03dc8df0f4601ec03f88c7114e07b412f86151295005e00b868d100201f404089570e32014405180ed9d86038c49a40178f62005c46388df1206551c45340178e1e200403e8081093a005c4978eb1126903a68f78fa11db90336066895081b30ccc13b827523b61952066c5fb124d0246014806a803302442308bb30d261ad44219153108a209c30c86cb23fe54fc06680a30a72021c5d38bad090600645d740cd80d6024430c846108aa2eca048c4610146033435d8845109e205c41387bf01b214dc035853901220bd45d7812717ee0e4c07483df1d723094127861d0b1e0d72074c68f114a1dbc5d3409181222e7a06cc619019a50f43668bae819b028c27189df09ba46f45d2409180e2028c2308baf0d9a024435d8845168e1274035409189b6138c4ef831b098901760dc873680930d041a1402980ae0ccc2408555237a00a406c88b700921aac01987ff1c961362019c5550666018401989830052155419980d90372018402486ab0326025404e91bd09024f5c45b820f00ae3a3c0a0813d0122244a024d1bd0066015c194804907f60172024c20f090203649eb80290aaa0ccc0c9809d009255241c988b70066015c0038cc11a9e03b446880cc81b3036402e8061021e00cc1078057000e334c69d8c37033e2f3a06cc033237a083c02b848101b213a425980e90656001c2ae873481d31b4c339866b101202a43cd87ed0372168432f40d98da619ac3f380a910920d442b784d3038e06d2019d1bd0aaa015c24084ed0d420e34ad64029805204648de805701d200cc19183fb0c8641c2019c02902fa0ccc13c811d0232021404f803704ea03a402b914f00661c4403085551306056a019d07101e602a2014c0d9005200cc074c2410b9900a6030848127ae1554ad6833301d200a44c183c2805312049eb8333004200a2074c0d905921204788809d060a0db206cc06101b215548de88b7066603b4074809d0caa183ca16893e81db1554ad680610666260a074c555237a12049eb88b700c20ccc1e181032a4619541ac40d98aaa56b424093d70756057a066c87302350296277852f04c50266199879701d1018604c806100b9027e99582788133164c2fd91bd00ae0cac6dd8099014a083caa183510aba027c88e40a589d63e042c98dbb02ea012204cc057000d01868de84eb00ae19ac24086770ce604ac4844057890246f402b84eb0b26018435784d50d5e04e409b406180c21a3c07680570b261abc240880c80af03b406c855500ae1a3c35780610902076c07695230401015e03080ed0d5e120433986dd00ae1d5c07890430979015e03084810dba03b41fd805720860bf480a84bc80af01848de84810dba015c07680a5006600d436986730da21abc19985e70c7a3e947498275116e12f4337877d0131029624086730d1e03340789335014a13a44a083fa81e31b4c33986af07f61d5c17e83011691033636e86730d5e120428084bd014a410c3ab40a58da61b443578783266a06d4a2a80998262244a030d1bd01da015c35784810d1e0264052820f00c1029601680830b6e2ddc33f406180c2164c1d28481076a03c408c80a5019a1abc347803701ea3b648e840f5814a033402b86af2bd201842c98481076a0e940788119006e029427580cd00ae1abc347813b026e07943578cf91c8a28b2078c4eb275d029634780f10d5e018402b8481013203b498185b7014a079428940f180c213ac02b86af090219cc36e8909096e046409b84d4813301842758dbb0902260423e813901321b4caca813081330184240868f0dfa029407690d480c3018407680cd0666120404c86dd097a3b6416482790cde302204cc0f100ae120434791630666018407680991a4a09c407a81038f3e4f5a07ac3330c86268a04cc333251603c402b93030bbe120434786fd01ea226404c829116121abc18c83110276501204cc333013209e207ac6af02722c2418c40f181da036606685fc80c30474199928b0d5e1204347806101b203c48e888d281e3040c3578057063201849818cd50666120434784d509620da437640d980ae0184981810306661abc34780350b66036425886ed01ea33543578057066603c207ac33300c2015c98185b3006a253a030c1030666052428082e70c7e1b24311804d00c2052c01a837d087205f474a82c10ffa03d43b48721039e074428886b882971b4c36886db0902052c0a6918f015206d40088173029d0536357891282970fec35784d90da619cc357918f01520bf4a0185e682931abc24084b309a904de3698131070e358a098c3fb14ba02a2081c11d019a04c408182c90659040e1998102826304e4199928b01da033402b84810d1e0fec1d785fc81e3253c1b4831881db25542aa83331306033627684812aaa015c35780cd0db619cc369875501da0e9c04e8d63043103b6240868f2a862502066c3330aaa3e6a065c02b02e1015e16b8057019613b427784eb0f1e0ccc0148099087201549ec40cb890223a202bc0570cee41c202bc6770666085419980570bd64b241bc84f480af1c6416b802f0f5204c433d867706661a3c09b8057030a) (ReplayFast.packedGroup 6 0x246346868b0bf9019e14980ad044e088c0108031248e19a43478117023e386c79e40098012019c63e40098bde0022033c0090bea31ec5488067174217e463f40698c7e2072033c0b300ce01a404880cd0a7600a468e40918a6e0024369809106663922034c2eb0011019e03480b701d2019a034c06701662d54173806880cf02cc004806705d630e2059cba101661b5c00485f518f62c8454894a9102a454c3c680090a6e1b5c29386d318fe31dcaa894ba8167019c034c0090bea31ec54881ef049a14dc0fe8c130a46317c18e8ebf0215019e548800902021b5c0868ba08013320403380b30b72002417a406780ce31ec05a8c8118f60264005406799021a0c03382f5003a211c09681370e5a0ab43088d2b05ea2ebc00e88450fea1ec440b809d02623464431806916e104de2dc82e900d63204098c05705e904b664082f5003a21142dc868300ce1254248876680d31264089400998f6002403441239d4600aa05ac0e90015025617a806b03bd00ae04c8095016a00aa061c8ab0ecd0256061833325960d2c199809481871a0c05a806b003a211407480bd0ece030c59580ed8c222cba061c0b50032185465c40bd92c60064455409582461e5c0fa82cb012902d604c801d108a02d41a586a70ae2014419992cb037502d62038683083623841f1897b107e1d9a04cc007001b003408e8098801b02640ff8099001a4a1451d40998e1e0c5c05a81c3013203b205ac0c3038e026438781bf025a1a9c09b80bd068e02d406881310ee504de22887070ab200a403580a3234a1aea098c347017a48c416387088187071c04c870f018606fc09686a70e0e1564014812b80d60b3c05140c38132485c0e181bf068e0cc4061858d0e12121c81d802925c5030e0e180c3025504b6014808c82571b04a1b40b586624b2a04cc023093a06fc9f1834506621c3c25f855725c602d200dc171023a02642e780510256006c003412b8bea17dc64040cb9736083453d4099860a026402880ca813317d408e832500a217a42fb809924be0adc113940d15562dd204cc00d0bee17d42f4812b025a22fc199800b04f21c2c31e8851013104b60008cc1041a30da095c5f70bea0ccc0c68982823b04740b84125853a52ac31b411da0ca28ea079c20f0029029e3678dce814b16040d89044802b02943cb8cf11aa242ac028802b000e02942fa955b1a9e3664053891d11ae23ec00a88be814f1a9c24080510056029c2fa80f3023a46f41c6411d896625da079c4812baa014401590ab064a001c35386d109021a342f48d030bee029c277860f236235b455d40a789021a9c368868d03b6251c079820327ad0296368870b13460edc028802b0f2e4ea405380a50e66063c21440f380aa1b44aa640dd803a2114341876708aa2a3a03dcdbb097d007600e81c701e5007608e80f30e2e1aec26d86b50d221ac400e80dd0a9e11b4315828b0766168c403856d090e18c410f864919f201ec0b986690316085a06ec12502560474977801d01e601440438d111a7203745cb412b816603ca092c5f1003b047407980510e2e1ad434a864d0c9e1aec9778dad1b6e18440b38125003a03344d58501075a0e4c6b0853d04b504960e080f2823b03cc07fc051123602da079c0ff023a1ad434a92ef024a03fc079811c824b17dc69b411d823a015c35a869525de04942f88b87003236b2092cc7b00322d5208ec6bb0d6a1a5497786b12c3a17c44d340ff81fe028c035802b0d761ad434a92ef0d6213745cb85f11af6268456885f91b0103fe35d86b10146138c8de80fe808f15cc5d24017802e011a08dc0170259046600b8d048207005c74140f5802e4e8a078c017252d013e00b92668097005c8fb4009801203d42dc80b70096040c5e88baf25de1a4c422804f07261dac0788087052d03c641385a90c222d4a025c0090aa2046407885b9016e059c4228bd1178a2ebc5e682b50c3e012c5e141198b7202dc0b38845102e06b4081c00901e307c454840098b7202dc0788009108a059a07ac2f303d20026356813f0b7202dc078884525de1aec004893a81e3205c8f78c7e81a701442fe4027a816009a04ac0d3012a0c7a007c00f0efd033665680cd01e202dc2fd8caa81e317dc1758d2281db23cc15f40cd819a31dc07685f7194903b65d38c8708c22c9c2f88ca7041e50741cc8c94819b03345d38ca508c20d8459340cd8bee31da05dc0bb04aa096478240bb9d66094475b4081888a25aa03fc2470492033c800407d848e092405d956880f30b241a49436802f252c07680cd1dba20a442387d10d762fdc26d8393002e3cdc03f4017819a03b476e88290fa22fdc1c9801706b6001c42386bb09b64bbc41687bb00fa020403c85010ace03d203fc08100fe01ac7b340ed81e203b40b889a881e303b406680f11052211c97786b5135a1a5408140f181da03c44a1893d019a03ce35881f881e3020403f85ad288618344d686150c262364182898481db24f4066801706b6001c074c051005501eea38946c80f3033435d84db00f2049200bc0cd002e03b403d811b01e101ee06680f3002e248c03880e925de01ec4d940f381da033449180f3002e248c06692ef0236046403d88fe8237033400b92ef01da248c4d6807b8bba01ea08cc1f103e6033400b92ef12462304011889a81db005c07680cc8207)))) (q (q (ReplayFast.packedGroup 6 0x3cb4763805f1c4900e6004802700620084009868d0dd24c9c0fe9331049a00e402a803f07b6016423f8e46807f004c37085c10c9100ee004802707ae1b9c346868f00da004c370800907ae192430e80310042039c00b855900763cb47778ec704fe00fc6d3824d00e500ee009800907ae00c416e81770042039c04482f1007600fc70640898042039c0098f311de63b2c714827f007e017e12c8da68063009c0108237001217c400b80130dce1a34370868f00620e4c1eb86490c3a1134058802b00be039c036c15b264e109c189405f8d1a1a2c578872b15d500c6004868b004217c46f880170dce1a3c6f4803101ce0324700844d0c7602c42118df50056100c5634031801237b40098ddd0d1a1ba499381fd1b864cc412680d71cf2102c02a874b0182371c3e78df512b60f6c6fc402780261a3437480270c3a00c402f81fd02ee09d202fc0170ab2004c3748dd104e201ca02cc01301aa3ce2018c0310dd200242f88017004e004430e855900260164138805f00e63ada02fc08900da017a044c03d007600fc706817d1c8501b623f81770175017e01080e71dce3b6c1408eaf007e093c6d340598dd2004c346868f008301640ad81fd02164cc2018c05f001200842f88017004e004430e80130062010416e83dd00da02247778eeb1dee3b9c77984310502100c07a819d098e39b2044c021002e156434686610cd21a2c117827f08fe2244126874303fa1eb415e835b154201cc003818102d901b600483dd004217c400b80270022004c79a8f2d1e523c947828f311dbe10c4142840301ea06742638e72808318ec0134031807a010401d8e5902fa388a013c017035e021400480210be2004c370868b0d1e19241eb847501020a94013802b07f20d1c6da9109064a01040368f210002093423f40278012004c370864908e2005c22283db00421984333858309aa1424013803500623c1478e8edb00cf10fc39240318012004c370864907ae00840188f7d1e623e8c779822f1ef500d67c98e5b0e7e3d2a018c0130dc2192400483d700420e144d287d5265e4d843a287f31e7e3e2478080411121009e0108ded1be2376470080b50c0a0fb2010c009002e03ac222847508e200846f68027005a00c40d7808124161e842c182a11be237642848e010fe22692018c00901d611a401894a7006a17c403382248063009c00480eb08e2005c22286e70cc606a41e6402d8dce198c0428089017e0f32010c021004f019c00480eb08ea19843708667014a17c407e802d0afa23aa010c067001203ac234847108ea005c22280130dce198437486e10d16199c07c84d503661e843b0829f0be208940598027004200c407295ef017604fc11c87df064a387207cc00907b603aa078c68d0d16157417a857880cf004c37480090be2497c059827101d60f6c23886610cce135404883011eae019c03640eb8012005c2ac80130d1a1ba4370868f0c9217c4202861d2c6a1b7c92f8271004200d40398dd11d9e3adc76390c51d663aec02f843104fa0c0417e8e691d82067445d80f5251e10041e389af1d8901ce346868b0d1e0874015807281bf0c947a1407390d201ca00fc013003e3ca423f8eea803f004c16e80eb08fe3bcc1298ef6802f005c00486610cce0f6c2674017822a378408a810d1b9604046fc8ded00ca37d46fe843301be1a2c0aa80171bd226bc947832905fe0c040788de4802f040408a8df9021a372c0aa8df51bfa10cc06f868d0d161a3c1ec8507077e007c2c2840114ba115c07c8de50fd637540d08016822b040400986e10c920b749e88115022e002400986610cce133c1ec81191e963d1c790837f008209a4118822f1d761014000411980261a2c19482ff060204647bc8f291f0a3d9477584310502068408dc22f023504660098041023e3e547968f691dde10cc0d08281045e046208fc04100be004c21889af06fe4a3c134810301e23cec1178efc8207004c773822f1e4903c600981a1020603c41408ede822f004c16e868b1f4e3ea47a98f8f087a00241ec83291efe0bfc1808d971ede3bdc9478102822b1984333894881d7004c79a8ddd01d63cc2086c12127a1037e00982dd01be3772085c09d0625040626d8bc081cf039c0808dd1045e3aba080c2310531039e0098ddd1d6e08b476f40b380261a3437481d5016502ee00980bb1c3238341278e1481ab045472640b7816e3cfa064cde91bda37440648dd4816f004c7948f2d1d6e032476f40ab8026036c06a8e18809b02ac6f4804d1ba102ce47c81fc815b2b541cc8ac68157010401f8ec480db1a3434581fd00d9004e009808b8be20022033c68d0d1e082c38e401380ce02ac009868b015a1a340fe816d065a087407386610cd2474c1888006802702b403380ab0026019c330866901160dac188408b815a0b1492340138d161a340fe868f0652378475d8001043a022c009822d00e22b3c4b28a74815706fc0598067015a0a9c32280aa816b37546f685d91c0102ae346868b0d1e07f419291090bfa00047a98ebb09f20874045803f045a02ac88a802b02f24d9c03940b38d1a1a2c33385fd012313e45c6406780ce49741498227012213c427c84db015a1a3c059802b0c7a02d434683010612131c75d8f611e863d743798072816b4f442ac868f025502ce056868d0d1608740b683731d75) (q (ReplayFast.packedGroup 6 0x11c6dd802301a60062011c08700ce205c01180ed0d3e01c2011c02f010e0bd400e884322a6211c033868301da01340118016809b120c54b88270d061d9c5998b2f064e2cb2023c06700da019c40b82f5010e16e45af804700e21a0c00e884700ca2c8a023c02f00ce00641858046805f0bd400e884700ce205c2dc86830056155402692f1253e005c0178b5f0ece01bc473830b119900be041802f11c2526400c839317ee2352026c2f5069600ac00e884700ce205c341804d1b76106c00c8c79165e18445fb80a70726005c039c555007e120c0978267031e0eea038cbf71709013617a801d108e019c03885b916be1a0c0368503009901c6591830b174501b62dc8019017a028c3208b2280cf211400e82f4808f011c0438ba300122c641c9941d1759011e0338ba3008e2fb41cc85430441011e22a8543008d019e30c8af880cb0e4c28180091f56005a031c02b002e007442386830a060374511851b0a76424c55e404f837e001c0df81c1237a00ac03581b70d06007409a8845108e018c02784db09ba16d43968c990c8218440238b8d091a12241aa815707c2350a031c1c10145013e8de81c100d60b3c2ac813528220022025c04f06620b24138931d04f2148412683ff07f61ae4031827f259e1b4c1ad836702ee02a41608e272b2a4b0c95d842d0095013e0df83fb06620d6c1b3820501520dcc00486f100ca1b4c12683ff05024b0c0338e272b2a10b407b804e80cf1b743698dbb013a24fca4485d680bf07a402d8cbb156607c405640598e3200b202ac71900770ccc01d404d880e005a008c01103ad010600880e2807f0044452403d802220c201dc011071500e6008871a806f00449f54035802245ba018c011231500b600886ec8047029c05140219e46103200fc01106621c6416482ef0716005e00485fb1956005c656802b01e6329400b8cab195a00ac10780f300423a8c00f4021802e32ac656802b041e11845934017995600840038cab005a00d46558b270062008c65280a3060a289400b4031806a32ac349801d108a209c40b8b27015e1b2c0148030806b00d45938cab005b00b4a9f8ba6805b1bbc01640358052004484493eb003600d4652806b1956007442287f50f62205c34986cb174e028c64a811305f61374062865d078100d600d8cab003a21143658ca500632e9c6438357192900866558031006a174c01085b9006e225c03c4037806200d42d38cab001a32b4349805b042653d201ac037195600c4038801d108a205c0068cad0d9600d402d81e923de36546a6808706ae35ba01ac035195600c4038801d108a209c40b800d195a1a4c0578ca8806f00d4655803100e200744228827102e0034656869317e6021c5f181bf13be0ad45ea80af175d00d66558031004301c40068cad003a211440b85b90bfe47bc0108126806332ac006802d87a23292013c5fb0011008e0288ca480432dcca9f8d90803f2c0c00c8bf0802f11543098b590036352a009c2431abe47bc6b24011803e002400986610dc21a2c33380110c920f6c26a801705fe054419440178026378479086610cce002400986e10c920f6c26a801f004200d47b080670001004600b801f001217c4008401f803e0084334868b0046023c06f40238026007c79280211dce09fc6f280db02061a34347835b057a1eac96088911c9e01dc01e8ec1027e051c72a401f8cd21ba40108009002e004c37386610dc2199c01687970aee246c11d80a50c6a18ec013801f06f6121c21380310632024401184c7007100c600b80130d160ca455b81c8803f00b400b8577047618ec013801f0042004c334868b011e442419282dd1ea63c8474d80011e963d3c21782810332046a016c0090dd2004c346868f005a11c427883dd008200b401080e7038e19a4010868b011e0e22016c009003e199433080210be2005c00986e70d1a19a437486630dc2199c0188319012206cc2638139005a23d4234874f07620e8c3248037089a0f3412b81252662079a01cc0210d1a1a2c34781fd097e087407381090e3e3b42016c017098e06cc004801f0042004c373868d0cc61b8434780390c92111423a83d7005a0f342b194a704f60a940ad948500fe039c026824d00b2369c8864039803e002400b86e70cc6113431d8647079900c637480130cc21b84345866701e20dec194815d1689009e1ef801700261b84324844d0c3a008434686e90d161a3c015931902b651ac073827115d62bc410e8590803f009c00b801f0a52058c00f802704ae005c2948449035e021400486610dc20f74278920b026608a4aca4027802e007c29484490012004c373868d0dd2009c13c809f02b64d5c1fb87792b79009e00b801f0a52198433380270f161352013c017003e14a41ef80090ab21a2c34784db09e213e490586ef005603340138b6d01261f6a013c68f001213c4035801f07be005c2ac81610a52482c37780cd0a3a200c3e8868b09f200ac08485f11982136c3468c9f0fb60444a6d8c04803f005c010855900261b84018803b0072039c026803f0c920b7430e80750e8a1e1400f824d004e022417880731d8d009e01f80270026005c0d786e10c920a742268486807f0024013803b0072013401080e70062005c042801308ea11a4040863b04f600fc03e824d1b4e02da01fc02101ce004c055808905e2) (ReplayFast.packedGroup 6 0x7600d8006801f002c003861100310016014800503fa003c002801d005246f4000802325b60cac037835100fa4322011c07d0c7d0016011800f0009008e2fb800f00c201f4007800709d612042c995d50726043c0118018801f13b400e86a1001e120460f401d803a17d400e80050bee00762aa8027003a015c08780090b260e4c00c800700fa008e7528064803b56b4003801d0c32120402b802300ca07cc2e387c500da00b6980802080471c6403e81fd00d10076ad680570079005e1cc80158d0a04a2009c02d000d00363698016801700041e8400580160006013808b01fe01fc000801501d2001c2d3800d092601ac00980230009004e00080150025003600e8001002a03a4003808b00661864006804c8067005400080e900fa022c03f8001002a03a401180ff000e00742d3882b001a01aa00ec001002a03a4045807f00e200fc00e8023800e195c032803d0106539200ec001002a03a4045807f01fe001c2d3807d10561504051401581fe1c2c368801b006a083c01d800700f6007464b8063002a019a00ec70b007601ec36880350036001c045807f02fe00fa00ac0fb00390006013800080230b4c017400181161c2c0008de30c5239aa000c00106c20042000c011011601fc0118085002a0002011c01900421a9c008808b00fe00cc0118043002b00541924033811601fc2d6802f011601fc385869d2a8e1ed43d7879d0f7246d419a92d120ed004601f8011006317dc0044011800e0044010802d83e20192008c0070c2e022c03f953700ca001c01082f7005d001603e882a8007002400c80790be201fc01682c916c650dc231847500220014001811d000e0cbc03a8055197e005c410804f0bb602240424005a0ca0012008d06527c60124083831b021201fc08e80070b520cbc1648719006601540258031002e004481d823700a6187c03b80410172011a029c00704de017c395402d80b60d9c38c82c90c3a0474003832f07f600b4018903b0eb208dc029405b820e1c64164805b019e52ac910832f005a00c4a16903a80b70cbc83282c90e320154025805d0062004414e903a809f016c08e8007065e0b24046804e8113022423d86cf023a001c2f8807f047e00ba046c55b10cd0226030802a80f311a403c40878be201fa003c0071975021600380ca8107001c4c54081800e041203fc007198101f6003821c80f7001c6cc4077800e21aa03ac007067d01ce003958a80e3001c447406f800e1572036c00718dd019e0038d4480cb001c5d84063800e2faa02dc00715c9013e0038af4809b001c5b64047800e359a022c007199101060038da8807f001c648403d800e2cc2017c007184500ae0038c9e804b001c6074023800e2c6a010c0071541007e0038b0a803b001c56a4019800e331200ac3310aae00fa009c00701d221b2006cdbb0bf9001e00681710026008c0038019002a00dc3588390802b005400e4019838e004a003c013038e001a009c0090056006400980a3003e36ec04e80250aae11a43ac842b021e001c1c9801d108a1fd42538c98803f004c00c868300b6001c00e8845003e32e464586130185007e00c89668027028c006802b0026007c00e8845066600643418021002e152c298935700c201ac061802f013a11a404d933125c20b0c79583f10cb20362017c019070632e2010c01d109a1ef400c802109ba00a464c40219f16006465e401f803a210c8a980190e3200cc1648041037e028c00b871d05de32f2009c0070066004c027808c8027001c019806b03d2006445e8021108a210c40b91530a8e012c38c80350026007c0a1402b80321a0c015806b007a001c00e8845005e030a01ec02b00d600640068719008200f401780dc807b006400688bd005e0252015c02b001201ec003402b80321a0c00e8847014600ac2958017005e029a015c02b003900be0508cb88057008c00ac019007a2caa006c00d0246028a006c02b041e003400a8023008a0f9c0178099005636ec00e884f0f7e1ac41af833510150116015802f01320d2c385801d108a209c42386a900321a0c05380c3002e2664241826701de01cc78880d1074e17ac04b896912020f7c2d2804716fe182430e81450089011e04c801d001a00f600c851918d100be2c28099003a211400c868316be259c0614015802a00aa011c0191536008c35880f307a1008e01589868033008c014801880470bd400c802f0d62008c1c88036804700ac0358023007a1154023904f15ae13ec564404780560f5201ec6110c2e008c647402f8046016c38c8019065e008c2dc802f008e185c026803d00c5013600e884503d200bc02381dd0c82325a023c023190900be0f48023003a2114004802f0732205c1de402f902e1a042e285c90b4e185caef40238012008c2dc804e804700646dd802305ea00744228827102e1ac408480470d2602bc01790a102223272017c2f5003a211441380190046205c0238693015e00ba023c02305ea007442280190d6204246dd802b104e205c650811110ae02bc663402f83e22a7a011c2f5003a2114413881700322ebc09386110b520a3200cc02301da00bc0118019152e0bd400e884300ce209c40b86830ece01ac5998b2f118a2be4592869317ee47bc1ab80e107260e5c1cd8b2305aa0a2471c402380ce0c2c40b8baf20ce299a00cc6b1010e))) (q (ReplayFast.packedGroup 3 0x20c00b400d80ca0064006806b003a00040078073007a002401081ed002a17dc0034019801a01ac00e800f000201cc010801b000e004c00a400d805601940288007003a000400780190f6a1e64022800d10ba00f200cc06d00a2001c00e8001001e0114006803d03e600a416f881f0791003602886cb000e00dc00c800d0b5214ec011870280531efc016401d80da00ac0328029005e00fc1cc801c805f0e4ca788008805318940078029004e00c400380a30382042408882e524f20062014c03d000201cc17c81090a7e1d9c3c880271ab6241401782d100420abc8b983351ad2081c1194027806201f2011c1f10041) (q (ReplayFast.packedGroup 2 0x5c0358625001e0202003c001001a000c00383d103f9001e006800300020084009806b002a009400f86cb0016001c06380870011005600a800d0006009a00ac00d1d7e0054198855700b1005675e801300d6002c0068003001e00fc01580150079004e010800d00a2004c75f8038802f071c0064015800e) (ReplayFast.packedGroup 1 0x90bf600140158065001604440848065002e001c006831b00220004039806b0c4a000c007872d235e009c16f400b80ca0004006800300e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40555 : (runProg 6 (evenMask 217) (s40555,get4 s40555 0) p40555).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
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
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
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
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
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
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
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
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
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
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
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
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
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
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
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
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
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
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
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
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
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
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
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
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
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
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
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
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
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
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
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
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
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
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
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
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h36 h64 h68 h78 h80 h84 h90 h93 h99 h107 h116 h117 h118 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s40555 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3735,(R Z6833 u68 68),(R u1 Z3 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z4814 u29 29) u36 36) u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1924,(R Z5402 u90 90),Z1924,Z1924⟩,⟨Z2729,(R Z6026 u68 68),Z2729,Z2729⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4000,Z7185,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5090 u36 36) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R (R Z5530 u29 29) u36 36) u93 93),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z2965,(R Z6208 u99 99),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4314 u29 29) u93 93),(R Z7648 u28 28),(R u65 Z422 65)⟩,⟨Z1375,(R Z5198 u90 90),Z1375,Z1375⟩,⟨Z2284,Z5646,Z2284,Z2284⟩,⟨Z3257,Z6446,Z3257,Z3257⟩⟩,⟨⟨(R u78 Z686 78),(R Z4540 u117 117),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u1 Z1666 1),Z5301,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u107 Z2446 107),(R Z5779 u117 117),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3489,Z6612,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3786,Z6890,(R u65 Z22 65)⟩,⟨(R Z964 u84 84),(R Z4842 u36 36),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1963,(R (R (R Z5427 u29 29) u93 93) u117 117),Z1963,Z1963⟩,⟨Z2837,Z6068,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4128 u84 84) u90 90),Z7283,(R u7 Z302 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z5113 u29 29) u84 84) u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2157,(R (R Z5550 u29 29) u93 93),Z2157,Z2157⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6264,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z493,(R (R Z4370 u29 29) u93 93),(R Z7737 u28 28),Z493⟩,⟨Z1439,(R (R (R Z5223 u29 29) u36 36) u93 93),Z1439,Z1439⟩,⟨Z2323,(R (R Z5683 u36 36) u117 117),Z2323,Z2323⟩,⟨Z3319,(R Z6494 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z725 7),Z4652,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1736 u36 36),(R (R (R (R Z5328 u29 29) u36 36) u90 90) u93 93),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u80 Z2500 80),(R Z5839 u117 117),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3525,Z6664,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,(R Z6972 u28 28),(R u1 Z39 1)⟩,⟨(R Z1049 u29 29),Z4889,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1997 7),(R Z5460 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 (R u116 Z2921 116) 120),Z6108,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4187 u84 84),(R Z7512 u28 28),(R u71 Z325 71)⟩,⟨Z1210,(R Z5141 u84 84),Z1210,Z1210⟩,⟨(R u107 Z2216 107),(R (R Z5579 u29 29) u93 93),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u116 Z3115 116),Z6366,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z548,(R (R Z4402 u29 29) u93 93),(R Z7762 u28 28),Z548⟩,⟨Z1584,Z5242,Z1584,Z1584⟩,⟨(R u62 Z2362 62),Z5711,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3355,Z6532,Z3355,Z3355⟩⟩,⟨⟨(R u80 (R u78 Z797 78) 80),(R Z4757 u84 84),(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨Z1760,(R Z5350 u90 90),Z1760,Z1760⟩,⟨(R Z2581 u52 52),Z5942,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3613,(R Z6735 u68 68),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3879,Z7082,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1102 u30 30),(R Z5071 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2061,(R (R Z5510 u29 29) u93 93),Z2061,Z2061⟩,⟨(R u121 Z2949 121),Z6152,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R (R Z4260 u29 29) u90 90) u93 93),(R Z7578 u28 28),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5172 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2258,Z5606,Z2258,Z2258⟩,⟨(R u126 Z3200 126),Z6408,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z599,(R Z4472 u36 36),Z599,Z599⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5266,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2417,Z5746,Z2417,Z2417⟩,⟨Z3415,(R Z6566 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4787 u36 36) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1873,(R Z5372 u90 90),Z1873,Z1873⟩,⟨(R u116 Z2644 116),(R (R Z5990 u28 28) u68 68),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3663,(R (R Z6796 u28 28) u68 68),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3756,(R (R Z6844 u28 28) u68 68),(R u1 Z7 1)⟩,⟨Z919,(R (R Z4819 u29 29) u93 93),Z919,Z919⟩,⟨Z1928,(R Z5410 u90 90),Z1928,Z1928⟩,⟨Z2740,Z6032,Z2740,Z2740⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4010,Z7211,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5095 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z5535 u29 29) u93 93),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6218,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4322 u36 36),Z7684,(R u65 Z430 65)⟩,⟨Z1384,(R (R Z5204 u90 90) u117 117),Z1384,Z1384⟩,⟨Z2295,(R Z5657 u36 36),Z2295,Z2295⟩,⟨(R u126 Z3291 126),(R Z6454 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u80 (R u78 Z691 78) 80),Z4560,(R u80 (R u78 Z691 78) 80),(R u80 (R u78 Z691 78) 80)⟩,⟨(R u65 Z1694 65),(R Z5308 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2459,(R Z5785 u117 117),Z2459,Z2459⟩,⟨Z3501,Z6626,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3805,(R Z6894 u99 99),(R u65 Z27 65)⟩,⟨Z969,(R Z4848 u36 36),Z969,Z969⟩,⟨(R Z1975 u118 118),Z5433,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z2849 u56 56),Z6078,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4136 u29 29) u84 84) u93 93),(R Z7353 u28 28),(R u7 Z309 7)⟩,⟨Z1183,(R Z5117 u84 84),Z1183,Z1183⟩,⟨Z2164,(R (R (R Z5562 u29 29) u93 93) u117 117),Z2164,Z2164⟩,⟨(R u121 Z3057 121),Z6280,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4378 u29 29) u93 93),(R Z7743 u28 28),(R Z515 u43 43)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5228 u29 29) u93 93),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2336,(R Z5688 u36 36),Z2336,Z2336⟩,⟨Z3323,Z6502,Z3323,Z3323⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4679 u117 117),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1744,(R (R (R Z5333 u29 29) u90 90) u93 93),Z1744,Z1744⟩,⟨(R u57 Z2512 57),Z5852,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3546,Z6678,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3861,(R Z6993 u28 28),(R u1 Z43 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5057 u84 84) u90 90),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2018 71),Z5468,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u120 (R Z2928 u118 118) 120),Z6120,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4200 u29 29) u93 93),(R Z7522 u28 28),(R u71 Z329 71)⟩,⟨(R u120 Z1223 120),(R Z5147 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u107 Z2225 107),(R (R Z5586 u29 29) u93 93),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3124,(R Z6376 u99 99),Z3124,Z3124⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R (R Z4406 u29 29) u93 93) u117 117),(R Z7827 u99 99),(R (R Z569 u16 16) u28 28)⟩,⟨Z1589,(R Z5247 u36 36),Z1589,Z1589⟩,⟨(R u126 Z2382 126),Z5725,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3373,(R Z6540 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u80 Z801 80),(R Z4768 u90 90),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1764,(R (R Z5356 u36 36) u90 90),Z1764,Z1764⟩,⟨(R Z2586 u52 52),(R Z5960 u68 68),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3620,(R Z6750 u68 68),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3883,(R Z7097 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1107,(R (R Z5075 u84 84) u90 90),Z1107,Z1107⟩,⟨(R u120 Z2068 120),(R (R Z5515 u29 29) u93 93),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2953 121),Z6178,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4274 u90 90),(R Z7589 u28 28),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1352,(R (R Z5179 u84 84) u117 117),Z1352,Z1352⟩,⟨(R u107 Z2269 107),(R Z5613 u117 117),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 Z3206 126),Z6416,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R Z4488 u36 36),(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨Z1639,Z5271,Z1639,Z1639⟩,⟨Z2429,Z5761,Z2429,Z2429⟩,⟨Z3424,(R Z6574 u99 99),Z3424,Z3424⟩⟩,⟨⟨Z864,(R Z4794 u90 90),Z864,Z864⟩,⟨Z1893,(R Z5377 u90 90),Z1893,Z1893⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z5998 u68 68),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3672,(R Z6802 u68 68),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3762,(R Z6859 u68 68),(R u1 Z14 1)⟩,⟨Z938,(R (R Z4825 u29 29) u93 93),Z938,Z938⟩,⟨Z1936,(R (R Z5418 u29 29) u93 93),Z1936,Z1936⟩,⟨(R u62 Z2777 62),Z6050,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z270,Z4026,Z7227,Z270⟩,⟨(R u71 Z1158 71),(R (R (R (R Z5103 u29 29) u36 36) u84 84) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2128 121),(R (R Z5540 u29 29) u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3018,Z6238,Z3018,Z3018⟩⟩,⟨⟨Z456,Z4338,(R Z7696 u28 28),Z456⟩,⟨Z1389,Z5211,Z1389,Z1389⟩,⟨Z2304,(R Z5662 u36 36),Z2304,Z2304⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6464,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u78 Z696 78),Z4582,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R Z1706 u99 99),(R (R Z5315 u36 36) u90 90),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z5824 u117 117),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3509,(R Z6636 u99 99),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3820,Z6898,(R u65 Z31 65)⟩,⟨Z982,Z4857,Z982,Z982⟩,⟨(R u7 Z1984 7),(R Z5447 u36 36),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 Z2858 120),Z6086,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4151 u84 84),Z7367,(R u7 Z316 7)⟩,⟨Z1194,(R (R Z5123 u84 84) u117 117),Z1194,Z1194⟩,⟨Z2175,(R (R Z5567 u29 29) u93 93),Z2175,Z2175⟩,⟨Z3071,Z6352,Z3071,Z3071⟩⟩,⟨⟨Z522,(R (R Z4384 u29 29) u93 93),(R (R Z7751 u28 28) u99 99),Z522⟩,⟨(R u126 (R u78 Z1542 78) 126),(R (R Z5233 u29 29) u93 93),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2345,(R (R Z5694 u36 36) u117 117),Z2345,Z2345⟩,⟨Z3328,Z6510,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z748 71),Z4707,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1751,(R (R (R Z5338 u29 29) u90 90) u93 93),Z1751,Z1751⟩,⟨(R u121 Z2542 121),(R Z5859 u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3564,Z6708,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,Z7003,(R u65 Z67 65)⟩,⟨Z1079,(R (R Z5061 u36 36) u84 84),Z1079,Z1079⟩,⟨Z2030,Z5489,Z2030,Z2030⟩,⟨(R u57 Z2940 57),(R Z6130 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4224,(R Z7528 u28 28),(R u71 Z333 71)⟩,⟨Z1235,(R Z5152 u84 84),Z1235,Z1235⟩,⟨(R u107 (R Z2237 u99 99) 107),(R Z5592 u36 36),(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6386,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u80 Z578 80),(R (R Z4415 u29 29) u93 93),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R Z1601 u93 93),(R (R Z5254 u36 36) u117 117),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z5731,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3382,(R Z6548 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z817 1),Z4774,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1790 u36 36) u43 43),(R (R Z5362 u36 36) u90 90),(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨(R Z2611 u118 118),(R Z5974 u68 68),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3641,(R Z6760 u68 68),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z162,(R Z3978 u84 84),(R Z7128 u28 28),Z162⟩,⟨(R Z1124 u118 118),(R (R Z5080 u84 84) u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u120 Z2073 120),(R (R Z5520 u29 29) u93 93),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z2957 121),Z6188,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4290 u90 90),(R Z7593 u28 28),(R u1 Z392 1)⟩,⟨Z1360,(R (R Z5188 u84 84) u117 117),Z1360,Z1360⟩,⟨(R u107 Z2273 107),Z5630,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3230,(R Z6424 u99 99),Z3230,Z3230⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4500 u36 36) u117 117),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u80 Z1646 80),Z5285,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2435,Z5767,Z2435,Z2435⟩,⟨Z3430,Z6584,Z3430,Z3430⟩⟩,⟨⟨Z879,Z4802,Z879,Z879⟩,⟨Z1899,(R Z5391 u90 90),Z1899,Z1899⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6006 u68 68),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3696,(R (R Z6811 u68 68) u99 99),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3778,Z6885,(R u1 Z18 1)⟩,⟨Z954,Z4832,Z954,Z954⟩,⟨Z1954,(R (R Z5423 u29 29) u93 93),Z1954,Z1954⟩,⟨(R u62 Z2790 62),Z6058,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u78 Z290 78),Z4046,(R Z7253 u28 28),(R u78 Z290 78)⟩,⟨(R u71 Z1167 71),(R (R (R Z5108 u29 29) u84 84) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2145,(R (R Z5545 u29 29) u93 93),Z2145,Z2145⟩,⟨(R u57 Z3029 57),Z6252,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u78 Z473 78),Z4350,(R Z7733 u28 28),(R u78 Z473 78)⟩,⟨Z1393,(R Z5218 u117 117),Z1393,Z1393⟩,⟨Z2316,(R (R Z5668 u36 36) u117 117),Z2316,Z2316⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6478,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4628,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1729,(R Z5321 u90 90),Z1729,Z1729⟩,⟨(R u80 Z2489 80),(R Z5833 u117 117),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3519,(R Z6650 u99 99),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z35,Z3825,Z6906,Z35⟩,⟨Z1027,(R Z4864 u117 117),Z1027,Z1027⟩,⟨(R u7 Z1992 7),(R Z5453 u36 36),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 (R u116 Z2909 116) 120),Z6100,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4171 u84 84),Z7496,(R u71 Z320 71)⟩,⟨(R Z1205 u56 56),(R (R (R Z5134 u36 36) u84 84) u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2185,(R (R (R Z5573 u29 29) u93 93) u117 117),Z2185,Z2185⟩,⟨(R (R Z3095 u28 28) u52 52),Z6360,(R (R Z3095 u28 28) u52 52),(R (R Z3095 u28 28) u52 52)⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4394 u29 29) u93 93),(R Z7756 u28 28),(R u107 Z535 107)⟩,⟨Z1563,Z5237,Z1563,Z1563⟩,⟨(R u62 Z2351 62),(R (R Z5704 u36 36) u117 117),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3341,Z6518,Z3341,Z3341⟩⟩,⟨⟨(R u80 (R u78 Z787 78) 80),(R (R Z4752 u84 84) u90 90),(R u80 (R u78 Z787 78) 80),(R u80 (R u78 Z787 78) 80)⟩,⟨Z1756,(R Z5342 u90 90),Z1756,Z1756⟩,⟨Z2560,(R Z5871 u117 117),Z2560,Z2560⟩,⟨Z3572,(R Z6719 u68 68),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,Z7040,(R u65 Z71 65)⟩,⟨Z1088,(R Z5066 u84 84),Z1088,Z1088⟩,⟨(R (R Z2055 u36 36) u56 56),(R Z5499 u117 117),(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R u57 Z2945 57),Z6138,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4251,Z7557,(R u7 Z338 7)⟩,⟨(R u121 Z1277 121),(R Z5165 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 (R Z2241 u99 99) 107),Z5600,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6400,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u80 Z585 80),(R (R Z4420 u29 29) u93 93),(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R Z1605 u93 93),Z5260,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2401,Z5737,Z2401,Z2401⟩,⟨Z3388,(R Z6555 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z845 65),Z4782,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u116 Z1858 116),(R Z5367 u90 90),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2632,(R Z5982 u68 68),Z2632,Z2632⟩,⟨Z3647,(R Z6775 u68 68),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z194,Z3992,(R Z7134 u28 28),Z194⟩,⟨(R Z1128 u118 118),(R (R (R Z5084 u84 84) u90 90) u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2083,(R (R (R Z5525 u29 29) u36 36) u93 93),Z2083,Z2083⟩,⟨(R u121 Z2961 121),(R Z6196 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4306 u90 90),Z7627,(R u1 Z405 1)⟩,⟨Z1369,(R (R (R Z5194 u29 29) u90 90) u93 93),Z1369,Z1369⟩,⟨(R u107 Z2277 107),Z5636,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3234 u64 64),Z6432,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z681 78) 80),Z4524,(R u80 (R u78 Z681 78) 80),(R u80 (R u78 Z681 78) 80)⟩,⟨(R u80 Z1652 80),Z5292,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u107 Z2440 107),Z5773,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3443,(R Z6602 u99 99),Z3443,Z3443⟩⟩,⟨⟨Z909,Z4807,Z909,Z909⟩,⟨(R Z1920 u117 117),(R Z5396 u90 90),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u116 Z2706 116),(R Z6014 u68 68),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3713,(R Z6818 u68 68),Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3737,(R Z6835 u68 68),(R u1 Z4 1)⟩,⟨(R Z915 u90 90),(R (R Z4815 u29 29) u93 93),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1925,(R Z5403 u90 90),Z1925,Z1925⟩,⟨Z2732,(R Z6028 u68 68),Z2732,Z2732⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4002 u36 36),Z7202,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5091 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2115 121),(R (R (R Z5531 u29 29) u36 36) u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6212,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4315 u29 29) u93 93),(R Z7651 u28 28),(R u65 Z424 65)⟩,⟨Z1376,(R Z5200 u90 90),Z1376,Z1376⟩,⟨Z2285,(R Z5648 u117 117),Z2285,Z2285⟩,⟨Z3258,Z6448,Z3258,Z3258⟩⟩,⟨⟨(R u78 Z687 78),Z4546,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u1 Z1668 1),Z5302,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2451,Z5781,Z2451,Z2451⟩,⟨Z3491,Z6614,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3789,(R Z6891 u28 28),(R u65 Z23 65)⟩,⟨(R Z966 u84 84),(R Z4843 u36 36),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1971 u118 118),(R (R Z5429 u29 29) u93 93),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2839,Z6070,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z304 7),(R Z4131 u84 84),(R Z7310 u28 28),(R u7 Z304 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5114 u29 29) u84 84) u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2159,(R (R Z5559 u29 29) u93 93),Z2159,Z2159⟩,⟨(R u121 Z3048 121),(R Z6268 u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z496,(R (R Z4371 u29 29) u93 93),(R Z7738 u28 28),Z496⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z5224 u29 29) u93 93),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2330,(R Z5685 u36 36),Z2330,Z2330⟩,⟨Z3320,(R Z6496 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4654,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1739,(R (R (R Z5329 u29 29) u90 90) u93 93),Z1739,Z1739⟩,⟨Z2501,Z5842,Z2501,Z2501⟩,⟨Z3528,Z6670,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3858,Z6978,(R u1 Z40 1)⟩,⟨(R Z1070 u93 93),Z4893,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2007 71),Z5465,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u120 (R u116 Z2922 116) 120),Z6114,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4192 u90 90),Z7516,(R u71 Z326 71)⟩,⟨(R u120 Z1212 120),(R Z5142 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u107 Z2219 107),(R (R Z5580 u29 29) u93 93),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3116,Z6368,Z3116,Z3116⟩⟩,⟨⟨Z550,(R (R Z4403 u29 29) u93 93),(R Z7763 u28 28),Z550⟩,⟨Z1585,(R Z5243 u117 117),Z1585,Z1585⟩,⟨(R u62 Z2365 62),(R Z5713 u117 117),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3357,(R Z6534 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u80 (R u78 Z798 78) 80),(R Z4760 u84 84),(R u80 (R u78 Z798 78) 80),(R u80 (R u78 Z798 78) 80)⟩,⟨Z1761,(R (R Z5352 u36 36) u90 90),Z1761,Z1761⟩,⟨(R Z2582 u52 52),(R Z5954 u68 68),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3615,(R Z6737 u68 68),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3880,(R Z7085 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1103,(R Z5072 u84 84),Z1103,Z1103⟩,⟨(R u120 Z2062 120),(R (R Z5511 u29 29) u93 93),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2950 121),Z6160,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4266 u36 36) u90 90),Z7583,(R u71 Z363 71)⟩,⟨(R Z1312 u28 28),(R (R Z5174 u84 84) u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2261,Z5609,Z2261,Z2261⟩,⟨(R u126 Z3202 126),(R Z6410 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z612,(R Z4474 u36 36),Z612,Z612⟩,⟨(R u80 Z1635 80),Z5267,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R Z2426 u43 43),(R Z5748 u117 117),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3417,(R Z6568 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z854 65),(R Z4789 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1876,(R Z5374 u90 90),Z1876,Z1876⟩,⟨(R u116 Z2646 116),(R (R Z5992 u28 28) u68 68),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3665,(R (R Z6799 u68 68) u99 99),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3758,(R (R Z6845 u28 28) u68 68),(R u1 Z11 1)⟩,⟨Z922,(R (R Z4820 u29 29) u93 93),Z922,Z922⟩,⟨Z1931,(R (R Z5413 u90 90) u117 117),Z1931,Z1931⟩,⟨Z2741,Z6040,Z2741,Z2741⟩⟩,⟨⟨Z247,Z4018,Z7216,Z247⟩,⟨(R u7 Z1146 7),(R Z5096 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z5536 u29 29) u93 93),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6224,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4326,(R Z7688 u28 28),(R u65 Z431 65)⟩,⟨Z1385,(R Z5206 u90 90),Z1385,Z1385⟩,⟨Z2297,(R Z5658 u36 36),Z2297,Z2297⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z6456 u28 28),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u80 (R u78 Z692 78) 80),Z4570,(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,⟨(R u65 Z1695 65),(R Z5309 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2475 u64 64),Z5788,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3503,Z6628,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3806,Z6895,(R u65 Z28 65)⟩,⟨Z971,Z4849,Z971,Z971⟩,⟨(R Z1976 u118 118),Z5436,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R Z2850 u56 56),Z6080,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4142 u36 36) u84 84),(R Z7358 u28 28),(R u7 Z310 7)⟩,⟨Z1184,(R Z5119 u84 84),Z1184,Z1184⟩,⟨Z2166,(R (R Z5564 u29 29) u93 93),Z2166,Z2166⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6284,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z4380 u29 29) u93 93),(R Z7745 u28 28),(R Z517 u43 43)⟩,⟨(R Z1445 u84 84),(R (R Z5229 u29 29) u93 93),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2339,(R (R Z5689 u36 36) u117 117),Z2339,Z2339⟩,⟨Z3324,Z6504,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z742 71),Z4686,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1746,(R (R (R Z5334 u29 29) u90 90) u93 93),Z1746,Z1746⟩,⟨(R u57 Z2515 57),Z5855,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3547,Z6680,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3862,(R Z6995 u28 28),(R u1 Z44 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5058 u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u71 Z2019 71),(R Z5469 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2936 57),Z6124,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4206 u36 36),(R (R Z7524 u28 28) u99 99),(R u71 Z330 71)⟩,⟨(R u120 Z1224 120),(R Z5149 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u107 Z2228 107),(R Z5588 u36 36),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6378,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u80 Z573 80),(R (R (R Z4407 u29 29) u93 93) u117 117),Z7837,(R u80 Z573 80)⟩,⟨Z1597,(R Z5248 u36 36),Z1597,Z1597⟩,⟨(R u126 (R u78 Z2384 78) 126),Z5726,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3375,(R (R Z6542 u28 28) u99 99),Z3375,Z3375⟩⟩,⟨⟨(R u80 Z809 80),Z4769,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R (R Z1787 u36 36) u43 43),(R (R Z5357 u36 36) u90 90),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨(R u116 Z2589 116),(R Z5962 u68 68),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3632,(R Z6751 u68 68),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z153,Z3886,(R Z7100 u99 99),Z153⟩,⟨Z1108,(R (R (R Z5076 u36 36) u84 84) u90 90),Z1108,Z1108⟩,⟨Z2069,(R (R Z5516 u29 29) u93 93),Z2069,Z2069⟩,⟨(R u121 Z2954 121),Z6180,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4282 u90 90),(R (R Z7590 u28 28) u99 99),(R u71 Z370 71)⟩,⟨Z1353,(R Z5181 u84 84),Z1353,Z1353⟩,⟨(R u107 Z2270 107),Z5625,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 Z3209 126),Z6418,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z625 u29 29),(R Z4490 u36 36),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u80 Z1640 80),(R Z5273 u117 117),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2430,Z5762,Z2430,Z2430⟩,⟨Z3425,(R Z6576 u99 99),Z3425,Z3425⟩⟩,⟨⟨Z873,(R Z4798 u90 90),Z873,Z873⟩,⟨Z1894,(R Z5380 u90 90),Z1894,Z1894⟩,⟨(R u116 Z2694 116),(R Z6000 u68 68),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3689,(R Z6803 u68 68),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3763,(R Z6874 u68 68),(R u1 Z15 1)⟩,⟨Z940,(R Z4826 u36 36),Z940,Z940⟩,⟨Z1937,(R (R (R Z5419 u29 29) u36 36) u93 93),Z1937,Z1937⟩,⟨(R u62 Z2780 62),Z6052,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R Z271 u14 14),Z4030,Z7234,(R Z271 u14 14)⟩,⟨(R u71 Z1161 71),(R (R (R Z5104 u29 29) u84 84) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2136,(R (R Z5541 u29 29) u93 93),Z2136,Z2136⟩,⟨(R u57 Z3019 57),Z6240,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z462 u14 14),Z4342,Z7701,(R Z462 u14 14)⟩,⟨Z1390,Z5212,Z1390,Z1390⟩,⟨Z2308,(R Z5664 u36 36),Z2308,Z2308⟩,⟨(R u126 Z3302 126),(R Z6468 u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u78 Z703 78),Z4586,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1712,(R Z5316 u90 90),Z1712,Z1712⟩,⟨Z2481,Z5826,Z2481,Z2481⟩,⟨Z3512,(R Z6638 u99 99),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3821,Z6900,(R u65 Z32 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z4861,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1986 7),(R Z5448 u36 36),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 Z2859 120),Z6090,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4160 u84 84),Z7490,(R u7 Z317 7)⟩,⟨Z1196,(R (R Z5128 u36 36) u84 84),Z1196,Z1196⟩,⟨Z2177,(R (R (R Z5568 u29 29) u93 93) u117 117),Z2177,Z2177⟩,⟨(R (R Z3092 u52 52) u64 64),Z6354,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u107 Z523 107),(R (R Z4390 u29 29) u93 93),(R (R Z7753 u28 28) u99 99),(R u107 Z523 107)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R Z5234 u29 29) u93 93),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2346,(R Z5696 u36 36),Z2346,Z2346⟩,⟨Z3331,Z6512,Z3331,Z3331⟩⟩,⟨⟨(R u71 Z749 71),(R Z4719 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1752,(R (R (R Z5339 u29 29) u90 90) u93 93),Z1752,Z1752⟩,⟨(R u121 Z2547 121),Z5862,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3566,(R Z6713 u68 68),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,Z7031,(R u65 Z68 65)⟩,⟨Z1080,(R Z5062 u84 84),Z1080,Z1080⟩,⟨(R Z2052 u36 36),(R Z5490 u117 117),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z2941 57),(R Z6132 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z334,Z4230,(R Z7530 u28 28),Z334⟩,⟨(R u57 Z1239 57),(R (R Z5153 u84 84) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2238 107),(R Z5596 u36 36),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6390,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u80 Z579 80),(R (R Z4416 u29 29) u93 93),(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R Z1602 u93 93),(R Z5256 u36 36),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u126 Z2391 126),Z5732,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3384,(R Z6550 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z823 1),Z4777,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1791 u43 43),(R Z5363 u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2613,(R Z5976 u68 68),Z2613,Z2613⟩,⟨Z3642,(R Z6765 u68 68),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3984,(R (R Z7130 u28 28) u99 99),(R Z163 u36 36)⟩,⟨(R Z1125 u118 118),(R (R Z5081 u84 84) u90 90),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2074,(R (R (R Z5521 u29 29) u36 36) u93 93),Z2074,Z2074⟩,⟨(R u121 Z2958 121),Z6190,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4292 u90 90),(R Z7594 u28 28),(R u1 Z396 1)⟩,⟨(R Z1363 u28 28),(R (R Z5189 u84 84) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2274 107),Z5632,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3231,Z6426,Z3231,Z3231⟩⟩,⟨⟨(R Z651 u93 93),(R Z4506 u36 36),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u80 Z1649 80),(R Z5288 u117 117),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2437,Z5768,Z2437,Z2437⟩,⟨Z3437,Z6586,Z3437,Z3437⟩⟩,⟨⟨Z882,Z4803,Z882,Z882⟩,⟨Z1902,(R Z5392 u90 90),Z1902,Z1902⟩,⟨(R u116 Z2700 116),(R Z6008 u68 68),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3703,(R Z6813 u68 68),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3780,Z6887,(R u65 Z19 65)⟩,⟨Z956,(R Z4834 u117 117),Z956,Z956⟩,⟨Z1955,(R (R Z5424 u29 29) u93 93),Z1955,Z1955⟩,⟨(R u62 Z2792 62),Z6060,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4123 u84 84),(R Z7254 u28 28),(R u78 Z291 78)⟩,⟨(R u71 Z1169 71),(R (R (R Z5109 u29 29) u84 84) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2147,(R (R Z5546 u29 29) u93 93),Z2147,Z2147⟩,⟨(R u57 Z3031 57),(R Z6254 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u78 Z479 78),Z4362,(R (R Z7734 u28 28) u99 99),(R u78 Z479 78)⟩,⟨Z1426,Z5220,Z1426,Z1426⟩,⟨Z2318,(R Z5670 u36 36),Z2318,Z2318⟩,⟨(R u126 Z3306 126),Z6484,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4636 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1732,(R Z5325 u90 90),Z1732,Z1732⟩,⟨(R u80 Z2495 80),(R Z5834 u117 117),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3521,(R Z6652 u99 99),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,(R Z6949 u28 28),(R u1 Z36 1)⟩,⟨(R Z1044 u29 29),Z4883,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1993 7),Z5454,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6102,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4176 u84 84) u117 117),Z7497,(R u71 Z321 71)⟩,⟨(R Z1206 u56 56),(R (R Z5136 u36 36) u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2186,(R (R Z5575 u29 29) u93 93),Z2186,Z2186⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6362 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4396 u29 29) u93 93),(R Z7758 u28 28),(R u107 Z538 107)⟩,⟨(R Z1574 u29 29),Z5239,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u62 Z2354 62),(R Z5707 u36 36),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3351,Z6522,Z3351,Z3351⟩⟩,⟨⟨(R u80 (R u78 Z788 78) 80),(R (R (R Z4754 u29 29) u84 84) u93 93),(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨Z1757,(R Z5344 u90 90),Z1757,Z1757⟩,⟨Z2566,Z5890,Z2566,Z2566⟩,⟨Z3608,(R Z6720 u68 68),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3876,Z7042,(R Z87 u68 68)⟩,⟨Z1089,(R Z5067 u84 84),Z1089,Z1089⟩,⟨(R (R Z2056 u36 36) u56 56),Z5502,(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨(R u57 Z2946 57),(R Z6142 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4254 u90 90),Z7561,(R u7 Z340 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5166 u84 84),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2242,Z5601,Z2242,Z2242⟩,⟨(R u126 Z3195 126),Z6402,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z588,(R Z4422 u36 36),Z588,Z588⟩,⟨Z1606,Z5261,Z1606,Z1606⟩,⟨Z2404,(R Z5739 u117 117),Z2404,Z2404⟩,⟨Z3390,(R Z6556 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z847 65),Z4783,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 Z1861 116),(R Z5368 u90 90),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R Z2635 u52 52),(R Z5984 u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3649,(R Z6793 u68 68),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z3994 u29 29) u93 93),(R Z7136 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,(R (R Z5086 u84 84) u90 90),Z1129,Z1129⟩,⟨(R u57 Z2089 57),(R (R (R Z5526 u29 29) u36 36) u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2962 121),Z6200,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4308 u90 90),(R Z7633 u28 28),(R u65 Z415 65)⟩,⟨Z1370,(R Z5195 u90 90),Z1370,Z1370⟩,⟨(R u107 Z2278 107),(R Z5639 u117 117),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3247,Z6434,Z3247,Z3247⟩⟩,⟨⟨(R u80 (R u78 Z682 78) 80),Z4528,(R u80 (R u78 Z682 78) 80),(R u80 (R u78 Z682 78) 80)⟩,⟨Z1654,(R Z5294 u117 117),Z1654,Z1654⟩,⟨Z2441,Z5774,Z2441,Z2441⟩,⟨Z3445,(R Z6604 u99 99),Z3445,Z3445⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4809 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1921 u117 117),(R Z5397 u90 90),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6016 u68 68),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3715,(R (R Z6829 u28 28) u68 68),Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3739,(R (R Z6839 u28 28) u68 68),(R u1 Z5 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4816 u29 29) u93 93),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1926,(R Z5406 u90 90),Z1926,Z1926⟩,⟨Z2735,Z6029,Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4004 u36 36),Z7203,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5092 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2117 121),(R (R Z5532 u29 29) u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6214,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4316 u29 29) u93 93),Z7656,(R u65 Z427 65)⟩,⟨Z1378,(R Z5201 u90 90),Z1378,Z1378⟩,⟨Z2287,(R Z5649 u117 117),Z2287,Z2287⟩,⟨Z3259,Z6450,Z3259,Z3259⟩⟩,⟨⟨(R u80 (R u78 Z689 78) 80),Z4551,(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨(R u1 Z1672 1),(R Z5303 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2454,Z5782,Z2454,Z2454⟩,⟨Z3498,Z6618,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3801,Z6892,(R u65 Z25 65)⟩,⟨(R Z967 u84 84),(R (R Z4845 u36 36) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1973 u118 118),(R (R Z5430 u29 29) u93 93),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2842,(R Z6074 u99 99),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4134 u29 29) u84 84) u93 93),Z7316,(R u7 Z306 7)⟩,⟨Z1177,(R (R Z5115 u36 36) u84 84),Z1177,Z1177⟩,⟨Z2161,(R (R Z5560 u29 29) u93 93),Z2161,Z2161⟩,⟨(R u121 Z3055 121),Z6272,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z499,(R (R (R Z4374 u29 29) u36 36) u93 93),(R Z7740 u28 28),Z499⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5225 u29 29) u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2332,(R Z5686 u36 36),Z2332,Z2332⟩,⟨Z3321,Z6498,Z3321,Z3321⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4670,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1740,(R (R (R Z5330 u29 29) u90 90) u93 93),Z1740,Z1740⟩,⟨Z2507,Z5846,Z2507,Z2507⟩,⟨Z3531,Z6672,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3859,Z6988,(R u1 Z41 1)⟩,⟨(R Z1072 u117 117),Z4897,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2012 71),Z5466,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6116,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4197 u29 29) u93 93),Z7517,(R u71 Z327 71)⟩,⟨(R u120 Z1217 120),(R (R Z5144 u84 84) u117 117),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u107 Z2221 107),(R (R (R Z5582 u29 29) u93 93) u117 117),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u116 Z3117 116),Z6370,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z555,(R (R Z4404 u29 29) u93 93),(R Z7765 u28 28),Z555⟩,⟨Z1586,Z5245,Z1586,Z1586⟩,⟨(R u126 Z2377 126),Z5715,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3359,(R Z6536 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u80 (R u78 Z799 78) 80),(R Z4762 u84 84),(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,⟨Z1762,(R (R Z5353 u36 36) u90 90),Z1762,Z1762⟩,⟨(R Z2584 u52 52),(R Z5956 u68 68),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3616,(R (R Z6738 u28 28) u68 68),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3881,Z7086,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1104,(R (R Z5073 u84 84) u90 90),Z1104,Z1104⟩,⟨(R u120 Z2064 120),(R (R Z5513 u29 29) u93 93),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z2951 121),Z6168,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4270 u90 90),Z7584,(R u71 Z364 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5176 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2264 u36 36) u43 43),Z5610,(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,⟨(R u126 Z3203 126),(R Z6412 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z4482 u36 36),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1637,Z5269,Z1637,Z1637⟩,⟨(R Z2427 u43 43),(R Z5749 u117 117),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3420,Z6570,Z3420,Z3420⟩⟩,⟨⟨(R u65 Z856 65),(R Z4792 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1879,(R Z5375 u90 90),Z1879,Z1879⟩,⟨(R u116 Z2648 116),(R Z5994 u68 68),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3666,(R Z6800 u68 68),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3759,(R (R Z6847 u28 28) u68 68),(R u1 Z12 1)⟩,⟨Z926,(R (R (R Z4822 u29 29) u93 93) u117 117),Z926,Z926⟩,⟨Z1934,(R (R Z5414 u90 90) u117 117),Z1934,Z1934⟩,⟨Z2744,Z6046,Z2744,Z2744⟩⟩,⟨⟨(R Z268 u14 14),Z4020,(R Z7217 u28 28),(R Z268 u14 14)⟩,⟨(R u7 Z1148 7),(R Z5100 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z5537 u29 29) u93 93),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6230,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z436,Z4330,(R Z7693 u28 28),Z436⟩,⟨Z1386,(R Z5207 u90 90),Z1386,Z1386⟩,⟨Z2299,(R (R Z5659 u36 36) u117 117),Z2299,Z2299⟩,⟨(R u126 Z3293 126),Z6460,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u80 (R u78 Z693 78) 80),(R Z4575 u117 117),(R u80 (R u78 Z693 78) 80),(R u80 (R u78 Z693 78) 80)⟩,⟨(R u65 Z1703 65),Z5312,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2477 u16 16) u64 64),Z5821,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3505,(R Z6632 u99 99),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3808,Z6896,(R u65 Z29 65)⟩,⟨Z973,Z4852,Z973,Z973⟩,⟨Z1977,Z5437,Z1977,Z1977⟩,⟨(R u120 Z2856 120),Z6082,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4144 u36 36) u84 84),(R Z7359 u28 28),(R u7 Z314 7)⟩,⟨Z1187,(R Z5120 u84 84),Z1187,Z1187⟩,⟨Z2171,(R (R Z5565 u29 29) u93 93),Z2171,Z2171⟩,⟨(R u121 Z3059 121),Z6292,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4382 u29 29) u93 93),(R Z7747 u28 28),(R Z518 u43 43)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5230 u29 29) u93 93),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2342,(R Z5691 u36 36),Z2342,Z2342⟩,⟨Z3325,(R Z6506 u99 99),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z745 71),Z4691,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1749,(R (R (R Z5335 u29 29) u90 90) u93 93),Z1749,Z1749⟩,⟨(R u57 Z2518 57),Z5856,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3550,Z6688,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3863,(R Z6996 u28 28),(R u1 Z45 1)⟩,⟨Z1076,(R (R (R Z5059 u29 29) u84 84) u93 93),Z1076,Z1076⟩,⟨(R u71 Z2023 71),Z5472,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2938 57),Z6126,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4212,(R Z7526 u28 28),(R u71 Z331 71)⟩,⟨(R u120 Z1228 120),(R Z5150 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u107 Z2234 107),(R Z5590 u36 36),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6380,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z575,(R (R (R Z4408 u29 29) u93 93) u117 117),Z7850,Z575⟩,⟨Z1598,(R Z5251 u36 36),Z1598,Z1598⟩,⟨(R u126 Z2386 126),(R Z5728 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3378,(R (R Z6544 u28 28) u99 99),Z3378,Z3378⟩⟩,⟨⟨Z811,(R (R Z4770 u29 29) u93 93),Z811,Z811⟩,⟨(R Z1788 u36 36),(R (R Z5358 u36 36) u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u116 Z2590 116),(R Z5964 u68 68),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3633,(R Z6753 u68 68),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z155,(R Z3903 u84 84),Z7103,Z155⟩,⟨Z1113,(R (R Z5077 u84 84) u90 90),Z1113,Z1113⟩,⟨(R u120 Z2070 120),(R (R (R Z5517 u29 29) u93 93) u117 117),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 Z2955 121),Z6182,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z387,(R Z4284 u90 90),(R Z7591 u28 28),Z387⟩,⟨Z1358,(R Z5182 u84 84),Z1358,Z1358⟩,⟨(R u107 Z2271 107),Z5626,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6420,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4494 u36 36),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u80 Z1642 80),Z5275,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u107 Z2432 107),Z5763,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3427,Z6580,Z3427,Z3427⟩⟩,⟨⟨Z875,(R (R Z4799 u29 29) u93 93),Z875,Z875⟩,⟨Z1897,(R Z5381 u90 90),Z1897,Z1897⟩,⟨(R u116 Z2695 116),(R (R Z6002 u68 68) u99 99),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3690,(R Z6807 u68 68),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3775,(R Z6878 u68 68),(R u1 Z16 1)⟩,⟨Z942,Z4828,Z942,Z942⟩,⟨Z1949,(R (R Z5420 u29 29) u93 93),Z1949,Z1949⟩,⟨(R u62 Z2781 62),Z6054,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4034 u117 117),Z7244,(R u78 Z287 78)⟩,⟨(R u71 Z1163 71),(R (R (R Z5105 u29 29) u84 84) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2140,(R (R Z5543 u29 29) u93 93),Z2140,Z2140⟩,⟨(R u57 Z3020 57),Z6244,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z466 u14 14),Z4346,Z7727,(R Z466 u14 14)⟩,⟨Z1391,Z5215,Z1391,Z1391⟩,⟨Z2310,(R Z5666 u36 36),Z2310,Z2310⟩,⟨(R u126 Z3303 126),Z6472,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z705,Z4587,Z705,Z705⟩,⟨Z1718,(R Z5317 u90 90),Z1718,Z1718⟩,⟨Z2485,(R Z5828 u117 117),Z2485,Z2485⟩,⟨Z3515,(R Z6642 u99 99),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3823,Z6903,(R u65 Z33 65)⟩,⟨(R (R Z996 u28 28) u52 52),Z4862,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1987 7),(R (R Z5450 u36 36) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 Z2860 120),Z6092,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4162 u84 84),(R Z7491 u28 28),(R u71 Z318 71)⟩,⟨Z1199,(R (R Z5130 u36 36) u84 84),Z1199,Z1199⟩,⟨Z2180,(R (R Z5570 u29 29) u93 93),Z2180,Z2180⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6356,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u107 Z529 107),(R (R Z4391 u29 29) u93 93),(R Z7754 u28 28),(R u107 Z529 107)⟩,⟨Z1553,(R Z5235 u36 36),Z1553,Z1553⟩,⟨Z2347,(R (R Z5698 u36 36) u117 117),Z2347,Z2347⟩,⟨Z3333,Z6514,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z751 71),Z4730,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1753,(R (R Z5340 u36 36) u90 90),Z1753,Z1753⟩,⟨(R u121 Z2548 121),(R Z5864 u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3568,(R Z6717 u68 68),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3873,Z7033,(R u65 Z69 65)⟩,⟨Z1082,(R Z5063 u84 84),Z1082,Z1082⟩,⟨(R (R Z2053 u36 36) u56 56),(R Z5495 u117 117),(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨(R u57 Z2942 57),Z6134,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4240 u117 117),Z7535,(R u7 Z335 7)⟩,⟨(R u57 Z1245 57),(R Z5155 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 (R Z2239 u99 99) 107),(R Z5597 u36 36),(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,⟨(R u62 Z3181 62),Z6392,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z582,(R (R Z4418 u29 29) u93 93),Z582,Z582⟩,⟨(R Z1603 u93 93),(R Z5257 u36 36),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z5734 u117 117),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3385,(R Z6552 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z840 65),Z4778,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1855,(R Z5365 u90 90),Z1855,Z1855⟩,⟨Z2626,(R Z5978 u68 68),Z2626,Z2626⟩,⟨Z3644,(R Z6766 u68 68),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z3986 u90 90),(R Z7131 u28 28),(R Z164 u36 36)⟩,⟨(R Z1126 u118 118),(R (R Z5082 u84 84) u90 90),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u120 Z2075 120),(R (R (R Z5522 u29 29) u36 36) u93 93),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u121 Z2959 121),Z6192,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4294 u90 90),(R Z7596 u28 28),(R u1 Z398 1)⟩,⟨(R Z1364 u28 28),(R Z5192 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2275 107),Z5633,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z3232 u64 64),Z6428,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z679 78) 80),(R Z4510 u36 36),(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨Z1650,Z5290,Z1650,Z1650⟩,⟨(R u107 Z2438 107),Z5769,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3439,Z6592,Z3439,Z3439⟩⟩,⟨⟨Z887,Z4805,Z887,Z887⟩,⟨Z1908,(R (R Z5393 u90 90) u117 117),Z1908,Z1908⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6010 u68 68),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3708,(R Z6814 u68 68),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3782,Z6888,(R u65 Z20 65)⟩,⟨Z958,(R Z4838 u36 36),Z958,Z958⟩,⟨Z1957,(R (R Z5425 u29 29) u93 93),Z1957,Z1957⟩,⟨Z2825,(R Z6062 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u78 Z293 78),(R Z4124 u84 84),(R Z7256 u28 28),(R u78 Z293 78)⟩,⟨(R u71 Z1171 71),(R (R (R Z5110 u29 29) u84 84) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2149,(R (R (R Z5547 u29 29) u93 93) u117 117),Z2149,Z2149⟩,⟨(R u57 Z3033 57),(R Z6256 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u78 Z484 78),Z4364,(R Z7735 u28 28),(R u78 Z484 78)⟩,⟨Z1427,Z5221,Z1427,Z1427⟩,⟨Z2319,(R Z5671 u36 36),Z2319,Z2319⟩,⟨Z3317,Z6490,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z722 7),Z4642,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1734 u36 36),(R Z5326 u90 90),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u80 Z2498 80),Z5837,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3522,Z6654,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3833,Z6955,(R u1 Z37 1)⟩,⟨Z1046,Z4884,Z1046,Z1046⟩,⟨(R u7 Z1995 7),Z5457,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6104,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4182 u84 84),(R Z7502 u28 28),(R u71 Z322 71)⟩,⟨(R Z1207 u56 56),(R Z5138 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2187,(R (R Z5576 u29 29) u93 93),Z2187,Z2187⟩,⟨(R u116 Z3105 116),(R Z6363 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z540,(R (R Z4399 u29 29) u93 93),(R Z7759 u28 28),Z540⟩,⟨(R Z1577 u29 29),Z5240,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u62 Z2356 62),Z5709,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3352,Z6524,Z3352,Z3352⟩⟩,⟨⟨(R u80 (R u78 Z795 78) 80),(R Z4755 u84 84),(R u80 (R u78 Z795 78) 80),(R u80 (R u78 Z795 78) 80)⟩,⟨Z1758,(R Z5345 u90 90),Z1758,Z1758⟩,⟨Z2570,(R Z5926 u99 99),Z2570,Z2570⟩,⟨Z3610,(R Z6727 u68 68),Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z88,Z3877,(R Z7043 u28 28),Z88⟩,⟨(R Z1098 u30 30),(R Z5068 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2057,Z5508,Z2057,Z2057⟩,⟨(R u57 Z2947 57),(R Z6144 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4258 u29 29) u90 90) u93 93),Z7563,(R u7 Z341 7)⟩,⟨Z1296,(R (R Z5168 u84 84) u117 117),Z1296,Z1296⟩,⟨Z2254,Z5602,Z2254,Z2254⟩,⟨(R u126 Z3198 126),Z6404,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u80 Z591 80),Z4430,(R u80 Z591 80),(R u80 Z591 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5262,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2409,Z5741,Z2409,Z2409⟩,⟨Z3412,(R Z6558 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z849 65),(R Z4784 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1866 u68 68) u99 99),(R (R Z5369 u90 90) u117 117),(R (R Z1866 u68 68) u99 99),(R (R Z1866 u68 68) u99 99)⟩,⟨(R u116 Z2640 116),(R Z5986 u68 68),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3651,(R Z6794 u68 68),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z3996 u29 29) u93 93),Z7163,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5087 u84 84) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2093 57),(R (R (R Z5527 u29 29) u36 36) u93 93),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2963 121),Z6202,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4310 u90 90),Z7639,(R u65 Z418 65)⟩,⟨Z1372,(R (R Z5196 u36 36) u90 90),Z1372,Z1372⟩,⟨Z2279,(R Z5643 u117 117),Z2279,Z2279⟩,⟨Z3254,Z6438,Z3254,Z3254⟩⟩,⟨⟨(R u78 Z683 78),Z4534,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1659,Z5296,Z1659,Z1659⟩,⟨Z2443,(R Z5775 u117 117),Z2443,Z2443⟩,⟨Z3446,Z6606,Z3446,Z3446⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z4812,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1922 u117 117),(R Z5398 u90 90),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6018 u68 68),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3729,(R Z6830 u68 68),Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3754,(R (R Z6843 u28 28) u68 68),(R u1 Z6 1)⟩,⟨Z917,(R (R Z4818 u29 29) u93 93),Z917,Z917⟩,⟨Z1927,(R Z5407 u90 90),Z1927,Z1927⟩,⟨Z2738,Z6030,Z2738,Z2738⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4006,Z7204,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5094 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2119 121),(R (R Z5534 u29 29) u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6216,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),Z4320,Z7682,(R u65 Z428 65)⟩,⟨Z1379,(R Z5202 u90 90),Z1379,Z1379⟩,⟨Z2294,Z5652,Z2294,Z2294⟩,⟨Z3260,Z6452,Z3260,Z3260⟩⟩,⟨⟨(R u80 (R u78 Z690 78) 80),Z4558,(R u80 (R u78 Z690 78) 80),(R u80 (R u78 Z690 78) 80)⟩,⟨(R u65 Z1692 65),Z5306,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2455,(R Z5784 u117 117),Z2455,Z2455⟩,⟨Z3500,Z6620,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3803,Z6893,(R u65 Z26 65)⟩,⟨(R Z968 u84 84),(R Z4847 u36 36),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1974 u118 118),(R Z5431 u36 36),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z2848 u56 56),(R Z6076 u99 99),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4135 u29 29) u84 84) u93 93),(R Z7322 u28 28),(R u7 Z308 7)⟩,⟨Z1182,(R Z5116 u84 84),Z1182,Z1182⟩,⟨Z2162,(R (R Z5561 u29 29) u93 93),Z2162,Z2162⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6276,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z514,(R (R (R Z4375 u29 29) u36 36) u93 93),(R Z7742 u28 28),Z514⟩,⟨(R Z1443 u90 90),(R (R Z5227 u29 29) u93 93),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2334,(R Z5687 u36 36),Z2334,Z2334⟩,⟨Z3322,Z6500,Z3322,Z3322⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4674,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1743,(R (R (R Z5332 u29 29) u90 90) u93 93),Z1743,Z1743⟩,⟨(R u57 Z2509 57),(R Z5848 u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3545,Z6674,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3860,(R Z6992 u28 28),(R u1 Z42 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z4900 u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u71 Z2013 71),Z5467,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u120 Z2924 120),Z6118,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4199 u29 29) u93 93),Z7518,(R u71 Z328 71)⟩,⟨Z1222,(R Z5146 u84 84),Z1222,Z1222⟩,⟨(R u107 Z2222 107),(R (R (R Z5583 u29 29) u93 93) u117 117),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3120,(R Z6374 u99 99),Z3120,Z3120⟩⟩,⟨⟨Z561,(R (R (R Z4405 u29 29) u93 93) u117 117),(R Z7767 u28 28),Z561⟩,⟨Z1588,Z5246,Z1588,Z1588⟩,⟨(R u126 Z2380 126),Z5716,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3372,(R Z6538 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u80 (R u78 Z800 78) 80),(R Z4767 u84 84),(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,⟨Z1763,(R (R Z5355 u36 36) u90 90),Z1763,Z1763⟩,⟨Z2585,(R Z5958 u68 68),Z2585,Z2585⟩,⟨Z3619,(R Z6744 u68 68),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3882,Z7091,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1105,(R (R (R (R Z5074 u29 29) u84 84) u90 90) u93 93),Z1105,Z1105⟩,⟨Z2067,(R (R Z5514 u29 29) u93 93),Z2067,Z2067⟩,⟨(R u121 Z2952 121),Z6172,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4272 u90 90),(R Z7588 u28 28),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1341,(R Z5177 u84 84),Z1341,Z1341⟩,⟨(R (R Z2266 u36 36) u43 43),Z5611,(R (R Z2266 u36 36) u43 43),(R (R Z2266 u36 36) u43 43)⟩,⟨(R u126 Z3205 126),Z6414,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4486 u36 36),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u80 Z1638 80),Z5270,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u107 Z2428 107),Z5752,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3422,Z6572,Z3422,Z3422⟩⟩,⟨⟨Z859,(R Z4793 u90 90),Z859,Z859⟩,⟨Z1888,(R Z5376 u90 90),Z1888,Z1888⟩,⟨(R Z2665 u99 99),(R Z5996 u68 68),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3668,(R Z6801 u68 68),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3760,(R Z6852 u68 68),(R u1 Z13 1)⟩,⟨Z935,(R (R Z4824 u29 29) u93 93),Z935,Z935⟩,⟨Z1935,(R Z5417 u90 90),Z1935,Z1935⟩,⟨Z2745,Z6048,Z2745,Z2745⟩⟩,⟨⟨(R Z269 u14 14),Z4022,Z7223,(R Z269 u14 14)⟩,⟨(R u7 Z1149 7),(R (R (R Z5102 u29 29) u84 84) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2126 121),(R (R (R Z5538 u29 29) u93 93) u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6232,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z440,Z4332,(R Z7694 u28 28),Z440⟩,⟨Z1388,(R (R Z5208 u29 29) u93 93),Z1388,Z1388⟩,⟨Z2300,(R Z5661 u36 36),Z2300,Z2300⟩,⟨(R u126 Z3294 126),Z6462,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4576 u117 117),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u65 Z1704 65),(R (R (R Z5313 u29 29) u90 90) u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2479 u16 16) u64 64),Z5822,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3506,(R Z6634 u99 99),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3818,Z6897,(R u65 Z30 65)⟩,⟨Z976,Z4853,Z976,Z976⟩,⟨(R u7 Z1981 7),(R Z5444 u36 36),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 Z2857 120),Z6084,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4150 u84 84),(R Z7361 u28 28),(R u7 Z315 7)⟩,⟨Z1193,(R Z5121 u84 84),Z1193,Z1193⟩,⟨Z2173,(R (R Z5566 u29 29) u93 93),Z2173,Z2173⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6350,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4383 u29 29) u93 93),(R (R Z7750 u28 28) u99 99),(R Z519 u43 43)⟩,⟨(R u126 Z1541 126),(R (R (R Z5231 u29 29) u93 93) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2344,(R Z5692 u36 36),Z2344,Z2344⟩,⟨Z3326,(R Z6508 u99 99),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z746 71),Z4706,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1750,(R (R (R (R Z5336 u29 29) u90 90) u93 93) u117 117),Z1750,Z1750⟩,⟨(R u121 Z2541 121),(R Z5858 u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3563,Z6706,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3864,(R Z6997 u28 28),(R u65 Z66 65)⟩,⟨Z1077,(R Z5060 u84 84),Z1077,Z1077⟩,⟨(R Z2024 u99 99),Z5488,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u57 Z2939 57),Z6128,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4214,(R Z7527 u28 28),(R u71 Z332 71)⟩,⟨(R Z1229 u84 84),(R Z5151 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u107 (R Z2236 u99 99) 107),(R Z5591 u36 36),(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6382,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z576,(R (R Z4414 u29 29) u93 93),Z576,Z576⟩,⟨(R Z1600 u93 93),(R Z5252 u36 36),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u126 Z2388 126),Z5730,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3380,(R Z6546 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u1 Z814 1),(R Z4772 u36 36),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1789 u36 36) u43 43),(R (R Z5361 u36 36) u90 90),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨(R u116 Z2602 116),(R Z5968 u68 68),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3635,(R (R Z6754 u28 28) u68 68),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z158,(R (R Z3919 u29 29) u93 93),Z7124,Z158⟩,⟨Z1114,(R (R Z5078 u84 84) u90 90),Z1114,Z1114⟩,⟨(R u120 Z2072 120),(R (R Z5519 u29 29) u93 93),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2956 121),Z6184,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4288 u90 90),(R Z7592 u28 28),(R u1 Z389 1)⟩,⟨Z1359,(R Z5186 u84 84),Z1359,Z1359⟩,⟨(R u107 Z2272 107),(R Z5628 u117 117),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3211,(R Z6422 u99 99),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z4498 u36 36) u117 117),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1643,Z5276,Z1643,Z1643⟩,⟨(R u107 Z2433 107),(R Z5764 u117 117),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3428,Z6582,Z3428,Z3428⟩⟩,⟨⟨Z877,(R Z4801 u36 36),Z877,Z877⟩,⟨Z1898,(R Z5390 u90 90),Z1898,Z1898⟩,⟨(R u120 (R u116 Z2697 116) 120),(R (R Z6004 u68 68) u99 99),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3691,(R (R Z6808 u28 28) u68 68),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3776,Z6884,(R u1 Z17 1)⟩,⟨Z943,Z4831,Z943,Z943⟩,⟨Z1951,(R (R Z5421 u29 29) u93 93),Z1951,Z1951⟩,⟨(R u62 Z2789 62),Z6056,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u78 Z288 78),Z4042,(R Z7248 u28 28),(R u78 Z288 78)⟩,⟨(R u71 Z1165 71),(R (R (R Z5107 u29 29) u84 84) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2141,(R (R Z5544 u29 29) u93 93),Z2141,Z2141⟩,⟨(R u57 Z3022 57),Z6248,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u78 Z467 78),Z4347,Z7729,(R u78 Z467 78)⟩,⟨Z1392,Z5216,Z1392,Z1392⟩,⟨Z2313,(R Z5667 u36 36),Z2313,Z2313⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6476,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4624,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1720,(R Z5320 u90 90),Z1720,Z1720⟩,⟨(R u80 Z2487 80),Z5831,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3517,(R Z6644 u99 99),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3824,Z6905,(R u65 Z34 65)⟩,⟨Z1023,Z4863,Z1023,Z1023⟩,⟨(R u7 Z1990 7),(R Z5452 u36 36),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2877 u117 117),Z6098,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4168 u84 84),Z7493,(R u71 Z319 71)⟩,⟨Z1203,(R (R Z5131 u36 36) u84 84),Z1203,Z1203⟩,⟨Z2183,(R (R Z5571 u29 29) u93 93),Z2183,Z2183⟩,⟨(R (R Z3094 u28 28) u64 64),Z6358,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u107 Z532 107),(R (R Z4392 u29 29) u93 93),(R Z7755 u28 28),(R u107 Z532 107)⟩,⟨Z1560,Z5236,Z1560,Z1560⟩,⟨Z2348,(R Z5701 u36 36),Z2348,Z2348⟩,⟨Z3337,Z6516,Z3337,Z3337⟩⟩,⟨⟨(R u80 (R u78 Z785 78) 80),(R Z4751 u84 84),(R u80 (R u78 Z785 78) 80),(R u80 (R u78 Z785 78) 80)⟩,⟨Z1755,(R Z5341 u90 90),Z1755,Z1755⟩,⟨(R Z2556 u117 117),(R Z5865 u117 117),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3570,(R Z6718 u68 68),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,Z7039,(R u65 Z70 65)⟩,⟨Z1086,(R Z5065 u84 84),Z1086,Z1086⟩,⟨(R Z2054 u56 56),Z5498,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z2944 57),Z6136,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4248,Z7553,(R u7 Z337 7)⟩,⟨(R u121 Z1276 121),(R Z5156 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 (R Z2240 u99 99) 107),Z5598,(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,⟨(R u62 Z3191 62),Z6398,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u80 Z584 80),(R (R Z4419 u29 29) u93 93),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1604,Z5258,Z1604,Z1604⟩,⟨(R u126 (R u78 Z2394 78) 126),Z5736,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3386,(R Z6554 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z843 65),Z4779,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u116 Z1856 116),(R Z5366 u90 90),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2631,(R Z5980 u68 68),Z2631,Z2631⟩,⟨Z3645,(R Z6768 u68 68),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3990,(R Z7133 u28 28),(R Z166 u36 36)⟩,⟨(R Z1127 u118 118),(R (R Z5083 u84 84) u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2078,(R (R (R Z5524 u29 29) u36 36) u93 93),Z2078,Z2078⟩,⟨(R u121 Z2960 121),(R Z6194 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4300 u90 90) u117 117),(R Z7605 u99 99),(R u1 Z404 1)⟩,⟨(R Z1365 u28 28),(R Z5193 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2276 107),(R Z5634 u117 117),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z3233 u64 64),Z6430,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z680 78) 80),Z4516,(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨(R u80 Z1651 80),Z5291,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u107 Z2439 107),(R Z5770 u117 117),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3441,Z6600,Z3441,Z3441⟩⟩,⟨⟨Z897,Z4806,Z897,Z897⟩,⟨Z1919,(R Z5395 u90 90),Z1919,Z1919⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6012 u68 68),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3710,(R Z6815 u68 68),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3783,Z6889,(R u65 Z21 65)⟩,⟨Z961,(R Z4841 u36 36),Z961,Z961⟩,⟨Z1961,(R (R Z5426 u29 29) u93 93),Z1961,Z1961⟩,⟨Z2836,(R Z6064 u28 28),Z2836,Z2836⟩⟩,⟨⟨Z296,(R (R Z4126 u84 84) u90 90),Z7262,Z296⟩,⟨(R u71 Z1172 71),(R (R (R (R Z5111 u29 29) u84 84) u93 93) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2151,(R (R Z5549 u29 29) u93 93),Z2151,Z2151⟩,⟨(R u121 Z3045 121),Z6260,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z490 u90 90),Z4366,(R Z7736 u28 28),(R Z490 u90 90)⟩,⟨Z1430,(R (R Z5222 u29 29) u93 93),Z1430,Z1430⟩,⟨Z2320,(R Z5681 u36 36),Z2320,Z2320⟩,⟨Z3318,Z6492,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z723 7),Z4647,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1735 u36 36),(R (R (R Z5327 u29 29) u90 90) u93 93),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u80 Z2499 80),Z5838,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3524,Z6656,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3835,(R Z6961 u28 28),(R u1 Z38 1)⟩,⟨(R Z1047 u29 29),(R Z4885 u117 117),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u7 Z1996 7),Z5458,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 Z2914 120),Z6106,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4184 u84 84),Z7508,(R u71 Z324 71)⟩,⟨(R Z1208 u56 56),(R Z5140 u84 84),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2188,(R (R (R Z5577 u29 29) u93 93) u117 117),Z2188,Z2188⟩,⟨(R u116 Z3106 116),(R Z6364 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z546,(R (R Z4400 u29 29) u93 93),(R Z7760 u28 28),Z546⟩,⟨(R Z1579 u29 29),Z5241,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u62 Z2360 62),Z5710,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3353,Z6530,Z3353,Z3353⟩⟩,⟨⟨(R u80 (R u78 Z796 78) 80),(R (R Z4756 u36 36) u84 84),(R u80 (R u78 Z796 78) 80),(R u80 (R u78 Z796 78) 80)⟩,⟨Z1759,(R Z5346 u90 90),Z1759,Z1759⟩,⟨Z2579,Z5930,Z2579,Z2579⟩,⟨Z3611,(R Z6734 u68 68),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3878,(R Z7058 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1101 u30 30),(R (R Z5069 u84 84) u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u120 Z2059 120),(R (R (R Z5509 u29 29) u36 36) u93 93),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2948 57),Z6148,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4259 u29 29) u90 90) u93 93),(R Z7568 u28 28),(R u7 Z344 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5171 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2255,(R Z5604 u117 117),Z2255,Z2255⟩,⟨(R u126 Z3199 126),Z6406,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z596 u68 68),(R Z4470 u36 36),(R Z596 u68 68),(R Z596 u68 68)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5264 u117 117),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2411,Z5742,Z2411,Z2411⟩,⟨Z3413,(R Z6560 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4785 u29 29) u90 90) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,(R Z5371 u90 90),Z1871,Z1871⟩,⟨(R u116 Z2643 116),(R Z5988 u68 68),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3661,(R Z6795 u68 68),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3998,Z7179,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5088 u29 29) u84 84) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2105 u43 43),(R (R (R (R Z5528 u29 29) u36 36) u93 93) u117 117),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u121 Z2964 121),(R Z6206 u99 99),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4311 u90 90),(R Z7643 u28 28),(R u65 Z421 65)⟩,⟨Z1373,(R Z5197 u90 90),Z1373,Z1373⟩,⟨Z2283,Z5645,Z2283,Z2283⟩,⟨Z3255,Z6440,Z3255,Z3255⟩⟩,⟨⟨(R u78 Z684 78),(R Z4539 u117 117),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u1 Z1663 1),(R Z5299 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2444 107),Z5778,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3447,Z6610,Z3447,Z3447⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4813 u29 29) u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1923 u117 117),(R Z5401 u90 90),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2723,(R Z6020 u68 68),Z2723,Z2723⟩,⟨Z3733,(R (R Z6832 u68 68) u99 99),Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40555 ok40555)
