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
private def s37828 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424613) (lf 101165002440724) (lf 57349)) (node (lf 125355869642884) (lf 9371981900930087698456) (lf 125355869642884) (lf 125355869642884)) (node (lf 121510062301381) (lf 123158993305676) (lf 121510062301381) (lf 121510062301381)) (node (lf 17114718439) (lf 1130511269750145062) (lf 17114718439) (lf 17114718439))) (node (node (lf 1269899) (lf 1026904286984699928) (lf 909828290133966874) (lf 1269899)) (node (lf 4228243495) (lf 116555346772008) (lf 4228243495) (lf 4228243495)) (node (lf 119311307530437) (lf 8265096220299510841420) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577781943) (lf 1130534361507938372) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403111059) (lf 1116992772475125814) (lf 936849888971980842) (lf 10403111059)) (node (lf 9076653869361651826838) (lf 8412634126500250615852) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029675162) (lf 138002266234954) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3285391) (lf 1071941381091704840) (lf 3285391) (lf 3285391))) (node (node (lf 1548437) (lf 864774695634141208) (lf 8191291225207982391364) (lf 1548437)) (node (lf 1613893) (lf 1117009263874179124) (lf 1613893) (lf 1613893)) (node (lf 7181475939) (lf 134700107087892) (lf 7181475939) (lf 7181475939)) (node (lf 3244337) (lf 7969669056758351577100) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597573) (lf 3309935) (lf 7674755343157132083220) (lf 1597573)) (node (lf 26940786663461) (lf 100059182432296) (lf 26940786663461) (lf 26940786663461)) (node (lf 6375989319) (lf 14630600794) (lf 6375989319) (lf 6375989319)) (node (lf 1007735) (lf 1130522265135022122) (lf 1007735) (lf 1007735))) (node (node (lf 253969) (lf 119856096297000) (lf 7969759141945038684196) (lf 253969)) (node (lf 26941055115281) (lf 1144039658134208552) (lf 26941055115281) (lf 26941055115281)) (node (lf 16577667223) (lf 1026932872340865100) (lf 16577667223) (lf 16577667223)) (node (lf 1007723) (lf 1103500669920936016) (lf 1007723) (lf 1007723))) (node (node (lf 30238650343447) (lf 1106026) (lf 1071957878195994672) (lf 30238650343447)) (node (lf 69823350956087) (lf 9371927868729675431980) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305037) (lf 138000118136840) (lf 15101305037) (lf 15101305037)) (node (lf 3293453) (lf 792726996127137800) (lf 3293453) (lf 3293453))) (node (node (lf 1564831) (lf 10200973336) (lf 1564831) (lf 1564831)) (node (lf 1026932878448541828) (lf 1144040757645852724) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 107598678076771388835266596) (lf 1103489670912180246) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309887) (lf 792710504929165324) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 7969741119849947774998) (lf 1409392645)) (node (lf 95668988559498) (lf 1008906378532012072) (lf 95668988559498) (lf 95668988559498)) (node (lf 12396644407632502292496) (lf 17046683754) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2056439) (lf 1130534360165761072) (lf 2056439) (lf 2056439))) (node (node (lf 1433735) (lf 918828891312324652) (lf 936838887815823396) (lf 1433735)) (node (lf 12282388643) (lf 1144008871808237612) (lf 12282388643) (lf 12282388643)) (node (lf 6510288921) (lf 9371954912317672259668) (lf 6510288921) (lf 6510288921)) (node (lf 1153058959936684220) (lf 936825693675814920) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 48929945346057) (lf 112159515033676) (lf 999903583229689918) (lf 48929945346057)) (node (lf 1144019320927797406) (lf 954863182198259764) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 140202833862815) (lf 138003205521416) (lf 140202833862815) (lf 140202833862815)) (node (lf 3408153) (lf 118759604551688) (lf 3408153) (lf 3408153))) (node (node (lf 1843393) (lf 123155503644696) (lf 1843393) (lf 1843393)) (node (lf 5973352457) (lf 8265060179407863906358) (lf 5973352457) (lf 5973352457)) (node (lf 15504007335) (lf 137999044624410) (lf 15504007335) (lf 15504007335)) (node (lf 3195211) (lf 6051207677487115059220) (lf 3195211) (lf 3195211)))) (node (node (node (lf 319495) (lf 9060024331) (lf 8191210135125922136086) (lf 319495)) (node (lf 103915728511141) (lf 954868679756480552) (lf 103915728511141) (lf 103915728511141)) (node (lf 1728659) (lf 8486484164185122619456) (lf 1728659) (lf 1728659)) (node (lf 2007269) (lf 134702925660222) (lf 2007269) (lf 2007269))) (node (node (lf 1450129) (lf 123154631229492) (lf 999900283486847014) (lf 1450129)) (node (lf 11437260579116744491030) (lf 126455380754476) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 52233044189211) (lf 9372063002007264231514) (lf 52233044189211) (lf 52233044189211)) (node (lf 2105599) (lf 738672804676943880) (lf 2105599) (lf 2105599))) (node (node (lf 1270031589404983306) (lf 1026943869403299936) (lf 1071967774337515594) (lf 1270031589404983306)) (node (lf 12953526449) (lf 954868679756480564) (lf 12953526449) (lf 12953526449)) (node (lf 1585320401323098192) (lf 1130514566540247052) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3408169) (lf 972888576092618760) (lf 3408169) (lf 3408169))) (node (node (lf 8338730055520019054755) (lf 9150503878454858579992) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 981896882577490058) (lf 8486529194683838267446) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 109412288176132714901618730) (lf 1103489671851704356) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3359067) (lf 7231871355800711905300) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 286727) (lf 3359079) (lf 999900282278887444) (lf 286727)) (node (lf 56628540203047) (lf 819749693805658152) (lf 56628540203047) (lf 56628540203047)) (node (lf 990906280989769924) (lf 136353133035596) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 17114718383) (lf 1130517866820010022) (lf 17114718383) (lf 17114718383))) (node (node (lf 9887652990688889487364) (lf 1143997877296545816) (lf 1071957876719599642) (lf 9887652990688889487364)) (node (lf 11879702695) (lf 1026940568519524392) (lf 11879702695) (lf 11879702695)) (node (lf 121510599237781) (lf 9150539935839179931724) (lf 121510599237781) (lf 121510599237781)) (node (lf 206716307161204) (lf 134704670638150) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1220629) (lf 14227767307) (lf 882798990151155754) (lf 1220629)) (node (lf 136901614297241) (lf 8043735273822407524396) (lf 136901614297241) (lf 136901614297241)) (node (lf 1810525) (lf 81371712356360) (lf 1810525) (lf 1810525)) (node (lf 3449251) (lf 882795691481792520) (lf 3449251) (lf 3449251))) (node (node (lf 12684796045) (lf 1116976278524985368) (lf 972888576092618822) (lf 12684796045)) (node (lf 6778691653) (lf 1035947767908483124) (lf 6778691653) (lf 6778691653)) (node (lf 15369789635) (lf 936830094608564244) (lf 15369789635) (lf 15369789635)) (node (lf 3391797) (lf 8191048000041778364428) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1204363) (lf 3391859) (lf 8781587009179482718228) (lf 1204363)) (node (lf 1333091880732508196) (lf 116553870114856) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14966989007) (lf 126458870415456) (lf 14966989007) (lf 14966989007)) (node (lf 1007715) (lf 1130507971886301232) (lf 1007715) (lf 1007715))) (node (node (lf 385055) (lf 126450682626055) (lf 7674638258362913259556) (lf 385055)) (node (lf 11215908654132681342992) (lf 1144050653250650152) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1108007568621060246) (lf 1117004865827848268) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 1007725) (lf 1130534362313244752) (lf 1007725) (lf 1007725))) (node (node (lf 10256632915856673923078) (lf 16644137080) (lf 7969876242132420296752) (lf 10256632915856673923078)) (node (lf 11732696719070564040734) (lf 9371954890327439704108) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1810637) (lf 16845832200) (lf 1810637) (lf 1810637)) (node (lf 3260687) (lf 972870983906312200) (lf 3260687) (lf 3260687))) (node (node (lf 14966579355) (lf 1026904284635496472) (lf 14966579355) (lf 14966579355)) (node (lf 6912794691) (lf 112162400469046) (lf 6912794691) (lf 6912794691)) (node (lf 15369543845) (lf 1103496267982045206) (lf 15369543845) (lf 15369543845)) (node (lf 3440961) (lf 101164465569804) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630683653) (lf 3441021) (lf 792716002487304214) (lf 4630683653)) (node (lf 59926672416811) (lf 1116992771199516712) (lf 59926672416811) (lf 59926672416811)) (node (lf 123709085556881) (lf 8265060184905422045248) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056419) (lf 138001864130628) (lf 2056419) (lf 2056419))) (node (node (lf 1695919) (lf 94567328989228) (lf 8191327236412815376420) (lf 1695919)) (node (lf 1387172460461703204) (lf 8043600165833586163756) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 16711885013) (lf 9371981933915436531796) (lf 16711885013) (lf 16711885013)) (node (lf 14093884496544902529118) (lf 738671705165299720) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10268893333) (lf 981901273039798283) (lf 936856486981271620) (lf 10268893333)) (node (lf 175926223028272) (lf 1116992771199516724) (lf 175926223028272) (lf 175926223028272)) (node (lf 140202699612367) (lf 1130488178260787212) (lf 140202699612367) (lf 140202699612367)) (node (lf 3195163) (lf 104458302767112) (lf 3195163) (lf 3195163))) (node (node (lf 2617548835) (lf 136349643374616) (lf 2617548835) (lf 2617548835)) (node (lf 58829979623499) (lf 8043735279319965663286) (lf 58829979623499) (lf 58829979623499)) (node (lf 16711999717) (lf 1130522264061280282) (lf 16711999717) (lf 16711999717)) (node (lf 3391821) (lf 675621312663830548) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1677795333) (lf 123154362793995) (lf 909809593067552790) (lf 1677795333)) (node (lf 792728653582860428) (lf 1035933474257109032) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48933972369429) (lf 8486511185782886891584) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147495) (lf 1130517868430622782) (lf 8121147495) (lf 8121147495))) (node (node (lf 1543675923) (lf 126452897726516) (lf 882796791127900198) (lf 1543675923)) (node (lf 11437512784544503480342) (lf 7527136367765052981292) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 52232909840411) (lf 1117015860944126048) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249018081) (lf 882787994900283400) (lf 17249018081) (lf 17249018081))) (node (node (lf 14698143899) (lf 1117015861950873696) (lf 999917876880851032) (lf 14698143899)) (node (lf 9445602264933595545776) (lf 1116998268757737524) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15101321425) (lf 1130525561656688652) (lf 15101321425) (lf 15101321425)) (node (lf 3162411) (lf 999917870841004040) (lf 3162411) (lf 3162411))) (node (node (lf 55528357437477) (lf 954846691000483864) (lf 55528357437477) (lf 55528357437477)) (node (lf 51132727140427) (lf 9371981917422762115126) (lf 51132727140427) (lf 51132727140427)) (node (lf 7315693645) (lf 1130514568150859812) (lf 7315693645) (lf 7315693645)) (node (lf 3490139) (lf 7969741118750436147220) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 286739) (lf 3539303) (lf 7453367392674450538516) (lf 286739)) (node (lf 88859811120685952352403462) (lf 954857684640038952) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1695823) (lf 125358553464916) (lf 1695823) (lf 1695823)) (node (lf 1958065) (lf 1130534359494672422) (lf 1958065) (lf 1958065))) (node (node (lf 9887797121270128132100) (lf 3489988619) (lf 828753601907441700) (lf 9887797121270128132100)) (node (lf 12819226795) (lf 1144034160575987752) (lf 12819226795) (lf 12819226795)) (node (lf 9003002018649834406036) (lf 8486484170782192386124) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712130745) (lf 138004682096710) (lf 16712130745) (lf 16712130745))) (node (node (lf 10182981044251920580612) (lf 14630871130) (lf 8781623050071129653290) (lf 10182981044251920580612)) (node (lf 1116998273120780440) (lf 954857686116761644) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 6510321749) (lf 134700240912392) (lf 6510321749) (lf 6510321749)) (node (lf 3178761) (lf 792724797103849480) (lf 3178761) (lf 3178761))) (node (node (lf 2080595991) (lf 7084324427007554584600) (lf 8191327260602071187536) (lf 2080595991)) (node (lf 125907840311491) (lf 1026943867054456884) (lf 125907840311491) (lf 125907840311491)) (node (lf 1035953273856082082) (lf 1130488178931875862) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3522869) (lf 7969732107153134878732) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597587) (lf 3375481) (lf 693636810684973078) (lf 1597587)) (node (lf 58827026571307) (lf 126450682724392) (lf 58827026571307) (lf 58827026571307)) (node (lf 16040845519) (lf 126459138850916) (lf 16040845519) (lf 16040845519)) (node (lf 811059) (lf 138000521019440) (lf 811059) (lf 811059))) (node (node (lf 1187975) (lf 136348502523944) (lf 101166076182564) (lf 1187975)) (node (lf 106114751766673) (lf 918828887084269612) (lf 106114751766673) (lf 106114751766673)) (node (lf 1777753) (lf 8412697198885266473044) (lf 1777753) (lf 1777753)) (node (lf 2056413) (lf 693631310173929480) (lf 2056413) (lf 2056413))) (node (node (lf 12282175639) (lf 981890281211904064) (lf 7969930285327948841008) (lf 12282175639)) (node (lf 140200686117023) (lf 1035922479409578028) (lf 140200686117023) (lf 140200686117023)) (node (lf 12913288357932668928030) (lf 138001863180296) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3195157) (lf 936845484885409800) (lf 3195157) (lf 3195157))) (node (node (lf 1302681) (lf 8043600154838469885976) (lf 1302681) (lf 1302681)) (node (lf 5973270597) (lf 125356540198966) (lf 5973270597) (lf 5973270597)) (node (lf 56631493189671) (lf 1130493676758532122) (lf 56631493189671) (lf 56631493189671)) (node (lf 3211591) (lf 7453340366678639755276) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221601413) (lf 3359103) (lf 882806692101259286) (lf 13221601413)) (node (lf 59926672416805) (lf 14630469672) (lf 59926672416805) (lf 59926672416805)) (node (lf 6107603027) (lf 8043735284817523802176) (lf 6107603027) (lf 6107603027)) (node (lf 1859763) (lf 134704134553680) (lf 1859763) (lf 1859763))) (node (node (lf 3288473613) (lf 425995) (lf 792724798580326438) (lf 3288473613)) (node (lf 1499191) (lf 9150404810258172526636) (lf 1499191) (lf 1499191)) (node (lf 16711884953) (lf 9371954915616207143002) (lf 16711884953) (lf 16711884953)) (node (lf 140204310388959) (lf 855765297221763080) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14563877015) (lf 1035944471588290644) (lf 111063023042630) (lf 14563877015)) (node (lf 12953575613) (lf 14630469684) (lf 12953575613) (lf 12953575613)) (node (lf 9371954918371161129118) (lf 1103478675124649996) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3178789) (lf 936856480001851400) (lf 3178789) (lf 3178789))) (node (node (lf 11476967587) (lf 8265006119719660945432) (lf 11476967587) (lf 11476967587)) (node (lf 99740291233317385788735498) (lf 9150539923744552026166) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030211084331) (lf 1130494776941264932) (lf 61030211084331) (lf 61030211084331)) (node (lf 3342673) (lf 828752501322055700) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2751668233) (lf 10201653272) (lf 8191327228716233981974) (lf 2751668233)) (node (lf 1433647) (lf 1008918473160097832) (lf 1433647) (lf 1433647)) (node (lf 51133264076869) (lf 9371972915721065496640) (lf 51133264076869) (lf 51133264076869)) (node (lf 7986798647) (lf 134703328313412) (lf 7986798647) (lf 7986798647))) (node (node (lf 3422740499) (lf 139646432870411) (lf 972868784883286054) (lf 3422740499)) (node (lf 101717107859607) (lf 8412580083304722071596) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357895706) (lf 1117018059967381604) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17248821441) (lf 999881586956746760) (lf 17248821441) (lf 17248821441))) (node (node (lf 1269901) (lf 1144039658134208523) (lf 972881979022819390) (lf 1269901)) (node (lf 5033746499) (lf 1026932871938015284) (lf 5033746499) (lf 5033746499)) (node (lf 15101305041) (lf 1130493676355878932) (lf 15101305041) (lf 15101305041)) (node (lf 3309867) (lf 828743704692031500) (lf 3309867) (lf 3309867))) (node (node (lf 88255274378863047984037892) (lf 981868288764755992) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100344827939109294114947140) (lf 123158187999296) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826438324327) (lf 1130534359360454692) (lf 69826438324327) (lf 69826438324327)) (node (lf 3375457) (lf 7969759133148945661972) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1106053) (lf 3457387) (lf 936830091722801172) (lf 1106053)) (node (lf 819750800901554310) (lf 1035922479140667432) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449747535) (lf 139652204838996) (lf 7449747535) (lf 7449747535)) (node (lf 1712305) (lf 1130511270018580522) (lf 1712305) (lf 1712305))) (node (node (lf 13758472325) (lf 1138728) (lf 6494019616045590200356) (lf 13758472325)) (node (lf 16040583343) (lf 1144037459110920232) (lf 16040583343) (lf 16040583343)) (node (lf 14967054547) (lf 8412724216084984234060) (lf 14967054547) (lf 14967054547)) (node (lf 16711884985) (lf 1130522267282505802) (lf 16711884985) (lf 16711884985))) (node (node (lf 14295408773) (lf 15301959780) (lf 909828291610361904) (lf 14295408773)) (node (lf 12953559213) (lf 8412697176895033917484) (lf 12953559213) (lf 12953559213)) (node (lf 14832853205) (lf 137999715434504) (lf 14832853205) (lf 14832853205)) (node (lf 3293449) (lf 936839987327189000) (lf 3293449) (lf 3293449))) (node (node (lf 6375596055) (lf 8412490000317058220056) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311429) (lf 1144037459110920244) (lf 125907840311429) (lf 125907840311429)) (node (lf 13134604257418382426180) (lf 1130500273559961622) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3522871) (lf 828755799320117260) (lf 3522871) (lf 3522871)))) (node (node (node (lf 872488965) (lf 3473785) (lf 7969732112650693017622) (lf 872488965)) (node (lf 10994736874783047434250) (lf 12214255656) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6510223439) (lf 15435907174) (lf 6510223439) (lf 6510223439)) (node (lf 2056437) (lf 1130517867491098672) (lf 2056437) (lf 2056437))) (node (node (lf 1302667) (lf 94567328546860) (lf 1071957877390688292) (lf 1302667)) (node (lf 864788446912544912) (lf 1026915279751774252) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8120901717) (lf 9371927890719907987540) (lf 8120901717) (lf 8120901717)) (node (lf 2105533) (lf 792710503452475400) (lf 2105533) (lf 2105533))) (node (node (lf 6715326495144419672198) (lf 981896874993221643) (lf 104465953243198) (lf 6715326495144419672198)) (node (lf 1144019871287656622) (lf 1144008871808679980) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15101321423) (lf 138002265882632) (lf 15101321423) (lf 15101321423)) (node (lf 3227927) (lf 107764488110088) (lf 3227927) (lf 3227927))) (node (node (lf 1581209) (lf 105563317338136) (lf 1581209) (lf 1581209)) (node (lf 5973270537) (lf 139650191573046) (lf 5973270537) (lf 5973270537)) (node (lf 13208400242012121219142) (lf 138001058578458) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3424585) (lf 972854491232124940) (lf 3424585) (lf 3424585)))) (node (node (node (lf 882795696851353733) (lf 3473791) (lf 972878684648833046) (lf 882795696851353733)) (node (lf 11068532859376786243596) (lf 868392) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14295916739) (lf 9150539929242110165056) (lf 14295916739) (lf 14295916739)) (node (lf 958565) (lf 138003206307928) (lf 958565) (lf 958565))) (node (node (lf 5436219409) (lf 112159514787892) (lf 101166210400294) (lf 5436219409)) (node (lf 34638307581975) (lf 116559775957036) (lf 34638307581975) (lf 34638307581975)) (node (lf 136904298930329) (lf 9150621008329054142554) (lf 136904298930329) (lf 136904298930329)) (node (lf 9445881521099734106302) (lf 936830091722391560) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 119309428007061) (lf 1026940568519524363) (lf 130854232637510) (lf 119309428007061)) (node (lf 12953575601) (lf 868404) (lf 12953575601) (lf 12953575601)) (node (lf 12986944728738600517712) (lf 1103489670241091596) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211559) (lf 111055641034760) (lf 3211559) (lf 3211559))) (node (node (lf 12013854883) (lf 8043699234030272217112) (lf 12013854883) (lf 12013854883)) (node (lf 120410416439491) (lf 8412724203990356328502) (lf 120410416439491) (lf 120410416439491)) (node (lf 58830516477995) (lf 134702523777060) (lf 58830516477995) (lf 58830516477995)) (node (lf 3424597) (lf 7969732111551181389844) (lf 3424597) (lf 3424597)))) (node (node (node (lf 221195) (lf 954846692946640920) (lf 828753601236353050) (lf 221195)) (node (lf 7449485359) (lf 1144026463994478632) (lf 7449485359) (lf 7449485359)) (node (lf 102762974726248130400632852) (lf 1116998268758081600) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114783975) (lf 1103500669115629636) (lf 17114783975) (lf 17114783975))) (node (node (lf 10134659219) (lf 1008906381149601846) (lf 828759099868315690) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 9371810775139363586092) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245066907) (lf 1144050653250650218) (lf 122610245066907) (lf 122610245066907)) (node (lf 3219847) (lf 882790193923571720) (lf 3219847) (lf 3219847))) (node (node (lf 12684845205) (lf 139646433312779) (lf 972885277557702724) (lf 12684845205)) (node (lf 14161584323) (lf 981901273039798324) (lf 14161584323) (lf 14161584323)) (node (lf 17248821457) (lf 134702523645972) (lf 17248821457) (lf 17248821457)) (node (lf 3457325) (lf 7969660049559096819724) (lf 3457325) (lf 3457325))) (node (node (lf 125355869642914) (lf 9150593950447406153752) (lf 125355869642914) (lf 125355869642914)) (node (lf 121510062301387) (lf 136352327729216) (lf 121510062301387) (lf 121510062301387)) (node (lf 69826438291535) (lf 134702523793446) (lf 69826438291535) (lf 69826438291535)) (node (lf 3514795) (lf 7674638249566820237332) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90117) (lf 3457381) (lf 909828289731313684) (lf 90117)) (node (lf 1368103) (lf 1143997876692402200) (lf 1368103) (lf 1368103)) (node (lf 114912724033677) (lf 125358016593996) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911055) (lf 137999849930790) (lf 16040911055) (lf 16040911055))) (node (node (lf 1400971) (lf 1035911486239457304) (lf 936849887898239002) (lf 1400971)) (node (lf 7449468967) (lf 1117009263874179112) (lf 7449468967) (lf 7449468967)) (node (lf 119311307530389) (lf 8412670172889455689804) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023607) (lf 138002265882694) (lf 2023607) (lf 2023607))) (node (node (lf 12013756563) (lf 12885426187) (lf 972878685991010346) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 918828889097732140) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029609626) (lf 138003608412254) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293443) (lf 765702099425329160) (lf 3293443) (lf 3293443))) (node (node (lf 1810581) (lf 918817891967893528) (lf 8191327254005001420868) (lf 1810581)) (node (lf 55531042021443) (lf 1144030862041055284) (lf 55531042021443) (lf 55531042021443)) (node (lf 6778806339) (lf 137998641971220) (lf 6778806339) (lf 6778806339)) (node (lf 3309873) (lf 6272586616372495335436) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1204359) (lf 3342703) (lf 7969903248337021779988) (lf 1204359)) (node (lf 22542605918217) (lf 426024) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449731143) (lf 136354072559706) (lf 7449731143) (lf 7449731143)) (node (lf 974947) (lf 1130525563669954602) (lf 974947) (lf 974947))) (node (node (lf 647185) (lf 123154362794024) (lf 828759099465662500) (lf 647185)) (node (lf 35737416572945) (lf 1144040757645852712) (lf 35737416572945) (lf 35737416572945)) (node (lf 16577716375) (lf 9150611993433217990732) (lf 16577716375) (lf 16577716375)) (node (lf 1007707) (lf 1130522267685158992) (lf 1007707) (lf 1007707))) (node (node (lf 84022336846697872777953286) (lf 868363) (lf 855780690921766960) (lf 84022336846697872777953286)) (node (lf 11732417495893667069982) (lf 8412724198492798189612) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1843421) (lf 134701985955848) (lf 1843421) (lf 1843421)) (node (lf 3162383) (lf 101166478606344) (lf 3162383) (lf 3162383))) (node (node (lf 1826975) (lf 918817891967991832) (lf 1826975) (lf 1826975)) (node (lf 1026937276495052932) (lf 136347495776308) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13134604257418382180388) (lf 137998776188950) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3350935) (lf 7969786150348663422988) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3375485) (lf 828755799991205910) (lf 2483134469)) (node (lf 1417261) (lf 1026920777309929512) (lf 1417261) (lf 1417261)) (node (lf 123709085573325) (lf 139654620758136) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023651) (lf 134702926594110) (lf 2023651) (lf 2023651))) (node (node (lf 1695879) (lf 981879286095626284) (lf 972867685371658276) (lf 1695879)) (node (lf 12282388627) (lf 100067101294636) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769369) (lf 1026937270387376212) (lf 66526963769369) (lf 66526963769369)) (node (lf 2089087) (lf 972854491231649800) (lf 2089087) (lf 2089087))) (node (node (lf 48929945329673) (lf 1117004866834595916) (lf 1071961177267748926) (lf 48929945329673)) (node (lf 1581121) (lf 1008906378532012084) (lf 1581121) (lf 1581121)) (node (lf 14967070927) (lf 134705073340424) (lf 14967070927) (lf 14967070927)) (node (lf 3424537) (lf 122058139484168) (lf 3424537) (lf 3424537))) (node (node (lf 12953264273) (lf 125354526933016) (lf 12953264273) (lf 12953264273)) (node (lf 1477229060987322376) (lf 8412634131997808754742) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 16040911015) (lf 1103492969715548186) (lf 16040911015) (lf 16040911015)) (node (lf 3244363) (lf 6124994653782087483412) (lf 3244363) (lf 3244363)))) (node (node (node (lf 581639) (lf 94567060045835) (lf 882787995034877974) (lf 581639)) (node (lf 97318390243469) (lf 981890277923356712) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569923) (lf 981890278997311552) (lf 14698569923) (lf 14698569923)) (node (lf 2007253) (lf 138001460543550) (lf 2007253) (lf 2007253))) (node (node (lf 1712273) (lf 125353386082356) (lf 1071957877524906022) (lf 1712273)) (node (lf 11437512784544503578662) (lf 11543593004) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 51133398278219) (lf 1026943867457142880) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249067233) (lf 747680004065902600) (lf 17249067233) (lf 17249067233))) (node (node (lf 10404368998033136959498) (lf 1026943869671735392) (lf 972891881070067792) (lf 10404368998033136959498)) (node (lf 141300197695665) (lf 981890277923356724) (lf 141300197695665) (lf 141300197695665)) (node (lf 123710025212113) (lf 1103496267310956556) (lf 123710025212113) (lf 123710025212113)) (node (lf 3424553) (lf 999910174259494920) (lf 3424553) (lf 3424553))) (node (node (lf 1351717) (lf 8265096191712208519192) (lf 1351717) (lf 1351717)) (node (lf 981897982089117834) (lf 1026920777712959542) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315742821) (lf 134701180829732) (lf 7315742821) (lf 7315742821)) (node (lf 3391835) (lf 747678906701889556) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548871) (lf 3408231) (lf 1071957876316946452) (lf 548871)) (node (lf 88858040197222780681601030) (lf 11543085096) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 990906280989769868) (lf 139651667968076) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1144045712428351662) (lf 1103500667102363686) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 9887797105876965343236) (lf 94560953106443) (lf 8191210137324945391642) (lf 9887797105876965343236)) (node (lf 12819243183) (lf 1035947767908483112) (lf 12819243183) (lf 12819243183)) (node (lf 119311307415701) (lf 9371900864724097204300) (lf 119311307415701) (lf 119311307415701)) (node (lf 1693419988264583256) (lf 138003205521478) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 46732801122323) (lf 14228217940) (lf 7969876238833885413418) (lf 46732801122323)) (node (lf 136902151184537) (lf 8265096202707324796972) (lf 136902151184537) (lf 136902151184537)) (node (lf 6510321755) (lf 134700106678280) (lf 6510321755) (lf 6510321755)) (node (lf 3514795) (lf 90164651393032) (lf 3514795) (lf 3514795))) (node (node (lf 14832279693) (lf 1143997876691861528) (lf 972891874627551302) (lf 14832279693)) (node (lf 55531042086981) (lf 119853881704500) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789603) (lf 1130517865612050452) (lf 15369789603) (lf 15369789603)) (node (lf 3424565) (lf 8781343810401557757964) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335435) (lf 3506547) (lf 8191327227616722354196) (lf 1335435)) (node (lf 1333088032240467976) (lf 119852807651368) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 16040730831) (lf 15033253984) (lf 16040730831) (lf 16040730831)) (node (lf 1007699) (lf 1103489672657010736) (lf 1007699) (lf 1007699))) (node (node (lf 647199) (lf 126452897726504) (lf 7969786163542802956324) (lf 647199)) (node (lf 11215908654132681310224) (lf 819749693805723692) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 135254427451542) (lf 1144026463994724428) (lf 135254427451542) (lf 135254427451542)) (node (lf 893021) (lf 1130534362850115672) (lf 893021) (lf 893021))) (node (node (lf 10256632915856606773254) (lf 17046757502) (lf 936845484885590064) (lf 10256632915856606773254)) (node (lf 106115691372703) (lf 1026915280154820652) (lf 106115691372703) (lf 106115691372703)) (node (lf 1826911) (lf 134702925594632) (lf 1826911) (lf 1826911)) (node (lf 3293455) (lf 101166881308680) (lf 3293455) (lf 3293455))) (node (node (lf 12819095703) (lf 100065759117336) (lf 12819095703) (lf 12819095703)) (node (lf 6912860231) (lf 116560447045686) (lf 6912860231) (lf 6912860231)) (node (lf 1099004218327990436) (lf 1130517865746268182) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3522881) (lf 936849886958714892) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630814725) (lf 3473789) (lf 7674638250666331865110) (lf 4630814725)) (node (lf 24741897609229) (lf 12885426216) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027432081) (lf 8412634137495366893632) (lf 14027432081) (lf 14027432081)) (node (lf 2056403) (lf 16443179078) (lf 2056403) (lf 2056403))) (node (node (lf 7600842271574581133446) (lf 1116987274648551468) (lf 8781623046772594769956) (lf 7600842271574581133446)) (node (lf 1387172460461703188) (lf 8264961094718503436332) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14564368537) (lf 1144030862041235540) (lf 14564368537) (lf 14564368537)) (node (lf 14093884496544902529086) (lf 747678904554258440) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 101715094462613) (lf 981901276328181844) (lf 972885284000301124) (lf 101715094462613)) (node (lf 21475369008) (lf 12885426228) (lf 21475369008) (lf 21475369008)) (node (lf 140202699612319) (lf 1130493675819008012) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244315) (lf 972881979022753800) (lf 3244315) (lf 3244315))) (node (node (lf 2885984291) (lf 139648178307096) (lf 2885984291) (lf 2885984291)) (node (lf 58829979607107) (lf 8265096208204882935862) (lf 58829979607107) (lf 58829979607107)) (node (lf 2040039) (lf 1130525562596212762) (lf 2040039) (lf 2040039)) (node (lf 3457357) (lf 7674521155976508391444) (lf 3457357) (lf 3457357)))) (node (node (node (lf 22541666230281) (lf 83571943735320) (lf 936831191234428950) (lf 22541666230281)) (node (lf 846773498580123788) (lf 105560230330408) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 51132995625029) (lf 1008911876761583680) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147447) (lf 1130522266477199422) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812111379) (lf 9329000500) (lf 7969876236634862157862) (lf 1812111379)) (node (lf 101717107957911) (lf 7822284272944942678060) (lf 101717107957911) (lf 101717107957911)) (node (lf 50033349713947) (lf 1144037459111002208) (lf 50033349713947) (lf 50033349713947)) (node (lf 17249018049) (lf 82468069883912) (lf 17249018049) (lf 17249018049))) (node (node (lf 14698111123) (lf 1117015862219309152) (lf 1071975470918910040) (lf 14698111123)) (node (lf 1597507) (lf 954875276826345524) (lf 1597507) (lf 1597507)) (node (lf 17248821471) (lf 1130534357749841932) (lf 17248821471) (lf 17248821471)) (node (lf 3195179) (lf 1071975465952673800) (lf 3195179) (lf 3195179))) (node (node (lf 55528894308389) (lf 9150539907251877609496) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535388921869) (lf 112163071557696) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315693613) (lf 1103496268921569316) (lf 7315693613) (lf 7315693613)) (node (lf 3277151) (lf 8781397857995132813332) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548883) (lf 3359083) (lf 7674728321559367811092) (lf 548883)) (node (lf 100617059360931) (lf 981879282806915112) (lf 100617059360931) (lf 100617059360931)) (node (lf 5436465227) (lf 126458065109076) (lf 5436465227) (lf 5436465227)) (node (lf 16040730801) (lf 1130500274902138922) (lf 16040730801) (lf 16040730801))) (node (node (lf 11611021453) (lf 9328558120) (lf 7231871364596804927524) (lf 11611021453)) (node (lf 16040452267) (lf 1026943867054456872) (lf 16040452267) (lf 16040452267)) (node (lf 9002984002601856041108) (lf 981896876067078220) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17249018073) (lf 1103496271471706186) (lf 17249018073) (lf 17249018073))) (node (node (lf 10268876947) (lf 15033491552) (lf 855785096081817648) (lf 10268876947)) (node (lf 136351858475160) (lf 9150539918246993887276) (lf 136351858475160) (lf 136351858475160)) (node (lf 6510321741) (lf 137998775795720) (lf 6510321741) (lf 6510321741)) (node (lf 3211529) (lf 101166210138120) (lf 3211529) (lf 3211529))) (node (node (lf 4228112411) (lf 7527046284777389129752) (lf 8781623070961850581072) (lf 4228112411)) (node (lf 125908377182403) (lf 1035951066443415604) (lf 125908377182403) (lf 125908377182403)) (node (lf 1876069) (lf 1130493676490096662) (lf 1876069) (lf 1876069)) (node (lf 3359031) (lf 828753600296828940) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597603) (lf 3408249) (lf 8191048005539336503318) (lf 1597603)) (node (lf 10994466657705893576714) (lf 7113965608) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1071978771065200842) (lf 15301689444) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 679987) (lf 1103492971191943216) (lf 679987) (lf 679987))) (node (node (lf 1302673) (lf 136348770959400) (lf 936849888569327652) (lf 1302673)) (node (lf 12953460909) (lf 954857684640104492) (lf 12953460909) (lf 12953460909)) (node (lf 6510288981) (lf 8486484175180238897236) (lf 6510288981) (lf 6510288981)) (node (lf 2056381) (lf 738667307118723080) (lf 2056381) (lf 2056381))) (node (node (lf 10671546515) (lf 1008911878707740736) (lf 8191327243009885143088) (lf 10671546515)) (node (lf 140200551833775) (lf 9150620983040286703660) (lf 140200551833775) (lf 140200551833775)) (node (lf 12913288357382577569822) (lf 16442245128) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3277077) (lf 972874282441244680) (lf 3277077) (lf 3277077))) (node (node (lf 1581215) (lf 8264961083723387158552) (lf 1581215) (lf 1581215)) (node (lf 4765294601) (lf 126456051843126) (lf 4765294601) (lf 4765294601)) (node (lf 65428391780391) (lf 1130494776270176282) (lf 65428391780391) (lf 65428391780391)) (node (lf 3227975) (lf 882782497476739084) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074183301) (lf 3383707) (lf 101165136658454) (lf 11074183301)) (node (lf 11068262641749675245580) (lf 15033172008) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12470404363979179180050) (lf 8265096213702441074752) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 1728691) (lf 138002669437008) (lf 1728691) (lf 1728691))) (node (node (lf 5435957261) (lf 1138740) (lf 7969786164642314584102) (lf 5435957261)) (node (lf 34638307680295) (lf 9371765739143089799212) (lf 34638307680295) (lf 34638307680295)) (node (lf 136904298930389) (lf 1026940568922259546) (lf 136904298930389) (lf 136904298930389)) (node (lf 140204310257855) (lf 882786895388639240) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 119309428007063) (lf 1117009264881107028) (lf 114361557975110) (lf 119309428007063)) (node (lf 106115691389105) (lf 15033172020) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843297) (lf 1130500272888872972) (lf 1843297) (lf 1843297)) (node (lf 3195173) (lf 972885277557686280) (lf 3195173) (lf 3195173))) (node (node (lf 12013838499) (lf 8412580072309605793816) (lf 12013838499) (lf 12013838499)) (node (lf 113813212455107) (lf 8412697182392592056374) (lf 113813212455107) (lf 113813212455107)) (node (lf 59930564976683) (lf 1130496975964553252) (lf 59930564976683) (lf 59930564976683)) (node (lf 3277139) (lf 7010501419716539875348) (lf 3277139) (lf 3277139)))) (node (node (node (lf 79790579942186610048679940) (lf 10200743947) (lf 8781623039076013375510) (lf 79790579942186610048679940)) (node (lf 3288719403) (lf 1026932871938015272) (lf 3288719403) (lf 3288719403)) (node (lf 51133264076821) (lf 1035933474525855808) (lf 51133264076821) (lf 51133264076821)) (node (lf 17114800375) (lf 138001863196740) (lf 17114800375) (lf 17114800375))) (node (node (lf 5570224147) (lf 12214255627) (lf 999890383050162214) (lf 5570224147)) (node (lf 135802102669479) (lf 8486367059599694495788) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584816600607743361050) (lf 1144039658134257764) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162371) (lf 1071939182068416520) (lf 3162371) (lf 3162371))) (node (node (lf 1548443) (lf 126452897759334) (lf 7969930293024530235454) (lf 1548443)) (node (lf 5570617411) (lf 112157300195380) (lf 5570617411) (lf 5570617411)) (node (lf 141302345441489) (lf 1130494775867523092) (lf 141302345441489) (lf 141302345441489)) (node (lf 3326251) (lf 7231790286609372577804) (lf 3326251) (lf 3326251))) (node (node (lf 125905692565667) (lf 8412724187497681911832) (lf 125905692565667) (lf 125905692565667)) (node (lf 100344827939107644646129676) (lf 125357211287616) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 61030076833871) (lf 1130496976098770982) (lf 61030076833871) (lf 61030076833871)) (node (lf 3408225) (lf 828759098391920660) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1138821) (lf 3506539) (lf 972858889278636052) (lf 1138821)) (node (lf 1035923583015338118) (lf 94565113888808) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5302214727) (lf 123159932829786) (lf 5302214727) (lf 5302214727)) (node (lf 17248690353) (lf 138000118366250) (lf 17248690353) (lf 17248690353))) (node (node (lf 13758734477) (lf 112159246352424) (lf 828755800930730020) (lf 13758734477)) (node (lf 8781505959783715651750) (lf 1035953265466703912) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14564352151) (lf 1008918473831350348) (lf 14564352151) (lf 14564352151)) (node (lf 9445854497302812229816) (lf 1130525565817438282) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 954846693886673028) (lf 15435874315) (lf 936849889374634032) (lf 954846693886673028)) (node (lf 1581245) (lf 8486484153190006341676) (lf 1581245) (lf 1581245)) (node (lf 14832853197) (lf 134701314785288) (lf 14832853197) (lf 14832853197)) (node (lf 3178765) (lf 972868784883023880) (lf 3178765) (lf 3178765))) (node (node (lf 6375858207) (lf 8486276976612030644248) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182341) (lf 1117018059967332404) (lf 125908377182341) (lf 125908377182341)) (node (lf 13134604257418382426148) (lf 134702523662358) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3162431) (lf 7453250294686092181516) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1409359877) (lf 3506553) (lf 828753600967917590) (lf 1409359877)) (node (lf 783720904639398026) (lf 918834384642424872) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6510223437) (lf 136354877866086) (lf 6510223437) (lf 6510223437)) (node (lf 2007267) (lf 1103500667773452336) (lf 2007267) (lf 2007267))) (node (node (lf 1433739) (lf 11543085063) (lf 7969849213937586257956) (lf 1433739)) (node (lf 1466419) (lf 1035922479140732972) (lf 1466419) (lf 1466419)) (node (lf 5973385241) (lf 8412724220483030745172) (lf 5973385241) (lf 5973385241)) (node (lf 2007261) (lf 101164465094664) (lf 2007261) (lf 2007261))) (node (node (lf 1253401) (lf 981896878281670732) (lf 909831590682116158) (lf 1253401)) (node (lf 1144019871287656606) (lf 9372062976718496792620) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 17114603743) (lf 134704133701640) (lf 17114603743) (lf 17114603743)) (node (lf 3277079) (lf 12348604424) (lf 3277079) (lf 3277079))) (node (node (lf 1843353) (lf 112160387203096) (lf 1843353) (lf 1843353)) (node (lf 5973352517) (lf 8043645207327418089526) (lf 5973352517) (lf 5973352517)) (node (lf 13208400242012121219110) (lf 1130507970409906202) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3457353) (lf 8781559983183671934988) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1105927) (lf 3506559) (lf 999900282413105174) (lf 1105927)) (node (lf 97318390292645) (lf 16643981352) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916691) (lf 9371900858127027437632) (lf 14295916691) (lf 14295916691)) (node (lf 958549) (lf 138003608961118) (lf 958549) (lf 958549))) (node (node (lf 1187981) (lf 116557292929076) (lf 909828290939273254) (lf 1187981)) (node (lf 65425170161703) (lf 119858310889516) (lf 65425170161703) (lf 65425170161703)) (node (lf 1117015867454554264) (lf 9371981937213971415130) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 9445881521099733975230) (lf 972858889278226440) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 14564139161) (lf 1026940571136852058) (lf 936859785516154954) (lf 14564139161)) (node (lf 17248559295) (lf 16643981364) (lf 17248559295) (lf 17248559295)) (node (lf 1585320401457348696) (lf 134699570216972) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3227943) (lf 114354578571272) (lf 3227943) (lf 3227943))) (node (node (lf 15235080355) (lf 8265060162915189489688) (lf 15235080355) (lf 15235080355)) (node (lf 8043708269824413548682) (lf 8486511180285328752694) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 109412288176133265261609034) (lf 101166076616740) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3473749) (lf 6272640663966070390804) (lf 3473749) (lf 3473749)))) (node (node (node (lf 352267) (lf 981868290979348504) (lf 855785094605422618) (lf 352267)) (node (lf 3154468903) (lf 981901273039798312) (lf 3154468903) (lf 3154468903)) (node (lf 102762974708232082422267924) (lf 1144019866924957760) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2089207) (lf 1130522266879852612) (lf 2089207) (lf 2089207))) (node (node (lf 10403094675) (lf 1026920779659116598) (lf 7969786166841337839658) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 7822338316140471222316) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245001371) (lf 137999716098084) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227907) (lf 84667093172232) (lf 3227907) (lf 3227907))) (node (node (lf 12684845197) (lf 774702701744554008) (lf 999906875724578884) (lf 12684845197)) (node (lf 15235326147) (lf 1008922871206674484) (lf 15235326147) (lf 15235326147)) (node (lf 9445746397716005191888) (lf 138001058529300) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3522861) (lf 828744804203675660) (lf 3522861) (lf 3522861))) (node (node (lf 1026915284114751620) (lf 8486529178191163850776) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912724082829) (lf 139650862661696) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826438291503) (lf 138001058676774) (lf 69826438291503) (lf 69826438291503)) (node (lf 3539297) (lf 7969786154746709934100) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 155653) (lf 3506533) (lf 936849887495585812) (lf 155653)) (node (lf 56628540153895) (lf 9372062965723380514840) (lf 56628540153895) (lf 56628540153895)) (node (lf 121510062301325) (lf 126457528238156) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040911023) (lf 1130514568285077542) (lf 16040911023) (lf 16040911023))) (node (node (lf 1663115) (lf 83571944275992) (lf 972878684917268506) (lf 1663115)) (node (lf 7449600047) (lf 1144030862041055272) (lf 7449600047) (lf 7449600047)) (node (lf 117112149942421) (lf 8486457149184428113996) (lf 117112149942421) (lf 117112149942421)) (node (lf 2039929) (lf 134704133701702) (lf 2039929) (lf 2039929))) (node (node (lf 14161240211) (lf 13690830859) (lf 1071957877793341482) (lf 14161240211)) (node (lf 106115288719513) (lf 9150503889449974857772) (lf 106115288719513) (lf 106115288719513)) (node (lf 9224362949183415074970) (lf 134699569741832) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3318163) (lf 792723697592205320) (lf 3318163) (lf 3318163))) (node (node (lf 1548429) (lf 981868287690604568) (lf 8781623064364780814404) (lf 1548429)) (node (lf 5704884293) (lf 1008926169741606964) (lf 5704884293) (lf 5704884293)) (node (lf 7181492323) (lf 1130514567077117972) (lf 7181492323) (lf 7181492323)) (node (lf 3326257) (lf 7010456379322219577356) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1335431) (lf 3482023) (lf 7969930269934786052116) (lf 1335431)) (node (lf 26940786663433) (lf 105557411659816) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449862223) (lf 139652607492186) (lf 7449862223) (lf 7449862223)) (node (lf 974931) (lf 1130534359763107882) (lf 974931) (lf 974931))) (node (node (lf 253963) (lf 125353386082344) (lf 7010555471708161441828) (lf 253963)) (node (lf 91880723694654925561987088) (lf 136347495776296) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 135254830153938) (lf 9371972922318135263308) (lf 135254830153938) (lf 135254830153938)) (node (lf 2089211) (lf 1103503968455868496) (lf 2089211) (lf 2089211))) (node (node (lf 10256524826167014998022) (lf 1138794) (lf 7969849220534656024624) (lf 10256524826167014998022)) (node (lf 11732696719620923834398) (lf 1008900881645305900) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 14832804045) (lf 138000520839176) (lf 14832804045) (lf 14832804045)) (node (lf 3211535) (lf 882798990016725000) (lf 3211535) (lf 3211535))) (node (node (lf 10671579287) (lf 954846689523826712) (lf 10671579287) (lf 10671579287)) (node (lf 8412670172895966150788) (lf 139646433312820) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369789637) (lf 1103492969447112726) (lf 15369789637) (lf 15369789637)) (node (lf 3375425) (lf 855785093665898508) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630618117) (lf 3391869) (lf 7969759134248457289750) (lf 4630618117)) (node (lf 26941055131685) (lf 1035927976698888232) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448525) (lf 7822338327135587500096) (lf 14027448525) (lf 14027448525)) (node (lf 2023635) (lf 138001461477438) (lf 2023635) (lf 2023635))) (node (node (lf 1433759) (lf 1035922481355735084) (lf 7969903257133114802212) (lf 1433759)) (node (lf 100067571941522) (lf 7527091331768779194412) (lf 100067571941522) (lf 100067571941522)) (node (lf 8120901657) (lf 9150611997831264501844) (lf 8120901657) (lf 8120901657)) (node (lf 69826975096895) (lf 1071933684510195720) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1261056275853262868) (lf 1117004867103031372) (lf 107764488126532) (lf 1261056275853262868)) (node (lf 175926223028272) (lf 1026920777309929524) (lf 175926223028272) (lf 175926223028272)) (node (lf 17114587355) (lf 138003608223752) (lf 17114587355) (lf 17114587355)) (node (lf 3490073) (lf 130854232637448) (lf 3490073) (lf 3490073))) (node (node (lf 1008911880251703440) (lf 126454038577176) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 1477229061658411016) (lf 918834386655871030) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 1108016365720846502) (lf 1130514567479771162) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3260747) (lf 828744804740546580) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1237127) (lf 100064618266635) (lf 7674728322658879438870) (lf 1237127)) (node (lf 103915728511117) (lf 1008911876090232872) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698569875) (lf 9150566950839874437184) (lf 14698569875) (lf 14698569875)) (node (lf 2023543) (lf 1130514569895690302) (lf 2023543) (lf 2023543))) (node (node (lf 14027202705) (lf 125351036878859) (lf 7231979452087373643814) (lf 14027202705)) (node (lf 11437512784544503578646) (lf 136350985551916) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 51133398212635) (lf 9371972933313251541088) (lf 51133398212635) (lf 51133398212635)) (node (lf 17249067201) (lf 792716001010696200) (lf 17249067201) (lf 17249067201))) (node (node (lf 1270064574955216906) (lf 1035951068658057312) (lf 999913478834339920) (lf 1270064574955216906)) (node (lf 17248559289) (lf 1026926274868150324) (lf 17248559289) (lf 17248559289)) (node (lf 123710025179345) (lf 1130517865075179532) (lf 123710025179345) (lf 123710025179345)) (node (lf 3457321) (lf 972891874627551240) (lf 3457321) (lf 3457321))) (node (node (lf 55528894275619) (lf 8412670144302153367576) (lf 55528894275619) (lf 55528894275619)) (node (lf 1679437) (lf 9371972910223507357750) (lf 1679437) (lf 1679437)) (node (lf 7315742797) (lf 137999715713060) (lf 7315742797) (lf 7315742797)) (node (lf 3440987) (lf 7453232284685629177876) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 286731) (lf 3424615) (lf 855765297758978068) (lf 286731)) (node (lf 88859811084653856798556166) (lf 864785690750451752) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 990904631520952460) (lf 119860995244116) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2105583) (lf 1130522264866586662) (lf 2105583) (lf 2105583))) (node (node (lf 81000834017446539126980612) (lf 94567328481320) (lf 882790194058133530) (lf 81000834017446539126980612)) (node (lf 16040468655) (lf 119853881704488) (lf 16040468655) (lf 16040468655)) (node (lf 121510330671253) (lf 8265123241897275113548) (lf 121510330671253) (lf 121510330671253)) (node (lf 206716307144792) (lf 134705073340486) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 46732801155093) (lf 14630838362) (lf 972870983906541610) (lf 46732801155093)) (node (lf 105565532897432) (lf 8412670155297269645356) (lf 105565532897432) (lf 105565532897432)) (node (lf 6241869909) (lf 81372115009544) (lf 6241869909) (lf 6241869909)) (node (lf 3547567) (lf 936838887815544840) (lf 3547567) (lf 3547567))) (node (node (lf 990895282450497676) (lf 774702702281457688) (lf 999913472794427462) (lf 990895282450497676)) (node (lf 55531042021381) (lf 1117012562409111604) (lf 55531042021381) (lf 55531042021381)) (node (lf 15504007363) (lf 1130525562193559572) (lf 15504007363) (lf 15504007363)) (node (lf 3473717) (lf 828752500785184780) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597579) (lf 3539315) (lf 8781623037976501747732) (lf 1597579)) (node (lf 1333091880732491784) (lf 123151745187880) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14966972619) (lf 136354475212896) (lf 14966972619) (lf 14966972619)) (node (lf 1007667) (lf 1130511270421233712) (lf 1007667) (lf 1007667))) (node (node (lf 81605370723245044590002182) (lf 126450682626059) (lf 855785095276511268) (lf 81605370723245044590002182)) (node (lf 11879702701) (lf 11543150636) (lf 11879702701) (lf 11879702701)) (node (lf 135254830153878) (lf 9372062994310682837068) (lf 135254830153878) (lf 135254830153878)) (node (lf 1711434936395595868) (lf 1130534363252768862) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10268893331) (lf 17046683659) (lf 972874282441424944) (lf 10268893331)) (node (lf 140200686117047) (lf 9150611975841031946284) (lf 140200686117047) (lf 140200686117047)) (node (lf 69825498701915) (lf 138001460477960) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326223) (lf 882802288551657480) (lf 3326223) (lf 3326223))) (node (node (lf 14966579351) (lf 7527091320773662916632) (lf 14966579351) (lf 14966579351)) (node (lf 12027736546106338197510) (lf 119858981978166) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1892455) (lf 1130525562327777302) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 972878683977744396) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 3506557) (lf 7969786155846221561878) (lf 10000375941)) (node (lf 59926403964941) (lf 13690830888) (lf 59926403964941) (lf 59926403964941)) (node (lf 1008921229322190992) (lf 918839884214009920) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056371) (lf 16845832262) (lf 2056371) (lf 2056371))) (node (node (lf 1187857) (lf 1116987274916986924) (lf 828755801064947750) (lf 1187857)) (node (lf 11363716796102272647188) (lf 8412535047308448284716) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 16711950553) (lf 9372062998708729348180) (lf 16711950553) (lf 16711950553)) (node (lf 14093884496544902398014) (lf 792714901499052040) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 119307280507029) (lf 1008922873824018516) (lf 999906881764573252) (lf 119307280507029)) (node (lf 106115691421881) (lf 13690830900) (lf 106115691421881) (lf 106115691421881)) (node (lf 17114587343) (lf 1130494775330652172) (lf 17114587343) (lf 17114587343)) (node (lf 3277083) (lf 999903577189629960) (lf 3277083) (lf 3277083))) (node (node (lf 2886000675) (lf 7822284261949826400280) (lf 2886000675) (lf 2886000675)) (node (lf 99739700883462732043010058) (lf 8412670160794827784246) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2040037) (lf 1130534358689366042) (lf 2040037) (lf 2040037)) (node (lf 3490125) (lf 693635711173345300) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1677860873) (lf 83571943833624) (lf 972859988790263830) (lf 1677860873)) (node (lf 846771849111306380) (lf 954875276826345512) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 51132995624981) (lf 9150593972437638709312) (lf 51132995624981) (lf 51132995624981)) (node (lf 8523800679) (lf 1130525565012131902) (lf 8523800679) (lf 8523800679))) (node (node (lf 5570207763) (lf 136348502523956) (lf 909818389160575014) (lf 5570207763)) (node (lf 105015777091751) (lf 8043645201829859950636) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584825608357357961290) (lf 9372063005305799114848) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2105569) (lf 936831191234035720) (lf 2105569) (lf 2105569))) (node (node (lf 981871590588432522) (lf 1144037459715145824) (lf 1071978769453793374) (lf 981871590588432522)) (node (lf 4765294659) (lf 981896874993221684) (lf 4765294659) (lf 4765294659)) (node (lf 123709890961617) (lf 1130485979774369812) (lf 123709890961617) (lf 123709890961617)) (node (lf 3244331) (lf 1071978764487606280) (lf 3244331) (lf 3244331))) (node (node (lf 55528894341157) (lf 8412697165899917639704) (lf 55528894341157) (lf 55528894341157)) (node (lf 59928551710733) (lf 116561118134336) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315497005) (lf 1103500666968145956) (lf 7315497005) (lf 7315497005)) (node (lf 3318163) (lf 828755799856988180) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548899) (lf 3391851) (lf 8781532965983954173972) (lf 548899)) (node (lf 127005875298467) (lf 1008900880973791272) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465223) (lf 14227947604) (lf 5436465223) (lf 5436465223)) (node (lf 2105553) (lf 138001058709546) (lf 2105553) (lf 2105553))) (node (node (lf 13758505101) (lf 100064618266664) (lf 747687702794911780) (lf 13758505101)) (node (lf 12819226791) (lf 123152416636968) (lf 12819226791) (lf 12819226791)) (node (lf 9003002017000365523092) (lf 9150566957436944203852) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249018041) (lf 1130517869235929162) (lf 17249018041) (lf 17249018041))) (node (node (lf 14295408787) (lf 15033524320) (lf 882806693846089776) (lf 14295408787)) (node (lf 1116998273120780440) (lf 9371900847131911159852) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 6241820749) (lf 137999044263944) (lf 6241820749) (lf 6241820749)) (node (lf 3227913) (lf 882796790993436680) (lf 3227913) (lf 3227913))) (node (node (lf 6375596059) (lf 7822194189957278826520) (lf 6375596059) (lf 6375596059)) (node (lf 125908377247941) (lf 123152416636980) (lf 125908377247941) (lf 125908377247941)) (node (lf 55531981545509) (lf 1130494776001740822) (lf 55531981545509) (lf 55531981545509)) (node (lf 3408183) (lf 747674508655378444) (lf 3408183) (lf 3408183)))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 738672806958759958) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 136347495333928) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712209) (lf 136354743648356) (lf 1712209) (lf 1712209)) (node (lf 111830139851395718072385586) (lf 1130514568956166192) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1433745) (lf 139646432772107) (lf 972878685588357156) (lf 1433745)) (node (lf 11879686289) (lf 981879282806980652) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769429) (lf 981901274113589332) (lf 66526963769429) (lf 66526963769429)) (node (lf 2105589) (lf 747674506507681800) (lf 2105589) (lf 2105589))) (node (node (lf 12282159251) (lf 1116998269764829248) (lf 8781623053369664536624) (lf 12282159251)) (node (lf 140200551833759) (lf 9371981911925203976236) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101321435) (lf 16844898312) (lf 15101321435) (lf 15101321435)) (node (lf 3162391) (lf 1071953475719790600) (lf 3162391) (lf 3162391))) (node (node (lf 1843359) (lf 8412535036313332006936) (lf 1843359) (lf 1843359)) (node (lf 5973352519) (lf 12214681654) (lf 5973352519) (lf 5973352519)) (node (lf 61029808136231) (lf 1130496975293464602) (lf 61029808136231) (lf 61029808136231)) (node (lf 3293511) (lf 909804095509413900) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221666949) (lf 3408255) (lf 909828289865531414) (lf 13221666949)) (node (lf 11068532859376786292772) (lf 15301640232) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1745107) (lf 8412670166292385923136) (lf 1745107) (lf 1745107)) (node (lf 9224480056518695862450) (lf 134704671424600) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288473609) (lf 105557411659787) (lf 855785095410728998) (lf 3288473609)) (node (lf 34638307680279) (lf 105564659515436) (lf 34638307680279) (lf 34638307680279)) (node (lf 123709622493337) (lf 9150612001129799385178) (lf 123709622493337) (lf 123709622493337)) (node (lf 140203773386943) (lf 81368558239752) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12416393365) (lf 1144030862041055243) (lf 118759604551750) (lf 12416393365)) (node (lf 12953575609) (lf 15301640244) (lf 12953575609) (lf 12953575609)) (node (lf 53332690051161) (lf 138001058463756) (lf 53332690051161) (lf 53332690051161)) (node (lf 3227941) (lf 999906875724562440) (lf 3227941) (lf 3227941))) (node (node (lf 15235063971) (lf 864774698452910104) (lf 15235063971) (lf 15235063971)) (node (lf 120410416455883) (lf 9150566945342316298294) (lf 120410416455883) (lf 120410416455883)) (node (lf 61030076801067) (lf 1103478676735262756) (lf 61030076801067) (lf 61030076801067)) (node (lf 3375445) (lf 738671707447132180) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1138699) (lf 10201686040) (lf 828752501724708890) (lf 1138699)) (node (lf 3288719399) (lf 112157300195368) (lf 3288719399) (lf 3288719399)) (node (lf 48933972254741) (lf 9150620994035402981440) (lf 48933972254741) (lf 48933972254741)) (node (lf 2040055) (lf 1103496271069052996) (lf 2040055) (lf 2040055))) (node (node (lf 3422773267) (lf 12214951990) (lf 7969930279830390702118) (lf 3422773267)) (node (lf 105015642841255) (lf 864785693569187884) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610379350219) (lf 9372063007504822370404) (lf 122610379350219) (lf 122610379350219)) (node (lf 3187075) (lf 747682203089190920) (lf 3187075) (lf 3187075))) (node (node (lf 1810587) (lf 1117019160485757030) (lf 8781587032269226901566) (lf 1810587)) (node (lf 6644359235) (lf 1117004865827602484) (lf 6644359235) (lf 6644359235)) (node (lf 15101272273) (lf 1130496974890811412) (lf 15101272273) (lf 15101272273)) (node (lf 3391789) (lf 666609715362562060) (lf 3391789) (lf 3391789))) (node (node (lf 125905692565637) (lf 8486511163792654336024) (lf 125905692565637) (lf 125905692565637)) (node (lf 100344827939109294114897932) (lf 126456722931776) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 61030076833839) (lf 1103478676869480486) (lf 61030076833839) (lf 61030076833839)) (node (lf 3440993) (lf 7231916391796985692180) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1204357) (lf 3162479) (lf 999880487445512212) (lf 1204357)) (node (lf 1035927981061849222) (lf 1116987273641295912) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989323) (lf 125358956118106) (lf 6375989323) (lf 6375989323)) (node (lf 140753461969072) (lf 1130514568553513002) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 7527046280383705464964) (lf 116557292929064) (lf 7010528450110397169700) (lf 7527046280383705464964)) (node (lf 1450033) (lf 125351439925288) (lf 1450033) (lf 1450033)) (node (lf 16577716441) (lf 9150593979034708475980) (lf 16577716441) (lf 16577716441)) (node (lf 2056315) (lf 1103512764146368586) (lf 2056315) (lf 2056315))) (node (node (lf 1237015) (lf 15436177510) (lf 972878686393663536) (lf 1237015)) (node (lf 1548461) (lf 981879283881033772) (lf 1548461) (lf 1548461)) (node (lf 1810651) (lf 137999849668616) (lf 1810651) (lf 1810651)) (node (lf 3195149) (lf 999890383049900040) (lf 3195149) (lf 3195149))) (node (node (lf 1302683) (lf 9150359763266782461976) (lf 1302683) (lf 1302683)) (node (lf 1026937276964839618) (lf 1144039658134208564) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 13134568224772871192612) (lf 138001058545686) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3211583) (lf 7969759128750899150860) (lf 3211583) (lf 3211583)))) (node (node (node (lf 2483101701) (lf 3539321) (lf 747680006213517334) (lf 2483101701)) (node (lf 95669055742090) (lf 954863182198259752) (lf 95669055742090) (lf 95669055742090)) (node (lf 5436448785) (lf 139653412798566) (lf 5436448785) (lf 5436448785)) (node (lf 2007251) (lf 1130522265537675312) (lf 2007251) (lf 2007251))) (node (node (lf 1695883) (lf 11543085067) (lf 882795691616272420) (lf 1695883)) (node (lf 3691421747) (lf 94565113954348) (lf 3691421747) (lf 3691421747)) (node (lf 66526426865689) (lf 1008922871877861460) (lf 66526426865689) (lf 66526426865689)) (node (lf 2007229) (lf 882782497342062600) (lf 2007229) (lf 2007229))) (node (node (lf 13745439023113) (lf 1008918475777507404) (lf 936853188446388286) (lf 13745439023113)) (node (lf 1144019871287591070) (lf 12214255668) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15101321375) (lf 138002668584968) (lf 15101321375) (lf 15101321375)) (node (lf 3293463) (lf 111063023042568) (lf 3293463) (lf 3293463))) (node (node (lf 1581201) (lf 116558433779736) (lf 1581201) (lf 1581201)) (node (lf 5436383241) (lf 8412580088802280210486) (lf 5436383241) (lf 5436383241)) (node (lf 13208400238163494748198) (lf 1103489671180615706) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3490121) (lf 8191327223218675843084) (lf 3490121) (lf 3490121)))) (node (node (node (lf 73735) (lf 3539327) (lf 1071957876451164182) (lf 73735)) (node (lf 97318390292621) (lf 17046683688) (lf 97318390292621) (lf 97318390292621)) (node (lf 1794259) (lf 8265123235300205346880) (lf 1794259) (lf 1794259)) (node (lf 958517) (lf 138004682702958) (lf 958517) (lf 958517))) (node (node (lf 11879456909) (lf 119856096297012) (lf 936849888703545382) (lf 11879456909)) (node (lf 65425170161687) (lf 123156845821996) (lf 65425170161687) (lf 65425170161687)) (node (lf 1794139) (lf 1117012562409242714) (lf 1794139) (lf 1794139)) (node (lf 9445881521099197104318) (lf 999880487445102600) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 972878684850667668) (lf 119856096428122) (lf 972888582535184458) (lf 972878684850667668)) (node (lf 106115557171377) (lf 17046683700) (lf 106115557171377) (lf 106115557171377)) (node (lf 1585320401457348688) (lf 137998105100300) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3309863) (lf 118753161953288) (lf 3309863) (lf 3309863))) (node (node (lf 12013887651) (lf 8412634115505134338072) (lf 12013887651) (lf 12013887651)) (node (lf 927853687049044106) (lf 9150593966940080570422) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 109412288176133265261609002) (lf 138001058660388) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3490133) (lf 6494001592850987663380) (lf 3490133) (lf 3490133)))) (node (node (node (lf 614411) (lf 1008889888475185176) (lf 882806692369694746) (lf 614411)) (node (lf 4228243499) (lf 1008922871206674472) (lf 4228243499) (lf 4228243499)) (node (lf 102762974726246480931749908) (lf 9372062987713613070400) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114783927) (lf 1130525565414785092) (lf 17114783927) (lf 17114783927))) (node (node (lf 12013707411) (lf 1026920777309929483) (lf 855785095679164458) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 8043699245025388494892) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410684874907) (lf 138001863581764) (lf 120410684874907) (lf 120410684874907)) (node (lf 3252619) (lf 972862187813158920) (lf 3252619) (lf 3252619))) (node (node (lf 14832328845) (lf 83566373699608) (lf 7674755369545411149892) (lf 14832328845)) (node (lf 15235375299) (lf 1026937269984591924) (lf 15235375299) (lf 15235375299)) (node (lf 1859683) (lf 1130507970007253012) (lf 1859683) (lf 1859683)) (node (lf 3178801) (lf 675616914617319436) (lf 3178801) (lf 3178801))) (node (node (lf 125355399856260) (lf 1026904285038542872) (lf 125355399856260) (lf 125355399856260)) (node (lf 121509793849541) (lf 116561923440716) (lf 121509793849541) (lf 121509793849541)) (node (lf 13503516619794991923246) (lf 1130507971215212582) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3375461) (lf 855785094202769428) (lf 3375461) (lf 3375461)))))) (node (node (node (node (node (lf 286725) (lf 3539301) (lf 972878684514615316) (lf 286725)) (node (lf 56628540137507) (lf 94561490010152) (lf 56628540137507) (lf 56628540137507)) (node (lf 121509793800333) (lf 13691076684) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114718415) (lf 1103496269055787046) (lf 17114718415) (lf 17114718415))) (node (node (lf 1155085) (lf 1116976279532273688) (lf 999900282681540634) (lf 1155085)) (node (lf 11879702699) (lf 1008926169741606952) (lf 11879702699) (lf 11879702699)) (node (lf 121510599237829) (lf 954875278302806092) (lf 121510599237829) (lf 121510599237829)) (node (lf 1693419988264583256) (lf 138002668585030) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 7748434236364146507923) (lf 13691347020) (lf 7969849217236121141290) (lf 7748434236364146507923)) (node (lf 136902151184567) (lf 9371864818334892130348) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956382669815962) (lf 137998104625160) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3416479) (lf 101166075904008) (lf 3416479) (lf 3416479))) (node (node (lf 1810573) (lf 1026904284635398168) (lf 936859778536783942) (lf 1810573)) (node (lf 6778626117) (lf 1026940568519524404) (lf 6778626117) (lf 6778626117)) (node (lf 15504023779) (lf 936830094205911060) (lf 15504023779) (lf 15504023779)) (node (lf 3375413) (lf 7453178237092054122508) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597575) (lf 3359091) (lf 8191291198819703324692) (lf 1597575)) (node (lf 26940786647049) (lf 112155286732840) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027448523) (lf 125359358771296) (lf 14027448523) (lf 14027448523)) (node (lf 974899) (lf 138001058758704) (lf 974899) (lf 974899))) (node (node (lf 647179) (lf 125353654517800) (lf 792723699068698660) (lf 647179)) (node (lf 11215841098488869093392) (lf 139646433312808) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122060287918230) (lf 1035940071595622476) (lf 122060287918230) (lf 122060287918230)) (node (lf 2056411) (lf 1130525566220091472) (lf 2056411) (lf 2056411))) (node (node (lf 10256632912558071889926) (lf 16643981323) (lf 882802288686039088) (lf 10256632912558071889926)) (node (lf 96114251527134608588390430) (lf 9150593961442522431532) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1810645) (lf 16443179016) (lf 1810645) (lf 1810645)) (node (lf 3244303) (lf 93463186325512) (lf 3244303) (lf 3244303))) (node (node (lf 12819095707) (lf 1008889885857579032) (lf 12819095707) (lf 12819095707)) (node (lf 1026937276964839556) (lf 105565330604086) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15369789605) (lf 1130514567211335702) (lf 15369789605) (lf 15369789605)) (node (lf 3408193) (lf 882806691430170636) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483200005) (lf 3416479) (lf 828759098526138390) (lf 2483200005)) (node (lf 26941055131661) (lf 100062672109608) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101206733) (lf 8043699256020504772672) (lf 15101206733) (lf 15101206733)) (node (lf 2023603) (lf 134703329247300) (lf 2023603) (lf 2023603))) (node (node (lf 1695903) (lf 94567060553772) (lf 7969930278730879074340) (lf 1695903)) (node (lf 29140480991253) (lf 7822239236948668891180) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101272277) (lf 9371972926716181774420) (lf 15101272277) (lf 15101272277)) (node (lf 69826438225983) (lf 675621309442588680) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1261056275853246472) (lf 981901276059746388) (lf 909834889216999492) (lf 1261056275853246472)) (node (lf 21475369022) (lf 1035927976698888244) (lf 21475369022) (lf 21475369022)) (node (lf 14967070879) (lf 138004682096648) (lf 14967070879) (lf 14967070879)) (node (lf 3162395) (lf 882809985133166600) (lf 3162395) (lf 3162395))) (node (node (lf 1335331) (lf 10201415704) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 9150503894947532996662) (lf 1663051) (lf 1663051)) (node (lf 1892581) (lf 1130517866014703642) (lf 1892581) (lf 1892581)) (node (lf 3293515) (lf 7231799298206673846292) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1368199) (lf 112159246352395) (lf 7969876227838769135638) (lf 1368199)) (node (lf 846773498580123812) (lf 1026926274868150312) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1744981) (lf 8412724209487914467392) (lf 1744981) (lf 1744981)) (node (lf 8523817079) (lf 1103496270666399806) (lf 8523817079) (lf 8523817079))) (node (node (lf 1204243) (lf 125353654517812) (lf 855775193363628070) (lf 1204243)) (node (lf 11437512780695877238806) (lf 139649520484396) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909905947) (lf 9150621011627589025888) (lf 52232909905947) (lf 52232909905947)) (node (lf 2105593) (lf 101165136265224) (lf 2105593) (lf 2105593))) (node (node (lf 10404368998033136959498) (lf 123154362876000) (lf 1071971072872398928) (lf 10404368998033136959498)) (node (lf 17248559281) (lf 1035933474257109044) (lf 17248559281) (lf 17248559281)) (node (lf 15101321433) (lf 1103500665357533196) (lf 15101321433) (lf 15101321433)) (node (lf 3522857) (lf 999913472794427400) (lf 3522857) (lf 3522857))) (node (node (lf 29140078370853) (lf 8486457120597125791768) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535388921925) (lf 1035927976967716918) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742765) (lf 1103492970386636836) (lf 7315742765) (lf 7315742765)) (node (lf 3473755) (lf 7674593213570546450452) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 548875) (lf 3457383) (lf 882786895523250196) (lf 548875)) (node (lf 88859811120685952419553286) (lf 918828887084204072) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 990906280989720716) (lf 123159530176596) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1958097) (lf 1130525563401519142) (lf 1958097) (lf 1958097))) (node (node (lf 9887797121270329483274) (lf 9060122664) (lf 972862187813519386) (lf 9887797121270329483274)) (node (lf 11745452199) (lf 1117012562409111592) (lf 11745452199) (lf 11745452199)) (node (lf 9003002018649834406084) (lf 8412697194487219961932) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130777) (lf 138003608223814) (lf 16712130777) (lf 16712130777))) (node (node (lf 46732801122309) (lf 14630469643) (lf 8191327239711350259754) (lf 46732801122309)) (node (lf 136352328261814) (lf 8486457131592242069548) (lf 136352328261814) (lf 136352328261814)) (node (lf 6241869901) (lf 137998641561608) (lf 6241869901) (lf 6241869901)) (node (lf 3383707) (lf 972867685371379720) (lf 3383707) (lf 3383707))) (node (node (lf 1302559) (lf 94568200896536) (lf 999917870841004102) (lf 1302559)) (node (lf 117111747289283) (lf 1144034160575987764) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007331) (lf 1130534358286712852) (lf 15504007331) (lf 15504007331)) (node (lf 3506485) (lf 738667309400621068) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335443) (lf 3252619) (lf 7010456384819777716246) (lf 1335443)) (node (lf 1400875) (lf 125351036878888) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 139653010145376) (lf 16040714443) (lf 16040714443)) (node (lf 811091) (lf 134701986136112) (lf 811091) (lf 811091))) (node (node (lf 1187979) (lf 9060565032) (lf 882806693040783396) (lf 1187979)) (node (lf 12953460911) (lf 864785690750517292) (lf 12953460911) (lf 12953460911)) (node (lf 135254830104726) (lf 8265123246295321624660) (lf 135254830104726) (lf 135254830104726)) (node (lf 2105595) (lf 666609712007053320) (lf 2105595) (lf 2105595))) (node (node (lf 100615985504407) (lf 17046790270) (lf 999895880608301104) (lf 100615985504407)) (node (lf 140200686117039) (lf 9371972904725949218860) (lf 140200686117039) (lf 140200686117039)) (node (lf 12913153249393756454942) (lf 134703328296968) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178773) (lf 96761721257992) (lf 3178773) (lf 3178773))) (node (node (lf 14966841503) (lf 7822239225953552613400) (lf 14966841503) (lf 14966841503)) (node (lf 5436399685) (lf 123157516910646) (lf 5436399685) (lf 5436399685)) (node (lf 61029808365607) (lf 1130534358420930582) (lf 61029808365607) (lf 61029808365607)) (node (lf 3162439) (lf 855760899712466956) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074117765) (lf 3539325) (lf 855785094336987158) (lf 11074117765)) (node (lf 26941055082509) (lf 14227767336) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 9150503900445091135552) (lf 1728595) (lf 1728595)) (node (lf 1859795) (lf 138002266783818) (lf 1859795) (lf 1859795))) (node (node (lf 1140957193) (lf 100064618266676) (lf 828759099599880230) (lf 1140957193)) (node (lf 1387172460461588500) (lf 819749697295401004) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15101272217) (lf 9150593986731289870426) (lf 15101272217) (lf 15101272217)) (node (lf 141304358756543) (lf 101165002031112) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 12416393367) (lf 1026937272333533268) (lf 1071964475802632260) (lf 12416393367)) (node (lf 106115691421873) (lf 14227767348) (lf 106115691421873) (lf 106115691421873)) (node (lf 17114587295) (lf 1130496974353940492) (lf 17114587295) (lf 17114587295)) (node (lf 3293467) (lf 107756837699592) (lf 3293467) (lf 3293467))) (node (node (lf 11208532131) (lf 8043645190834743672856) (lf 11208532131) (lf 11208532131)) (node (lf 99740291179273090748661770) (lf 8486457137089800208438) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16644882660) (lf 1103473179177041956) (lf 16644882660) (lf 16644882660)) (node (lf 3178833) (lf 6125057704176870785044) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2751602697) (lf 819738704125280280) (lf 7969930271034297679894) (lf 2751602697)) (node (lf 846773498580074636) (lf 981896874993221672) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 46734814781461) (lf 1026926275271098432) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523800631) (lf 1130534361105285182) (lf 8523800631) (lf 8523800631))) (node (node (lf 1812127763) (lf 136348770959412) (lf 936839987327451174) (lf 1812127763)) (node (lf 105015777091735) (lf 8265006130714777223212) (lf 105015777091735) (lf 105015777091735)) (node (lf 104576584825608357357961242) (lf 9371981942711529554020) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105537) (lf 972859988789870600) (lf 2105537) (lf 2105537))) (node (node (lf 1269909) (lf 1035953267681312868) (lf 882809985267433534) (lf 1269909)) (node (lf 5570601027) (lf 1008918473160097844) (lf 5570601027) (lf 5570601027)) (node (lf 15101305049) (lf 1130488178797658132) (lf 15101305049) (lf 15101305049)) (node (lf 3260715) (lf 6124985642184786214924) (lf 3260715) (lf 3260715))) (node (node (lf 55528894275589) (lf 8486484142194890063896) (lf 55528894275589) (lf 55528894275589)) (node (lf 44535388872717) (lf 119859653066816) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 1130525563267301412) (lf 1957999) (lf 1957999)) (node (lf 3342687) (lf 7231889370199221420052) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441003) (lf 909808493555925012) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 1026915279751708712) (lf 127005875364007) (lf 127005875364007)) (node (lf 6376005711) (lf 136353669906516) (lf 6376005711) (lf 6376005711)) (node (lf 2105521) (lf 1130507971483648042) (lf 2105521) (lf 2105521))) (node (node (lf 11610988677) (lf 327691) (lf 7969741127546529169444) (lf 11610988677)) (node (lf 16040452263) (lf 1117015860944044072) (lf 16040452263) (lf 16040452263)) (node (lf 9003002018649834291348) (lf 9371927886321861476428) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 141303956054201) (lf 1103500669518282826) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14295441557) (lf 15301640203) (lf 101166881488944) (lf 14295441557)) (node (lf 136352328261784) (lf 8265123224305089069100) (lf 136352328261784) (lf 136352328261784)) (node (lf 15101305051) (lf 134701180551176) (lf 15101305051) (lf 15101305051)) (node (lf 3260681) (lf 91264163037192) (lf 3260681) (lf 3260681))) (node (node (lf 4228112407) (lf 8043555118842196099096) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289221) (lf 1117015860944044084) (lf 117111747289221) (lf 117111747289221)) (node (lf 59930162274341) (lf 1130496975025029142) (lf 59930162274341) (lf 59930162274341)) (node (lf 3424567) (lf 7453232280287582666764) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1089541) (lf 3449251) (lf 7674584207470803320854) (lf 1089541)) (node (lf 10994736874783114616842) (lf 139646432870440) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 5436465229) (lf 139653278580836) (lf 5436465229) (lf 5436465229)) (node (lf 2023669) (lf 1103496269726875696) (lf 2023669) (lf 2023669))) (node (node (lf 1695889) (lf 94561490010123) (lf 999900283352629284) (lf 1695889)) (node (lf 12953460881) (lf 1008900880973856812) (lf 12953460881) (lf 12953460881)) (node (lf 53332287332377) (lf 9150566961834990714964) (lf 53332287332377) (lf 53332287332377)) (node (lf 2105565) (lf 765688905285599240) (lf 2105565) (lf 2105565))) (node (node (lf 12282224791) (lf 954875280517398604) (lf 882809992917844030) (lf 12282224791)) (node (lf 864796144030826654) (lf 1116987273641803820) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 140202833862875) (lf 134703730999304) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211543) (lf 104465953177608) (lf 3211543) (lf 3211543))) (node (node (lf 1253521) (lf 819738702179123224) (lf 1253521) (lf 1253521)) (node (lf 5436399625) (lf 136351656640566) (lf 5436399625) (lf 5436399625)) (node (lf 65427854647335) (lf 1130500273828397082) (lf 65427854647335) (lf 65427854647335)) (node (lf 3342663) (lf 936825693676290060) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221798021) (lf 3441023) (lf 936849887629803542) (lf 13221798021)) (node (lf 11068532857727317475340) (lf 15435874344) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14698586323) (lf 954868681233039424) (lf 14698586323) (lf 14698586323)) (node (lf 991349) (lf 118759604838488) (lf 991349) (lf 991349))) (node (node (lf 5435957257) (lf 112155286732811) (lf 882806693175001126) (lf 5435957257)) (node (lf 30239992635415) (lf 112161729380396) (lf 30239992635415) (lf 30239992635415)) (node (lf 136903762026649) (lf 1035947768177016922) (lf 136903762026649) (lf 136903762026649)) (node (lf 9445881521099734106334) (lf 909808493555515400) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 14563877013) (lf 1008926172627337306) (lf 122058139484230) (lf 14563877013)) (node (lf 141300197744825) (lf 15435874356) (lf 141300197744825) (lf 141300197744825)) (node (lf 53332690018385) (lf 1130507969470382092) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162407) (lf 1071964470836232200) (lf 3162407) (lf 3162407))) (node (node (lf 11476983971) (lf 7822338305145354944536) (lf 11476983971) (lf 11476983971)) (node (lf 120410282221763) (lf 9371927874227233570870) (lf 120410282221763) (lf 120410282221763)) (node (lf 61030076604459) (lf 1130500274499485732) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391829) (lf 7674584206371291693076) (lf 3391829) (lf 3391829)))) (node (node (node (lf 106507) (lf 918817895927611416) (lf 7969732114849716273178) (lf 106507)) (node (lf 4228259887) (lf 1117004865827602472) (lf 4228259887) (lf 4228259887)) (node (lf 102762974726248130400632900) (lf 9371981922920320254016) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712130743) (lf 1130517868833275972) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570256915) (lf 954863185621057590) (lf 8781623047872106397734) (lf 5570256915)) (node (lf 105015642742935) (lf 9150449846254446313516) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245066955) (lf 1144040757645885542) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195139) (lf 101165404733448) (lf 3195139) (lf 3195139))) (node (node (lf 10403094669) (lf 1144040758250029158) (lf 936856480001867844) (lf 10403094669)) (node (lf 13624713411) (lf 1144026463994478644) (lf 13624713411) (lf 13624713411)) (node (lf 17248821465) (lf 1130500273425743892) (lf 17248821465) (lf 17248821465)) (node (lf 3440941) (lf 7674512144379207122956) (lf 3440941) (lf 3440941))) (node (node (lf 94569074278532) (lf 1008889886529028120) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912724082885) (lf 12885770304) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826438324303) (lf 1130500274633703462) (lf 69826438324303) (lf 69826438324303)) (node (lf 3490145) (lf 792714902975676436) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1071938082557181972) (lf 1335429)) (node (lf 1035927981531652230) (lf 1144008871808172072) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449731147) (lf 126458467762266) (lf 7449731147) (lf 7449731147)) (node (lf 958547) (lf 1130517867088445482) (lf 958547) (lf 958547))) (node (node (lf 139271) (lf 119855827861544) (lf 765702101304426532) (lf 139271)) (node (lf 35737416605737) (lf 1117018059967332392) (lf 35737416605737) (lf 35737416605737)) (node (lf 14967054487) (lf 9371954907919625748556) (lf 14967054487) (lf 14967054487)) (node (lf 1040507) (lf 1130534361910591562) (lf 1040507) (lf 1040507))) (node (node (lf 30238247673875) (lf 868359) (lf 999900284157935664) (lf 30238247673875)) (node (lf 1564735) (lf 9150566939844758159404) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 134701583253512) (lf 15101305045) (lf 15101305045)) (node (lf 3244301) (lf 1071947978161569800) (lf 3244301) (lf 3244301))) (node (node (lf 1302679) (lf 819738698689445912) (lf 1302679) (lf 1302679)) (node (lf 954875284410613892) (lf 1117019159478976564) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13134604253569890156580) (lf 1130507970141470742) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3277119) (lf 828759097855049740) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 7674593214670058078230) (lf 4630585349)) (node (lf 94569476931722) (lf 981884780365135912) (lf 94569476931722) (lf 94569476931722)) (node (lf 6510223377) (lf 16643981418) (lf 6510223377) (lf 6510223377)) (node (lf 2007219) (lf 1130525564072607792) (lf 2007219) (lf 2007219))) (node (node (lf 1302663) (lf 11543863340) (lf 7969876235535350530084) (lf 1302663)) (node (lf 3557187603) (lf 1116987273641361452) (lf 3557187603) (lf 3557187603)) (node (lf 8120967257) (lf 9150593983432754987092) (lf 8120967257) (lf 8120967257)) (node (lf 1810621) (lf 76970511663112) (lf 1810621) (lf 1810621))) (node (node (lf 48929945346069) (lf 1008918476045942860) (lf 972881985465417790) (lf 48929945346069)) (node (lf 9371810785588483047582) (lf 918834384642424884) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 140202833862863) (lf 134704670638088) (lf 140202833862863) (lf 140202833862863)) (node (lf 3326231) (lf 114361557975048) (lf 3326231) (lf 3326231))) (node (node (lf 1843345) (lf 119856968712216) (lf 1843345) (lf 1843345)) (node (lf 5973254153) (lf 7822338321638029361206) (lf 5973254153) (lf 5973254153)) (node (lf 16040911075) (lf 1130511268944838682) (lf 16040911075) (lf 16040911075)) (node (lf 3162443) (lf 8781623033578455236620) (lf 3162443) (lf 3162443)))) (node (node (node (lf 188423) (lf 83571943604235) (lf 855766397270605846) (lf 188423)) (node (lf 95119232770189) (lf 918839882200645672) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728707) (lf 8412697187890150195264) (lf 1728707) (lf 1728707)) (node (lf 2040053) (lf 1130511271360757822) (lf 2040053) (lf 2040053))) (node (node (lf 14026940557) (lf 123154362794036) (lf 972878685722574886) (lf 14026940557)) (node (lf 65424633159703) (lf 125355869110316) (lf 65424633159703) (lf 65424633159703)) (node (lf 52233044189259) (lf 1144034160576118874) (lf 52233044189259) (lf 52233044189259)) (node (lf 17249067257) (lf 1071938082556772360) (lf 17249067257) (lf 17249067257))) (node (node (lf 1269787) (lf 1144034160575987723) (lf 999910180299456586) (lf 1269787)) (node (lf 12953559225) (lf 918839882200645684) (lf 12953559225) (lf 12953559225)) (node (lf 1585320401457315920) (lf 1103492968776024076) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326247) (lf 122052099489800) (lf 3326247) (lf 3326247))) (node (node (lf 15235113123) (lf 8486421091800106762264) (lf 15235113123) (lf 15235113123)) (node (lf 981897982156300426) (lf 9371954895824997842998) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 109412288167125515646877738) (lf 1130507971080994852) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3539285) (lf 828753600833699860) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1155211) (lf 1008889888743620632) (lf 101165405093914) (lf 1155211)) (node (lf 7449468971) (lf 1026937269984591912) (lf 7449468971) (lf 7449468971)) (node (lf 102762974726248130400518164) (lf 8043735291414593568844) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023655) (lf 1103512763743715396) (lf 2023655) (lf 2023655))) (node (node (lf 14161191059) (lf 1035927978913873974) (lf 882806693443436586) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 8265060173910305767468) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956933029675210) (lf 16845283398) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260675) (lf 999883785980035080) (lf 3260675) (lf 3260675))) (node (node (lf 1220749) (lf 10200875032) (lf 7969930296323065118788) (lf 1220749)) (node (lf 1017928978064244931) (lf 1035944469373550644) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 6913040483) (lf 1103489670777962516) (lf 6913040483) (lf 6913040483)) (node (lf 3211569) (lf 7674521151578461880332) (lf 3211569) (lf 3211569))) (node (node (lf 1026915284114751620) (lf 9371972893730832941080) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112713566560397) (lf 119860458373196) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503584176538181550126) (lf 1103489671985922086) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3391845) (lf 882806691967041556) (lf 3391845) (lf 3391845)))))))
set_option maxRecDepth 524288 in
private def p37828 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x644077805f01a2091c13f807b25624acc065841125494ace35780e30c394ac604288c90bae393a945c3431b7248cc00e802f03ee3774068804325164abe04482a5255b1c743bfc8410efd4aae9468e26a523021421380caa51b0a549385285852a019c94681cf2522068494252a9a54602b294ad29501594a9e4178738a5471ce4950c82f0e4d4a5639491e502454a1614a80db251a01fc94280670e121a9419e834101960d0c17b8171252a090c94d92a11c4e4a8c6ce52a5815a1c9c37e873902554a8e02f84110c9619049518429095d4a8e13c92990f0702b439582a90e0b1c143c152a19b3a06446dc529fa37e187294ed29d1b9606646c8529d832206546d6529b80f201ec6da529981b2035469e5295839e013c0fb528d852a01fc94280670e121a940d0833d06820d0c17682f701b6032c0b8928d252a38546ce8e271b7209fc0c880790822017c92380d51a514a5e6da81911b2d4a567138ddd048a3852949c83f0e6949be02f926ea5230bb410c528f903e1d32946c2950d4a0d041768ddd2517389c1138d28a5131a9452e85f114ad4a1e3528a1b143e17c450c528583ae090291dc6a506a60bb419c4e5d85a20d0c94147098e1249d47204709a4761c24359829d04ce0a449388e5ca4ff09d403086a5015a491c39383430dfa0ce43ad82d1041548ee0d0923aa4c7498c3ab523d852a0bfa91dd23d05a249fc38482631c82351c06a805d04be389413986a524760cf414a817f1c22363c112924b00761d5c37a871100e6397409e82ef1b5d4a0e15291e904154a0641f8756a4ff1c2493ed27524f149ee4208748a4f31acc135826f01060a4493bc1d104811ebe41f87ae82c7058c05687c58e921c0642087248017058c3a4874d0df21c0439287c5015a002c1e6527583421a94145835906791c263848e5ca4bb497439552418c9a1904032806705fe4902384c70924e149ce05982b8a4e31a940d08355067949be077926d815a49ae39386fd0e720492934c1a724651c263528709249d37c607c81388e13494c7128709051639041228df1048e35ac14a8e11018a0b441778daf009e07dc017923302fe3734077819100c2363c6a3813d0076089406a9267824601cc932c73524c720fc388473190821cc2384d2651cba0d4c72081a114161c2435281f91be20884708926305da0d02932c1a10d4a0cf4931ca0b0e120a541458e111c8208840fc8df0a4c3214c41352538106494a92fc3fb07bd475e04291d6a4bb082c92dc7050eb9496642a9257908e205292ac75d015a1c1439552498d4e4922929c291047908068df8eac83f307e400f8200a4a31a94177924f86aa0ce2926c0812491492e0e6820aa49304040b65247854a4916056877d107e1c8a921c4211d21490635280bf01820d0291fc1cf04311c26384923d8d4a0ce491dc3551cb948be245811a8e131c2491786991cb91c3e0338295039e086a384c70f0d4a2cec59b869d063e351c50e85c716661614336923b101a1c2442b86caa47716e491d85ba8e1f48bc25886a50d3a0c7c91c870f0cd2171c59a470f863e1a7491784b124721a9459c868710621c3c40485c7143e2cd42c285b90b76351c91dc3b7044a3aa430c8e40a473199c90d86caa46f19b4365923590a21c3c421c8430d5948be917833aa4671a9c918c08102d9468633391a0a45f0bbc72e433b8c96190425543398676031419c522d8d4a0a6430580c706791e6637086010db11c363868798a457198c264869a83b707640ed86548e1706f4065468b88f21f74345870b1075486e428870f243548a618d92278cc61b02912c13105fd488e04a840e8e0f1ab43838844a443199c906521f90661e264238788a43b20d438487a90689486e4188686a43310d430e5211858200d22aec6ad0aba484442252178cee197c37583070d351c1e38387f30ab51d063a08146a42b075401a46cd8cde1b323d2c7a50f27214c3c952138ab21f5c908c8470fe5483e33184550996149c08b8490a41b1a7c366478b8f160d1c905c7090f51482642888530f0d481e29386c0a40b0b2c8edc6ad23b61e2a901c2bd040a0b8a900c44b0c391f6641b87d8a3ff1a9433986d88e8b1c2c3a251fd8faa1f8642987e0a3f7038415c51f9906e1e2a8fbc2b7055e032a8d9c6490c7646ca8fac31b0d8147ce147823aa3e315648f7c835106e1fd28f6c66f06420b8a8f5c01d00620e7a8f4c757107e1df23cdc83f0f35479e35286e506321b028f1d1e30955479640f873aa3c7068c33d8550a3c302f40618034a3bf19642d191dd8d5a20048edc837109107560e981d50ca947660428d4523af10b41f151d58d32474e0ad84daa3a310c406551cf8a42102a8e6c4130881472e26e86a5237e47028e4c15709b5471e290840ea38b197c339869aa3871a9462046458c8212a2256c4ad0c8a129a2bcc5790ae21b028e0cd3909d235128ddc08506ee46ea8dfc1a30ad246f62148550a3770fdc21383daa3731ab41a28845108e1e9a8dbc529063a1b028dac64b0c7a46ce18d91b18a521b028d7c853108546b6149823ca357195c344859b235320cc3ffc8470ffd469e29086c0a34b142c27751a38cae199c34f85c50bde468634486cb233f20c48cec85310a1466e32b84bf0d19466632b866b0d15465e22c845b0069465632b868b0c4e0b22343c6570d0d) (ReplayFast.packedGroup 6 0x3e40a4819f027118e64288ddf1b2219149818bf70d6218e432086af0c96389c6e581c11856127c2488dc9182a12dc25a89c7187e053c34d4e278d4e30848e1864526062fdc29681c11855377e0b788510d6218e43258ddf0922132490783131b39377e92488511ada19149818bf7182a2d6408681b9138d2146322930317ee06e4428468b8cae114425e850d0d153636144923e90a32ed432282d912424c0c5fb8a5910a236e46d98361260e36dc14b82191a2a073c1138db090a305bc4288d73124224943538c2123861a940ce816d005e070410c8c2b019214b42a88d8c90a32d644e386b10c72192c084813d021a305424884c9062634a2322ca5910a2367c6dd8e450c8a0c341b08dde8c8b047419d86a7124a391408e819d02da00bc4908c2123861a943228c2b0a5a39b42a884d101920c3c10c8e268c8b2d6432e84d90c8a0c3a6efcb590d6638a498781711bbe09bc0f38ae29c4f39146fe8e2706c238a2713d30f0442377a428ca590d4a0ce498681a706820a541458851262637ec71382211bb92146352924e8c8b1a9c61091c30c960c2c61f93151062214c42892210a5614b432284cf18554c563338688a62736e4988d27524d205c4017801d24f207da987c0810d661a9c14e819d02da05c4017801d03ee09ac6968241044a0a3c6fe52b5a56a37da3f1c8470fc527c629586a70c821a943258a0313e214b44fb84cd09514c361aa8db8906b20dc41a530b8e5602b26cfcdbb2492367a6cecd9d261349246dc47d7908e1f5a981d30323854c1e6e686a70d4a1abc8e186c7253e372a982c3531b714c0e1908bb4a5ef111c30e52ab81024aaa96fc1a706814aae11f823d005e03149195249834a492294bc0390076355c0bb8d7ca517214c42892208147028c50552879b6a175c6e240a3853a4a1c6aa80a325154a1e051928714164a2e6fd82251a5147068e08d14a50f0a6435281a10682028c920925305ee170c305821b082210ac218802f24d24a6c94e86a506820bdc19e83431b3a017c70a8e5304e603643c1527f88621542928c05f1c464a2c0cc812aa3971a940d582ef0681374e1138dd0951b03ec93440a3853a028c54692b498c7170c30540a381462a3614c92708dfb01940d586fc8eff1a9430584110f051da6213861c8dfb0bbc09c40a395c6028c05280a10e12494c92892710176032437e92971a4208943bf46fd8406192432085d70ed2089437e4769831e1a9c6898d3903220f8c68a80312465028e14e80a28dfb171494346f9907e1da237acdd325be353a053c06104f202b439386fd0eb61c8c37a877d014d028e95a80a30e1117ce0418291047a090412181c724fd029e352924b05a20ce41a182aa8147494413c86a70d4a49c41aa80bb01920a4419c82d101461be493c809b02e20f7c05385f301aa4a646908d152396175c63182a3151917ce94d92f6814f4a6c6e28da71a7203bc06a92a481471a9c35280a3014e106420f842508464aac69a85f30dea1c6c97193019d2a46fc74d52e38d4e0f7c97283e50072022a37cc6a506aa0ce416892710522032405d806104f21a9c37c83e325d600c4934929b015a1c9c37e875b25c608946908d3525ff07342da8210a5c70184925820f0b6a386a37cc6a506aa0ce416892710522018413c86f91a72387406a822500f602b4950d2a124954b86417875a8df31a941aa833905a249c4148925100c209e403e86f902e24b842eb92e325ef4bdc1128d131a2a03bc95252e38d4e035494c8d1523962a341508b1ca5c3365c94592e125c51be603e806104f24be405687250e4e1be437e876b0e721d6c97f8d9725164b8c0b792fca5ff01f40308279039a492c2eb8225046a091c68352fd9b2e35d469092fb827a048a97cc0d501a2341a97bd29b00c202b439386fd0eb6492c6cb928b25c63872974c221044a34626e9c24f048e374a38ac82f0e2917ce03082790d4a1c8c3ab80ad084634d411292b90be617e455352dd80c2089496e52b5a4a2355495a92f70d5e1a9c3528d9525d2066494f8e0ea56b01d403c807b1b6637cc0d392b4a5ef035468e52e99aaa3654974870925e209e4352835506724bd616892a4a5e7017c09252f18846380a952c05f25494ba607380ef25d14bbe06c80aca5db038c2ba81c4a5d70354068929924be341a974d2691b654b9e0638340a5cb1a9c04283df1aba0fec74352e380fa4a5c95252e1a4a60354690477fa4a6069c91980fb1aea09e40b88d4f0082022438e877f054d4b7e1228d4aa5bb00ec03952db8d4a193432081a124e20bfc1a052d99c0a16d474152d7a55a023296ac8410e39491692282a6a5a7382492f8d4ca5a30b4492551af8c6a1ab48d78826a4c318d493087fca59f1d64420876aa5434a843ad52cd80c24ae2965c0ad01164b26391883f0e354b1e068824f054d497e213925ea58b107c2118e82a5871bf4960c72701594afe41787b2a57b154425252bb80c2018c70152b9839a083295bc5b5256d497e03f86a724bd4ade1b883aca56b48cc148928d805e0902942c2910481492604092489aab4a1493c9253251a355470a52b38e72048a955c6a70d4a10642128e1f237e388a945c0e701de49a46da4d55a5561c24942928d24f20a5435281a1067a0d0416882f725163552958c073000a048a945cd9d048e09fc03d80672516)) (q (ReplayFast.packedGroup 6 0x10ca9cec05d2496089472783531c694d3e0ca827f269d4e6e38a876ca6ff183c9bf51e9844a47a29ccc09304dd4dfe9bf8ea7076e3a3a8f4d1e92495396e1a98e5aa6ff183c9bf539780ba10849618e2c9aa703540678d529c5b01743ad83b31c0238b40e6822504194e0e70d8e19876638629bfd38305324dfc7319387876e39a29bfd383052e0a3413880c90176138427384e9032a01e4353937f270e0f8c1bb93891d0e4e4e1d98e76a7130edc1de8e72a70f017434e8d011d2a38d470280d7082e073411280ad24aa1c8c3928727107e2104417877d0ed61d6c15382390416179c2c282daa6ff4e0c14980c126fd4e0e3079382a70b1a9c9c3538393e21ac43539393270602149c453838d4a4e4c305938309d239949c285c325b54e568fb835324814e4e9c184e90c82192c2179385095d4e2e93a8e34a707183c9c15387810a0f8c0139386a70727c435886a727060214217938987be0f8c0139388a7074e2c13e938309d2065403c805d26de3a5407780d7082e1f129c5c4e90d4e4e4c9ca8085085e009c1f1538389d227c43598065271610ac3099383270e387471a80e3019601fc6b0826b048e22fa9c3c6a7010a4e1c1ef53838d66020c11e8241019607449c1538b80ca27c435886a7271613a49c9539589d24e4c9c0937fa6fe386a9c9d37d1d054e4601380caa71f0914051538da4ea38fa9c5c085085e0f7c1f1938981960ddc91153859cca0a649c2525da4ba02b29c3c44b01954e168e58e4ea707037c137538181060a4c12080330d4e10bc1f1537f89d227c435886a726fa021421783df07c60ddc20780db076e032c1498e1ea6fb0edc74a537b9c62184c74353798c3238d29bbcd6b24be3aa29bad3651d354d6e7368e691aae13a49ad53739c46353c70f84e924be38729b8c0ad0e4a21043a481648e5b1cb4056536f9b5a13a46d3536da562385c13f8e6e8a671b1c299536b87ca0f7a9b4c13d02494d9e0a692871b990f462eb83d0a56309f495853658a564cda9b1c2d104314d8691d8e5a879709f4009801502ce0f2c11c4e8187663a0216ec377249d0b5616e82d5235d27c6320864b033e27c29afc23900220582959c82f25654b169628e9108363a7a9aec72301594d6e92f8e64a6b34cd413b8e16a6af4a6c6da81cd24a94d569aa8283050a37f29aace11050239ba9a9c6a70d4a385c70e86c709d2336a9a8c0791c02353401f808aa69f1a9c34e86a50d8e30941948c4109d2139c27085d50ba2381468082db85b60b4c8d75255a4aa08329a4c18f2691083e8f4820ea69b175c70b51e9a3d20aaa9a5c847105218d29a4c75d0fda1cf40955319a6321d729a2c52b26894cc635386a526620c8461253478d4e2fba9a2c11d266d4d0e02e8223007a01ca9a0c7150f014cfe121933d8072022299dc5ad0c154ce60448d4ca66f190432584aea66b09f41398e28a66700e401d8d4d02ee35ca958c2851c49499e04d826c800f017495887ed0eba082c008800724cd4ac602e87190e7a4ac2921c42524854cc63538baca65f1b1c19352df8d4a0a2c96f4d9381de064403d82d902c2364c953874a8e03005c05687010ded4cb63f68770a4ef020c93b530d83a24c32991c0eb032601e4991532b83f207f4994c1d104d54c9e3d187b6a64b01fc12e823ca6470c8c0b087a10fda1d3a964d2c901594c86027825f03a207da98fc72501591f1605687c502c14c6e041930ea62b4c4c1a5530d8106096c11f5307856609aa905c155062d470e09e8d7a9baf1c5438f4d9381de048a6c8c6a51b2136360338d8c9b23069c145833c9ae301ec119414d829a364c31c930714b236448e18d7124920204359864d0c8206749198171004649f41818203261e09ac14e82890436172c11487670f5a20f461f8dc98cae4c526c9cd71029a02040ce923302e200bc6b74d71829a49246c8920b1b264aac52c86390c9a19040b8816f1ae204f46ee89c7037206dc986830315c61bd46e48dd6a61b49d41768dd7044a3742905c14d0c72482c0fb9307a4921934320802f039e49a41815303853e0d2a905c0810d4e00740ce816c8ec7482c3b14dc985120ae26c8ca5903c60534040819d246605c40178b5903ce2b8c6b7c6b304de09b43bfc2870481053668a931b029a36dc31c8a59044a36e46d982f11b221dfc6e48141138d1dfe6dc931b0d320c5c1a18a590c7205346db8db9260636ec1128db305e236440cb82271b624c346b78053039e07dc121827701aa017449193070b860a5c3bf531ba61a35bc0aa8db8829b34540a69305029a18e4326864126360d8417e531b829a18e4326864126360d8417d531b8c720bc46dc49f1834612ba0a6d31b261a35bc52c86a500e20534145833d035606bc6e58db902b227c418b414da61a35bc31c864d0c82271c0ac814d05f94c6e98d8dc8a63b1dc498cc7ed0e414c369868db902b6345498c8dc8a6370f0430c8dc6a6330ee46e0530385da49d49815317a4ea36da989c8350f514c366dc8d15261a0c5c4e381430d323722986d30d1a294c3e0eb828f04814c3631c8db914b2271c09e8d9105e20d84981cdb3044a36da927c3b31b7d48fe3f68702a4430a2410c4e278d12377e3568833108e2112490c78d0ecb20943b248518c82192c0a7815b09511916320864b095e05442524639924221446ef8d910c72) (q (ReplayFast.packedGroup 6 0x1c6c2988d551c52398c1db8e691c324d6a298d37f011e0b5416d832913e20a2472f8e151cd248ec7294329832a01e429882891c9e0214353853101920f8c019828904fa490c02e80ad1c5a1ca439586c7103e1fb43cf8821065217fc16880670b5a0872298c531019e035c9bb86c70d4a01bc52e453184fa27c4298892b1a0138b6921827d00ba02b4391883f0e361abc7209219010a1a9c9bb8ea91c33091c213936b09c114c6921805d015a1cac3f688210e52207c3cf80671cde1b1c19482d10bfe16b410f42db811e0b549bf82db1c5a14c406a80cf01ae4d6c1458e188a634dfc16a808f05b638b427380850d4e03241f1837704e2490c0ca80790a620a2c9a793970b6a4ad2298c5311cc538b604286a701920f8c1bb82710c8219242e2822f2486065403c805d0d4a0c7c14d8e2d015a033c06b92e526ee1b1c61e85b525a538b613886410c9217140ca86a50e52207c3cf85d50d8e0ca461e938914ba081430c8e0885b70b5416d8e2d01aa033c06b935b24ea3862716c08f26fe0b6c273827f0d4e0b540429243032a01e402e80ad0e461c9c41f882f0e361d6c928934f076e3a0492f91bb084e0f7c1f28e2d0b6a4d4295ad2b51bf54d3e2738e631c06029c7185251a6fe490c03c8195011e0b6c273827f00ba02b4393882f0eb60b544f88e5f1c2a4942961ce63067a0d4c72652519d023a1a70ac3b71c29397e04286a71cbd3a0613f89f100ba1a947048e69039a16d41a082d10421385693a8e6285b74dfc32082d50c921714047819500f227c4352827d1d021b1c61e892b05b6035c70a42db8d8e1abc4f8892b0c3a490c02e80ad0e52207c3cf82db065124ae213938485b71b1c35286a7125602144f886b105b60f7c1f180cb270a472e1bb80dd081d0b6e36386a50c8219242e28c3d084e0b6c2da83b71c110b6e35282db1c053a0674080cf01ae4dda740ce11039a09f4353808524860174056872510821dac1198e6f1c82175412383771ad60ffc1f04e6f8d4e3a4404289f1076e3aa472fc42701ca0c969c883e285b7081452e408f93e21904352864b011e0b6c98d8e17052a0d0417b84ae85b7023c16a80850d4e0b6c19280c905220f8c73183770a630ecc72f432585b64dfc04784e705aa27c43528531064a4d5413c8283067a37dc1a98dfa864b1a9c042824100660f841f283e3084e08f41219243032a01e402e86af015a1c8c41f871b0649385670485b51d0d139e3848e6e85b7023c16a937f2486065403c805d1c4a37cc70b828309ce14c496182da89cf0b5404286a701920f8c1bb938285b71ce44f886a506820b449288d9723963852047c2d5010a1a9c27380c907c60ddc047931b2705023e16a80850d4e139c06483e3006609c416d8287047e023c727c0d501ae38666a9925f1c71023e121937f0d4e0b5404283e306ee490c0ca85d50d8e340421a925f00f201740568723107e1c6c04286a707be0f9404792e31a9a37a62da892e9a031abc30e45d59d023a4216dce1b076e0b6c067937289cf0b54353853109ce4c6c70d85d5237638622ead31b0ba30edc70f4531810a27c406680d5019e035c9b98241004a032c2138e39264a3592273d37f063e4d5435382d5010a490c0ca807900ba1abc0568723107e1c6c16d823d0482090c01983e307c2109c1f283258c3a4c9419284e180720232192cd65076e357216dd37f248601e40ca831f26aa01740568723107e1c6c35382d5010a386c1db8e1f26e6109c01c936b01150b56274937f2486065403c8e9f05b637a470e82d51cca0a541459379274d0b562748de91c3a0b6c13880b526fe3a7c68084e109ce490c0ca807913e2017434e86a50d8e31042e885d5269e0a2471a80d5015a1ca440f879f0fd60ca419283431c9e0b549b7814f038a154c298534fa6fe13a474f86c7273d37a616d8271018202ec9bf84e91d3e490c0ca807913e20174148930f050e39947028e350d8e035405687250e52210440f87490f3e0ca416882d926de393c0a7813901ce0582497c0ad0e561fb441085fe85b74d3c9bf84e91d3e13842739243032a01e44f8805d1bd2387413f9375125e39949bc80ad0e4a1c9c3948841105e207c3b5875b0f3e4e8c16d537981aa4e2a497c6a50d8e24bc49580e301954dd69bf84e91d3e37a470e827f269e490c0ca807900ba4dd405680d526f14dd69bf84e91d3e37a470e827f269e27c43528727105e1d6c9ba8e6506820cf4168939d274638129bac729103e1e7c05b8e9f04fe0654320864b0d8e0c949ba83431c9e053c0e2857509494e7e74f86490c821a949d24de9a6fe13a474f9243032a01e46f480d5019e38d49928d60a69f4dfc2748e9f2486065403c805d1d2a035c9cf8271015a1ca440f879f274238749a78e65052a0a2c9d3ce051c6a029e11280a6a69f1abc9a782890c394d3e274934f1d3d4e962e292d918794e8635782870c394e7e2748e9501ae4dfc74f84e109ce490c0ca807913e201749cf8de91c3a09fc05687250e4e1ca4420882f103e1dac3ad879f05b6019c9d08e65274749d46aa53a19d3e1a9435786c7125e032c070861c85b709fc4f886a51c0a0b6c7328341067a0b449ce42db9c0a073413f8d01032a01e434e86c7046608e419485e70baa0b6a6f4c05d01064c3c1208e05038e07441418de904464b6492a539fa6fe) (ReplayFast.packedGroup 6 0x23c21683e306ee39cc35283bd0f3d00fe01f808f0472105472dc0850d4e10b41f183770d4a27c42a883df088e4e4a272c3b9076639ea01fc6a7011e1a944f88239085a154404283e306ee0f7c1f284e504fa064c03c805d015a1c8c41f871b0baa39cc01f8e5b1c0639bc71883bd25ca091c0464e6f810a1a9c1f18377004e0f7c1448e5f019603748e34e5b84720214353808f085a0f8c1bb86a513e21544272827d00f2064c02e80ad0e4620fc2ea871b05b6368c24f92e31c5b0f0474545d5876e0ee41d98e7b0aca39da11cc2390baa3a0c04782390baa104c707c6a71c031a943cfd1bf1d0d175620d84150f3e4b1211cc4e504fa064c03c805d015a1c9442087490ed6175411c82d51d0508e62ea808f102a3a4468182391d05340e3528c6284731a9c04786a513e220542a8855309ca09f403c819300ba02b439288410ed61c8c41f87cf1c06073411c83c91d2247346814de580ba16b492a82251c610b6e0c9807905b520562188e908bab139413e807903260174056872510821dac3a4808f13e21a9c35285d505aa20542a88d5d87720edc74c85651d292056272827d00f2064c02e80ad0e4a21043a4876b0baa0b54047842926f90b5613e819300f20b522eac08f0d4a20542ea8e9f0862318a2eac08f13e21a9c3528de501920a5c2a883b9076e175240acd5d09ca09f403c819300ba02b4393882f0eb61c94420876b011e14ac34e86a51c02381471a81cd044a08e411992b90bce16142ed85b7102a211c42a86c914b93806272827d00f2064c02e80ad0e4e20bc3d9872510821dac3a4822f063e023c4f886a70d4a0f2c1db85b31a96154414d83b90c1e159c7514de589ca09f403c819300ba02b4393882f0f661c94420876b0e92023c1e583b71a9535766ae86111d3d3576272827d00f2064c02e80ad0e4e20bc3d9872510821dac3a4808f13e21a9c35283cb076e16cc6a58551051a3aa42b283b91d55352e4f8805d0d4e1a942d98551075a0ee42d6860b0bab3aa42b28eaa8b6710a42188ea889cb064c04780790d4e1394042842d07be0f8c1f2803306ee16cc6a5930f2702090411f8287048617547488e031c6239cc20c8225007e4b9496b8e5a8bab108c2ea4d4b8d4e1a9470d8415237e387a2d9c6a7085a02141f1837706d6009c019831f00ba16cc987938104824d5414380ad0e4e20bc3d985d51a9637947014d4b80ba0eb41d985b51c0116ce21685b31c35139604786a70d4a13946a58419083e46fc74a4d4b811e352c98d8e1b0ba34c6c2e885b393e21a9c352855107720edc2d945d1885217426a5c4e5050a064c0478e0f1a9635740c980791c060a1402e80ad1c5a03046f2c0830e4e20bc3ad8723107e1df4388828513e2017471882251cb6090c11f802f038e07441058de505a20b649a18da3027604e272dc285054d38b6041823d048638b2727c0db019538b6391883f0efa0a147188e0d844a0a9a6aec28500f2064c02e80ad0e4e20bc3ad87b31aba381496c8e35044a083400a83ac9abb01e402e80ad13e21a9c352837105a637dc6ae80c90aa20ee41db8dd19c1a15947044d5d81061c9442086f70e4620fc388807900ba090400f802f038e07446e8803d044e005c03980eb02760ee41d98d731c1a48bc70042d386e201740568727105e1ecc1694d4b810601e402e80ad050e4c34152823d0482090c0e38d4b1ab9388607080ca9abb1c8c41f871b00f237946ae803d0111352e03c805d015a1c8c41f871b1a9600f499c8e1980ba16d411192549a971c8c41f871b00f24cf46a54e0f850a01e40c9805d015a1c9c41787b31c3a37cc70d805d256d139604784e51c1d38568df8ea89c1f3a444f886a70d4a0ee41db8eab1d5237be21485650aa11396352843109ca318e14b8c6289cb18443ab8c3909c935a616c8006987330e474184131a07183c7434c39883610543cfc60f1d291d5e13b82811bed13963088431032601e402e86a5015a1c9c41787b30eb6139470d872b8e560a4c99d472b80ba380c70d8e3101060a4c1208225038e0832272c6a70d4a27c4218855100ba13941b883ad0b5a0ee41db860b052616ce70f85651c411396307937c85b703bc16c92a484a33ab4272827f084601e402e81cd05b616d42d99254811f023c29882508b67089471f45318d4e3a3c1d983b71cfa46ec7534251811e094406a8e3f01ae186475344eb8b8a0ca62da8c38854b0a1c9924251a6fe023c7568e9b04a239b41528e230bae0ca4272ce0f26c23552194c08f05b638fc1128a5885b727c4352828b1cb60cf2152c9f100ba1a94041930f0522494c707824106820cf41218283038e074416883431bde088c1058757107e1df4152938c84a34dfc0478ead083e01e402e8193050a02b439288410e921dac128931b1c460b562eb935e84a34dfc0478ead083e01e40c9805d050a02b439288410ed6383c1288e230bae073411c4251811e383c9bf8ead083e01e40c9805d050a02b427284eb05aa38fc112825085a716d41d6425181060a140568727105e1d6c681869d248a090c11f81c703a249541058def0b6616bc1698251235d0b560418723107e1c6c0478079050e4c9411e933f1ad1023e9bf82d5011e0b6c1948531019e035c9d1935a8a63023c9bf82d505b60ca4273827f010a490c0ca807900ba1a9c0568723107e)))) (q (q (ReplayFast.packedGroup 6 0x21043e080f51c7200fc4f886a70d4a0f2c98d8419077214c46f78e3c8797390471c878508521e7a155c23901ea183c71c40f5847203d4208841518c638c420a803f0d4e083c701424985b22eb2107c22514a103d621a82390d5e03d430e40f7844a4ad207ac3b713e21a9407a8299068203dc1768e4c81ef08e471880f71cee083a07bc9f10d4a0a641a082d100f201742188e031d1e089413a81950be602b49508e1a81eb0edc11c803f00f20174353869d0d4a336c124931b1a064d64218842f12ba33fc7418e8f1cc6386c05687251842309442085d30bb21b143a4876b0f820f2c0b383cd01ee03d41f44249876e4adc1db8cdb007e01e402e82491bfa09d49b84249876e336c2f78239007e01e402e86a70d3a1a9413b80ad0e4a21043a4876b055630846128167077a004407b80f504660924122872b183e161433685b91012202c42988470ffa20a42ce8635183a33ec2d48cfc8e57379470142ab847201e402e83b719b609dc0568727105e1d6c1558e1b0d4a1caa155c03f00f2017405e80c9086225747018e630502089405687230e4e20fc417877d0eb649141558243266208f4168924b1c35336e11c8e308f0b190432485c50d4e1a947148df71c8238fc2eac6c70b6a336a20cce29011e3902128c0c9017a090411e81c704864a0a11cc9f1053a106411c82510baa4dec9218e0f1d1d175612884110512106c21085d11cbe184c96245d18d4e1a947538e951cde1542128c4110d4e1a9420a84131d3215447378e828473494411c819324ea3a2c4ae4239a4ea094492884190512019c14e803f13e208e49bd85d1245e4b0a2e8ce6909ce039472f85d5019508e611c83d11cc63a3c047c6a70d4a023a1e8ce9108563a1a128d25108320a2498d807913e21a942e8831f068248ec16882f707a21e143848d5d01de4d941288e9f04fe4a921e8c5d1083227c4352828906820bdc928931b007e01e402e8d4b0e124d941288429085a387c74a827f07a135762e8841913e21a94144834105ee494498d803f00f201746d58d971cbe09fc6d383d1815a0f4471687249a97190432592b88ba3494420c8289263600fc03c89f100ba1a9c35291bb0c224db405687250e4e210441787c10f664b4c96b85310aa239bc2e88d5d06e20f446a552d788320a2492891bb0c22019c01f89f1245f1a9c3528c2512221b1c06580e51d5146ee9288419263600fc02e91bb245d4b4e70b8e6909ce397c1e88e64a37701e42158e692376387a2eac5d51cc94b0e98d803f13e21a9c3528e8f0aa23a447378e1b18423a6e2eb8e828a6300fc03c8ead1c4614c41e88e9aa4a3494420c828900ce00fc4f886a701c224440655251a4ea49421e8c37107a109461288e22a57310c42575251876e494495bc1931cc5494620c931b24a248be9b6922ea4a3106498d803f00f20174218895d076e398c70d91bb84fa4dc24aec193032a39b23c2c6131ca5106693a84188bab1a9c041934d12b9106620c85d50c3239a22eac419007e1e142ea86111c1e1a9c20886a513e2154421192c51d5246ec2b284e48bab18449218ead08461752920c5c50b6a307a917c07900ba4736056872510821d2401f8164883310641db8e629d471ec4716c8410f8110667168415083218447484e2d9d4618449aa83b71c060b6c6d1849f1c593aae04283de9d470edc74c87851cc53a6620b8e8e8f0b18449aa8079032601743c24e01856a032a1f4c3e9235d1e16056872510821d240c9803f00f205922eac6a70d4a3a3c748808f8d8e309201fc08f007e175406a80d70f6e49d473d45d58baa1e143538e01011d39ae30784e68bab17547358d031d46355474c4ea3a4ea3a62735c4350d5e39ac74c92750c393a663c2803f1cc539ae3c286111cd638c473bc2751c0539ae01f85d50c221e14731820f93e201743528299067a0d04305834305a216b47188e03044a083a3c2c08f0baa00fc74c83b70f0a340c6aa87b68f0b3a6404786a70d4a1e148df8d008f6f1a9c3528ea28f0b0edc74c86a7011e1a944f885d50aa200fc3db878508360ee41d98d5d1cd602141f1829906ee4e1473b47b78c1e382413a8e388f0b0edc74c808f0d4e1a944f885d50aa200fc02e83b91cd60a6419e860b068616b43078eab1c1238e41d682250f6e0aac3d187849d570dac1b88e7d1d2939ae73485651cd53a8e8df8e689d3f4c6c35386a50aa219043258e1f1c2e15941a082f709553a6601f808f076e3a2e35386a5237e49d4734479f8d4e1a944f885510f3e0dac1b88d5d1cfb1a9c739c08507c5374692080ca8f3f108c35386a513e2154402e83ad077216d46e845d5811e1abc21484310c3a27c435280c9007e4b0c047843108521abc30e89f10d4a032401f808f08520edc734833d06a6394a037c5f1180900fe04786a70d4a00fc06b806f0f3d08e62148e8680df023c01f80cf01ae39f403f80d51cf639cc06689f10d4e1a9403785511d0208e41ef83ff0ba93a060338289019501be047842d00dd39f635386a5237e359211cc6a70d4a18448df8e951d52175c11c4e7b8d4e1a948df8e389ce71a9c35291bf09d735941528e1e80df00fc06b80cf01aa023c21485b31d2a38e46b282a51c3e175c0378a5885ab1d243b582d48473192432084eb1c1100fe11c803f1ce5318e352841918c63a42739c0850d4e) (q (ReplayFast.packedGroup 6 0x38d470985d71c810b4e1ef8239007e4d5416992490f0a01ac67d83b70b651e1611c83df26aa0b4c353808113e205b407d80e7005e19049248cdb0d4a192c486878507be08e49aa879f05a52436064824112190b4e962803f0d4e1a943578dcd1b8a36cc1698815a53e01aa169c07d007e36dc06a82d287bf0f7c681823907be20544148081249227c466d86a702da03ec4bb40079b46001c6c149778eae38c47018cfb1b4633f46c1481587be340c1ef8815249233ec11c8cdb0d4e02044f8816d01f61d5c4bb8293187238d467fce051b4e361467ec225000f0b6409e800699f700fc4f886a70c821a94325806b0f0b1e142a84cdb82e2354a61cc371083601f43ab86a7010227c40b680fb01ce492402e80ad0e461c94393883f108220bc38886f70e721d6c2e88c391b2a4da46b94c398d4e02044f8816d01f6039c924805d039a005c01d8d771ada089416c924a8ba31a9c04089f102da03ec9248e131aea365c2e88df292ef1a9c04089f102da008c92486a501964cdc0df8550902b00fc307873b876e371a34ed33526b2384a2e8c13d25b90f7e218879f007e10ac6e383b71b8108e601f814d13e21a9c30882391b76139c040816d00620f7c2eb8e6507c6398c213938687bf08e407a82871c2d08e630889f10d621a9c11c85d126360a24275869d07a210d404283df07c6472c74045d1847200fc4f886a70ba21cec04283e31b8200c40b6473b8ba218449aa8239007e05344f8882909d60a1c7488e9b249238746cb81970d8b1a9c04089f102da03ec0739249007e053402e807d083e175c6f98d751b2e04f416c81230e76207c39480ad019e19160b88d4e8ba308e401f89f10d4e191411c86a70d4a27c42e885510c224d54320864b0d8a49243c2c56709551b16962803f00ba37346d98dc507a216d41b8930d075a36c43da81c904461fb43ae820c8ba308e401f89f10d4e1744322c08507c600c41bb9233249d174632086110472192c1db86450c8219242e2803f13e21a946e38dcd1b66372c1e880e50d8e16d4041828712ee032a275c6a70ba10f4601f93668473184401f82390b6601ac1e8931b25620324061861126361a7492486a7017a27c40b6802f01ce16cc208922105a21b1472f84eb1b56387c03d92a48d8b1864219469d807e05344f88dc71b9a397c94343d1807e08e42d980c9017a05344f886a70d3a0f446e0816d005e090470d85d71d06397c74345b3819202f401f814d13e21a9c21485b3085a371c74a816d0bae00bc1208e1e8d3b190411c80c9007e27c432586c51cbe1a72362c03f00d618449aa80c9017a05344f886a70c9a190440a924902da0c0c01780e701f6090448680cf0d8a1e142eb81711ac11b1632086490b8a388c39586c4902b104406480bd007e05346e68db31b8a4a1c03e930d054a09046d88d49038e033c70c42398822030c05e8611007e27c402e86a701ae0edc11c806b102a4c6c9588829249205b401780e701f6386c6d18d8300f604f405692210e4e0b449594815807e0edc11c806b0c224d5461c4239819202f401f814d102a10b474d82389873035c20880c9017a27c402e86a7105249240b6802f01ce03ec1208e1b1c06368c6c1807b05b204f494a490d882200fc0a6805d121a01ec0568727105e1ce461c85d71c0a369c3d98d84987301746d78d8f0f663842486c411019202f402e80f71be6365c03e82d9015a4a8c97e4829807e3702404c1971b5e369c3e0c5d71b2d1ece16c92fa8f3f492499b478582e235aa395ce250b6a37ca362c6a51c4a37cc6cb86c705b22fa234ecdc70c8b492425745d1810205b40118e2089d700fc06780d71aca05c46e34419a6d2362a1f4c03f1b6a02041db823881eb00fc4f886a71b76385c04080f4847300fc4f886a71b8203d470d40f7807e27c43538dc51c3a03d6946816c80d7065c0cd8dad2492372a01fc9f1007e03d406680d501ae01ac07b8d531c7201fc1f48201853210ac9388dd081ef49d4035c0f501ae035401f806b01ee39ec20c8e3e81ef27c401f80f501aa033c06b806b0c321a9c32486410d4a38e47348ea909d6023c6108c251d4e175c2f88e95183e10b42e885c480d703dc30986a7007e294407a80d501ae39ec03540f781ea035c06780d5019a00fc4f886a71c723594146807f121a032c2188a5101ea01ae01f86a700d619144df40f581ee00fc35386a501ea490c11c8c21184a17dc10040f58c1e03d22e9c24715b503d607a8e8701ee03d420d84211d2a396c7534531a6624d1a155c6a70d4a080211cc0f7248603d47548ea70846383a107d381187103de11c803f0556083c2988d5501ee1a9c528425180ba089412843cb9c3e0a441e54531841e0aac07a89f10d4a0a641a0853104e6174c30782d100f2382417b8dab0bb303bc0c892a48ba70aac298827313e21a94107859d85320d04168833d068601748f44531841e0a6415580f50c1e0f2e4f886a506820b4419e834300ba387c041930f24a609047048243038e089413a9282841f03d41e5807900ba0aac11c820f26364d648e6420f81ea0f2c03c805d041e4d548e643cb83261edc4ae420f8c1e0aac07a803f0d4e083c70442ab847200fc1e582ab07d338c46aa8df71c821a9c324864124810f2e11c8e31047238a40c9807900ba0aac7208285015a1c9c41787b30e4a) (ReplayFast.packedGroup 6 0x4aec07a8083050e0904012823d04860a949868165029a08c607282018852032a0b2c6110c8219242e280070d4e1a9468e8d471a6a47042ea8d44829b001c69c80071a3a34f468c8d070502010c1f580d3024b4b2404640f78c9a190418180070d4e34746898d2d2382092207ac0a10c2202a600386490c82347469c8d470bae17141948d34814f1d2427481648143001c690403f9c4a19243208e1b0b8a1cac9a94007800e49d405082dd007d0286003803f263602841a9817124f2029c05193110de9029e01f800706a635544f880a101020a5403386a5067a0d040de80cb08620bdc0538d99033238fa050c007007e27c4352829506820bdc98d80a7253a1b141e8403f800e27c435380f7010a00fc924816d00620f8c06492da807f03dc04280f5014e02840548007007e27c435386a51b6636dc0928db505220cf41a0824106860b44019825107c5049607a803f1b6e36cc1128007029a192432081250e1217149444125814e0284054800713e21a942ce40f7800e27c435380f7010205b401792850d4e03dc04089f102da007401780f5000e00fc0a682390b6605c493c80a303ee1bd207dc81f0e6503de07a80a7014202a4003803f13e201743528db31b6e089407b808324a60a441208243067a0d040e38e5c81ef00fc05380a10152001c4f886a507a216746da40a7800e029c07b80fb06a60f7c6aa40f781ee001a07dc0a7010a27c435380fb02da00c41f180c9024903ee05380f5000e00fc02e86490c8236cc6e08db7044a09d416987090b8a108c2da9357115a17ca053c007014e03de07d927519b5029e00380a713e21a9414a834105ee0cf498d80f7046202041a98d55037a0804155827307d20f2a155ce31076e38e2118c00713e21a9419e803f029a0f446da8273046236dc6a59395056622fa07bc007014e27c43528295067a019c02e86a7055602040b68a8d01ce06f40658411083202b403d807d01ed106600389f10d4a0a541a082ed05a20174393882f0e7210648e181228833001c4f886a5052a0d04176803f1b390d4e93a80068557001c05389f10d4a0a541a082ed007e36e2053c0070c9a190405380fb2492336c6c892df06a60bfa07dc0d5000e00fc98b40a7800e029c13880fb24924b6a07dc00713e21a94138833d007e36cc13a93051b6d029e00389f10d4e03ec040816d005e4a1405380f5000e00fc0a686a505561c242d992f10bee089452e42ab81f608e6003924905324b6a053c0fb000e049414880a700f601f470e40a7807e053407a800701f6049414882990b661c2402e80ad0e4620fc38885d10bae029c7024125a4924b6c00340fb81ea001c18f803f1b6e37146d980fb083e104c7358dc681f7089401f8dc500fa001c4f8805d0d4a02b42f9872707a236d441782990eb64b441a040f5800e00fc4f8864d0c821a94145833d06820d4c98482fe800f00fc4f8805d0d4e08e40038dbb1b3e0204924816d19b600bc01880e701f6049473283e31cc60324208842f084e10b407a824126da39b403d8199083202b2092c03f000e367c6dd86a7010227c40b680fb1afa04f40738023005e08e466d814d00fa04946fe931b1c2e1a742eb84e7052e139415581991cda1b162188d028557017415580ac89cb106c73142ab80ba1c9c417873926c6048a092c07d007e001c6cf8dbb0d4e02044f8816d01f635f409e823919b64a5c71492dd0e26210438e8125033239b43db81711aae0fac04541258472001c714803f1b3e36ec353808113e205b407d8d7d027a336c96e8711107e1cd4073805d0249001e11c82ab000e0b761ef86a7010a00fc4f886410c960b7439d8dc085bb1a9c04289f10c82192c27286c505b9106602e8727105e1ce41db84191b550b7601f82dc89cb00fc92482dd85ba1abc3b443df885e340a003c2ab007e001c035842d1cfa33ec1bb9249093e13946e0400784721d5c35382ab010a00fc4f883df1c62370470180d5249205b411280fb000d0f7e15586a7010a27c4320864b07be1cee92486c582da00c41f1842d095d0f7e01f83df05bb0b7473e43df807e109c39d42d3807e27c42178e7d00620ddc9198dbf07663702155c03f029a0f7c155931b07a2492440483df05564c6c1e886a7010227c40b680fb01ce08e466d924925620b4c02e86a50d8a369c6c28e1d027a01ec3be80ad0822318c92193008efb017493546c587be0aac98d83d10d4e02044f8816d01f6039c11c8cdb24924ac402e86a500fa1b14056841d083e104c70a8eac8d8b00fc0a6931b0f3e0174393882f0e721b142eb87c08d8b1c9c417873900ba25da155c3df047200fc35386a50d5e205411c83df05a64d5441486a7010227c40b680fb19b649241558cff1c610aae1ef935504720b4c41486c50efa107420f841305563aa23bed2ab048601f4353808113e205b407d80e719b6492402e80ad0e461c9c41f882f0e361c4439c87850efa4ccc6ca8d73011204f46a6807304be374a3bec07d00ba02b4391883f0efa090c706478580ba36646bb87b31bed1b163628e9085a70f7c11c803f029a0b4c98d83d12492336c40492b107a21a9c04089f102da03ec0739249258a00fc0a6805d0f0a01f40568727105e1ce43cf890d0bae25de9b48d8e921b01743e0d3691ae91e7e3e08dae8f0b017470e8da71b0a01ec09e926c8b67))) (q (ReplayFast.packedGroup 6 0x1a7c91c46cd8d3e1b323ccc6a723b101ce02e80728bc31a842f045df8d42177a2eec6a10bb9176e35085da89e31a8c27844ed8d4613b22cfc6590b3d168632c85a082c301e40b0420b80c2082a046c0770119024603b8090846b01ec11a416780f2059a044c07701110f3e03e83ce875b018c1d6421180c20842106c061041904ae02f812a824f017c093412980be04a2091c05f02450f3603e83cc811701dc04542cd8cba0b32165c65d05950b3e32e82ce88f7196c23d447f8cb611fa23ec65b08f911e632d84788593197416446898cae1a22364c69f0d9113ce35184f289df1a8c27747978d464692346c6570d1911de32d84768d971a7c36545a38cb2168a2ccc6590b31166e32c859a811f053c0474791906e20323c2c8370f711dfe41b87968e8720dc3a1477d906e2002381c8470e051dee42387c88eeb211c3ba46dd905e1b723aac82f0ea91de641f935c8db320fc36c4771907e20723b7c83f0f7d1dae3d687aa8ed31eb43c847678f5a1dea3aec7ad0ecd1d6e3fc87f68eaf1fe43f447538ff21f723a6c7f90f991d263fc87bc8e8f209440c473b904a203a39cc8250f951cd641287ba8e67209440146f590a61bd2395c85310251ca63d188228e4f1e8c3f747258f461f42391c7ed1041114e40f84528db7210436d471d90821d4a356c84f0d591c2642686ac8e07211435646ff90961ab237dc8490d5918d641686348def20ac31a46f5904e18d2229c7d308a5005e38180168de71bfc00b46dd8df6005a36dc6f7002d1b6637980168daf019c91046c58cea48aa34ec6a50f311a6e04191f287b702141ed409d80fe027210cc06704310f7604283dc87c302141f0421d80ce087210dc0670435087e033821e8483020c120423b810608ea11ec083047908fe041823e8c731a9436e45f78d4a1b622f9c6a50dad175635286da8923198c24845018d4e1402281c6a70a051416353850489ff1a9c27f413980ca04e22d5c6610b55125e33184968927198c249448f8cc6123a24ac6630929174e32f869a8a0f1a9c283406b832601aa2e8c0071a8916ce0038d408b3b001c69e4533800e34e2298c0071a6913ae0038d3089cf001c68e44e5800e346220cc0071a250fa60038d0e87c7001c68343df8dc61b021e8c065033e053c09c43cb833e01940a48df086a720943bc432981aa4b7217bc3650d810b5618c82668557183436042a58aa2117428242a38fda1e82128d0db05b241520b6d275007d059638d883f0e8d02b600b923f0eb900fe0b2803f000e34e4696807d02de05c492480070d4e1a946928d1325f2341c687827700be065c020816d01121c744208725055602b469e841d237e35120b6c0070486091c9558d2082cb0594144931b00ce00fc9248081000e1a9c3268641033a05c4070814d02da13ac0b7802f0822488410d82fd06c20ae42e1861904864db469a8d391a2634f46838d0f00c601f40cb80d300820fac0924165807e0204353819d02da00bc3bf803f249219343208303000e34b40b8815f0c7249240b24237800e34a20b2c0070d62347469c8d131a420b642eb81651a8e184c205423383d646aa01fc0f5007e0532047c067033e0bc409c403f84a208cc01f931b000e1acc3538d25011e08dc1528a5117de0a7c56d8267039e0a8a152c0070d8a470211bc237007d023e00386a70d4a1abc6a3929f011d08de98d823701b601fc0038d2500ce1acc35382970546073c68c8267048a2b6c0d991d123810a8e14b80670b86086a11bc0071a4a34e435986b10d4e1a941358d0705ee091c8df8ae315b6102c1524233807e184498d936d04a2064c98d929b000e1a9c3528d391a8e023c8df82d5108234d439283710466001c69e8d470bae107c070828905460ae412182370ee21fb43e3843d079d0c8e0cf80ca8547001c1b08d2884a300fc124d31b014108ce96280ad00c6247c2eb8e90841f02b4394881f0fd614ba01fc03f01eb001c68a40a9810646b201fc03f0299029e149860a807f029c07a86af0d4e1a9494f803e811f001c8e0808f1a8900fe0038d3901ea029c003803f1a3a03dc16e80610152001c8e08d450d8e1a9c3528a9126424ba2054c41f05ba1d5c0c98079000e47046a292f9015a1ca440f87eb0a6500fe05380a9007d03de0038d4681cf10a430e40a781ce03d40538083052609040e881c70eae1a94063860b0b5a0b740cf80071a3a4ba46898061041a03bc16c934881cf1acc07a80a701060a4c11e824103a209bc06d80250eae064c03c820f019610ac95d82dd0526020c12081d1047a090c0038d1d25324ba492240a7814e067c0d180f6814f001c69c80f50492028416e86a70d4a46fc07a8757032601e40038d1d01ee47046a28061039a094420e80a7029e210439287590f3a02b4073853117de0b44151924a81cf01940c980790d4e0d0c19182d10272039c0b3874d103e1dbc11982a114a10bde00386a72382174c68342dd800e3492169c7290159092607a82488557104c97742a587922b5a128c6b30c9a190435782fb06d214c2124c757032601e40038d1d1a7a3484692806101b2104c0e680ad0e4a21043a4876b0466091c683817f1a1e03ac0b0423980c2364a0b2c6a7176a2eb41e48ba881eb03d40d19337033e03d201fc03f1c4503d60038d1501ea05360038d2c81eb01e40c98611258a) (q (ReplayFast.packedGroup 6 0x3f4a941c2bd10ea242c48a810d0596493c936c4b724d7114423c524b810a020428c924aa4c7144c37d525588f24946165924f8ed21f7a925c4570a0949160dc8312a48701fc041826ca483006c01581f6a47f00e4039523b8dca17522dfc5bf0ca948e626892378dce4742917c30b23a148ae37f87330b31488600d802b03f947668ec8688a3e701fc0419306a3d30214040845d0a8a141a475c8b90bce23aa8e0c76923814766386883c89df14b42774e57810a02041f6c45d0a0909361e58029017204e40a8920f1216196c47a807f01060f440dd89150a220fb435c831d117e474449484b523323eb48818e571066093438143ed80fe02040c686b70a52147448389110d460fb449491d18cea174a1f6c5110cb6021403f84b523323eb48ae883307da1c0a8e6ce0f08ed472e32b8687106647163ff87030c52166a8e1c67509a21bac2e951c1907a1a228ddc28f03ae086a894c289225146b6028809ca34b29fc1c38a6ca3431a7c2f385f1246d45f635a86af03bf07740ef8654a253073c10d4e15863a385236cc06103921b62893c0e106c20ae2845c41f06e216d41d6506187ba39cc7d8c51b1b250fbe1f383ef1f6140ce33686caa05f0384816c1a101953eee07081a301953ed68a583bd22c53ab688b91391d5306841458359066d3a9e1b0835522453a7e1a387a70f521e2441a91949d374a2c4184e99a3521a2274ac06509593a462c085a09d1f0e1c1e4917c9d17195c743cddf23313a0e7f885d7205939ee09e814320990ba618685d285c30b8431382e89cdf091c7374e7780a6046a737c089263a35c2736d2d5011539ae3ad8708923f033c01c8569123e1132734c0d708261fba3e4c0490f91399604182910195398e14a82189cbf061c6964e5d820648c23dbc7b70e251fbe02f926c82cb0594044474b8b5207f20b0c1910fde1d2c0b04e5b8b1a1a0432a4e4f84e6072c122823482534aa40944e4d834e0a4419b4da38a22368c2ac4e41898e0e7a71fc0dd013938f68fc87a89c7346743644e358afe166a718c6eb0d8138a628f86c09c4b147c2474e2188ae123a70bc65f1c2d387e3be88169c37026c1374e19859a0e9e31885a0873b0e7401083a69c2f1b9c3604e1581be0272709c05107fe0ddc1cf4e11857a1da41644e0f8ea61c22706c52d0a16156a704c51908ae12426bec5e31af938163eb87ff0b3218bc23b4e0388aa131c2484e0188ae12526fec1311bef1a0c2574df38d060bf2249c455092537c629586c89bdf0af419082e49bcb1bfc3a385de9ba711542484dd1872a16aa6e5c6ed0d81371e3f28dbf906a1a226ddc1790d8136e63f985589b6f1154293848e89e314b42784d759aea1fd26d8c75310761a1a6d7c6670d0d36b6148833c9b5720cc3434da78dde1b026d1c7f30fea1f5c41a84790c4a1a1a6cfc119092936762c585890069366621a85589b2b12d423b8381081e10d42b04d9388ba14026c8c2ad1c01363e6c785f28f6b14343da4d8f8c12181c0da4d8b8c12032a0dfd313068d06d60df81b50195361635686210d0d360e2a285d49afb01f403d8d729aef377c3434d75906a1a1a6b9c5810bbd1ed622884f2801b01843da92bf24b64b04006820c9adb01fc7274d6b803a07da005c4e90015359628d85049abb3aac7398377238d355e02981fc9aa7355c0c88d529aaf355c81781992115355e0cb8193033640ca6a9c195032641823d8d2d50f6108060d180e30401353633081fc9a97352489683bf224d35261d983b92251351e7dd85b51f6935162a1845d09fd350633d85f69a7b052c09c4d39832e0b6409147f981aa089413d81cd0ff134d622e85170a6a13fa698c183104706044114d2d830a1b02694c07900c20a040c9925c9a4b061c0c2882284cb09943604d218cfa17ca68ec53b0af51f1603d827d0f893466290840884a3094489d4d158fba0e7a689c455091d343e30385f29a0f11442764d0383924d0c931820a99ff19840fc4cfd8ad2071267dc35d0d81336e33d86e30a761752631c1810d8130e60c289f0951b06b409c49f18c2e1b024bbc50b0df50c8e0328322923f0f94045490d81921132456c1af066d214e29286c0909f056c2ba884d8d32136a425c19302c1186e30d86c084630a2c0d782308f7f072c11a87bf03e1212618e826c908f1cc408847f78072033c3fb484587de022a420d2f323ca1bca41fc18b031220aa1abc357062d20de01983a08f9311d4088472f8f921cba40fc81f066d03ee07d86f2905f0614416c187105718543604829830e1b02413c2d1066d1fe612380390ff120960ea81fe904715dc360482186720cdc33d881f853217ca40ec67b0be520660d5881581f204e2409c6d505320cfa407d1dd0b4120360c892f2901316a41d148038fc213b231ac2e30e1a18d2400c0df080602723fcc235273601ca3fbc089263a08d23f7d2a725e51fb693280728fd71ab43f4c76b068d1f761bd83790ca91f4e0ca87788fa31a5418747cd8dbe47123e5c6e30cf614ec2f947c9a5264bca3e0c7930f0d1efe3aa876c8f570344021824f0f551ef6071844c8f771d3438447b988a20e1423b47b7a5aa02223d9c68306050be617c864706011eb6077812a801701f400547ab80ee4aba092c07702491e8e030925485b70a0416d47a180c64bfa3cfc69f2341138603b84e08f3b) (ReplayFast.packedGroup 6 0x3d7c78586910d2a4cfc1108f2f0c220cdc8ff48f78b9a0e8a46dc0671e2e233e84a822721a118d6104830180ce0ed41e08f168413019c180936926b619d47f483090412238c46785cd11f625bc31a8f19077243ba31ac675267e1b7c2e5844f0c1e47fc18f93730a8a23dc4a888db129e251c338857f0cba0af4351863492df19d403284aa91f719d447188cf0b9a006401281fd08ce019c0138019074612cc46f896103d60e2484948e38cea228c25993731139233e46785cb26da12cc9b98950919f16b4102936d09664dcc47b486d90da07ac47d820512dd21b6467820511d108269b48fe9061204ec9ad830110da0822455c22104463cca409cfd3059108260338019004a17340fe82091e3643d484b86190c1e00f447190d321ee089c06a8279268201ca104c019004a19d42e681fd0b960824409822326e1204e78790c7044a4daa104c89511560824409860f26f218648c9937722594de67b585b51eb94dde00c802503fa03548c990c311c64d0c9a0d341054d464e0138019076616d48c29173a6e60e8a409c0bf00ca41bc8c582d90b6a45cc4099192a67f030c05f8065267e15429b8cf6500ce3c6c00c80250c32173479981fd04423c3a9b5c019004a18642e681fd21553fa6436933c9f8719d49b9486d8cea4da4180806700ca008c00c830b26d63f0c78d90410b9a21b409e8fe926e6046a436c86d10d6019c00c802503fa22040f590969f87008c00c937302364dc4033806526ee3b8c0a18fc2a6ef019c0a0813f1d954dae180867526d20c2c9b59375a6de4dce032845509554dbe9b7937190fa12cc43c536f897613044a6536d91f208144b24ef380ca3bac7708ef31dca16d411088aaa6d74da49ad830126d63d9403286eb018602fc33a84ab08ba15441aa860f23fd4dae9b4830706160c04032802300324dac83786750956115408d9025027a21ba9b5c30126d521be2e5886e911f223c086889ca6d71bac06180b100ca113433a91b509554d6e1808e9490df21ac9ad886ea6d30c0474a9365818602fc03291d10dbe154433a933f88ba12aa7a6c6eb23a10c0699f830102763d349b09364a6cf008c00c811aa6cb030c05f85510d4e04ec32f80b1038a1bac9a95363827a415a9b0c0bf0162483618d81c49e9b1744180813b0cbe1a648b28889817e02c40e2831b0186220e226852910551fc60328ef105b23d32180c8830d1e1a6499f84b100ce0194013801909a2132443e888910f219b428885590fe24674906831f060221bc2e6886b11020e8c102838921ad220e26885cb110538e671c87f0a6bf0c84366935d868a21763b5885ca67f1a6499f535b840a220a9acc6c126af149c9aac529073d4d4e28e86c0a67f4cfc9a8c6df0d894cfe2688027003217341d1933f269f454c9a6cf3f26930ecc8a4533f8ce61b7c32f860f23fe17cc24c933f065a4cf29a3c0671e26433c1139090a67f030c058844d004a1a94011933f058a46cc32a533f818202fc19b533d817e02c40e2533b844a088c8515339844a21aa99acf3b2667089488b5331803200940fe532584ea003298ec2750f454c5e327865303c14c460e482830419343e3708d0ea61f0ffc1bb83daa61303ac0b34e6f8cfa17da3e3c27901a24b0227cc4f924611c8e1e785fd0e461f1a453c2731cdd1eb60c887ac8ee7117c1be8654842309ec108475f8a360f546a2472980c616d403e85d7039a1dcc10687290ebd1dce45382350ee61ca639485fc914f0a8445385fca60f06fc34653058a76131c22a84a491c74c1445281e711c54c160f681e9111d4c0641987ff0b314bfe30086790be54bf62f683f0a5f71154978c6830ca94b762f492dc9c330e2470c847b0c5e18cc2d08fd3059538663ed87df0e661da470c52ef8c620b32972c38925c716042cc52df82621a0c96f52558c4a189c92a523b8cfa0cb491d52df88ba12ba96ec3870b314b663138688a5af0684732446f8c5e11bc2d0474d8afe17a42cc83f10e9a20121fac6ff0e720fd2969c68309494b46285852d09d94b2618e809b04d54b161908346a587453c7a283b322b14ae678990d70766436295ac8070eba08a2701d0cd21b6175c87149419f9e00aa47ac6fb23f20b22015c02b1252195c47a88bf1282070448a8e03256a20cc38192b78d42249295ac5110a16242c94fd24b122100ae45f88f5049a006c015929f0b9624742e6891903f622640f48205212146be3388585235d4ace18f869d8cf21a727ccc24f1f314abe0f485a2a5531bac36252a3810a020428e8502a54309ec3bc529f817600ac10c529d899a4742469c52111a54a6e37b92998ea611da014c07f0052006c040811b03194a36293831b25194a5e294840a90f717b443d48a18a2e2282946c6631b4d4a2e1658769107a1a1a944c5e511914a1e2f785f6a50b01fc00d8083005607f4136528380fe020c13551f38b363f4e399878c9f9f0c648f94fc1857a0b2a701c66b0d1125062f3892491cf147c70148a78e464c2a126c24d2489224e44981e703da229a449c89303d2239a469c08500fe111c20548c38b02166a450c085010214dc281487b8bce2502126c24d017600ac10c88f511a60214185831b06aa00fc0e083610dd6197c903807f0052006c041802b0102046c0c685090a3a09ac0fb92831142252c43d88c3021a079c7e08fcf05b2))))) (q (q (q (ReplayFast.packedGroup 6 0xecc226914b0c2a10046314ef99e023be410484bf0966045c4a94ef982c6464c1048887097e3be2780c163232604ec2608ef51df3395444491629deb464c10484db0916198c4448ef3a692454a778d0d7044a4452404c02700322022762d33b268d368e4588da311393a8e992800f0759203603390d90c324cd20b1c2090252058c79d83c111c64554406900109164722406c16302523cec471806520a610ec21f813d01d23a8c388871325264b547628fa902e2203483f4ec59e7600ec0454ea39e760194829813d00ce43649a190b111ff16a499847f18b52098c0fd46d18d82061447f416388720ef41e081290da204ec0b19193041202fc0589361038a060c1b28973244e1fc26f4d16f05b642324b9c6610d81058e368813b08720f04094820900ca25cc09e816320d925ce09484390da20f0409d82092036058e26d8663232602fc058936102c5250e980868c8fe3009c00c84db074645e2368c439077a0f04094843b087e009c00c86d10fe236ec4a183a312e536ee0618065099611544368e0923c5250e4a183bd078225ce0ad917892870f042d4815b128525be28d90f690c321843bc494380ce019483690f12036430c01d80e926861c44389929325aa4bcc0c8908f02e223fe0458fb88fe30ef41e0843b0412221c43b868d106620ec3ff875b0fe2156a442c6670d912206111886a8fe31aac284851110f2115424a8395110216642c088848da3055443844398876082421c84b1097e12cc260894312a6221c29281551ba510e60948f5d02b604a40338f1700ca3bac21c843f017e02c40e283551e92065c16c828105b63bec0b8816f1d7e3b5403b80e925490d3604d840e85ef0d540e24163838a149c17b4129887e10ec21c83b5076e04a4377860d0dc20d340b188ff0fe21b4247fc0bf0162019c78d8f13118b056c0e247f188ba13743f884fb12de3dac4628f608fe3030405f80651eda12bc2da86830cfe0cfc3f888fe92df08240138019267a132c1d185c712de16d40ad8f44918b0dc48458ea307991b461d783b7076a02fc0588f531e72424c9144163887e10e41da83b7075e04a435b86b90dde1b843068617069a13748c98209018602fc03380651b260a9446286d11e2a3ba47ab8ef90506058a462c0bf0182019c0328eef1e364cfc77e868305b60cfc7a546d1817e02c484986d082c7016c03c80ef0322058a368c06700ca009c00c83a309b6384c2e385a9027609bc36888c51dc63bd478f8f1100f2064413c926e918b3bcc2da8f351d8a3c0413a807724b91b464b9895112ea2314350865b0a221a342f38dde869b030c05f806700ca016c01385511e3a3bc47b6828321ee3bfc03c81910e5a4c9c739908b1ec504a61d783b7087210fc06180bf004604a479c8f5524520d342a886d10d86019477480671e2a016c03c819105b63d1c36a8f57050637a21a6cd2f1eaa019477480671e2a464c06080bf08ae146424a85451b763be416d8f47069a1b026ddcd2f1b7548a61d783b7076a47547a948a586e20f32368d2311df104a61db8439087610fc104806700ca229436884db027604a49148f131e863b9c43386350a8a43dc77b925d832249ba914c8a523aa1b4287bc0bf004648c2094c12923aa3d0a44ac653095d0d361a6833c825308240138019074619841cf91930186030405f85510a361b04094831b067904a626d813b23aa019c032805b1e263b9c4338f370c6a065c16c81288da3009c00c88a5074616a42e38661073e0edc1da8439087e464c10480c3017e019c032886d1dde3c6c7a08f0f0da24cfc2a886830a361b0487b8f4b05b223fc44a93790442184479950f7818202fc9a046d180ce3c6c36890f70daa4de44b7c95112ea1a3441d875b12dd43de0338f1b03920194777805b1e9617dc0cb82d905021844799822110c24972452c3b7076a464c87b886d1e824d6c91446d180ce3c6c0328eef0cfa1b4433c86d326f222947a5535b8cf64dca914c6632326082406180bf267e15443418e090a3248a43605341869a0cfa914c31b022e0c428c9c0c3017e1a9435385510ba143de24390f72452464a957c833245f1e2416451938412132c18b517383da17ac2d150f7875e0edc33182371e72121c87b91718dde47d287bc0bf0162424e26581c490cf01dc03e88671d760ffc79e4fe98fde132c42f470180ca3b9c0c881731ded18d614182751e8a18447954209841218d434c84c9004e00647f487011e753fa60138019076e0ebc47b8f389f87238c79d4ed3817e02c409d81c492df14442ad494f864245024a3c5eb255d23ee1de90628e030edc1de85cd07464512090c121076e0ef480741219daa0ebc769411f8242047c38048e3876e0ef48a247b18f62022a452c2d911fd21be086847e8c6b1a5431a820910da4d9433a933d114a485c0338065076e41b4878835510de45c403882d91129229601380191eba0ebc7a985cd22e521b67b483b7231d1a5631a82091d2a19d49b9936506121a5444e85cd114a009c00c838907463d4c1db91788d2b019c00c80250d2a0edc87885cd044607f4861469580ce00640128f1b0b9a07f478785cb10d91a4628884768c6b238c31a86eb245e3f0c9b746358c6a19dc9ba8677018202fc03380650612174c17c86df067918d631a8209018202fc00c80250b9a07f41da83c11e76) (ReplayFast.packedGroup 6 0x12341dc85b1876e458a246d1550782454a19dce89077e39c208fce85077a39c2009c0130b62047c19d8881076e0ecc1dc8c63091a460c2b1917e98c7004c2d8811f067622040c08c629fe317ac0f682cf1edb3f4c2d14c6387660ee468686ed18c5343676d8e7898c7001c3604881802616c408f833b0dda01940128d0d0602318c1df83c122ee454c8358f6d028243040aa888098c7001c8c58e89077a45e42468c629a1b16c4009811f067615a46864f959fd6035403390951f2a00f412784e11bae01ca7f5c29d044a236a686c007231e3a341df83c122f64634686818110550cee08f85b100260cec7f58ff11eba3d6c1dd8f4f0dda12346998c629fe30cec7f88d3f1eca0ebc7a9848d0dda318a7f8c33b076a0ec47a886ed1fe13a6e74d8dc89fe3123469d8c62891b009c00c848d1fdf14841cf4fed9e763d041da8f3e9fd716c408f8fe58ad23a527f0c3b11e5d0eae13a81c9049e049404683ab0e3e4b841064fdd84424c72712c4551c490cee032833a9e3b0304012824304763c7475982451d6d3c76123824f1e053b6e01380190cc619841d14d0d804e0064200848d073d047e2d880131a1a3b6c2b2856d1e8617446a191710d32047a76dcd0d00263b6c7ee8f671e860ebc0ac8f1d1ea93f762b385b09fb74e3c0504f7980460064331811a9db734342d88edb00253dce286926a9db73cec0ac8f6e9a1b16c40098edb098e0ecc1de83811ee6159468691569ee7008c00c8dbb1de53b6e2d880130ace3b6a7b7c4c726cd3b6e76d83b71dba3d5e0ab8f1d89164d9a76ec57523013b6e8bd91571da3122c6864ec9891636ee0ac811a9a1b05649b345b18b62244a684c5c70745258611190b285ef0bdc86345bf8c4e0b2a180c06721e20c0487742d7a1860f04860401392c2004c76a85b10b7e16c40098ed505ae40641e089611b763b5409080671fc6202417b8fd492c3004c76a82d720320f0480d856720390dd641987d708fd0b5e009901d0ad216c40098ed500ce3f8c30c88691fed004e00983b9076616c416b83750ff20fa403387230c323f7c7f98869844a228a1bac3b3076e0dd480945bf90fa01c4451437586ea23fc7eb437580ce3f9c17bc22311450b5e00983b9076e0b5c8158575204d0b5e2b485672049004e76e801312c20822009c5b11dba004c4b08ecf05ae3b641da8dbb23aa3b6a16bc0671d9601943078edf0b6a056c4b2867f0b8a193c25540138026258443e84c512d1004e76d8499093a258476d8d0d00ce3b2c0328ec71a123b3c1f4805b10d225a47ab8ed90242105417b837505ae3b7c00985ad0c223b340338ecb1146173c11085a91d91004e434801312c90dd605f80b101b23b341b081c485ef019476380bf0162065c17b8ed080270dcc68680671d9601947638d091a160fa402d82d700263b7c15d85be86e7019c765828304ea3b7c3088ecc80274b0495f83ad00260dd41b992a505be259a16bc5b505064b0495f83ad00260dd41b992a505be0b5c4b3c6870dea20c24b0c5670ad23b6c1da8ed8918f0e042be85a512c2259c2f185988b63154c0b188c70412464c78e85b11db23b3c76d815b1eaf030c058844d1a16136c2928f108b63154c2d84f47891245c418b4f1d8aa6082406180bf00ca12c425f84b312a612b49ad85510b62382277ac5810bc6166a3a1c68d110d16c6463816304123c742af87f5106a1d0c0a385b102aa055c7a045b1a336221a1aec64f0c8612aa08fc159062d03ce30b86c106ba0c5a078c27500b64c7c985931d0db6496c2db85b101e203cc10586f5023e20c434388869aff20ac4bac31b062d231e463897504123bd40ac84db0912198c8c98f1092eb058c6bf83b91b4625d2705c57f0b3135a61408d6892eb35fc1dc83b3118e3bd40b1820900ce00947ab89751c163d8c7a38f6d8b52355a7b1d17f0c1e46127abc067004a171c6ab8f4791623cd679a8223044e43d430c90d29e6b425c86382250c3242aa705c3b90766464c06180b100ce16d470590f521d6113430a84010d8205549b04d7f918e082478e81630412019c8c590f10c3235fc8964f1fa6c207142008da69e3b12fc25984c112a6045c4434f11918a4d846d34ef98f120b3a463c1630412030c05888c72032113477c84b1097e12cc4a98f018a4a374a77cc0671fc6406430c8ff71aff089477c48c79dea058c8c983b307721fe43919013118e35fc78093311fad3c060338fe70446082477cc8b11b471a3441d875b0abd231605f80b1118935fe0338fe704120e542d48fd7044622c444d868d0a2647c2463c3b923260ecc3fc87232026019c7f3820910123f5c1118da28ff3009c00c86630cc20e8c6bf4723818602c4226860f0ff2019c7f090150b6a0a0c21183e501820094463901106e21c8c2eb82411fdd231e0338fe10c323fd411280d5202a0a0c1f280c1004a0fe41fd882b1ee60c7411d8fef048e4b3498c84e08ff318641fb8403080220ac46387f920463a0e0ad93608ff30304012831d04764d8409d815b1ff63de474187f91fe1231e0338fdd1ede0c740338feb1fca0304012823b1fb6091c2eb88c69deb058c06180c10162019c0128ef5200a40047ef844d07660f947ff83f70c1e400c805841b06e20a0c2da87230bae09047f64ef582c63be40ab8ef49df3058c8c980c301623be472a915522c6)) (q (ReplayFast.packedGroup 6 0x64497987370e6249ec1078ebf018604440b380491e9e4c3c7ac84e91ebe34cc29880c3017e061c0c286c10ad61b842a8420f80ca3bac07490f71df60644397820e8f8f449c797472d8962019470484ad0a5614d41048375929a12fc4a9420f80820442078c0270032147c7f74023a5421c6a009c64f09290046009900300221f1c01180f1041e14ac1ba472389b60dce292812188aa1252078c02301e20044009806700ca016c11b8d271d9e3cec7898ee71e7210840cc836d0c1e18649618f2b0b6a0eb4993872d107e3aea011c0f10022008c79d8f39075e3cfa011c01101e20484801802302b21a6439180130a5601943e384db090612bc320837292eb0ebc78c48239d820ebc75e47f99e5a0ebc79847c781e2004480180130f8e15d410785230046208c090472d80ee09d4068872c8f8f03c400890031e763ce41d785751e7d1c960328ee9075e3bb2090c1211db1083e2958065266d008e01180190cc636ec68540f1a006083c2ba820f000e004480180130a5603c41bac0c30162185422680bf02b607148ea8375236a0eae294849481e303c400390032002392c0ab8888841f083c1de80f1000e004480191532032047c1d547238912148c26d44d59b963c421d5c69902b2008c00c8f4702350d8e127808c841f03c400380112006004c8a2900f1ce2083c6989177082e035c0ac806721d2019483180bf016207141aa816f1bd1083e00880f1228a400c8078159000e004c295836306e9049641c868c81e3083c078813b076e0ecc0088125041e0d8e2ba9002841f03c409d83b70766001c00890030962004c295820f06ea0d8a107c13b000e3bcc723888881e303c41db83b300261084008900300ce016c107819907563bcc86b860f0c324b0c88a85b501aa089475180048757400c00883b3076e12c41d58159099e0d8a1d5c013200600441d983b701e214ac1d58447024b049480943ab89620d8c00383759ef2019434c84db090612242578373a2e21a0c1884363800e1fe43919012841f001c032905120ca3f1c0ac869900ca368422384db091235fa078c3b70766004480180c30162083c0788159099e1134779420f800e12c47ff87f9202615d439140f1876e0ecc003801120063de407891490d32049426d84891e2104967b7900281e3030c0588f6f089900468018027003200441cf84cb0032009c008900306ea1a641cf8481002614ac03284af0d060c4a008c3752006008c00c8ec906e603c400884471db1004680183750d32004c107837301e213540cc852107ca108476d84b100ce04941b183ab08060ffc7f38d891b0e3fe4810807d06e200421d5c5751eed0d8e76d842107ca148426a8199024a111c1d58ff8824b0fa413283630c323ddc01c80cf0249135603285751f9503c61b983e90026083c21083751db60e0480184b100ce019426a86990e463f2c7f38d891b0e06643928f77080e0ffc810837104ca3fe403e801184ea089406a805b000a4b0409d8069257e03c41d68011040e4a92132c0c101620d8c15c861704c91c961f48edb09620e0439183e50072033c1d58ff90a5204941b1c36319f504960338fe7018202c402d82b90c22090c814828302490eae067803900ce3f9c02d8019004a089413a83ab024a3f5c121856d8b5207ea26ac42100ca3b64763856d07ee100c0cc8ed71d5e019c765805b0c1e186476f8ecd21164afc3e343738026083c210837520060edc26a839506e6154c8ea43738ada0e541b980651d8e06641f483e5018202c402d8ed101a603647578ecd080e47542bb836105720c744b9456d80ee01f475783ff1dad13561ba9003004e00641d1848707d23b6c0ad84c71e21083e1ba8edb2006004c05f80b10a6213542b69019041e154c0ad81c523aa4d841b28573890e1b02107ced512ea1a640328fc90332105c06b80671fc6016c0138019041e15cc960872d0e2a4b843928f5707420f942204f578b523f5411181c92686082c09d82d105b20c441aa900c9da31cb43928440841f137476a897500ca3f240cc841701ae016c107807700f23dd40b88fcc92eb019c7f1827505063fdc308901e8ae7030c03b807d1eea4c3c80b456d86ea3b44801450380ca193c32184ae89ab0dd480185030ada14c476d85730d82009c00c8447073e135426989748a070dd476d90030026030c0588065089a10041fb8ed11f92405c0cc841d0a06132c2988f108a07030c058844d1da2100c7ba86991daa01dc0328fc900ce3f8c02d84db0276001430c8ff686eb3b6c0098027003208dc80e8f57204e0e7c1fb83752002140c0bc882a8a0720348a8852b20fe140c274889e9ee31da41674375a00640947b88f57004e006481383a30702400c25888091fa2173430c8ec5113a22c4451868d0a220dd27e8c4cf26cd3dc67ab80270032409c1cf840307ca004c033806500b63f147ef8f71033200e406788091fa2088c1d58ff2a04f3d5c11b8edb200615d426588889fe718647f950239d9e40041db90049eaf400c8118f572009408e8119003076e40967ab8ecea047400c7ab9000a03b009c00c9003090e4d5280dc653202b191c257501187720ec479c500380263fee2958e949feb1a2490f82ca9fdb030405f86f10dc60cfa002c0d5044a09d43bc87ef0e2200140394c63818603040138e7d24e200fa440cfed091b) (q (ReplayFast.packedGroup 6 0x2940558191060205cc840430187ca1c443b787af0e26019c02d8371079a0eb436d84dd040e43dc83c42d3846e0044084806505a50b5e07492f2841f06649794163823e0ecc03390d7076e452438c87050e224a0406080250c1e186496191150b6a09e411282a7259a090c11d90fe823f004406180b100ce0194298820f0076047c72590d920a604f416b816311c6454c2ba844d07ca186488b80d506521c4c96a85291056022c0c28fa882c70b5c0088065023e414c107813d00ce436401d8019004a0c048a980d702c61c449a1874b2161058e08f820f00220194829813d01d200ec16b830122a6035c0b1856722ae066420b833b063e4a4c09182d11d5a019c86c805b044a09d44304163823e083c008806520a604f4074816322ae0664979820f023e004401d806520a604f416b830122a6035c074806721b21cdc8f287310e2e04449a18467101242c219dc06520a6019c86c805b05f244e414082d910ca4a520b1c11f041e004401d806520a604f416b830122a612c403390d90a5608240b1896906760d2418f82d905f223e21a4d11722720d64499834926261a3219dc20f0022019408f9053027a00ec16b830122a614ac0b1806710d24362180c06520a614c406180b100b615d43d5844d0c1e3ea41fb880d0c32456403b80cf22a201cc88b8279083e1c44389877925aa066448f915685af083c0088065023e392c2988109091a0b4e0ae8fe51111047e10780110212030c0588065004e006408f833b05a60b5c73d912d078244ac42585310f563e84067806721a20f941808713268623fc8534301819e00ec73642d785a60cec76d8011041e00ec29880d50ada04f407484f50f560c04112827506521c4c39888ff05ae340c168873d080e061436083650fa11cf601380190e3b1cf41cf44f58ada04f406a811f007613d4180822506521c4c96a871d11fe0b5c44d8fb707823ee244dc1c9004e0064045824f07ca07c42c983a089eb042406180b1004e006427a884b889a239c1cf44f5909623fc27a484b87ca03a409e80d50076030405f80730e221c4c94992d511fe3e5413a8d3901163ebc7c78355104e340a2b6c0d5007614c403380650032009481e906d044a0f040a1906b00e61c4c38c92d50e0a1eac7be884b07ca0234121824f0ada40d2425c06500ce40f413a802700320e842d482a7049e40d23d5cedb086f00640c3882b08063852169c33b0022083c08f803b00ca1a6447f84f5086e04f40369049206a22bc82f87ab1efa0b4c0b880eb20611eae0328067027a40f40ad803b0e9f072413a87ab11360d0c38f92e104160b4418842d380ca019c81e82750a623b6c427906b0162016c00c8171109640c43a7928f00f2064c38282d308260a9c834824307fe0272425c06502e2212c81848af80ca019c81e853111fe40d40e482750d32056c76d8355115e0b44105875925aa226c46d8f7c9137093c0444437841e004408f833b11fe13d434c815b0076019444d80d700e61c449498437267241240748d391d4e448c46288af0ace0b4489788778332048a21bc8ff0d32047c01d806700ca40f486880e900ca019c81e80d702b6217c02d84f500e61c4494988fb21ce09dc0cb8779086e104c43b8f9507fe43b247dc06500ce40f40ad8355115e231416885670246066487948af86aa0c4244dc011041e14c419d8edb109e056c08f806721de4ce489546d18a4e048219dc20f00220cec4b7815b0da204f443846d180ca23ec835433b86761b4430a835f1135213e06180b102b615d422685291e210cee331884f0675226e29880c301621b042bc852908991b4608f803b0a62019c032889b1a96035419d894d20da43c409e80e906521c44389929325aa1b442bc856902e6463c457908e8da314c406180b1089a0f9429486150da1253606a803b0a62030c058806700ca050c1df906321d203a419487110e264a4c96a894d089a0f9429486150d82022c0c28fb2929b019483185310af215a40b9917b211a22be0ca92f2913715d4462411f91363b6c30c811e913704244a683610c32226c34c889f82b60c5a44dc0c3004e0064180896f073e0e8470485a907b60b5c11188af1136227c1e49187078246224b7c96f07820efc8bb496fa2f20ef48c5494d8a62030429489f1063a449a46dcd25118920fe29482648f8f03a439ec46702211cbe088846710111cb6243839e8d2b146c205456b92de20aa27acfeb11b6135611190a6841f00441078f3a854701ec0e686da841f083c7ae80651dd603a46998531018602c40ad856b118a4d841b282a31eb60c9e8d8844c854723141a180651dd60d547a4819700ce3c5c1b08f2f04ea0b64095873d05460c9c36180d909aa4a9416d80771df605c475f44d582b64d846998531018602fc20b84131ebe3d642a884f509a915ae1078f5d02b61a640e0831688eb15ac74a420f841e119c013801908ea3d3c1cf83e5097212cc0328eeb027e03a408480c10a521cb475f80410d2a3bec0c68191063a4bcc39b92d5011603443e34695896234cc29881730d820d947fd80bf01623d7c2b581c50d2a25a2396c02700320e7c29480671e2e01947758d330a62384c2018f591eb601f420982651e5e09d406c87ef032220fa107c0651dd604fc084872d041e3afc397883f82e23bea397c1090e5a0194775813f01d2) (ReplayFast.packedGroup 6 0xc1d883b500b63d44008813f0212023404880270032239c47b40918376221a046c003002204fc08484b911ce06ec43c405b8022000c0848fe5018602c4226804980ca12b4780852b04120dd425984b912d1000e0248023023e00440488f65075e10547a98283011a03c40558111014a03a402d8123252a1cdc03b807d00061cc47618f6107fe1cf2088cd3f0b66034c06c8ec304ca3cca052c11f01223d941d78f53011a03c40c88efd02e60292055c0bf05a2008c00880e9009202447b2811f082a02ac06080671e360b647a5833f011a0ebc7a980f11fda3472046c023023e0244141801101d201247b284150222058c3f780bf0022008c0748049023e02447b2841505a63d2c05580c105be0b4419f808d1a7e16cc0cc819110da3bf436781750d810b7e011811f01223d9400880e900921054055816305a6044404682831a7e019c78d85b300b64a540cc81910872082477e893312d205d44f888df11463ccc1108e9e8507019c78d827505063ccc3088f6a82c734fc2d9816285a7044469f80671e3616cc02d828105b2065c94a8163887e10f406980d9127a3b0c41f8f32822301dc03c8ec302e23bf2055c0671e36016c1b083551e663d2c13a80d905b2065c94a885f060a2192048cd3f0b66008c7f280910dde0d7c0554091818602c400880491fca11341f280e9018214a40888ec30082058c39b92d50122022c12180d105723cca0b1cd3f00ce3c6c2d980c1017e34e497981271e9606441688efd067e05cc094c6e10d81044669f85b30545012669f85b30046047c05f80b1027601247a983af1eca04447f281c482230d941af81c10157030c0588326809304ec69f85b3004602fc0588027003201240e2936106ca4d62024c0231a7e16cc078804906ca0d7c360404981e2047c008813b00923d9404680a59a7e16cc23a86c0811b10540338f1b01d2030405f805b004a06140b9831d1d863bf411d807701a60644794827b0f8a17644138f4a809334fc2d98fe5018602fc05880a4804700440468023009204f409f8f408093008c08f80651dce0ee482c40238022023409d8237023e01940118ee71b360ecc1db905101564d8a011c011011a04f40118d27011a04ec11b811f1e720ebc79f85751111008e024808d002204f4693813b046e047c0558f3f082a044476980f10aee159c7a1819902520f9443386c100ce3c4c060805b004a061418e8ebb0476034c04580231e4504a601380191c8104460138019038204a41cf8487022104a62948111811a04ec0089361027a349c11b8da68157030c05f80b10aea029678f844c80930234008813d1a4e04ec11b80bf016201040248ebb1e7202ac0c286c10aee1bbc0e2408d823e00440328019004a029477380e9011a220479f83af082a3ce4094819905a63cac0888041008e3aec3f88f068223044416f80a50022019477380e9011a3cfc08f8415075e3ce4094819902c61cdc39880671e26016c18088091e0e072436d83711e7a0ffc75d80d30c6a1fba180c0650f8e3b9a088c0a50022019477380e9011a3cfc08f83af1e72058c39b8731004e00641cf83a108ce16a4783804702210b7e0b187370e62029408f808d1e7e0ebc79c801100ca3b9c074800310ce0f9439e42d380ca3b9c0338f13004e006413a80d90fde3fa443383e5073d04a6052811f011a3cfc1d78f39110212c40338f1300ca3d0c2b38129041225a416988f905f20c7c74d896d0daa1b4c7a282ff0b6a19442e2896485a708244b48f4300ca3b9c0338f1305b20b7c79b8e9b0d0e25b441986d50da61ffc7a285b512ca231c2e24163814a047c0468f3f075e3ce444084b10022019477380e900ce3c4c69c8f37041e3d0c2b38129041225a474d896d0daa1b4c7a285b512ca171432888c705fe1ccc47c883905be1a1a046c0a5023e058c8088f41018602c42ba844d023e058c052860f2586108c30c8f2b00ce3c4c31a80111e720124693823700b60f941698ebb00ee023406883f910561c0496542d3880a0a8e0c2882a811b047c0528f3d083601f41f2801102c63ce4024836d00ca3b9c07480671e26349c11b805b010e023420686bf0c6a18642b58f2b1dee03440c8931e82c7004403280a51dce03a46938237023e10dc75d804102c60f941fb84011e7a0dc4046873705a6064477b81731055023603b80671e26030402d802525aa1b6c15181c91e463c1c11d824304b602340688f2a85a70294008806505ae3b9a0b1c0110212030c05880270032212a052c0a501aa033c08f83b7076608dc0b1911b222a1eac7cf41638c320294067811f076e08dc4408ef31ca23eac61c80ab804e0064203872c814b047c1db8067014a02ac77990dd268623fc85940ab8022029408f83b300ce02ac86b83290c324452055c01100760294039861911fe3b12052c71302c602940558011023e0edc032905701d21cc496a803b004e006438e83e507fe022c7d540ab8022047c1db806520ae03a403390dd0e261cc4388803b22b601f41b886d90e5e42ca052c1630e264b543888771002200ec08f83b9046e030c06080b100ce019401287ab014a40ec82c8f7b0aea113430783e507ee186482e808d20aa411c21185b504f217f42eb82430476410a052cedb0e224a4c008803b023e08dc06180b101d20b4c2ba844d07ee100441592f3024e)))) (q (q (ReplayFast.packedGroup 6 0x9ba39ec47f249e0b3a393c6590e4d1cc633985d48e5f30a42f88c2e8e4f1a842f187268e5b11e4394c63305951c9e2c08de48e4b1a7c38ec6671aed1c666ef868c8e2f0c3c72a47138d3e1a845d2471184e61ca2380c0d1114d0d8e1c3874c8087010c1b146d38a1a49b2367c5e325c91a6e33192fa8c6b034c42245ff851640ba0b0c0ef02c113c628584f08bfb09fc3d045d98cae1e7a048c1a901210d36294834c8b6f178c74845778cf64c122b9c3210d99138606784e08adf001c3cc44d580f201f46e28dc100f636d498d8db327023734324864109a9030e0608065004e1a9c0618e7300ce4b6c01f44398dca10e2082c1a9020915b6374929c8ad717b4944452f8dc24bfa27ec30b238513e636f91fe89eb032411e44d58b6a171448d448d8d3e1bfa23ac69f0d46257a21fc109059d10f696983ca88730cb4737443783d217ac71a44078512087a1e6c7ff0ec10dd6017801d03f90db60e7821c80b70d8402d435f886206bc36a85508423073410843498cf611742a284a4867715146c943298a3e124208fc039023d041608284f884170724140820a864f28140388aa88603115c28042838b1e00d2130c66705050836377861c83af075c34d411f819e1edc03940f3820a13f491840f1919e089426a40a5867a348419b4091885a13ec2a8405b81c2071415c80498a460c746e5404181f20bac69e40238bd21662008c6690afe4c043444003818602c403380650022047c0018419004601041dc803b07660edc820906720de1eac30c8f81209a033c1128049089a183c1f290730b6a23fc81c836326324c42024c0650046000c08f801100820ee41db906f1ff615a4838404180ca042477783b507623bb47748fe50091008e03280030832008c08f805b014a0244688884f041a01042b991d48123019420c80c30162009c00c83b3012203c42268041073e08342b940f1876614a4048806508320982052c05b1d06008a048c0651db6368202dc5750006016c032811f0082024447f8ee081230194001805b0046106408f80411db603c434c8011099e03cc77280671dc60424110886b11ce223a02dc11f00060104011801100760edc34c806501e23b6c20c815b11fe15dc81b80f3209603540328067207e088c0ad84190d820d7c46d874f1efd0106032872507660edc8324003823e000c02080a507660edc02d85671dba0664180405b8006008c08f80a5076e1a64008813d00760244258805a8603154c00880a5027a047c1d98091000612c407481090842083c473873f099a21e439388870a5e0b4c34640a580820244001801100460c042ba80110046000c0488041060201942b38123023e01040018011004602441808567064e15bc2bb80e90d32318c05243279eaa0ebc7b340a58842066405286c101e60d7c3fc88db04ea208c188807701a24bd2180c1090d320bde36884da85b3149c24a404185b2008c001869900820244258801105ee00ec09e83010256016e02d91ef0e850c0601380191a110bde0118c63000623fc76d884f05b21a640208381012212c403383c51e323c3439a883905ee159c33f85030b8a18443468f31044222c217bcedb0d320c0216cc02318c6000c34c8edb01220bdc16c830189b608349b0857285b3004408488e7000612c40208381002204f41e287351072019c0118edb109e3c6434c811f05b216dc3438953021a23b217bc09110e10b7e286845108ed016e25880e910fa136c2af846700b6083a16cc951021a23a2169c833011b1434228808c8507486c364426583923f72020c0910006008c0208edb004e00646319361041a09942b9839e84cb318c76d91b08083010408f83b70122000c01180f10aee3b6c47f869918c6105403386c101e60d7c46d831d02e63ad475c83111e3a3ac406c827505a2218c2ec4041823e024400180110046042402088e7090e3b6c6318f1084c31b04106c365118904ae08488e68083034c0208087076e3b6c074802700320e7c106884d0d32009c0618e7d07ca15dc2b391a706be05cc04583110e3e0b4495387ad0256066477f420d804e00641cf84350a52009c00c840b073d082692d820c82c739ac2b041238c7a18dc257411183ee16aa055c5290819029603389751e290246001815b004502363eb8476800702340dd808d023e000c1db83b9076602448bf80f100ce3434008813d000e008c06080a5226227c4435912704c23cd2052c06721ea04f499c40919fca02367fd811f011a024400183b907663434008813d076e001c074802300ce08242af87fb0ed6029405590f522fe048c49a811113e244c41948711252634e41a3412380ce43d41b09131044a22c2088c02700324d5a055c3b90766343400380c30162220a052c35f126a0c744659303116102464b48ffb04110236489808d0022000c09e811f076e0ecc1dc80e900ce18640488d4921d63d8c1948275084616d438892930ee2083c69c8e9b0bfd024608f800307721a3441d875b018602c4046844d00220edc08484011ba6019c4048f35113a14442b0408d8022000c08f83b707660ee4084806522fe12b429580911b460232048c065095a030c05f8090811b019c87a880905ed016e42387368007047c008810900060ed41d8805b1ea20234024c0c3017e01940138019095a01241cf80919c124d6c2a8408d823e) (q (ReplayFast.packedGroup 6 0x25470984030866032a42fc50d10bd3fce225840a8e2345a48b5905922aa437c88e910322ba06643884ba58cce19ac3348be8822300cc010858902212e2e5d2852d17153fbe2938117036e46b40c64fed885a10bc6e24503817e15442814b738bda2dca7f5c5130a162db27f4c0af017207127f3c08100fe06327f2c65d240924d67558935095d3f8e0c680db03893f7618f85d499bb1a8c3508cdc9b0b20f46c2496992d210327ebc28704753f561bf80349fa319840944fcd872a3f2e1bb83dc8f771eec97e4fc99f9217942f38b069f932ce42f68caa9f8f10ec97e4fb98982058a7dbcfb70bca179c5824fb7966e17b46544fb5963a17b46494879889e18cc43c4fb3a6ba1b2a7d7c1e705913e862938f5788aa3d5a26fcdc90e9a20c48ce84df1d6923e646f832126b921e647c849489e707540fb415f82be13ca3bbc8790eed3e560f58a1a9f031a7c3518cde9eff079c6cf4f7d8cd63482758c6a31d6100460088b309ef70ddc1f04dc58dbe37127bcc6691e313dde6e48f75a35620cc318922e9ee3189c40947098bd21c227b7c86d0d193dae18f8ee89ecf12c47b1c1091ba53d867e98e349ebf144c2858c8e9eb307b40f58a149eaf13242474f559eaa143c2858c9c9eab333c2898c949e9747e49774f4997aa31941908ce09e8f1a042c786549e6b07b40f58a1c970b2dbc2878b84828f01c40a34f318cae1c6278fcf1f0a16144c64b4f1f993e143c6684c4988761562623cc471892143c62e4c478a16144c6234f1d83da284a78cc6571aed3c462588d129e0346a43434eff83d2289a735c05507412ca659481e7153116de1c081090b6d38560f38a928b6f38542db46cd8bc639aa2aac3210f5e15541a3885d0d993bf6672851319493bee02b80530929328632e8ca09df30a7c8dc4c859966143c6424ef39972143c6454eef8bca178c6414eed9d560f84213842f0ee23522585cb090a162c2a761c5e31d8539ee32e8e7a9dd719743814ee9a43a1a2276ec5e71db93b962f28edc9dc717bc14e861c9dc347c46d74e998bc63a649714edf853a0d2a76ecd8924b23ad276dc5eb0e0537061c48dc09db34a644024ed783da07ac5064ed58a52488a769d1dd25c53b460f691de88f3043423c4ecd878e21a2765c4b3071211da764c8551d693a462138e909d8f143428a8c969d8b1df43d44ec38b0207ac2cd4ec180ae0e8a75fc5230af5220e4418d889d7b19a46904eb58be219b43644eb188a237924b3c2bd12cd3abe1c58e049d5b07a48d54dc19b821f6c23b4ea78a1a14445c24c8d8a1a14542888c8c9d4714342888cd09d3f04343964e91888e3aaa741c4b517b139ee0f68d029cd7179c5784dcd8a42373247ac65d11e939060f38a7e88ff494423f4e3183d6287a713c2bd0ce21bd255cc5e30bce2ae270acfd3059d384634082fe9c1f1dac9814de988ba4b4a6f2c65b2399318e63191989bbf1a0c09884a89b9b111c2bd4dc7973217c45c94dc58ce617ca6ddcd491b75370639992e29b7f19a43444dbb9ae60f726dac4350bde18726d9c6571c4d369e25a8d209b4707b46cfc2bd0591366e7b886ac9b2b1bfc3a38d889aeb178c6ba4d49806600846a44d73819202dc6b94d898b0a17c42ed4d878bce17945584d7f81ca0ae2650ce110d592c0e65085eb0bd22c0a650cb2b0bda32826bac5e70bca2c026b9c2b91a4935261be8377022134f61cf85aa8e5b49543964d398bca178c6514d31a3c20f72692c427085e1872394c72908f9348632e8d769a1b383c23f4a33946228dc51985f1206534262f1870297af2f5c8cc8ce0910f11444434d038d4216042f18cfba3ba166a631c2bd255d281614c861c92eb14941fb8427091e116422b8e72887b10f425649538d4a254a4b7c86d0d0d25b625f84c513e525a67398445081d25966ba855a92a719ec32a43978a4a0e5c6cf4951863220224a6c6570cb22e6a49ec6df0e611ebe19087ae926b031c09c4933805e00c412080c91ce5227606280c71139247e0d3833c922700c4010811a91ff16cc8ea8236919f198404d831d0a52233c360874b8c2e1d2a47dce772462063247cc109059523de08682ca91db043434548e98bc635ca463c4b5118e1a3246fc66f06421b2a46dc1b10195233e330809b063a14a442348cb86fa39ca463c529106620ec3eb875b1b29231637285f2916319fc25248af8cfe1712443c6a10b0a19a49a58886914f1d4c40248a3885e0a4c44ec241006639ca3d0c7a110ad1cb634388330f121f5c396489b8c6611e2447c3810b552226957868c8e9b1a7c3a6488790661a22441c6671b7e205a43ec8330d1916fe38186fb106647e42df868890f347e416748718f0e0b22436cef9106521ae22892d090d3114496886671b8d219e230865490cb19cc6874863895e129409684da90bf114442f87b490c312c4256485fa3fa11da427c461026a37da426c1351097118408348479056103a422c4b1094920fe7da8f40904f00840fe48238c6e1b02012c02501820902406c2b104dd202632f8e308ff703140e247f9a3de1a323f8c5850bc317c42f047d18b6a036413247c7818200d23e2cdb108ed1ede3b482ca8f5f06fc8cc47ab9ffa402c36390088f4320d46e4479f8cae196c5c04799833a032a3b8c2b304191d3e1cc840e8e9b1c0c4198dc88e9716a41374743a4ee) (ReplayFast.packedGroup 6 0x465c01a811509214a3e5c5928f18d946563ef87530ed220ec8ca919b17314c3e0c681b12461404698784b920214cde92a9312a4b7496c6175335826212b23d9c35f0aa206b43d9531da63a305a5c7cb97171a14b45c7533191be2ebc992c52d17594c761c28c08a6332d3c1c28b4ca6270e1466652258d06489292acc0b070a4962169c68d24aa0b4c92c4cc1906620ec3eb875b192e0b7c6458c491981325e6688c49192d4c4604d9296a23f03fc88f500f82620be2805cdfd09b52f468078bd098b3402c62c84b318d9402e25c900aa61f33342598cec98b731f425c8c5a81ff3bcc9828855182e1f5c07f530591be2eda779cef31b5d4c063eb92db984a0b7c60c528fa5e64a3a88fd2db25e642de5f68daf10661f5c16f8bee9a53433c99d8f2a8fbb0b143ee494f929e34a208dc055023534a67a1914121c2421c88f90b701aa4cec0e48d28a5ff0c845db52fd9e86455c1db9164a5f704dc6fb52f5982e308c604904118594bce632852d18d94b6e5c592daa5cb2fbc2878beaa5c32f545e38bd120822f7296dc7a1251e31b296cc77f10ad3bce77988330fae2eac16f8bac81ff0b7c61140fd81fa03fc32a52d1816e031c0e248db836e236a966c1a10679055e0ab818ca597147427f52af88be0dfa952c2bd175d4a865f78beb20822fb292dcc0b24b6306294ecd9f1771424e84988dea53318441335295826212ba947cc4f18ca410462c5289911233b25c7d289171e1e845c08b7520822e325c7cb8f16ee41045c15289972e09845cc52818a5a32dc92d8c94a2931a648a4525b8876496a673ca97040a339a938c68910661e246cf8baf175a2ee44348baa9b972fc45f78bed10d22fea05fc5231b95019603280bf067a0be2937c4650a0149b63448dc9174149ae8678b571446081459e525b870a12cc8bf47a18f42221292cc889170549564448b8ea4a3024c1354ef386421e72158c31d01260ac41354ec79d8e3bca1e9c3d3239d48a620583d39aba0f4c8eb5227897213144ca5223897213144f4521f8972314290ec3891da50b1e163847c951b12ac54684a4a437160496e521396ee143c5c745df845e177a904c24f023d177e1e385dea40b428486285d7219547fe2c085daa3fb10bc19251ef974a1a1a8f2c28b067d47361908344a38714ec2974d1d8dc6347289ac5231c2d3efe89a8fbf049e432a3b3c76704b1464e8c9850d0a1e32228c9ccb70a2a32526c7c387128d11263718d8e8887112422180caa31b149c24851898a5a156a8c3c5e70e9946160848490a3070c7c1b45181871e0dfa49ad04912692b4e5698b149ee33dc42cd517b8cfe1954141c58d050544be084912e9d5b16042f18eaca2df04942cd51318a2229ea7bbc6670bd607b47bb50e78efa47e416782c9021218c48738494a25f0e0424b50f78bc643da896c4b11ba5209602b882495a72c8422886571582259c569512b8eea1e9a3b7c76f0e35448e37085f6824b1ccc09250ff8dc239ba461c8c30d19259e3358966962317ac2f18b10a1ef1a1c461d1a9118543d6304870a9007200c3fe50f3821243b2751cea3198143be538850f150d0c96042832491ef0af447b4e3183da38c278ec1eb1e3932e6288850b197143b62648dd29c6338c45604fe58a4e3d5c1c091728b6f13247ab85b71ba5226e25b810d0df63f943ec889a9b3714440868d9aa1cf0e042d04e399c72156a868c511161542562b99093a412367a847c11709ae1242846c5f115e517762c085dc8eef07b43bb8256a1170c242e94ed38d423b4a3b3c767100d4206288850b16f125f60f4897ca0e73f4c461507183da204e40988c2a0df0d1c71e82caa0db08142dd506ba3e60b22834c3811ead37062598dc0960735d45814d038cb2340a026c04d0235419e086847ea0cb031c22650638bde14ac6e2505f8bde0c7c27c50558cae1c92825ce0f0d5941262168eaaa08f117c32a44df89be220a821c3c7070210221f8c4b307e141061c2843b0966484c16f503f8fca1f6416f503da04a01440c64fb988763ee281bc51d1c2d40d61c28de4a06314a470b502f8a2614445b5502b8e06215436450298d3e1a8467c5027885a0f723b6c5130e991b4e08686d28dbb072c36e876d1ae13a7e59287249b6312f474f4caf8a561752646caff0e992e2e6468cae87e311441c2843b07e20b7c1e487d7171636e239cc451079212cc1f8c385087611dc1f887390fb52f163358db0958b2b142f685e5159d2b165e285e7158936c66d882de9b0f0e1416f4b73a3e21a1a57dcafb0bda17945884afb990e179c57d4abd9b0e2dcc55e5025831a408606d809ca02f04c43d94fb58fae1c0c351862b0d42405c23b4caf995e144c2858c7e995f32042878cae811b02345924f818d423e026c2cd850ed20b2431686271aed2c967da85e50bce2bf2277c45109dd2bfe59285e50bce2bfa592cc9b0bda2c9280fc52d15d9407631682c8a0334b641645017870a324a388d15d22d6107c3885013897627aa3e2c6330c4e1f123a7c52901321d3a808c4bf1981403e2598bdca01b0af433582e28e03428c84d8f8d1e0e00e43804ccf8a221434667500b897e314a5d0c6691741402614f8344a0073fec5cb84b317013fee25f84b916f5371e25c8bca93f3143462e49eb93f212cc4f54b95972a2e645cb8dc704c13fe62f38d209fef))) (q (ReplayFast.packedGroup 6 0x20cc41d875b0e262ca40f393490ab210ec53c47138e262e549a487029e3f126424e81d4832b405c26d40a5814a01440ca80dd013a0ffc0b685290cc230e2734c0c103c200d46b2c68310cd221e32b8886832b02940ca8d5387fe036a59cd1ad0162014403f8b3781821a6a599c4a104c12b4e5698c592022447c7344ad395ce327c59b8b0515ee2ccc97f85f122ea10ec59340c185824a22032c06701820192400c60d22da1b020cac0a503b22ce430e86b90dda06522abc84f24221a6a0ecc0511001065659c80a5032a16a42d286610b2641d429484031ba20e4430e86af03b23c7c6a99361266a0ce41878ad318b24044734911f22ce155c56e4ad39aca2b4a6a9c1711aa53c7e18b935722063d0488e90b522ba45ac13f803d044e175c3df4d65894245aa6a9c3811aa605fc1284d5387da14ac6a98c49089e2b9c6b28e6909421e82734cb2709662c4a6b2c4a126bd354e2958339061e47ac62c9011223e1eac59b91432276175c87e4c498d0604c425541d98006014426d8c4902e20762250cae10be22b8a0ecc4db02b64d8409d84030006014403f8d651fee3c7c01a81d906720a54160922483b309c4258829b042607645698d530942126c32a4d539aa640548b3907b0d8e441482e91611e8a422403d80ef1cd14056843816120b53c7e089812d08c240540834d658362136a624c07f093a126424f865502e214ac09d84b10a5235940ad81b1054a032419e8f1f03b60b046244f1f806a086c1618c499e3e2b4c62487ab223e42b46948a1ca0eb029406d4b3b95ce2cec64f8b370be22cca624d08d15e92cee1308b0519d631245934b39814a1984306805120ea02742948b3b0192031c19e8b38a6bf2b9433382610d0e20cc3eb8add21a214b423b8b089677014483a809d0a52182c14c8b39807e34b2569cf8116762ce459a858515a541d605a80b70c1506562d485a5014a014411e80b5052602742018dd10c3a1bb42d4823d016a0a4414980c9018a08fc01281d700a202742018529005e4d7c9b0923126c60714256814f25fa47ac8089167032a155c83a8d2914294d8e26d815b25fa3da4573536188ba4b2a9afc03f26bb05c41525357a44e27aa94ccb270a5a2c7a06dc0db235934a694c8d28814b16a40525289858600d292cc429089946561908a4aa2fb0a5c10d516da45a00fa8afc42926793c7e844910521c6450c11c905c9ad310c415280c50c1533ae364866d1875001603080049893216c3ad91ee97bf4a245cc4bd798164d241fa9259232a2aa4312847687eb33e481483f519992aa6343883b0eb63122052c09b014a384c1bb85271f9a0f84216845701ff05c428040a5863a198407f80a5131702fc4a7c317046d0296052935701fe0c742938661062e1f4611b89f08867144c9ad425183463f8a052d35701fe014404d898b012619842d287fb063a149c049809b04a21854415844d007e031c21480a484a30c74133861d0866094220fd15f22da107c4a744338d5e09040ee80252376149c049807f0d36115419c831522fa10cc0bf8dd28f57447c97f44338916127425087ab08664bf40659167031e105c55486c70fa201f489d4aa99ad23d1409e905c84a309041c082508feb0bfc67582fa84a31abc0ee91bb0a4e026c34d845522fa09440bf849084a30c5419c84b1093a12849658f1f04a22aa43fa935b181509465ef8bd704a14d6e21d8560a6af03fc028809b063a19841cf8033030e4d641339357048202fc148803ea6b3185c0b686c0a6af014404d839f00660c741338241018a024c0e2533da5a604e425650138a564b2a4f5d01313d6130465f51eba2c645541db8f4081ff0c7407f82670cc220a630b816d105131ae88f935f25c131a663585f118d103fe028809b01fe03241208033241e0e7a07fd20f01fd3da609d815b02a24b5c6a991671ad2105c99e4ceb852233460d5833c993f3724130883b0eb601bc39785131ed215625ebcceb193e0f2466840ffa3760974028809b1316024c18e83810cc20e7c8f5803306f209040628291007e02fc226861d0d6e2f5c07f81710a0948d634f935518f22da46368c75189e197475a85130bca48d29aac26123232fdc2f88bf4a23f372474d8831064246745da8eb517651cbe3978c2a9ed310ec037c06f180d37f661f85f1187503fe918855101fe31647b48dfd061e447c8c7d1670d8e41ee8c891389ed331647b440ffa31e03fc2589335061e065483d86c7211106568b3841700f206543e883b522b1459e8b386c7227903fe6fe80ff061e1b1c9a1d139227a46461db8f36a31f3da42589335061e4bf27b4cf6902b64bf27b4d18f1ed20edc8c84bd781362f5c965852b26850fd62f2865b08760fd29a1d011268630ba9a4c5110a26322a9a3c68d18854d0e621868d10761d6c60591ef8a2631225ebc5511bfa2e2c8089301106647bc5eb8ced99f233346568ced0e73179439c533d8d8e1f4403c907a9ad3438c85c8f4520ba44848a1822101aa35a23e8c6c7215a44e489e91130fa2435294cc22704423c4a554c8350f0a47bc6568327154710ec1e24a91819605a40d1850093170c7494c86610526029c12080c7085e00cc6d6803f267a0e7a345caa9150a2a8c5488a3713160434334868aa6831a0c23082c30ca94cc699886c8a67f28fc2968a40a67b149c15553398a4e) (q (ReplayFast.packedGroup 6 0x5746b28cf882bb4a94992911e8187400c258807f05760b243b4883d1b92000c4f58035018204b4089830f02b9029603385ab04be098c0f98027012e024c04d831d0b8e01fc3308ceb0186029230fd13f22d21b1c8b540c38d4e1474360860d0185150e232816b1a5a0b4e813850481871474353845d0caa34b4341854300062a42052c263012e024c04d831d17160f840f1807f05a60fd4052846119f1029603f81871002030c0018035014a213c6b292591a01029619c830f25fe029489f40c3830e01fc64f852b0c3e19040618b9e8c3f1954415868306720c3c30f8cc1a2ce325e36384ed91c63cda169cb8b00fe021c00182d31816338401a86330d1a11840c384ed0a56218c320882b014a496a276c83b0eb620cc3f18b8b1982325c1c284ed0792332a675c0670b5607cc0f18027012e026c2e38ced19d534b628e92cb0a020f740b591e099db1474326807f19da150c2a383dd054a05ac67cc003006933b6323865326c2218c6984ceb810e0aec5c582d307ea01fc675800301820ce418792ff263a44da675c6470ca6327c2958003173f218c01a4027863a198401380bf0fd308dc0dd8316804f2e7c2c480670b56097c131809301360c742e3807f0cc21fa4801845f03c6009c1bf8d2d19da1a9c1ec86c10caa18346754ced878e316480884b11d5610b425292d3095a1994938811d17a21f066cf87c11bdd1fa633080670b8e16242d581e304be098c5cf8187004e024c18e807f0fd21a9c23186c10caa0dfc30683d919d71a0c548c33906da0a6c5484ba382d214023f4c09b0fd2117c5c5837f078e3aac06480c7085e109c692833d0d5e19545d18ce107ea1a0c18792ff1bfa450a670cb8b17af33b46704ba38c4e2e2c3468831233a2e8c1fa8c9f0d060c3c8c793309747189c341927116b91fa622f808701362e2c16983f506fe3aac06480c7085e349419e8d530d5e0c3c32a866517464bfc3f4914297472e2c04382d307ea1a34418919d0fd24cc25cfc58900ce16ac0f180310066024c04d831d0b8e1984329864d0576191c16280bf19f2354c5cf84b125a612ac2a3813103892e7e04d808719be0f1c2958e8717ae33ac5d18b9f1dca2dd2675c2c90f0e46746fe8cea97af2f7c605931317ad3a1e4448c9f173249545eb4d539d5610b466f4d2d8d6e1474694cd251d5533e6329837e94ef2a3c39c8a768fd337f46e48c9f107a1b1c3f443f597da2fc45f78bf70e722faa169cbdf18164cdc16983f499bf402c9694ccd952e10ec53b4a6594ca14b453140678b8e019a59cc681018219524c4d19b10661e2494e8b5c8c3f199c3438261106214ac8ce93612661029626d812d022605c40834067814a090c028866100ce037430b809d0a520ffc0b68d2c87e7404465c8cf90c3e18941f98ccd08a233821f9cf810d1a35dc41985e70fae332c16f8cde83b3195c1218fc918822ee461786a126923a1a033c0a50486354c052824303b2019c376861d0a4619840c2880080cf16a42d280a504860e040438067078e384c1bb83ff235a02d405b8e7d16720c3c10f80b114ba1a7c90783f313122a5c51a8a770cba17b42898fb887e73724419877b07e52ce61218b38966f0a7c8468b5a87e7293452985ed0a260fca06dd1951471019e0528067072a036a033c067061e0ce42d480a507022cdc6948e690427084c7b4d2ff17f1084e3488ef30a561b1c9b082129de7447c9aa4e69a1fa42b412291129a530c3c2d49011210e310c8088243067200fc1878051070239a41cf85291a522e94344883320224c02734cba50d1220cc32b85a90b4a1984019803107220de482e82c51f921954058849d150a2a649b085111f692cde033830f0b52029412181d900a20e048dd80b1047e00cc1cf8529012a296c121823f005e0c3c8dd80b1000629743488b371a5305c41f64b37842617bc11e80c5019248c42a881c523d63da497e42139de642da058cd291e0e4cec848406780ce01fc02880a504860e548d680b10b4a0e4c83a803f166d058622b92ca80cf39a403382952599019e01f8051014a090c734905d00fe019c06085a90b4a0e041098160a073079c1144161807e19843418655089e11740b08ff78d22333e60b84b318591a4625c84bf181d05867c0824303ae421c67c831705e204ec7fb8691199e1a3475188330fae1f8c0b04691a24a42ec122910682c305843484ff7a0724114122904c842701fc028806704864174060839f0b4a0e0433084b109b61a0c6b28655006a113c24c845d04263e0467c8ff7199f305c66791619bca42a62f38c3e9fef0e0403f8ea30bde06c47fb4797996a17c465946918d8e1cbc3cb86909d471a3441987d704c23a8c844cc0f05be306a751c52d0d231a446064cf99f0232e47518cf921123332751c6570d1a42a44194cb999723a8a854c7d708ee1c0c2f38ccaa0bb00cc1c8821b016a46b2734d05d00fe014405285a50b52090c83a809d0722076485486611cd144160d784ac9cd3090c00192531cd142a6357922d0c3942360f38b94a0eb02d4059833ca0bb014482e9075072201fc341908d062e019406082faa11b405c3298c48a113179c6f247f58d06405c18b87f481b7090c06d5087a23a42d4122910285d70bac255505d89b6056c807505b96b6079c52d4b95a152429c1db8f049653090c7e486570d1a) (ReplayFast.packedGroup 6 0x33a43dc920482b300640ac81870bf91cb6148824084bf40449ab825f13d513be7c087110f42372441987e30cce09f46bb8afb164a1cb499184ee908b2c1458f8b13253241023dfca8314ee2a923dccb27152e079c5cb47a1957a1c923cfc4a115b614b43d0471195fe1c922fec6ef063619843608649046e16ac70984148a07494c7ed41598032070400c86ef06361984281818b0d82192c320823702b2136c73b80f909550566320864b02b217660a784aa8a0700640c383e889ef1f5c60c8c250f72302a251c44d0ee10fa6990804f0dde0c6c33086c10d4e08dc05083e903ee026c776841586aa00fa1f4c3e90686073c273827b081203d40dc8355062605341689322881300cc01786a7246249a406381959cfa00fa033c51311122e84554401980ce0064293845502fe12520bdc4bf1b8d04b69478b8b1e920c845ee852d25c1044e3c582c882233d0488e822521bd006600c8661037606144c540ff8cba1e7a04cc27d2645009e14a821a8033006407f845d09621474353811100ce009c2d586430b16026408984ff1a8a151c9ae4113a04e129204cc65101321a4442540278b8e009c001801908ba14743538661009e07dc99081d5030a1b04306861720421a0c22e851d00fe02543af8a9081ff006428e86a7004e019c3308113025a05ec1fd8c39009e07dc0ca845d01fd0b6e14c860a854737247b78831107a46743b590091465076618b861e81ff147407f41958d4e13dc27d81d5039e1a0c2518f1f06720c3c82c9163227e45548428f41223a437c20a80d505b505ee22e817a825b013c810411380ce171c01380030032044403f86610b56162c089812c82f714743538505081205ec415412d825a193c28e80ff0a3a1a9c29590270a0a05ec4f88b3b02f648d44158c9f166e296a096c6430ca2193c03f8003032a044e04a8099006a193c28e816b0a02151c089835d025a0712089c6510c9e136c24f8113020d065657382a307ba0324063842d067a086c62184a5032a0762151cae70a3a1a9c27f85050a5605ec360882b0c2e310c5fd8b29172a0a7c52e415da2221b1c88740198a0614a400c8111004e019c2e386610bfa05740e983c708120a8c18f823515ee31945b48c6d18f231d4285865d234108d68c885d883a7372c11a415d8bfa013c0fb81cf03a600bc04a852903c6057430a83fb05460ce401b871109624cd42764711834206140e287110d811eae0df8dc88e2308dc0ad85b289db1a444f5415d8a5210241e38e7323ae0324063842f067a48c40e284ed2006218480b811d0e22367c164815d17a11c463c387690f2620f46e48bd10a8719bc6f744eda02e0c3c434854325fe13b48b345fd809e07dc0e781d3012a14a40f18f81202232e42fe8b9f063e1c441fd82a3807e0a8a388cf81197240442fe8b9f063e14a420483c71ce6032406382b9038a405c3888ba518851c46187871124e2310a388caf924d5150e09d916902a24052281c019009e009c81041b1a02231da00cc0190a0614a40d8450397160fd220fca6503ce407c5774019830e00640d8c66100ce16ac32480990b16044403f81b1105611140bd8189083e190c32788630a05107e328864f0aa2140c0d681068363190c32784091196475c43191e08033019c2d581870c92198461c859300ce171c01381110b56162c2a181870c861944324864f0cc2211415186430c9e187435c8019067241d401b81a1252a071201bc1af0aa2032419e4019847e190c328864f02fe05c400c84b11052086c252852b04a212ac80b814f15a61eac734401982fe05c4812803700320f8411f8c7b03620324968821b202e0c3c20f80b1267e0c843df914283630f8411f81b119be08720d8c29b1ada06c40cf831709b61c4263dcb8b0a56327c97a4845971621123dfd13b21fa02c473490ad0bae09fc3df48458bde45f463d80c9018e10c419e884498f717bc30580c505321544422c8451f0231f47db8b8f0cba210c8ce8c7b260931f60528c7b832a4b4a2a1c0670b56162c08880270cc219243288643202231dc294800300fe026401a864f0a8610248eb88628a87000c03f901118ee026401a8529105611140bd8189020e04cc2a14c7799723e047e48f31188521a66e4883d0ed621a43d79303147121a656e8adb10d22b625cfd011268e20f43b5834514ba0a7c5734af9946e0a7c5604111804e019c0884ac59de614ac96583c723223724419925715aa2fd45fb88838b0a179c2ed480186422b145da8883176517f663d8af918fa31dc2f38f7884bf461c911423595ee4bcc63c8edd18e902963338dc9233e4cc2013c0670b8e1984121831d0136009c0528523017e192435385ab07c2097c13188010a6600fc05082dd01ee0ce46aa82730bae0b442738531039a17f496782349053031406492bc814b02942c58027012e026c03f8829018633e2414c0a50b4e20a2281d1e10a0600d2414c09b004e02941f0858b0c86193c18e8661173e20a41334b9f812e01fc1208025018a032401a85438aa2218a061c51d0a85029603385ab03e6078c01380970136171c33080a518b24044061884b173e1a9c22e86551a5a1a0c295911e973f030c425900318b212c403f83e119c22e7a425c07f000627ac01a812d02e2044c4254ce18c96190411b803f09560bbc1874b9f9b9220cc3c48d9f0592)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5a63538661081e1d3c2d287828207098432b81030e4a15642f38435182a3084766840a8207142c288879680b3040c9b081030d4e074c0d8800b0b8e000c34a84f5003219841e38d4907aa084c207860f089620ac02c841f02ba4a8c22e8d9319be05a419c836d0536032a20fc68d107a1dac2d583250c9e162c805823f083e3efc363834507330e64122824f1f390e667c882472141016634688330f12000c02c81e308ba337c4f540598f7e4a8c2d5864f0b16140401a817900b1084e0d881030b8e35241e392a30d4e074c00580030d2a006433083990b4a16a410987830649107e8648fbd049e44ca192c68d1066495c19c8ef3061e0c9419086c7176a220c5d942138d4e1e0c98381d986422b0a081c1d30362002c2e384f50032040c206840b0702183c3d5831f0426107c99a81d8883f1a0c26d900b0262194c8ea82fc846b1e7c56e410383a606c4005869509ea006433083c71a9239cc4b480c9018e349421785a5067a1abc35c861f2462040c6b2886883a7002c2e393550a56006400584f50362074c22e8cdf13e22b5452581e71695074e34688330fae1e242e381d3078e10342058381086a18d420f9355046a0b2436386331d45107e346883b0eb6107c1308b3318d2079c2ac851114c118d65b082df16c5140e16e803f0a0613920d8c5c7036218d447d8fc915ce211434688330cae1c4a519ca4d0a2a293a47dc6350362171c47d4635801606c434685c71a921c1c31a8bfb15ce20f43b5883b0eb64c0c54c8a3314f1187e0c691c92416187a31ad0270c6a0f1c5414a8f8f3a0a8c2504a838d1a20f43b592d1068e4b7c4004a77a4160632532cb1505be2c82519d34926b527c65a58c63174d27ae5568d9f1585262e529843b14990ae605780bb057124ae33086190c2e1b043538e7d1d560e4420747a185f6405c18b46958d2a0a7498a868c8e232d745738a5d03ce4a7234ac5c700162fec388892b00321e8430c86948f43002c388800312561e84035809909ea00640428d4901c23a0435386610c32185c207874f0d8216a40b9898b0f7e140498b8034931714ac9aa47118e2224ae005806b0e0e171c32b81b10d1a20cc47d8ae71f924d8429587138e262ca46058d850a2a306247dcc9f108b14ac9b0478381821e0a3dfc16b24dd1e86143823c8f0711749784711801601ac27a8019055e186420547079a920f72035c0c900d518d631a845d19bd18d622e8ac483632e2c0d844f58a4e148c27a85290a12333c2fec65720222a0c64644f58a4614a4293851d0a1206c62e381b0847302cc83241b1836203fc3d084ef193e1b1c11c44ef9f6e305c98e8eb118450c968898fa5049e42b2075ccd9151e32dc64a8bd5070a081487240b7853e08b204cc0c524e501ae05b82b880170704377831b06860064330800b0a4e1b04353809904860acc430927904d607cc01f931b04824e04499889d1a4a4aec13880f724620b740a685310aa2108c26a92f900d61e0a04cc6ef0cc20c6c29386c10d4e06f40d983e3013203ac16e80a3007e3494157cd491ce5028e92980a3048e0282075c0770d4e0abc9869275007e05348fe832512564ac42988411085a1674031806b01a616a498f84eb25aa011431a40998d4e19242728dd114ee00fc1ac850305b9002e377831b0032198400580990d821a9c07582b324f209ac01f889d126606e447d40eb837206cc26d80eb0b660b741f19357048e02840aec1d1047d03ae35386410c960adc1579275007e0c9421684a48133002c18d80190a5206f404c82b303e609ac12080c90526128a04cc00b037214a428e8509013216a407f86ef01d63e0407f84db09de05747db8c2d0e0e058c21a928082bb36bc41d875b02ba17bc11cc4f5191902660dc800b02ea060c0d9836106b213b41a182a1261a136c11c82d1210a440c8038099227d08e66c681391e82421486f9103200e44fc82c813d047104060d281010271158605a80c9083b113430e43f1834e48c2150c02f1ad5002e377831b00321984430800b0d8206e426d85b307c613949ab824f04960b7405082af0479097e1bb803482bb187421a856115fe4152005c175030606f40dc85290a3a142400c831b10c203fc12f88611f0203fc5328861001605743778611230627c20aeceed09b63e0407f86ef13e20c7c1b482af047a05741508fb7108a1efc1f881e721961b1c38342a19b5e20ec3ad898b0ab5057657f90550bf9002e07f836106260b44776800b01d740444f58aa51919002e07f84db09de05742f7860f0e221e847c080ff09ea3edc42287bf171e079c85590c51f22431c83b8fd90e0e0a8413b841d07d603ac0c9800a89eb09842968b250e99057637783430c3a10d48df844d09ea0572277cf8101fe29920aecf8101fe1e84519815d09de3edc0b14a7787c216241bb85aa93e303fc4f89011152e2aa24f8c0ff14ee1e8607f871101fe27c43d04aa995fe1d346164aa581fe2a5e3d08a83896a2bec3a64a779f0229967e4871917ad28ce6168aff01fe1c921f8cb8116ea0fc45c649f19d36262e2968e9e90c7007c0198d3c8e231c4461647a18f42308a430c2b304dd212e4e083e9896a26f20acccbf070a327200cc0190dde198418d81590a4e1b04353864907d2374477687b9807e0d5411b43e980320564293817f07d11e8629692f48bfb) (ReplayFast.packedGroup 6 0x29c27a82f302c605e605386ed00b212c427a801902f208d6223857b0a6a48a20bcc00b00b205e433080a709ea12c41c881811ba505e60058179014e1bb402c8c5b0d2a36ec69a8fc90cae3b1c38187a703760d2c913829f0d1505e605386ed00b212c427a800b003205e422391cf0af635cc29a82ae82f3029c02c84b109ea002c3308179072208d40c08e08846b002c11a83f307310e461c880be846b137c192865725ca1d320bcc661014e13d417980a700b2002c0bc823507e70fcc6e442f38d4e02fc152c173054714d46c942358376489a0bcc657243e137c192874d0a1a143c62240a7814e016425884f5003205e41ca840d12ea103a0bcc0a709ea016466784b10d220e5468940a780b2029c62184bf185d029e02c84b109ea029c0bc8e211fed05e634f800b05e6029c02c84b109ea1a4422b8e09022e05e40b7850482f30e6c1c9845724961a9c81385a50a02024474a84a70aae0402053c059096213d40538d130545029e02c843d046a0a8c35986b900b213d40bc85a500b212c427a8455241e374c08a839b0726002c02c84b109ea16a400184ef0c3e0a9430e80a70c1602ec41482972672191c0f042a58472113415280af0bf9187e04c82b9054a17f62568557027113be063806b09de18746b4933c89df031c8af4179896205e46e9443d8016016427a8019054613bc258818d1fde1214968843d0aa206b48f144ef87360e4c04084b100064ce40179231034a06a425643918c961244905823685472e2c2fe82a315c90586330884680b3171c33080590dda002c00c8161088e471c8e783911ae6357473e80bf0a6a05cc830416180b2058434a8fc90dda002c6dd8c431a6a195c27792130e3113be6058c3d184a143c75e416382c62b92130c4570a0a05e424a4161801601643768dbb02c22b9469a816398463024287826082c3002c02c86ed1b76058c0b08d350e02195c19292e50e490586599852b02c20e6632b8ae315b62b5c1cc8ae089bf195c5798aed15ea2ba41ccc5e509bd058e02c86ed0016058c6dd8d3481470b7405183e282c7058c00584ef01fe187c1cc87018cce1a1c1f9c83d0ed64c0c1f94399864a0e64392416382c613be8c984ee82c7016400586ed1b7634d43338687107a1dac32b81630cce1a1c41987d715b20b7c56d461f95b20e1456b416382c6187c9818a328c3f1c942f68b4d0bda36bc419878917fa187c3e282c882c7058c1cccbed0a2a2faa0b1cdaf10661e2439285ed188a2d7c52f87c51f5d01662e3800b02c6000c02c84f500321c44380840d081e02146a48427089625a422b8495072e04541cc47018e02310a388c16300b2310c1ca87019f921a5432b8c0b0e32144c61746958d4231022afc6a31849058e2e3816289430f1460d850f1801107e2f685e7180d0f16285851317fd058e02c84f5001600640b18395081a103c0428d49084e112c4b48457092a0e5c08a80030733198401a858b0b560a6c30c860f02ba2a420b1c69f0016058c179cae51f6e2fe46168a5b16b6302432e851320950a8e7aa82618d3e30fc5ad8c09184619741e48398846b35241f0416382c6016427a82352496115c24a8109022a0464179841f0546058429582610cae1a7c1e242a3800619841e38d49006a162c2d5829b03c62004151441f89ea058c02c800b046a115c24a8119022a492c3538003083e35248138035158a162c2ab441f82c214ac91a42f389ea058c02c800b046a115c24a8119022a042492580030cc22ccc29581611a9200d42c585ab0536078c56281d9151d058e34f805907020bcc5728fb7083e30b45ad8c0908761a5432e8513078e1c0c0b18160883f1a7c61f8c2d1812308c1e4869485e70164179823502c214ac64f43c580de1cbc2f685130e3908d61e2823487e7195c52c8a5714a2179c26f43c5993e195c1e28aff1856306c26f8c28878b157c2968bfe864b17b42f38c4c85e7002c6d7883d0ed6000c02c839b07260e0400c8661078e02147e683e1204e032403586a708ae34b411e81c70b1616a41e283f3064a03040f0865505e606c41a582450e010fce1f984a10f390f1641c87351066107c1e2469596b6302421d865d0bda144c3dd463583ce294a30fcb4d03ce29322afc6570bda1db220fc77b17d62fc42898fc687e70764060869b03b10f165748a0d15de10ec1e28071241e264212fc67f10cd058e2958db880b30164621816300b240a427a80190b8e097c20683c715ca03fc60b8c2d0a220e6661f85e710861cac6c48c3a84bf0164814838115ca416c07f8c17185a14448b0863304be0b245ad425f8ed242a4356416380b2058c62141d383a632fc2898c8883a7144428a8c9c836343e47cc909a82c703fc02c869f15ca302461685ed0876144c0b14169a26e4534363914e8207021412f405989ea0064330868d10661f5c0d8805902061a9c0b4840b105605cc1f641698d1a20cc3c487d703620164081883b0eb6000c27a801903a61c440b48c2e85371a9c3c141d38d1a20cc3c480590fae06c40e9810284270e6487d8fa3049642aa0e9c45d19be1c42081c4f50032040c206838107e62992081c4f5003235244b4838125b501660d8868d10761d6c2e3800309ea00640e980590a560984599911f0e5e040c0b4840b086a15642888c130be230520b4c52b010a35240b484350abd)) (q (ReplayFast.packedGroup 6 0x1e8a3a7c05f00c20b9a3a5c297043d0cee28c833a8e631cc43118f708e633dd4344472f8cba259a0ffc05703fd1c9632c91cb0c46188467d471d8cd217c4364437d8c9e1404282837d204d1c6635390368e2710b41ed47118e762162117c5810e661d1c117859a8e03475c25246958a8a4d82345c66f0f81187e67885e91951080610084a48c1b076c10e435b810601fc134888c86a30d6c1a886c08603146418045fd863e32ba2f0c5130bd23c622eec5130e05169e29391f48aaf11742a284ae8a7f237c96c91ec85ff194432182fe89bf3c4c2da8f3a845f137c0f1822f04cd145e00985aa84173a446ae40ad839202b410540ab813602aa27bc5e323fd13d6293908e89bf178c2ee44d98d4a3f42068c5e325c5010e068804287231b7c1c842a38a2e0a8a24ec69f0d2910f632e894c883b1a848d743f580f249721f9c6591db50fbe32d8d0c87db19648e243998a1e1bea1c8c6730be60a64398437f9caa1b021a5c4d90ba506fe0df8688864f181c6c542f387aa13fa166c53f1a1d0a6e1468fba84f70cc419780ca84db12e425f8cbc84b7401c7a0813d20b107d6049880c839b01fc042840c82f704d42554169826a0bfa0b0c6531be505667f58b84817f143428a893a804b1474012408d81761f1a033c4bf098a21fa032c51d04d90166419808d15f5009696585051a8a06a4065401982f62f42005c059001600640128065072a073411b831d072a149c0b040658b8e009402c831d0016198403381cd00ca08dc05f40658032002c02c831d004a019c0e6839103e607d40f185270cc204b40b48065232e12542478115022e00d411b86c10c2e1854306826b237605640e9c1a11b5905663308589046e0d2c15d84b105f2127c0ac8bdf0212074c3468cad064e10ec79f41d390661e241668b5c828b1d140a241cd8a4e0c5c08b815b092d05a6001805900320c74033839103e6002c1878025025a07d40f185270cc2465c24a848f022a00d416282370b121b0432a86150c1a127419c830f02b20fd4621415982b245944718f4282b3459c64b92c282af0f8401f406780b20c7401280190a4e0e4c033412d8a4e3f9c08b8fe880cf19842d4874b04de1b0435383e102d900962e38024806f49f401f402580b20c740058019004a0c5c0338529025a08dc18e8529006d04b633087d104dd019e0058025062e016418e80190cc2019c17981f3046e02fc360861704d60904075c0b50ff5029e0c680a5833a48c2033c00b004a0c5c02c831d0486006435b851d0a4602940f9841d04b644a405384db0c2213b403340a7a5a23aaa052c31d09e9019e881915d21be3eb47a0916b04f607342eb87f6804b00640058059004a14a418e8661014a09ac03380ab081e20ac3538237241624cc987406780b2006400580250b52019a052c0a7004900de2d48160804b198400c8059063a03ac0dd803704de07d40f1826b03a246ec04180250016090420e80c501920a4414986150b4e16a40528c4308ba000c096829b201e4b7c53b809106fd04b622e8003061e04b42958159107e055c048843c82b3400c62c909517a104b698e8168814b074c8dd8bd70aa2029480787f514ee0b0c91840a586720292075c01900b20c7401b826f04d6074435b852308390296187812d02d203ac8a0852d02b100de01b80a484db395c0618034806f0094005855700b244a40fa826d055a142428e852325ea14ac01b83ed07324b3480743ed88be0c3c8ea8dde806f148c28e8509000600dc1cc9225201e030405c833c873318445eb928f067204b42fe9142806f148c28e830f02620e643299017006e0fca1ccd1d5189109b62d4805900320c742d2886302f101be86a82231e6d019e294831d0cc209bc0bc802f0c2e1b04353823724164c3a012c0250a52016418e80190cc201bc033840f10561a4447f4067804a16a403340a78a52029602c8019073101be29484cf014d019e2948059063a002c00c866104da09bc8dd82ad02f207743e8830f09be29da012c05900320c7405282f303e607d40f1800b0cc2169c2d4839903760c74135824105260a4406480c5016a00948dd8083045e107422686af00ce403c037845d07de0fb421ec16b1fa90fbe22e869107ba00c4162865507de14ac24e861e87df1a446c983ef07eb262461743ef878e1a344199257087a222415e8631176a17845d9406f974a1a443468831233a20cc7558b8b0aa213dc0b483f5193e4cc48b386c707de01ba033c691061e29dc80b82bb058648c496f852b193e302c0338c2e8c3f327c92d443d81224c640b44399863a198430b93590d8224ac11b842d10a10bce1c8826d010609bc33085a50c2e218c6b786c0814b10f400585230a3a142435b8059063a00642ab81f305e60e6420e91290b5202949128683201e194c01b9294814b002c19c80a50bfb17bc14e8619198231aa2abc059063a006427ac17909df162c431443d8a121474291843d05e510761358241016a0324149841c887b002c291830f0d2210f226fc91f202d10f60988523193e14ac1f9c52323aa12b21cccbf117de14b4950439184da09bc2d582ad0b1609021a5c683208d0bce80884f710f908d67b5901682f309b413782ad0481058e81f886a80b3171c02c40a78dda02fc22386a7245215ea02cc0a70dda016425884f5003208d40bc8c430cc2) (q (ReplayFast.packedGroup 6 0x3a1e995826e9d03132402086c49cd3060487642e38efe0b8a72bc4d72115015637280549c7b180421c4e39964a002a687c5491a1d38a6159932b10c13886196836890b30c6c37788589c370c7470b4e15886e3b149814e13863a386a0f0c21503c1381628a8eae9bfb145481a474d8cae1d326f9c4b91b0d37be2bf892a9bbf10ac14c4dd78cf611226e5c6590afe17a48ee92dc9b8f15fc96e4dbb8dda3afa656c663195931de63b918a98f30c643778c789b73015c0ff4da78bc617ac57a4d9b8b1e09026c9c525091d363624589129b1715d43de4d7781c207126b9c4ab01f22a326b7c6a726a5343633b830909a21b9c2e942fd8cee485c183923b08720cb42e5849f05fa0be4160917c993f132490b437b8afe327a02acd0d0ba9010622a8dd3091e01541d0803106f60ddc25284ab035a052c37e8139008200fc34d47a58f4a0b8a6b5c66b1b6508ae3b0822a9ad307ac2cd42c78fae1974163934a8b37197437f86ad0e661da42cd4d658bd607b43ff87890b372a442cd4d5d8cba366a6aac5111b4d226e288865d1135354e1848d4989a2474269ec305244934c62f1921c9a5b09ec5c683269a33170c3a54d0d8dca0da414d85f6991b10b46464d019a023434539491380aa244c1d14d13810e091c0d84d0d870a4692680c3892349207e40f85d499db1bec314859899d71b9c3624ce98bd217946794ce18632216266fc67b224533662968e38999f07ac64b82ce998312d478c4cbf805e00740fd47678ece166a65cc1af0d3932de3ff878925de166a657c6ed234d32b63768e28995317a42f18c92993f0e2c0114c9d8c5246aa64bcfd30b3d3256207840b191b0ddc7394c7d884e0fec7554c7ba0ae401409e8f3e93c306a4918425b84b627847e281431dcd27860a0813f1d9d276e4eb89db096a278263cc2b306d131de5d283bd1eb931d622b86671c1212542588381164131b622a886898d7476c7bf4c6986424022632c38f05b1316e328864305f5313620b819b0ef10a6614c902c98830ffc7bd4c399356272c19089b897f7014408142db8daa0b6a007c1db04350036006800f07592f7e0a892ec97af077c120403d81aa00f25eac1ab22091e8e1fb87a297a3402471e8fae978b1b84065832701ce343a5d2cba51ea60edc8bf4ba5875e0ecc7b24a838d422a0a583c5eb0bd22c1a5d1c4bd098632ea5d0cbf306422ec256acbf506422eca0eccad503b22b9a5cfcf6918852e6e8cc8be48a8f151c5c74b97818237ca5cac1370d0612a25c7c51d17452e36370886695071a8c610489f913e426413b909c913f09cc13e90a482ab0acc44f8a8302aa227c6934b858b8a173a5b4c14f1ca927ae2128778913f197c159861913d63a141dc8ea1113e39424f5c2b307820edc32f8e89113e392a38bc0510cc2198c1bb89ea82b7197c38b415582b6055459dcd3f029e342a541c65f150515c62b887bc95972d0c56581ed17b129965128ed714cd07fe1d1803303fd258e00f8a6492b7178c2f588c891b3237446c850b11a623824abc8d31296258c285895a929714941ca81cc87bf148c1ef493f8d46244249dc94b127e142c49d494b8a1e144c4ab48d991ba143c46c493780fe020c42440bf817e252c28789368fa31f442b94b37827a3ff2594cb29166e3acc1228eb8966f091c1258f04817302ec05c802b066d2cce18e817896533adc781824f1e4121b60f5886d1b912c9e019803105892c96293831b09b1004e2928395002637423dbc0d11d32201c31387b696433c040684b1f8d5621aa1efc6a507bd2c563538c2095f3151440e44e187160342093cdd709c101ce093807295ef46a42cf412781d249940934aef8ffe2b4e91786310b3d2b162f48730951f035c06a8e36829f053c4a6c4b1151d053e4a6814f1a4e0ee47254abd8cd647046cf4aa9945a2e440f48ab6954b3d6470a8b22952f167c548c63105912a3e31b863d095528ce0f48ab2929b28cc4a684bd0986050c32f86631a4e0c5c0e08c0e929b050c547894d0cc6197c60b4a8f8cbe0704541c3171a4d28ce519865f139129de02b81fd14cb00cc1d14a338972198c4de4a0d8c6e18f425248fb8bd623ea4f8d2610b3127ae1ff83a4932315fc91549898bc63b4a0dfc66b037d259e2a68d0e929b197c25b810d172d24ae338906c9243248481c491f8cc60c7490348ff83d23bd247dc1ed0e6122168a4917e910738146d542f58caa17140ed82f490ff3c341dc90c0906f007c41b42f5852a0bd410c47fb8ff6374a435c1eb0e6121a62928395091d0a6e218829a90cf19ec2a785d48d2f1acc133850286af1a5c1ab4863839e355a42ec4551891216633186a70a321b02118cdc5046213e2428c52d1109211e35f826a908b2b7c55681eb141520a60ca8377007d203625a8bc49007143422885810716008c1e488028d9f1b3c25c8f009003239c28f84c70ff7015424747818f020a9a3fbc4471a310a4e14982408feb1b9413d85d48fbb149424b47d190ba4b123e3ca9f146a07b450e47c583ce07a45cd47bb8f762d140f38acc8f7707ac0f48aaa807b00f43dd47c18772429a3dfc1df04751eee11380728f570a043bc47a3884e3f2a3cfc3c709fd1e0e00e87828f3b015c01a839303fd1e5e03d80791f051e0e01883a08ef700cc01887dc8edb06b48de4015833e3f8a007c00f002a) (ReplayFast.packedGroup 6 0x2f3a4f9cba313e5369e330917097c740bc5bd851516dd2f2e5f18bc10a2a2f2a5f1c5130a222efa567c03108be2a32497c425125d2b365f18acd0bc62b3a5f1c5e70bd62f8a366cda70d9a31ba588cb11161a179c661505b8aee002a26cc4d900152bce63985e715e5416622a90e6a09b144c7be40df81be09aa7e4c6631f913fce2928ff2a08f309c2898c028c4b18943158476a08b19ac15e810d097a4a2a820c4c509722792751c6a115c52c2e7518b0b0a1a2c5a81fd1bb207d0cce199860921fd1bc629186f123e91e7e6c4852b0f3d25be08684bd12dd40fe10d828904cd14f622a84c70a7906be0d78550825f04bc17c417b8d0605ea81bc0c10d3540d62658c6ca0671a14005502d889611140654d958bca0f246ca5027889e4612653c5e90bc6329a4f9c9f3096a27922f0c6670d3e1782812c5e90bb9408622a84aea03f145465d454788ba151a80ac5110a2a29c2808cf1d145538a618c8e28a01f198c35384570ca9402e0b680a2a00f33a465250058a4e193c74a84909de7099c779826a983714342888c1a8133055404c4ab995722d623fdc5270ff52dce333850b0a5a2dca712c801098e0e847124ffda47610c421c4d1d8a7634726f4c5351bd134763718d1c9fef045467c4fef8a2236c2641c5130a22320a7f5c69f0d4233ca7f3c6a118650cae19580ca9dc7237c77191cc9f77117c7dd4fe1812e0e827edc3811fb3131c712422f8bc608ba0afc52902bd3f5632c922a856f0adc9004fd18dc2169e33185a69f9b1a742e74fcb8d4a1b8448f4d83863e19ec6c14fc988aa3eea68ecd1d0be53f1e2a680ca86b31b941ac829a9f8b0e042494fc39b3e3efe0f18ede9f7b0e0443cc8790e5d3b7e76f8e129187230c5ac4d2d863a499a00ac101002900d64b38d2c8007000c01a4d1d8006347263bc00318ed0a6e001829a8177000c05d4e9580063a5202ac00300a90a0e00182829f77000c8bd4d2d800634b27dcc00325212fee0018bfa8533000c14c4bc580062f12385c0030e152ce60018b389b3b000c6ce47f580061fd2118c00304611e76001879c84f7000c13d420180060802193c003064d0196001806491b7000c46d402580060092081c00302053ed600193388893000c22444438006110a060c00301813eb600190f49f47000c96b4e65800639922ffc0030bfd36460018d909adb000c6b641b5800606d27cec00323ed032e00180ca9f330c7c66f4e05800619f42244dd78006228429b8dd68c4b37943128f18804714541c588830c46189476c80229b5738146d5487d897a21f27c8c31b206121c60f5857f057a389c43845978b2e22227c6c6e10d4a46dc31b81551c264b247c3c1d11f07090414982910bed057e18e809b015606341e3815e9ef349dc1354f2187923c82401c38b0792200c8318f2090fb381443e4f758a8a24f27b8c5450951364e1c78d928f33000c04d8e13055a0ad4294818d0f32111498883d502f200bc0524f6f857a04247fa4f6b8bd20e627b4c6ef10a53d96377891e8ff3088468d455b8ff2156a700c5191c013d7626e83da9eb717946d943998d460e62441c5e911053d66245811a9ea33d448584f339e5a3f847994f518b6a42e27a7c2271e353d261488eb89caf428c34c90aa8e7b1aac39e46778cee395a7a3c335171934b6696827b19bd3c860688aa99c3e13da552caa515513c7e2eb91188f3302043cc4f0d956612cc55b4f03848a3e3224bc31d04dd0d0619b88c50681119603b807d1f0d118e28f8496806b119423180349e03068c2bd4d1d8dc63472779c04f03f92cde59b8f368fa701e43e94eed8afe07ac2cf48538cc6214a773c7c514b52b067188a49946e29060f481eb15810a6e2fb829b0ba928f65208a49096a28f23b3c5eb053e07a43b34ee5835210b491980311cf93b7604d89689db73b6c65185ed16593b6e2f585e916093abe2968eae8f4b1e941a34ed3a49e3dca4c4c65913113b3e2648c6c992b1afc64a41478982051a021c043255a4b1a2dfc6570b7d3b3632b8988911f15f444745fd8fe61e9c1a385fd0ab52e5629587d0940b19ec29d85d50342207a29ec53d172909a603f8268867b0cf41458a04972f178c43540bb81760304341923d172d377e067923e9a3b17546ef8d1c85470a8c4734ecb86422cf275fd19d2065204e0f5881286fb2ff425a8c0086771afc1be85aa850314d46e641a78a8a0cec33d85d5034e207a13ec28104fa43325d0cba1186d0a8e0b782a29d73191c31f864d0ca62f5a702c5e91c09377e0718dde974b066c5d24eb78a223b2a67ec1a319f9030e01780c283eb0c6c0fa42a58a460a92452c41b114933863778ce097bf067c5ef40a3a4f2028a16ac2b305a92176265885c92cf19ec4b3479780ee1e5a400c455100106960d2924c9d67196c94d402588ba0092409c5e310250ba637382e88f6710c43d94d858cba36126e0c5111b81030e00e80c29d63179c83847778bd61dda757c5112081098628e826090c30c644304ea38aa6434239cc50d0e713a7e1608f4698ef014c90a419780be065c98543ff80a20ddc1ff83a0974b0a14997492f83361b1c49743bb87762e941dc83b507623d421ddcc771d3e0efc1dd8f5a9d3f45dc1e08f4e98ef31dc8bc4e9b9f86454a74ac119022a0a0a6e6c6ed1b993a4614a821e9107144c1c584b51105)))) (q (q (ReplayFast.packedGroup 6 0x20cc3c4868505ca31bc3a28b5911ee315a172c01314d619ac34388330f122d64055c1eb1b3d004e00989ab0156004c17249838bce2b0a2d8ce0f10790b965d38a390d1a20f43b59303158502ae05580130d0a1d1417285b10bca1ebc59f8db1177d1ebe18e86f38a5213622d8c68501561bcc172c31d0a121362055c01301562cf41728bb081571a3441992570ffe290c2f1858122de03440f183810156486c51d42e58b02178c0f5916e828f19ac6cf8ee90442403205ccf7f14c1004e3428147062a004c0fb800b12ce1f2c66d8609017206d212dc4070e9618720fbc661022308dc0244013828e1a1418a81110026078c1508abd134207dc73b84db04b6067c09c41f78cc21a1400586a50a4e115433d81d51df607da009c111028e1a1418a85c70026136c85a82e50a5213642d8898321be087c05a80c5241916c6342831509b6051c2e3866b0d0e20c43c988330f12295c51182bd1f8216c47a082e7027a25fa2d8cf4122aa16d48b5860f0b610b96342831509b642d40a385c70d4213bc10e90df130629b474587af15f5004e0a3801305c920fe08c81151b390b960a386850a4e136435c85c7062a0b9485a883f1306437c203821f0e96158241fc66b0d0e20cc3c488310d42295c51185851b82409c7e042e5828e1a1429384d90d661ae400585c7107e19843358687107a1dac18a84550cf6259c30682e50162260614e86111f320d12172c6850cf619ac34388310f2620cc3c4831514460af47e0810905ca26044bf42e5823a127c7ee82e493031ef44c58c7a907f19ac34388330f1220fc0f18d9f169520fe335868710661e240a38685062a171c41f800b09b642d44c0898321be087c3a5829519bd2606530898111ee289241fc111028e1a14005883f0027004c6e88119022a252c6ce483f8d4240547988ff9188d04460a38685062a1d1441f81e3157a288c26d8110907f0c74330800b0d4a1b847c6836d89de397c0bc41118b8e0db42d481110c3220fa4c1c2231e811ebe3508e8b0bca29c45138fef13051d1618e85958a4e1362119c2252225069e1a681032621051e0a38b55034e051c119866b0d0e20f43b58831233a20cc3c486851b3e16543a286ed0f5e111c77189a31f7a331a4d1d1c30b9d1ebe33586a11aea41746904745954a270c7f78c108b2b1a847e1905d1efa179477788f713b9138e6418cba834f051c5aa8147046619ac343883d0ed620cc3c486a11f82042447381a71f963f0c2718f7d0bca4b1465244e38f5e3bf20a3c66b0d0e20cc3ff8ef50bc608cc41e876b10624674350814708a6165479884e31b5614445a68aa51f8e111c3768a231dc629022cac14708a619ac343883324ae2c845a78dab1699051e335868710661ffc06883810bc608cc92b87890d4211547ec859505b2069c0848b211ae23a1c0a3921b1345051e41d8745028d3a1e90d8b6e9ae3486c51344538cd61a1c41987ff1dea034492b85e310621e4c3c486a11a42368c6b884528de71a8479842338cd61a1c41987ff0f123b5c342831504661bcc62a8e87189617948264e8788aa0c7404d8397046e247c30b8e86a09b1a1418a82330cd61a1c41987ff0f123b5c18e908f18ce2d94350904c954701c455142338cd61a1c41987ff0f123b5c92b85e30b023bd406881e3070202ac33585810bc64254119921b16bd425690d8a5e9daf3b5c5338af11efe2d9276bcef5155f3b5c53281e9155d205611b8cac894f151c29a8815094d2b2e2888acaa11f32b42638e58a02b179c574c5e515d13fe633d80c30a8e151409c902093f33c6466089f89f8f19ac6b886a1198228145a94fbd973a23dc4ff4d718bc6466441886a10cd60af437a8d208de719ac34388330f12274c47b8b6489c71a846b5866b0d0e20c43c9883324ae1e243ff80d11dea2d3c6d18452834f19ac343883d0ed620cc3c484e316aa1a843358fc10212239c0d38ff915bd069e80a8347034e2e82271c5270cd61a1c41987ff0d42178c0688fbd1ad60e047ec8b530a1615545ae8b51034f1b840d34453809635f42c086a10cd60af47e081e50e5e1d3c1b780ed002e1bcc996845309c613dc474827f1ae1153e2a78fc69643178c590508d96822f3447d8ac6964343dc2c08b212117078c740c3810155318e2898d6a8b2b35ac284859490f3107c571459598c60e042ca8878840303241004d1d8cf63472011c4b500451e6618e8798993b188464e4cfd81c633f2061c0310185119603c846498cb116463248c78a22231a676c65919d902b603080ac9c4f19d47404cd98a163362660c5111981080605e8200993b1aa464e4d13853a344a4abd24b12ad370632e8e268bbf178c6e040ab9a5a177c0554fbd8d1a20cc3c487ff0d4216047de80d0939b12e426289cca10f0e1c643508595062e2c79849d787120e1c4eb507792763cc237ac6570b023a6423586f4a0e300fc64684aea0db2f342888bd8a02b309c2858c1c9c7f306c606850b181d28163718a0482bf0e040af4a6da02a29f42898a6c96871ae4133426384c638fa215cb43096a2d021a0c42908560d02083c64f0ca2190c08381ad20cb06ac2ea481d8a9e207261ecb91096a2df256acad51879418e0de8034a0c31b84433832719bd41766088515180540be633851118a9407e2a38bdb8a8a207a5e7cc83203e32625d1cbdb096a) (q (ReplayFast.packedGroup 6 0x422c06840198dba0794350868509c600640f2898289c70c74271826d0d0a1bca271c6dd03ca1a8434284e305ca10ac2f18d691479138e36e826d03ca1a8432b868d106620f43c487030ed6178c5668bbd17b22d145e680fb0c663efc164426d83ca004c2aa826d0d42079436e862509c617940f28db30cd2171c5d1462583ca1a8479885e5175109b60f2801304da15569078bca89c72efc25a8bc085cb3a0c5e6426d83ca09b435086850dba006600c8f3084db178c2f28bc283cb07941368b590cd61a24419878905c911f63448833106a1ffc676447188ba19ec7b844338c5e11f2136c1e50cd6138c3448833107a1e243b5826d1f862d62136c47103ca301c0f28c2b04da1aa4323801303ca1a145ac8abd03c615542198c210a3a212a136c1e50026483c3e48cbd0a2a09b431247c98026483c0f28513182a12d4312c66b0d1220cc3eb83850c49191e0f28c070026483c0f2866b0d1220cc3ff88350c8e338c65e85e907161454676464783ca191c2f48c328c8f004c90781e50c8e12d460a46478a26004c0f2866b0aaa220c7f38d2116b115569078c1489c707945fb4433896a10ca1becf7305be04240af41e589c6004c1be81e50cd61a8434281bb0de6155435c800b0ebe171c3238c1b1b66179c56e46478cd61a8466085e7155a0af4570888715b51556271801306fa079481a81bb0cd6303c35086850de61ae4005875f0aaa36cc2f38ad88aab142c60644e386fa079434287ae83cb191c0f285e308a7179c56f41e5802606ec907866b0d4235ac2718cc1184e19ac0f28453037d138e00981bb241e138c60785550a163064370875f1819191e1be84e30cd61a2441e876b10661e247e18b550bc61a2441992570ffe17862c08e9921163bd2271c01306fa191c81a84e30d0a06ec379800b18b21ae42e3875f0bc21a8433587c913f2179c579888715d91f263508aeb18a631442f3850b1ad51d7e33d901e8c8f138c36686a10cd6004c90781bb0d1217846d98831205e1bd45f644e38d0a138c3d7837c89c70df4009866b241e06ec27186891066191c6338c5f18aa114407d4647a4ae1a1462c8b2089c70c74942866b0a8e1d7c6c88e1303c61a2441987ff0f123bd46cf8b6486fb0df4238c1bb00250df62718013241e191c607847106f9191e1be86a10bca318a271c013241e191c350868509c61f244068d6b210a1424425c54709b2002c35c867b17b520362f38ad68f931a842f284711ad6144c60744e396061f2427146478026191c18e919910621a84335868509b2142428e8f190bca2d342e3920f0d422ff46028bff0b0a11446e046478026483c27186470f9311c4350866b1ad633045f18453193111c6350847089c71a847778d6b17c6114c27147b78a2636ca397c9371b224e6406546dda41e004a0f2c6a10bc6079474c46478bc6179460145d79afa13dc474827f0db9129e32382931e9217da248c5e515ad123e35f851688e7492c49d44718bca14546b543299e7a3d142eb8f2286232acc2888ab685a7144c5fe41e588e236ca0dfcb4f0a222d4a0a3c6a10b0227c209fc6a10cae342207dc09b118d02e622b82d30601004e00980b901f613144db40fb8172004c335872f13aa1a2441e876b01f627a425a89f7027e4b14501413f99b60c7c0df40fb802602e433584b108aa149c2488f6f16b102e639780b9002603ec25c89ae81f702e439786a1002612c407d8c6d135a17942588c6d135a11542938dd3133e04242df84bf0a1e26cc25389b081f702e43978013096226d422a85271ba6123c4cf810907021eda05cc0b901f6051c3358013027e1a2441e876b1096489c5028c39201225fa09fc9b9017303ec05c8013097a130c607866b0d1220c43c988330f1212f409f40b9802612f407d81470cd62bac34488330f1202e45b040fb81f61cbc00986850a4e416c40640fb8e5e004c335868910661e2425885271ba6042407d8fc1135103ee4d0866b0d1220cc3c48fc1157a20c43c982bd0e9e03ea0a3c0130e5e051c0f284b91349079600983110e5e051c194866b0d1220f43b588310f2620cc3c4831d057a367c7e08fc30e9e03ec0f2866107be26f44dd89cb08e617943a641e58d4227944ee84730bca35aa07dc0470d1220cc92b86a10cae16046be8e9903ca4d2c076836f01f61f22194c3290e8b269425a89a6865319ac344883d0ed620cc3c486a10d0a3f047e189db0bca35ac239851313c5051e335868910661e2425886850a4e203419481470e8a26a2194c6631f820424194864b009120364068815897e269a406c66b0d1220cc3c484b1101904fe5a784bd1f8204fc2a18a05183120367b18fc08623004c39789cd0d0a0c4440686631f96012419c8c391c89203625f89d08e5f131400945e1857a2d2a0a3cfdb1d31004e0098bb50026051c4e3443388a22034447872e828f051c335868710661e240098b5905cb29647bf8ae2828f004c0a38b5883ef0ce4722414785ca19ac343883d0ed620ec3ad88330f12004c3428fc311ee051c18a81f70e8a32f42198c86828f19ac34388330f120b9447b80130d0a0c540a38cc301562a020a3c66b0d0e20cc3c4883d0ed63f0c18e88310f263f2c40a85e1028e02ac1908cf28bc32a9c54a8a9d0bc229d2172c66b0d0e20cc3c4801314d60b9457a8f7f16b10b96009866b0d0e) (ReplayFast.packedGroup 6 0x70424842a380b20a8c2808b9d15422cbc0f381c119ca3bf46c284c3037227fa151c0590d3e199c27088790b2a36cc823805909de37244198789106a016432b853714e60e641518a888b2b21e40e08b7113ee2e4229bc1e7025704ac16744ef90f241743a644e196020704591851316061d32248c88307162a942d1448f9fa645ca1cfc3250d3e372441987ff073e107c7bb8a29144e13845ac441f941e281c50885151dd50e7e5398a7f0a2a12421b6c7ff1aca168c6c7838916d50da6435874d15661454558435d8bba28b21adc51309210d2618d924506d10cee4da89b6864b2aa454a423f964e1dca061c31b1add019e18e86dc80b3171c81986a50cc21b8402c831d123e0db202cc41f206619f41cf868500b216540618a8300ce16ac24783df021211cc2b58895047d019e20f903300b20e7c3528325067612c4033817a86770e6c1c99033073e107c11f80c10d4a2b0a192d20f00b108fe2b5835a8187030c92586251b3a0cec8078393018101661cf823f2066107c199868509de0d7427684db069201642d5821b062e193c62d92d30a561b5419240598d0a13b41c0805886931a141cf835d09b60d24819435d89de0e7c11f9033083e0ccc29b86530b56086c328864f0262405c1ae8df70daa12c4295832597161b843469085107620f457f83250eb61dac2ac89812431194e29b839f2066107c330838100b20ccc33e86a5096231244b386531142345202cc68d00b24212450c01b11b514de819841f0cfa343c3838694873f40cc2bb841f206608fc34281bb0de61f2c00d802d073e0c5c30788868893228429b8448912b16fc6d9866915d50c961928ae915e920fe2a292de81e303c41318f0a87bf193c41f82d8847f107c342823f096240cc35281b907be13b403385271e22374c08a864682f711540bd864787360e4c323423f883e40cc11f8611087108fe2e3823e86b7492c95b907683c30b040f0425f912a097a11fc6851c72107c3428b13063608fc1378b070cc20c1426d86ef0b66397a11fc685083e08fc18d86ef1c42002a11fcb13083e1a1418284db09de002c11f83330cfa48ec10d81bd03460d6c5e24b138d0a0f7e18d83de8fa71f4c38d4055865a19f402a4b07863a165463c82d509de1cb22eec5dd144d2056907881495e716fc7b38f3093ef144c3a6441f8026107c330903323ce061c430441f8026107c18d86850b29107e2e38b0715e62e2c541841f13ed2c1e28e80130d4e369a57dcc0d021a26fa579c68507be0c6c00945178a4e16ac41f851687bf19841ef800a897f12fc5b74aeb897e2e4a093c1271bbd06a60d480ca959b079c55e4acb8d06195425582ef007d2b0e2d2869a955317a42f58a0e90f3300c2f68ade8923199c34f8dc91b6620cc54a83f30bd2283a20fc879083e124254aca170bda29ca037c06f21592a3650a851114212a0618f90fe86b701fc455821306b5098e0788f1704423cba094c6a50251094e8958252809f013c13143e989860fa2530ca6121dd29d65278a53110629324fbc9f71e61187e69c861e83bf1a940ef8f8293ef27dc6d94a71897a2702536c1e913a92986285851314dd0396072844c947b14a476e409d814e027481e44438886473a407c659101d0cee19d85ab0102367251dc49f103d28963508c3e815302a492985f68c7306842ea43f187e248c40d48638940b152c5c744cf8a76133a4fdc66913f5133e26793348a032c1c2804a03990a143428a8c9093f3188c4ea49f78cd219ac5d1409d80a202724f8c511184d27a65f8851117d9278e28a8c0e932317a43564501994a17b4597446f8cb22642180c101093e0c02001d2a30006140204ec0a7013a02cc91842e59ad60b921f7c6ff07de3794399846e85c719bc36582e310ad276e34f902a90f7276c4f18cc48ad721ec2b588c093c70e141c48ca293b70e1c1c48c8893ab196467d43d99032212c0d784ae804b151c1ec8024939b2cdc82749b799760e1464c49b5870e0e2464043298652380a49aca8d00621c021f0c93500620f8212fc25f1f7633e24ced227162612ec4ce49b380620e8a4d7c5270a520e724d6d2e909cd0f661ec80ca9307260c78949a7827a414a387c70f22520da24d2c0570741268e292840c933f437c0a0903a93173c5c1d88f14930743641db90dc9157260c4558f0f044a42aa4c1d0d31e9e425a4b9cf0f218e0edc861493b873a0eea49bd0b1076e42ca0ffc5a903fd0ca649b8225065124de87c8f1f2241238e78d90eb076643c2463caa91de922c625883bf0772352c11390bc911f167427583af0a61221e74d934d11c60ebc79c484b81924b9a406c6591a611f263b0822c8c5f196c37f8733071216643178de48de714ec70246dd8d4e14744b946479b3a40da312c39b023238022aac7ff24ae034482184f687a7111c1e98dcc8173115c05c83770a0910ae72d8283167109b67098d2d050e2f5a0f2c6ab1b123ad41e39012802707940098bb4803314d422e88b08027004c0dd842b003209b40f28555175614445d7455583ca004c1ca81171c022eb42858bae8857006435581e500261554312920f20da10ac8468acb0e6118962aa80190d560794009920f20da42342c08acb22dd155600c86ab04da079400986850aaa483c836842b10d628f22aad20f0d1a20cc92b87ff0d5641b42c0916f09c7))) (q (ReplayFast.packedGroup 6 0x69c2078109031232bc09485578d1a20cc3ff878905962d6455c8ef50aae224c2858aa481a716b43578a33042e4c6c2e1861d0142167411b80f700f60bb40a680d3069a449a069c53100c6323462085d107c6034c1424a338b8a180c739838f111d078633180331d3e08540f08e73145f180c2e241e1807e4c4492981f903c128b603f8085081522364ad847d104f209c47d886b111905660ac8b1f14c128a679e8f4309d23bda299c50f0a65289e19c803e943f19848d341ab835628ea1fcc3f90d81281e0d081a31279036e06d8a5c93f73ca488683b32215098e458826307623cb24eed2d10f7926ce4ee818c8ee700744d943db8ee60f6a486c0b5121927e614584f884c7098c85349f79d221d2c27c49e59dee420c1db907e8c273ea475d83b71f551096212842322ad08c630982308eb3033c73687588b1744a4135416988be4abc257842d0aa1009e013917d09f102ee09a81690176086a0f9c58b03e616aa4eec19d1aed05a6341816893b7197c35286df236d2136161884c936f131c22a92d2936b17c42f389da935b40b42054055863601521efc5a507bd263632e8a2e92fb40b4207497b8cb619745be492f8cb240920b1c34d26220e041e3816291c307b46ae48dd83d628ca45cc8a114fa143454348a18a1644c244cc31d0e3122560f58d0291070c6402a43118b262a94288831103d2220a188ca8d03d60c42449d0111e3a07a455a43ef8cb20fba441c1ed14510fbe1c483ee90f32d640f68a1a902b20544bd81eb131905a6161816882c304dc0d181611bed21c6269921690a31a844e3462b897621ba2d0cd6d04d50196032859887df0fbc314862b1db21682032c62b00ca2012413c8e10a16237240ac1ed12f90dfe0f68827225e0dfa2c7c4c5102904c6098832d02c231221bfc65906fd155e2ab858e904f17ac76848238b262aba30dc61b081501963a98eb6804b00940324335866a40b23dbc72d26360bea3a2c389070e311239ac01b005a0e8c0e6412f866a04ba392cd0316b109a604182688dbb0c749958e128dab0a6400945499d4e42045bd44bd88b23ed21bfc6fb1e962752179c4570a920bca14cc37f053214a418d86d50dde214c42c84bd236a1b7411b835506c200fc69288288dbb14a41d5817f0796103c8df90208dab0dfc3318299063614a409446cf87d231da33cc6ef23650dfe0e081b906921bbc14c81b9038214a418d86850626136c72c837e897f164c2e744bd8c82208a251c745097a130c5bd42d585aa3a221f4c033104d0d261f48a71181d0a6634285930dde0a64117865324420acc1a4832f066212fc15986ef178a3e1c15842998dde1a142c9822f0ca648841598349037a070442582990945194e0fc822e8c5b17ac53646259c6a3afc3fe45d7878e175a2eec5e9071611f22dfc5ad0b9d11f632b847d0c46188491545958d46372a2c7d05514921c92011cb991706008c5bb4557a0aa38c4392451993ba0e144f244a78b7e18843168ff4804b00b401240038a3a000a0eec1dd094d02e628c80b88a6f1a947e841e18b1e078215bc6ef056d116622c8d928a671a846ca4285850a24ba280c51918e913be3038fac89c319ec2ab435d8cba21c216ac3b31cf108be117831b06ba3ff419982d503661cba16ac059045e0d747fe84390bde38f40dc81c109c213bc16a8f471f590b5658182d510d6226216ac8b916b2224c16a44ef950601645818c271ebe3cc46d984c313f5138618d81b30a3a3eb4925802886bb016411786e50d0a0d741598fcf03ea0d24198832f178a12fe33c85ce89232504831435d845e00ac83142e585ca3cc216ac8c7169a0f245a842a3857a28e2117c22f00b20a8c0e082d506ba124453c8b9719551246674849d10d62a6455385130b7e3cc44c48109083f12c47e2435d8a4e32947f58efd19d22bca16ac1c1054608bc2488c0b05aa2a140118a9885ab17a443542a38546016434286ef05660b541ae891f19c21904324931b1a5200fc18f91a30b9d0d761ae822f0382372441987ff0cce12fc20f8a74897f372441984bf0cce1a7c2f487b6897f1ffc34f84bf18020db628a836c897f32f47618a7c86bb0a8c0e08059037212441ae8ce1152629844c38a73153a130c2f2905489230a8c0dc81c105aa0acc02c868513e6295498d84db1155107e0f58ef5180d0db62f48eea845f08bc1518059173a28dc5bb81c11732008c5c1835d8dde0acc16a891f263626b416e422f85460d746e488330ffe199c0e08b59045e486c3678b6a86d321446da8b72845f372441987ff10720c6437782b319c208bc2f7861d086a486c5b78b6d097e2dca1aec2a300b22dc41ae8b590dde0acc670891f170e34a41e4853286bb01645b88dc910721cd45be81c1172230f451781b913520d6e1c28aa285470164151835b06ba140447d886b143d0d7602c82a306b6140451b8b77148207045cc8513193a27e46d9435b85460da41ae8f7715ae01640e08f7706da0d6c50a436d80b22c0c6e488330ffe07ac65b85a302120e04368435d85460db40e085eb1b9220cc34f865706ba3724419839f8ffe23fc5ac436d9b9220d434f8657156217a40e09263156d0da66e488330d3e0a8c02c836d1eee0da4192841e86d33ddc1b485e915ad0db6248839f1b9220cc2f581e906d912466e488330ffe199c5588ab30bd2) (q (ReplayFast.packedGroup 6 0x483490b84ed08aa08047b487bc82bb37ec12a90dd01123c4c86f81431fbe06046fc8578811309647c98f130072033c02e807704aa437409d860f0c32438c867827902ba022438d87210e0a0aa41a192ed19fa063c4f590e082bb090c123824f219a05748484259830a061c12a90dd1bf237ec4154255a1b20edc78942118b5202c207bc0e31305027636f86731b8a22b42fb4025813a0b4407b80131c7e107c373875f0049027604e80258422002c1f183d7004a09542888c1884ab30bc012c025083e199c75683d48423172c2e683e3004a03dc4f483f91c2a0f520dfcec5086d0276108809d0b9a107a04ec1bf01ee0094355809d07aa38d440389e91c1e0f8a0dfc1bf07aa0fe40128d650f4e03dc01289e907c64acc804421187c606fc16983e501ee00944f481e70d560a7c2d886891b7e189c7d7878d0eca0d4c81c822d04aa096410880390eb103de07b84491c7e1a9c01285091b4e2f3c47d8be281ef11243428e3f06360094121847d08f21bbc6b781f9013a376418280f709b637b204ec02504860c445528511013911f63778449053238fc353831b07aa19848d844799c7e1a9c2848da688b74ad421b44498a120c6c71f86a71012107a1fccc130a2230a21f1ca530a22293a1ebcc150a2230aa1eac9f11821009616983e3083e11241eb83f901360ed418e8509250a11e401281e31c26055422d86a707a9116e355845a88f31aac23c854910d6228223cc31d076a4a1404d85090d4e11e40f18e1302aa0f5630d83d50a8e364223cc6ab0e623fea224c3e30892107a22dc54910d622e2224c3d707f21aac0df843390d6294a012c6ab00490fe61fc83b5184d0fe628883f8883f305c2888c2c881f0ccc06543f9876a3042169c2d313c63002169c51105a50f8e32f85090dce0f8c1fc8e1b0d4e38fa1fccd6f16150f8e18e83d795b2144456e43d18a121aac3cf871c86630cc443343b58b9a1eba0eec89d246507463a98432835b1bbc98d833303ba3ff491d8f8301520c0c0d681d11ada21821d5c10d0e7a38621a5c5a907390cae49e87cd06560bbc256432b8f9a19cc25284ad08c20f4214bc5cd07390a163b7808a843319644bd410389020e8a07bc4a313e623ec9ab40a38f8e028c3e28f35157d028e54f87c51659028601980a1014600fc0b6872d0d2e0cac1f440a389ce018435386a5004200c401981030a62223c63e83e30c32183c03b82dd014603dc975814d0b6a0a148df85d081431a9c35286af2636087473186d7043202842d6814d007e0b7469280c5052e01ec69492eb01ee1874298844700c6154414285d086571acc35885cd09b10bd618d86610d4a1b948d842ab8dd20d2a152c5230d4e34d429a82a507f215ea141c5271c4d09b615e832120dd08561028f7f053e24820fdc511021a12dc2fe81cd8f121f5c0e64055860e01520f0c5f10bc618920e6c2cb0c6611e20d5c97310fe0f041da8f0a834f3c140b7d0a7077242aa0b5c5cd0015056637780c2824b03a443b411780c601f420d92c08223208c5328b6503ce2bc2069c6730dbe127c0d5893c813b2c347208b7c80071b54340920f0005020e02b805102f101162938e09231a124c22d809c800701142c98117000608bc02b83e90741000e0418685062e000c33181108007000c04180d3022e0e047e58045024a1a9c04186d50d0a0c5c18e85270cc6164c36084551d3e0aac30b8ef30f6e4c6c32888ae824b1a3441987ff01a220ec3ad815908fa17a46548c9b231232aa08bc0030da1034e293912c8107164c0228b030006020c08b859301a61a8409285130a1e2a94449850108922b02092c47d083e3cc208bc1171dfe2ac208bc8fb10d6283a069cb5910d621e2041c0450b262c0c00180830702168c399883901a61cc42c7868c81a7000c4734083892612c401240038302000a012c7311185000e00184850cc61b5408b86850b2601140128317046e122c293882b1101009608a81190cc6009430286030105000e6db86d5022e000c3428593008a009418b82370cc6149c4158886804b0464117922103fa3a5410a85c48007198c36a8119022a120c02285930d0a18143018083022e0c5c30086030c0a04642c980d3006616340129075024a127c9578eab02de000a092c5c305f1009630186050232163401980251d564aba069c483022e034c7128fe881a7045408c86631d2a030467c8b39042a06546688e10810708bc91081f90d9e0fa4714819501260caa022c663008a1a9c22b885924960e5c009808316720f5c8c04083808a492c42c801308ae0e5c1418e9502d62132022c0450c9e15f433c8083200a3a5425883ab0702034c3cc81e315ee1a32069c4b101a617ac4a140d389620494068859f1f2a2d62041c52711a607340968381063a256c54188271fa9011629385930b5a11540698447008a069c8c081e1010607341c092211a5a22320f0c3970cc62ce436a41a78cc611542d6859301a601142228447010a1e8c4ba8e7305b212c401881090d9e09b433186550576164c30782f50d3a155a022c44507ca183c30c80f705ba069c3d1925f1ce64bac29884eb07c60dac21180450f620eb20d3c03f2016026c0fc850281a711541cb85930daa07840d380d3262207ec0b68502834f149c5168455072e164c36a81e1097a12c4331865516720aec161838f18ca) (ReplayFast.packedGroup 6 0x361a26fc57f015607ac8f9445b853e07a422d41bf837e402225ec307046d0d361a685230dd2164c4bf81f9102a13340d58619088e264c713839d070e3c2445890be869b0d34374851f0b26389c26986e9088e11646e6852b123e15bc988434d8dd2197c2c9831d009235bc29184bd088e026c1a687731226029a25ec59313ae0e7427541d183d60b3c66781d10f1d128e24389a0892721ac4bf448783d625fa242c5e90a2635a2241c7ff03d62b4a240c4c10976303a23ec5f109a6111c6e685550a563b2223cc3950e461f72239c5eb1ec2368a1bcced31f81051e32c8146820319bc08041dd8d4e0772081c379020505860d081608683031c1a0427f81c609fa224c50d1a0d0bce28d82f2886711cc012425f8cfe097a20fc6a10de90d6e260835a87d7117c25541478bc6051a1f3c31d0e5d0d06064834083ff015c0ff415790ce13ba050c6a70142055a1ebc5e30bc10f566738bdc86a3121c1ce423598f208dc294835084530c1c44141c78fae1f8c0e34167926e3c1a090ca5307d60f9c614816707d630b4090869107ce30a4334868710661f5c1148c0f00aa24545a9800b1e8e259c19980cb046a42244b7883f138108d60908c0f122a0e041c28c01205a3b52114cb5303c608a402a83b500b2173461642298c6a2b72090c055122a0fac616812103c60f7c1ea412182423f2c1f5800b00a904865a983eb185a294c1eb812107ce30a402a8add04520a7c71c8bf0845319a434388330f122b747d782bb10721d94114822d040601c44e082351a7a2fc211ac9c10cd21a1c41987891f5e0aec11a43e78b8e0152090c3eb185a0f5c02a8baf0cd61a1c4198789024230a42c383e707a904861f5812082cf059c5a943d787ae30b41f5c5cd00a90f5e262920f138104865a9816714a5015661383d7185a1b5409089c100aa21743484055984e2d4c02a83d7185a04844e081b917e223ec3468add106620f43ff876b1dbe078c77a8c2a824301546138b5307ae30b447d8add02423e34617412194a601546138b5307ae30b4262868d10661f5c1f585250ffe07ac4368889021218c42cf838102410fae6078025071218aa1ebc5cb184e2d4c02a8a5318520f5c292906907d510060f5829f1aca1f221f5c57f21e6333a1ebcc0f004a2034615405594a62d4c02a8baf184e0fe4600405580aa0f5c6168c2718020e1c5a98a5303d60fac90b830709fa12c44e083ab2552303a1f5cc010bd20e1c61781eb0b461b9c399869f0cb22fc437f84a10d4e0faa02ac3d7185a309c60083870bd22d4c48a86a50dbe100402a8bf114a60fae0f585a3100e1d743b482cf07d6354c4e043eb80e204341168c0f053e149c1f54401984e30045a98baf14a60fe61c385e903d63db405543d798022d4c61385e90865059e0b380131859059e6168baf02ce2b3456e4167985a2ebc102866b23b2403418f891502ce0f5a1f5ce1b15b90f9e0f18d9f16a50f8e3c480aa87af30b414c800b184d0f566e88058808b0c6c02243cf914e371a1bec607064e152c3fa434b83820d2c30785cd079d0d2e1be85cd03760d2a1bec5cd06fa0f3e3e5800a86fb002c304860706fa016446981b486fb002c3038609125206d21a9c5ed0df50d2e2d48335862e221a188c317110108ce1198f3685b71a0c3d042d384463d42154c7bb144228240f68a4284e32b045508b2f03ce2e72074c81501d109763b9813884b30ccc7a3902c84ab0ccc370861d066a39ba107c20d09f20adc222827a8403081401d41c788a20df20e1cf45044a44820d6c4df1e89064602c81e31579059e63c8313038600d20aec2b306320cb47fe923b0cfa0ccc0d181ad0b41046e32e8c6a82030a7c1908fb281ef172c4fb40e9933226a40f3898680c7166c392403b9306018c0cf90d902363f7c07b8df91bf63c4c01d83b92572437c0a8857525da183c906834321c603a44168f9302ba0f94200808b093e06341a8871b21c2040486a879b05a22e920aecdfb1bf2260c78992b921b20ee486f8063033e054407b8575241a20b47c992ed0c3218542d3834b04b103a606a8254811310c416d4063a572046c7ef8f130076059c81d80e902ba436c86c83710836018c03e80891306183c871819121c2066410788410e6e1cfc0e38e2d264e0f3c1d68e030bea1fbc06a80cf219e3e4c12e8fd68323022407b8df91bf609fc2018401105608047c980cf07ea05cc83c4167a076059c86e83e521b206447c982711e2509fe2b4925884e309c41dc90de84e3033c08d8fdf01d2057486d841b00fa022407b857524b243840cc82010fdd064681d816721ba37e46fd882e82cf0f940ae90db01ee0fac1f38f9321ae46b40b8907902ce035c78941678322046c7ef80e921b2057486d82a90e6e4a9c93d811702ce09c427490e1034635b421890e304f209fc867825d21990aa60c8811b1fbe022416b42018c32183c10042558c32433a0aed2b904aa057212ccf132122022486780b12411095612a90dd084e0fdc6c5411b9e26046c4c1857521be0ee486c4201a1c609e4867411ba572057412c82012392134408d42118b9e1864108415d82ba436212cd0d902ba08043b991c91bf237ec33a85a501f9080695c90d90916057686f83b91e25050e1278126811303dc6fd813b04aa4374789808921be267c0a1819f1fbe0f2c341815d038a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a0c09a872d0605039e0bf8089806e173a025c119063a490c34184550cc6012c04480e703b63fda073c1c50d0602d4181804b0d360bfc18e84550cc612ac24483570d81022605a804b0d36071418e86830cc600cc2c683eb09121b0404482ff0d0602d418e81a081130c7402580b50d361634019903e8097071418e82c31fb20b4427284eb0832012c02f808900660dac0bc817709aa03d43d680ef0e6e1b6c0e481cb0492139a044c6a70d4a1abc22a82f705f2475c01f81af011205b407342f98d06408217bc2370d0612bc35386490d06475c01f82ed06be1712161c68308aa122c255425f846e1bf401f41c5823200dc0e2825f05660c5a12fc31d0a49071609a831d248605fc01b80b508aa198c11b842b0b9d068681f8357060505fe293831d09b200de26484551f4202d4341817f0d5e192435386c503420e3c04d8701006d068622a86631ef62b2a0bfc31d0a4e385a096c31102d502d616080b5025a13242658801063a020c04b817900a60bda096c4550ff502d605a864d123d02d6326831d195a0c7405a80c125060d9c09640b58dde0b04016885d05861944326831d0cc60d940e2817f016a031409b81a303423ae417c825f0b15071635b885d05860c7422a843302c205c405ac1c51aee02d428143658d6e0b0442e831d08aa14ca161c2c305820c741b2812d0a6233e2299c17902fe05c4219453186ca1adc42e853121da0c5a298c02d0d6e0b0c32686830a620e3c323848b008114c635b836510ba3d5c18b452582fe09ba282cd9104dd10ce12892fb1fc50c46219835301c610cc1a981bd0d4a198419a85a526820ccc21986470b9a259c46d84db06210b4e16981ac866b173419984330a0a0d4c4b381bd11b60cd2282c43301c60d4a281ceb904d510ce49291e9122210cc28185c70b9a252c01292b70a0a1a4448e890b1d7a1a342f38833038e22fa282c94b004a4adc35290031e62233c47545038b9a24a2219d2b70b9a171c219891d1252249448386691eb5123e3568769059e296c0f38ae481bf186406f44158afe18b2185c29913e50a0e6bc8d7b0d8109362478da2841b3f4c70540a180c21eaa022cf4d0dd6485c2e68505082a0a0c1ce824d0a0602840e083bb008a186411c851d06160834256451f857a19c43c98dc105ce113c230c11d09550c2e90b8f4d049a148c28e8675061606cc09c8461094a08361aa81bd04fe418493f820c8a2b49fc92c87708a0b19d47a6830b242e2b3a022c31b0cbe369c70d8505073a39ac022450590560eea20ac6eb0cbe3e4406191b51e9a485c320830b126a1052281c3551e991406471898b077e0ee4874429b8bfe0a6a27ccb9f268513be32c898c894f115c70083ff0a09124e37185410c71123619380cb0bee0a2c30e4143844e050a146c28d13f1121e4b08f3e88fb1a6429d87cb0c1e36ea231c2211e110e4630884f905160272156c6df016a0e4415686090c3a158c92c43ab87120eaa22cc6ad101e10fe3b48a9086ff3bd45ac4363887a328c66a8cf10a6633d21a4cd4b1e650a9614f8071045a1d8c98141bf894e27141b189bb06fe10fc0df89cb0cda0d2425882a5024214a422c89bf0a5a1b2442a885b0eb6156421a8463138615544e344638b9a064222cc363137614a44e2843f037e272c33681910d4e386c4d0898f0cba11744e385e7136a1234295874709fe0f1c6c4443f86920a940c884c900490dfe4e281bf139617c44e34363938a0d2425882a502420644289843b0b9a270c1b18dc7078e20142498349032213244de82a5024206fc4e58eaf26c226fa1a4c1910b9627142e689c3134225fc0f582a502420d2435580250a1638d44df88071c121da421f4349912a271a152c4ef0692064426681910dd2197c152434989de0d244e3837f137a2034243437f934213bc1a489c70a42064437481bf13961a7c26984591386178c1bf834c869326fc4e3852103221ba40df89cb0a1a26f42698459138611f41a4445988b214841ca886908c625a43258189143d0d361a6819089df26ec4e38487037e272c0c883871312034428a850f0ffa26f44df919d0e56115c0f28348837f06fc09084ef0aee26f2277c1bf02420d2c4e18dd7137e143440689c6837f271c25381bf1389129e2e5819089271d6c29591ee837f06fc4df850b032217340c886df1386124c4dd8803050626f20dfc1910d4a21d428e8f75063e386c4c790630b9a25fc4dc81bf1385124e0c889db131e39ec4d043dd9fda0f721a4c5cb138906461a489c30322002a243c34b138511e639481090f32078c54b43498692178c4e343499392124c4d04191939226840c889c3090e0d22207c5231a390d4e4b38f47081d0d2647d8ac5131e3e344dd4191939226840c8834900b2078c41a91f920310d2641a868d096231b425c89bc832327241a4819105ea004a0c8c349135626840c889c8869327244d08353137e375c09084791376016428981e309de263c2f684a71b0a04242588e09069113be330831d0dc235ba23cc47909de263a23cc353137e271c42885451f62146c6eb89c90cae21d42f386fb004a0e5423c854702ee0ccc4be43539392195c351834b0242142c1a984ef131e1bec2f389c689df1a9446743539392171c4e286690d1220cc3eb834b0242142c37086a30d4a195c4dd8353131e0d2c48f89bd0692) (ReplayFast.packedGroup 6 0x22ba03ac0c70d1a12c403a840e80ef031c03b811501e6063409a40f3818e05a403b8903053203cc6e4810512f105a608a80c7120605a403b8903018e37240c6817f020a23c20c6c0c700ee372408a890312e2041671e810482ff07ac0f680c700ee372448188b502ba222a08ac077022a031a0bbc95f0f6a25520b4c29900ee04d647e866b0d12031a08ac5c7020b36fc48d4077920601dc4199257122e35f449140778cc220cc3f1807900fa0414377834b024201dc0ae8115125901de468877500ee01ec45e889703ce095c2f38922820b041433087e300f201f449686ef0696048408ac4f10186243a082c789020a22f446888f31efe225a082c6e50fc601e403e853700ce24243da890e81e73bd470f8d7c819319644c840c7924e04540b48903018e22f403b807b11a2225c14f81e704a64c0a063c0f3018e01f403b84651ac20c740ba8e16818f041403b80f300f603243cb8d4f11320c7481880c6820b032444c88a31b8a04146d6817701923714079807900ee3e247c58f850d8e24b2082c899113903260d1889901e605fc82486750cbe01f403b807b1ac23e6c23292311cba041401786550192154436f8f82819301dc03e807b1f3603242188d9b026a246a0bfc9db0aa210b42149296826b351c10d8f9681e704d426a80f30a3a386a079c0f30dbe04d426a809b02fe247c0128909121e01e403e86a30f6a1d5c32c8709120905fe2e6891681e724b418e871908ea04d426a86e7123e009404d812101e605fc49c89490cb6210c2f485cd12b105fe4828eaf121103ce48787e100f201f4278892c818f069432f8675203612bc1ed80c701e504d60be813482d3148c0b48135826a386a0bbc89d126648c209ac07d00ee01ec35384d502ee353c09a8d6082ef135420486a7013605dc3968241007e0324755417789aa492403e807b1b2e38749a28ee51c4505a603b807b02d21354955864482d304540b488d5116e01dc1a588e50b96246c2bf8767112105a689a81bb10e605dc45e834b02d105de48485231cd105a603b807b021a1ddc48b413592660772098c4cd008904560e081150242249c27e890f026201142648908826301e403e807b0f6a1f9c3a38131063604d446b852910122d643528d7d11e223943f885c9123504d602284b100fa01e41c2885e826301f403c87b50fca1f643698872822b0454493411989fa268208ac31b0dd6197c6b740e78992011205cc0b911f62d7433386891062467441992570bd61a7c6d98f7701ce0484285800316a22d5c22b81e516b1039e01280b90bd623ec3a68b5c817323ec09080e70d1a20cc41e87ff24ae1dac08a8509004a142c05c86d516b20dfc068838102320f1c47484f7048a17bc54083448233198c094826116a102e605c8b4a822b17ac0738f310d422d62073c1210986268425a920f169d02e614c812111f62d6435080b90d1a20cc1f98537004902e625884c313420c1409840a583661c2a040c66309b613b472a4015806e0c7422a8527241e020405288e7017219fc041801504a212ba041c527063a020c26c80810a4e0c7405281b3017219fc0c680930136483c22a82d911ce3f2c01b8783094e04e428a90208173483c0418037062602e411b8f6481733f2c22a80a505b20204293831d031a026c05c8f810702239c0418037002630ec7aa817f0c3e039a052c115063a149c90780a501063f2c01b86631eca0c540098339173e44fc79b83c1105644f208ac0a51f9600dc08a8f65067104560528f650916483c0418fcb006e0c540098b9f01df44dc79b83b322710296041920f1f9600dc22a80a5098e122c077831500262e7c0fb40ef8d4e192432083d9007e0f8451e81b3079605a2052c6a70c8224d401f88190672212c25481c1035d020e9078527006e115426486751ae643b2040c083022a483c01b80a501020c3411b8617123d02060418177063a09bc08c81150102016c67c826b014a00dc72680ef0dce149c26c83e881df247c0ee803e810703bc0418031014b3384052408388aa0b6429390ed063a04d404184d90741020e22a82d9063a007c041413581de0acc22a839701360ed436e40ef806e3f2c0778527241e239c18e817f026a026c4d980eb0e864b220bfc52721da0c7426c41358a4e483c22a82d911ce0c741d081351df626cc24b40ef8a4e43b4009920f062a239c63292d101d61ef40ce833f09f1039e2378362816b132c18084e081130c744b3850480b74ca4137404b91660804480403782fe0224293804b0cc61a0c01b845503aa05fc77d81fc809700dc0bf868308aa1924358804b145e03bc4318494809700dc22a86b102fe08dc025886305da20a424a404b806e483c22a86b1016a05fc02d803100661a9c32486a50d060c742e286110526355c13588e7092a0ffc3d9804a80b71154324866301ce03bc73e805b098e2b2c11b40ef8d4e19243418237145e0bb4178907081cf1ac4324868308aa3f6424a805b10c628ba02dc6a70d4a1a0c0ca8e7d035e213c025c25f204100de907804b02fe00dc18e845500b61ac424a894f056609bc1ff87b880b7039c05a84550cc6396c18e804b02fe016c424826701de04d67f082d881df0c7430b885280b70c7492180e7016a1a6c2e084550cc63a7c0778fc9026a0a1c396868306060bec09b805a826b0c7404b826e81df)) (q (ReplayFast.packedGroup 6 0x15dc05f41b183d640746b441858daa009417240bf80fa061405f831083473f9c3814185830a0c74942812c83170c749288bc4825b0ccc18e812c830b195c05f8025003220cc082815d0e06061456f81878bc62b8a0c2c0bf0172179c619415d9d4602e47f341579332179c4fe412d86a6259c7a382b5034502fe03e8019106602fc199867b059a0d2c18e9285036902fe6eb86570de6234c05f893f0ad61c0a083c8d31bae35b4105844280fb00a4009405986ba1aa426f402b836201f47818f9e805300ac0b68028805700a417a802900b2490483140298dca0cc401481bd020e00aa014c0290382041c37281b902ba19ec0c28341065e04b4065815703e9061621a85d50a560054012812102fb47c43464157865e0d0493b82b104f500a60e081070dca00a40dc815d0cf617542958015004a156c0904029820e3aa40de81b9065e0c6c0ab8fa304f635b442380150051055e0de80bd02ad057600a830a82af0c9c3b8412d86364a12083c15d0a6e06e421c832d06361b9432985290052055a04bc6e50bee0adc13d40938a8a19ec37285d5118a147404b92a30125025e2178d44812706f413d4067a5a20c8a025c16b02da012c2d4834b00ce0cd4009406782d61b841da85cd0272019c61f834b024228946048c171846179422884b31bf902265a482051469012e1da804b069604b2025c5cd02da0c3c1a585c7009646ec68c821f080e2d0c2b0404b809601642e685c70696024c01d83d5012e22cc18e800b04de1b84308881d0111025e01d8c3b040a08445e3843b090d024e2e6831d030e1362025c1850b8e173402c8c3b03e608740b685ab0b120c3c025864306960c74005809309b2025c370817d031633e408383270be649642a6848c830b07cc599416d82d63f3c83141399f96014a099c6a312ed046e2bf867107c61e54405920320be24aa079c3330cfa032c5e28ffd00d502d61a586e106221d7a029c0b512ce1c1c34a8b2506960c4400980b50b9a3edc7aa8cdd00a6240446688ef023622ca029c67b08aa0d2c18880530b9a03cc099920f1ae504ce245851681e711548c6834b06222c941878013016a19ec35284550cc2171c30680530dc2132c0c88139093e03cc2ea8133104104e64ee80eb23f631ec0588ccc81e7127c832813880a7115433d86a50cc2075415080530f3a0b6205ac6a50dc2214c1ca834b0622259c1b98c6d016a0abc0c489a280a7014c35284f28143006441986570e061d342af4019803207040504019838a0284376868d09621a243328685038e006429084471b9a0a041e98f01067a14e46b68605042e18743d080f302da18fc0c28cae803307340e28dc9038e028434684b10032000c76384b91916332c1c38ecc839b0714050834b0d1a372426281bb13fd071e0e280a106961a243348dc919de1a24334868d1b9249b425c88fb199200dc59a41c581420d2c34684b10d1219a431086231bae470c29d8577099e373482084c51406275c6538fd48143466c090406589660194317407580ea02820cbc075032d069e03a8c4c815b01d405641a580ea0992002c0750009067603a86d882df01d43bc401780ea005a08ac075248d03de1a585ce811b023410d4035822a03dc01a86df0ce60ae4035829a822b03dc01a8593022a2d8c55a81f9112606745154115834a15fc07b8035112604542f5816f20d60af45dd8e15147d05be0d384b10f9a0c2401a8893022a164c0fc80f708fa2fbc0e2829f02de10020e2c98509822a1a0d3c035112604542c981f901ee395c5f7829f14a1045601a8115034e1a640e29239132d071634c80351426224c2c981f900e23c1a0d3c035034e284c449859303f21f341848997035301c478741a789621f341848997098211f458b4115806a284c449859303f206942bf85cb13ee2b241f182010ce20454102880b0d3216f41dc9096834b172c5c480f7006a164c6308b1b03da07e4545819d853e428c34c81a6832b32e429740f78ce6172c01a88930b2607e417e89f7032a25041ac80b1142628ac5458473147d00d64ed803481bf1a644434035806a11f406f4035833a1a942c98967063a4a1470b82ad11b600d2059cbd5171900d63618593063a4a147e58967034a02cc7a3803501ed06962c992850dbe19cc2468d9103470f9c0498f7881c7068c07181a0834719cc23e82aa8343113492c8864833b259c0bb87bc81bf1b7c339865f0f9a06743078dc50aca10a4226831d0932077c06f419d8b264d441ce8886832b1a6402240f7984a19cc0bf802509621b7c07b8b79181e2f2462885fd0f1202ac53d40f78712009407b818d93122d6207bc0f707120094612867302fe12c443783ab0fbe07ac3b488f7147d03de612867302fe26c42e5869901ee27bc100897e82ff01141744177899a14ec19541698976419a032c3890c521aa4032416391260eaa09ac4bb075500ae0158034822b08141f181eb0455031e08681cc80fb06c4689824b214501ee3e6847105de3dd203cc429035101de0e381630fe6366203ac923022a031c6be8817106a1df434680d109620e0403a8db700f501d606381151afa205c3be80d1070201dc1a18013106a1a342588dc910361d5c03c807d00ea3f646f4817680f701f403d80250e4d045608a89172066031a08ac917018e01dc1a18013020b0d2c18840f39196) (q (ReplayFast.packedGroup 6 0x284c26081a8811f015c04781bf001a2c64291889303f2284c03884cd1e1e12ec58485b71639023e0df800d063a148c26680151c2e16cc25d8c0c80eb003461280350099015e2e6800c809b0134006cc23001a309405f8139183a00346118c25017e3f2c09c80750aee015a03ac00d1846309405f8fcb11f62b6a006cc2300ea00340094079811e368a006cc23013203146118adb016e01e460e8121076a0f1400640b7818a308c33380191066495c3ff8adb07ae1a7c00a80b6818b031456d8c23013302647bb8b5081331b0c04c40c5802a001458a80490096031460e80251846006441987d70f121ffc333869f16a2048460684791aaa12d407d86330b2d03160258c23003220cc34f8c1d016f2d445ff836d181901d605b80750b5a12fa03ac0c5184602dc14c801910661ffc0148c250d3e01d411781e31dea335c649800306da32d203ac075184602dc14c80191066495c3ff8029184a199c1eb8c20818b01d461180b70532006441992570ffe00a461286671712000c5bc81b9134221f45b683d716b101d661180b7053200a4612801910661ffc2c988931dea01d41bf40b7984600a404cc00b183902462f4869f101e10fc064408f86421e2a043c5cd18bd02062e68bd280f30d2c60e4075963a3ddc6694057956a02e45c3404d8b9a307201ec1eb075500e60f480b6801b1d342f28afd0096323a002c03d000a00341dc83bf078200e42238e84807b001400683b9096218dc31e84ab029e198c32f84ed1b02052c725400d800a0034688804d029e342c0a58d26801b04744a68005800a349c0028d3f1a66003469783af03fa34ea006c1f30cc2198c1ce800500ae00f453b8099001a14ac33086bd0d6a197c3318d1704de073c05180bf0b8609c497b8667004a259455240578b5a1984331839d0132348c00686b50806014438b861d1a760e8c69b84310c0a170c06c841307d2346c68b81a5031e35b201ec6630cc20e741f2800514ee341404c8d230d7a345c137804304ea09cc68d81d71a3d0016006852b0cc2197c3318005073a01d401c83bd076621ec7428565004a05f419d40398cc2198c1ce800d04fe085a002c00500ea00e41de83b31d0a07f4725403980ea198c33086bb0e6a003404c865f042e38ac73885650896035430784db1cfe127c09d8279084636841fa8dbd00f200e411382251bc237fc147815480730264715860f1cfe09e41f280391bc2010c0b88d588073183c09d800d0072356404d8cfe80730f9435d86610d6a021c093840d0486024427d8cbf07e100161f2800d0132198432f8663000a3a2471780390aca100c26d8d5b027600f40938243049e36e46f1403d813238bc11380571bc500e601c86631d0a47540fa40398ace0032002c6610cc61aec39a800d076e02042b386630cc21aec39a83b701020f9400680990cbe136c24f813b007238dc6d480051d260ddc38b8ec11ac6050c6f54005876e026471b86b50c3a04ec33086630d761cd41e3841b081607cc2e1803d1c0e063c002403d801a10c43028095019500e6225800d0cbe198c33086bb0e6a0edc040863b0c6e183c01c8cdf0a9e0a545c240398c1e100c06783f7001a10a432f866309b604ec24f83b70cc21dcc29580390aa206bc4f080c5031e00f40478663004a026433086bd0cbe015c137823d113e028c5528ee104e1023e1b8841b0cc2197c0478116807b02647198e9d1b4a370c13c842307e900e620180cf07ee197c33184db02760f9404c84dd01f238cc6af803901161c7c38a803d00ae379a07cc6610cbe106c1b888a5011e1f0a040c3e5001a026431b863d1d4238ec22383f70806035474b8d6700720204255876d09ba0a1445240818c1e00342148637012e09640ad400d8c6e18f400684a480eb0b541df83b91ce1003603a81fd001901d600680750246198432f8663029202042238575073a03e472a41498d761af435a814902a22da414140f9877e391a03ac123001a197c3318075009a34fc2ba84da811f4afc2df83ac809b026469186bd0cbe198c0a78d0b01f2013473b8d0504de345c127899c80eb349c0a9814b167500360068d27001a34cc69d8075075e34ba03ac20b001a34fc1088d1102a634ec6a1841701b2198432f866309b60e743b9855307ca1bf4220808f1a561f3c68d819b00e9003604c86610c6e197c331863d00ba2a3c091822b001a0edc1de8217073a1dcc1f284a503ee3a3471784db0dfa105c2a98e61034e1102006ce851d4a108472880991c6e2a3c330865f0cc60ecc73a8773011e1bf47038e67044a09d40cd85bf001908ae09186370c7a12940a981f6834f1f3c13b81a6842f39c473a83b71a5d084608e812281b3026454780d91a45082e2588a0c839f073c1058d17044a373a105c2270ff1073e04c8d231baa088c6fa41558132198435e81cf02a907f632f86630aea474a067c09901aa033c6a841559de607e202bc0570132198435e866303f20fa46a683a50806016a04cc09906c218647288e4b076e349a04cc1fd02aa026432f830f0cc2198c0fc8dd90146044415480bf23ca09c41908e4283fb18dc31f865f03fa0a2c14487a083fb05548fd41f79ca207d61db8e4a83e7198432f85ce80ef14b403b41e58bd623820eec699046d07563368205057a0c843d241cd86421faa0e3c4e50b4d07167068c0e836b) (ReplayFast.packedGroup 6 0x15436a80191066495c05c86ab0b02000c026873103c61ffc74080d080ab013405c86ab00aa1cc205cc04d0daa006441980030172005402a8c1507122bba05cc6d5003204fc419405583d62962026c6d5003220cc92b87ff00062d641bf85e30b02138a008c4ff0019000e008818700aa0044001849d0daa006441880f524ae1ffc32b8703004a2b9c57188bb155a2b6433380d11dea0db420f838107060e3456b82bf0bae1fda008c0f51aca1ffc5ac88ff1445000e3428003002203dc05c4011800603d43ff804d030e3f6c008404d80aa000c36a80191062467441a80f50cae061c08a804d0019045622b849d24ae195c3818ae715c60f4457040558daa006441a80f50ffe164c32b80bf0a4e015495b924b001a045458187031ed623646b288c0822b01fc01688d312d202e41c080d11191015636a8333017e006441a80f50ffe164c32b81150de602e402a8ae30bc603440998381001a045e29380f908ae3804502818912f900460688010822b1b5400c883501ea046c2c98b030cae04541cc811682372b5c6b28b4c822b164c05c815d024224bc56b40f59066006436a40a784fe221a03dc07b02ee048203dc4b1008a12cc5f685cd1822172c0bb80a7090200940fc86df00f6354c07a8f0d161e046c56340f58bd60a7c1f687610f4e00e44c087c080f701142e68c110b96086433982e9132a279c03d84370bd600343be8132814f2a9425988dd182101862688fcb13b6038c49d405b80b60c6c1598267263609bc709824305ba08dc273806104ea4ba4353834306aa05c401f80f51d564124975895d0822045202dc2370d4e05b41aa803f00b631f41ff888e80b70d8418d803f0d621a9c02d826b1266355c05341278dde015a091d14d228e13a483e41198232048c0938245217a0ee485f4127a2120ee44fd412382320efc1d989fb048a430a08cc1230232091479483b11e4d048e78482451e49046678583b11e1d03c628088ab01e2098c45883b108c5045e6eb800c800b001411f4113800a2092007c005001d030e00280c281fb00140ef40f9800a04a2073c0051add036600286f08093001402440cf800a1dea064c0050f7d031600291b68133001472f4087800a03f2040c00512a501d600281da80c700144154057800a1b02026c1330241008600f80210b2100f6002868305d6195200bc209002d00d6009803d006a06e402b8299005201345f289ff208a331a026c29920821a7c333804d02ae3c640e08024809b199c14c90410052013441d875b00c6003447681c10389018e002815880af070414c803503722164006896d0052013441d875b106a195c09081331c1a2cbc2f38cf2809b36bc5cd4035853200d40148c36806b070414c8685009a015c189896d002a36bc418919d0d0a0e7426d914b006a0cea02bc1c1241e1a4400281c11b5e20c48ce88330fae013414c86ef006a030c64c8c0f1be60032026c1b9000a1a141898234807b0a645aa4035800a0c6c37782b306d235bc006c00d009a2fba006c03d00ae003402284c9004a018c01a85cd00ea32c40408b87070a0af40b44075801a0114264803d07ca17341ce838700ea07e44498699215d01d601e8387001a011426483e50b9a0e7403a843b0cea12c401a84eb12a21a644428c79068215c203ac0570241018e043807500c625fa043c00d006a13f44d84075801a1734031803d13420fe44f6406389fa003202bc131001900f602b803d001a01140ee8f90807b31fc00685cd191e2db402284b109fa276401e8a6e80af039c0064035801a173403a800d00ae12f41838f91006a2e1c5b68a2b1b8e20143a4808716f215b408c835b024100d60068057097a3e4460e8a5117fe00d40f585e91f02026460688710942018a04cc00d00ae294402284b1007a13f40df408780ae327c0064075801a172c60f4057809a2d8c0068a630132273c02b8c5d098201d40438bec80eb013404c89cf00ae31742608b63126200342938fa1002a43b4264838115da04242d98ff102f6317a02bc005001a03142698057009a2d8c4988fa108aa0054473838115da04247f88c5f136e3b3c1ef807507261c4c56540c5801a01345318099139e2d8c5f684bb010f00f40434057809a003402b856d18b9015e0268099139e298c5b1800d0982015c62f803d19d62fb204ccd0d0019023e0908025096611da03ac39307360302026cb51011e01d4006804d006a309444980b6811f023c2848098811f01340068035184a01d4062808f0bd2026429481d514dd023e02685e9001a00d4612807506420b441a1808f0a52172c64840c58d3e19740e64099801a013401a8c2500ea0c841688343011f386c19c814c80eb003403a8d0d175901d602681bf0132023c03a869f0cba07942f580c514a2149c0f685eb260641643d440c58aa61a7c012904b14f502660268121001a172c0df808f03da02640628135196610dc53d40c5900e1da457d82ce8133023c0f68099100e1da409540999fca0032047c1bf011e026400a804d018a303c5438481007903160648099002a003418e80750d3e06fc52884c1090a16cc01e80c48193294400684b1037e023c04c8015004a0c7403a869f112a00f42428b15018b40c463f40b7857a0c84089409980ae2c640df800d013212c42648163161102660478b1700ae06fc58c889303f2)))) (q (q (ReplayFast.packedGroup 6 0x1f4052401d8b9a00ac18e9285003a08a4002401d80563f2c35286e1018a00743a2831d01ce00345f684511c36142400d8019000a008c5b38b5f079e023a011c0231d6e18ac6a989d080471f6c3998bf506f62faa00ec02b1f962fb437085cd0d4a386c4d780c50ce600645b28c67004612cc1c2843b110a038c00e89d2805700642e6800505fa00ac5f98121169604443668e35100e1da4402875317ee0b243198eb717da149c2db402b80362fd2011c0fb0b9a312a010c8070ed206c200ec1fb17e5001624880230ce61b84002817f003a1264503881e803b008c3398491000a05fc06984af003a1a6467e8886803b008c01886730b9a006c35280cf0ee60e8c00f82c500420202002c0230ce61b842688d490bb2008c339801b09a202cc24885cd0dc2207c03080a908be113c0fc852b005627dc0188005001a1a8c00c805307460144035806304262ca41e081f9043200941098b290772007455284b316221572029c44f01e20d2408c80628063124401186730992115427a82e8805712441c88022800b008c01586950ce61a9400283dc8057008c2e6851b006200ac22580230dc208c4029875e80d701ec45540639422286c50a85df142d014e339837d041d00ae37080c30046281c03180230b9a1b8403581f90ce61874304851b145a014c68784dd0196054440f80cd1daa02544d684fb11b605fc1868d8d2686408c4f286130056059c0c9804702ca4c22035c51b145a008c3398d0f051a184404b809c80c73e34031801900a6008c3398d0f034208e4072890d015e062a031cfcb004617341ce805581be0eea029c0230ce61b8422e80fc805b0af4050402380361b84011874b1d223502011c0231f1a00b2011c02d0036050c0298089004600ea029c029009a19ec016801b0286014c02a82010047008c18740538036050c2c280a10036050c37086711efe1e343c3873b0f26480c18f9287125500b605d8019024200b40258053013600a439c800d005a024c05a402d800600b4026803583d603e2016c0030bd2006c0a18f6101f2000c02680ab0141007684f8f8f048e429a00dc6e100360074300861c803b007413f852e803718043708af912ce006c2e385cb087a000c00e801902621a7400686a3053a0c7c0ca8d911f3a04d405191df070e054a00dc01d0032006c0168085015e02f422691e9001a172c2e38129005204ac00183a108763a3a00ec6e10d4a031400e4031a4961cd200ec69d006a0a2c01886010dc200741a7806b1afe2be464a403580621a740ca860100321b84352861d088a112c2e585c71cca000c01486a10bc6160401a885304d6009405189d4806b1b8430085cb0b8e000c0ca861d0052160435080190d7e00d481681290e6a488407a924b04d20034060850b0c5900d637086010b960ccc34e832f061e0a540ca861d088a112c73285c700620c740fc802b016200d2018c69d032a180437086a500fe171c2e5800301ba095430e902d080a0fec031832f052a0a441878029065200c41518eb1063a00d206ec07f0d3a14bc14580dd0a9d00660838177017605dc6eb800d00520f240bb80290696000c3e580190bde231a00cc0290b26375c3e58577001a17bc00c8107027e3c8408a81ed022d041e3e586090cf6259c249810682a746e407d415186720cdc37086090c39020e0e081b90dde0c6404184ed09b616cc02b819102da03144d7813f1ea6053e038804c8007000c61a4089800602220a5c0031dcd0526001848e8287000c61d40a38006028a09fc00310f504e60019028826b000c76d413380062e7a098c0031ea904ae00189448253000c4b5411b80062fe208bc003160904560018b7481f7000c62740f980062d6a07bc003170103d600188b28183000c46640bf8006310a05dc003181102e60018ae48143000c5db409b8006305a03ec003125101560018ad0809b000c52d403580062872018c003146900a60018c3e80470c6c00ec52901f100663528048802700bc00e80310175000e014816b0006008c01a80130032012434287e88033013400c40138382000e0908035003220cc009809b03c601f40018035003220cc3c48b55059218cc07d805480fb000c32b807c813700d400c88330006195c03e803500260c740148685013634b443081792636074c16082da80fb01f46198c030bca068a03ec003208d015600a8c108027000c32b8055004a02840098019106601f40d140a180aa009400180290dde030c05c807d014102e600180291fd601f40c24055806a000c32b8019106a048402a8859001a01f4099405580aa006203ec45318650156011804d800602e456f4029805206d40904029817e3f2c014804d00460154366807d003220f43b58685068e0c7c7e64055817e015403e83330dc200644199257106a19f400186570266068c006895708ae28141798117072e032c1c780c1012a3fcc80783c70afa03d459585db0bde0a6c12a40f580fa006401480b9800616c45f940558aa601f400c88330006195c58190470345013602980be8047000c52a80230d0a04e40054023817e40ca001c023002a000a011c6d50006015434280230fd20122011c0bf004a013405c874d004621ac54285dd14f1008e05f80228173178c2f4804d180d0156026822f03c6006441987ff009a0dfc57783890ffe3bd48438aee809b) (q (ReplayFast.packedGroup 6 0x1fe0078ecb169501ee23381bb004901ae18e903e80cb13440014041800648e40019237269e000c00a8e530d26010406282968083000c02081ff2166173407440459eb23634001868f0b4a021a020c003008a31ec0c080410306394c3498056808b000c00a856d008a12048b140458006003c0cf813b0ada03ac9688d6d1f5635dc88d8015004a19d479f806900da01c4729849b269e0e043498019073a0f94062808b0226032438f871b2166019488087550df2072c727898903e1003e00180450d32003a033c5cb0005016e1c481d0809b15b40014021a16242bc1d98f06801f000c00782371f21003e00185cd002a1bac1ce804d00b606cc0de80a7046e01ac0fc8099056631e40108175108e003c44382911f7228a4033812280d70e7485780671e0d016e00185cd000a01340f1805b04e200541ce86eb0382029c552823700d614b403f406b873a45347a1806780e2340202dc0030dd6016c03d404d8006173400a839d06361bac026806712fe392403590af01d201ee04c886080d7000c2e585cd0dd607e43878f3905663bc2026c4fd0005012e2968030806b000c33a852b095d00b608680c70e8100a691b8002801701c41164003802a026c07c800b021a064407c807b000600a4182802d000a04e401280ff0106023c37d91f9013a0b22007c31b001d002e00580f8801f00ac0288126801700140148083027201ec01280ff011e0522001c0050052020c001800b03f1000e01a8025009a01ac007804b00050136026806b8052020c04e404d80523774026831b0a52049a026cddb006a009400780290106023c05d809b00d602e201ac04d00520d2c01a8ddd01b101ee0e0802880d7000c0a5807a80c30afc056404b81ee023c80183ee805303e40258029004a01ac07f8005011e04e404d812101721ab43b484b3000a04e46f286331f5e0132025c029004a01ac0478005027201340258003006a0182014c09b01f20d2c001806b000a023c040878d0e6602fc01491730171020608d834b000601ac002808f017e00a405c81ed01020b2440383a680530d2c34f8003009200a401585810a1a025c40740818ed60202035c11b013603e4050806b01760e2c049406b876a01aa050c0ff011e028404e8019000604840dd8191021a0b3c8398028814302e400281391136064428887030ec2027465088f501420aec026829f1df20c7c80b82032071027600c80a2812f07ac0264095840a0b8a049c04b0005023e00780030bc600a2044c015004901fe18d805100ad01f61c284b305bd018e1db89a7200100f60318a29076e455c83f84e922a100de01b8f39076e451201bc3af077a3cea00dc2bd0cde1e9200ac015007a07e401b803d00360054907800500fa4a3418a81330672028c856407d81461392020d05722c6050479f403d801e00de264801b0cea05fc22a84f48037006c2e6800f0037149c00d891900362d5401b801b007a07e402084e4807b01fc01e86e710a6389a01ec45500fa01fc26486b90d8a00f474a807f099200dc00d807d02121a0c22a80051866010425282cf0a561e1c8ce8c371d6a30c2020cadf03ce295200dc01b0b022d6400d807d021201fc01b857f0b023d5c1c08ff10b962cc200dc07f1eae0e0403e8109006e006c6678ff11415006e03f86831eae132401b801b241e01f41c0810908aa04844d084c10956047455c8599028a201200dc07f09921a0c2b6804100fe132403e8f570a7a1ba40228dcd088e060400d8e170a7220a203fc07f241e064401b80a303f20c5c0a78f0680ff0c6c01b80a303f21394093407da1da000c03e85eb08aa00dc03f80f903da439c3d4811b01034c0c026407f8dde028c0fc81c680fb43b401b80b880f70e2c030406380c6456a035c3890005019e4eb851880cb3eac88d824f2165018e8b284e92105018632c8458806b00d40014055884e3d72029c4dd24610036283800c80a31474006403188ba0032015c6a70019009e0758066804719c4901402192a2020a00ec6a5144d006e002833c803300140b5400f8016001601580050042008c2e6801d068600643708b030a52003c12c87350cee3fa2007c6a5004600ac2e68021160640c455c800503f219cc00e834300321b840318aa5001e174c18480e903f62c4496880990302382464a400f8046001402a83330ce6173400d86a50062003c013801f020500c6011802b0b9a00640fc8063154a008400e86e100622ae433980e903f61324588403180461a6401585cd00422c0c2948a2d000a04bc0db80f28057008c2e6831d250a04b40024021800a0064090801d0056008c33985cd00360064370803103f2008433b81bf0982014c02885130a164a7c0308a0b144629340f6825900c706ac34c816680c3007401185cd005600c437080190036008433b81bf00a601845568e1516ad0186011802b003a00c43708019003617340108677037e19cc260805300a2142c00684570a4e07ac87387a91b060d1a029cadf14aa2d540f382a480a301440298b571c2a288a029cd650bf9014642283ed0bf900860128b4f1822304c56c8a4f004210da018c0230b9a006c37086a5063a031470d8fcb0e3214245fe8c1118261654006402b8046006400e85cd08ce009409080650dc22d5433981fb1aa606fa011c01b000a04142e7401d803a046c00283331ffa) (ReplayFast.packedGroup 6 0x1cec8ce859f0b7216ec0f783a908fe0184365402f8046001c1c4807b1312291a011c0030712008c000802f0d3e093433882bd0afe197401b87ff26960344228802b143500de000802f0ce20af442a88df006e051c0534037817a004c2278df1094900be241880b1bdd008e1c4857f000a29740f58022804f0e2423d802708fd000e511801916aa00145ae801500ce023c0018007134201c4017803915662dfc01b8436807300bc0018007134201c40478389155a251c01bc3cd007100be00a802f006e2d3a017c015169e14340154003800a00bc01d807f000500ee00a85930036023c033803b11be215442b87ff0f2237bc5bf838901a22d6201dc015168200de1c4818c805f00542c9801b00ce00bc012803b011e040446f8037157500ee5558081168d00be0dd8010805700ac01740378e2237ba00bc1c9002d006e033801b000230c200dc00114ae00dc000801b0076178c05c801b006e00ec2f1803516b100ee32c869f00760c843f580038d861424056814d000500ee0008086806f000400d8033006e02a415e8001102602e201bc001006a2aec634839f0f4d00d60f580b6806728c40518079143100a60338be0803700040338bb2800317c4000801b1769008600a8a4e803f001c0df401b8be2296400a8007037e00645ac8c33182a15fc1c4810d199d000600d8001011d006e0008a23040a0c8400d82e1023a004c5ca84ac80370c8400f40018cda1a7c32e82bd000215fc00980bd00360c8400f8543023a1f441a3852b0f4e4d2c22784a88037000400d80590125006e01080bd002600042bf869f006616d428f87fd0f0e006c1bd82bd004e15fc2c98eed0b3e00a42348fc08067113c05e80130afe0af433680330b7a2044386846105cd00ce1028092805311fc08481e301961e6405740278d5611b4235820d0595008e64b8d9e803700541c480b280031b0c000801b0032090c15e82d1019602d416487870f260364011401b80320c8400082bd17a22952000c001040a006c004c0190119000600080190169000615e85fb0cda0c84013805f0002002404f874f0d161dfc0f887a90eaa1e041a24027817a0c8415e865d0bf217ec336869f003e47b42a185af040e16d408e87d10a5606641a387a70f521e249a587850596367c22780ed008e07c4254875109624a4c0b7819d05ae01b41b783c2803f1dfc3d4834680370c8400d40078182001a009c0a1000d00460528007800a0134003400f9fe2003608681be800f019c0038011110d001e00f8013003202ec003802900ca00547ac839d14ee258c11b83e51e0e0034007809901ba032410d823b1d763cac0588f3704fa010a006c01500320e7453b8798800f00a40328015000e01c40088041076e00644438a7712c642c411180e900d600ea003c02900ca001c034897e800f001c1db80110081001e014800d093e004400f9053000e00a403282d10082221c06b80452002018c039400d803200cc8ac800d002300a4032801f02c2030a006c01f084a213c8ab800700ba00a403280150082221c00680d7013636344b1839d010a00d45fd801107ca015c7d4802702e6445c045907f04f21f4a019c02900ca183c006842f001e182a006c01f109e455c0148065002a01044438d8d073a004424d81370019004600f900101ae0b4482980630fda0492006c00d00a614a4008401f80520194014801f019a007c0208019006600da01ac3fd06a100ce0cf801504b9003601e800c805f0144001401f80ce007a010c0150165007e026801f000a006401784ef14ba1a7c0108033064a013c00a80251a021c0c8578855154a0aa40658573009600d2027c019000a00a41ce8097091625fc05680db139900ce00c80bb046e090c48f8003073a34040c190511e7208dc7ff813d023e02647d34021805e013400f8019004200ec05d823703f20fa41ba8243123e000c4d28d0100a23ce48288033009e3e9c08f813b027a39dc7ff40339e72001488a827501aa0a9c3828887121a08e402a80ab01de45148a3841b032d00be026801f0032008401983e9134a00bc4438005009a243411c860f01560382017c019134a00ba019c01f003200cc00a839c8067013400f8019004202c4017c619110d008610f821d121a20dc443401f8a520f9411b80050176006400181f9015a007c020825b01c6008406d907a80430014308806e803f0014056801903f208dc01480e50406087400f802f006602fc03a810301de008406d80d3019e036422d80ca81cb001400c81f901761864071c03b015a08dc05880db222642b413a804301323e92037c0ad007601bc16980d281c300ec11980d30076070c0d685b5266501fe03f8b5c81bf001452e400f801e03aa00ec00f0039036e00780da81bb003c96640039c36000a06cc00f1741034e0078ad4819f003c0ec40cd801e2f7a065c00f0221032600791fa8187003c97640c18612000a05fc68f000502f633a800281771b9c00140b9801e31ca05ac00f14cd02ce0078bec815f003c52f40ad801e0ce2055c00f067d02a60078b66814f003c53540a5801e0c32051c00f14d1028634c8002813b003c638409b8d26000a04bc4d70005024e0078a4a811f003c5a5408d801e2fca043c00f17e901d603a808c8107000c01585cd161a014470d4027801e0384013408180061a7c20a85cd1689))) (q (ReplayFast.packedGroup 4 0x1bdc75990070eae057a009c01500060044005800d000a00640df8013004a007c6088ce5096e01c4016401f802a090c3368001003e303c2608cd90105007e25d8015004a031c3f981211c1a00aa009c1bf0032002c00680150092004c2d984bb18210046006801e8017005400680030022037c0118007000a006459789ff18220274138810d053e0b3c3c687650015008e00880df001a000c00c8005165e027410a8be480230034008801f80322952008c019004600345d880030022007c0868027001a00bc3d3930315bd00be0018789059e079c42240278032003404640238002003400182bd040a14fc0044021857a0c8404a4011801a005400c8c10801b00340108023002a003401380110bd22ff2008c015001a00440018021004e1a7c6b48bfd0a1e00aa010c00d0041009e00a800d149e02ec00a800d0022000400181eb004e031460a81e1118e0c7c1e3803e804f0034011c0150166385456c4011801a00540028c18801b00440038003001a00ba008c00500462ee4000866d0022000c0138013017a0e2424188550d9214ac25281bb006214b4090402f8006009c2bf8389199d009e001802f12fe043425d80370d560e2470588050ea6009c319847a806f000c017897f000a2974011810d000219b42bf8389097621bc3ed87d50e66) (q (ReplayFast.packedGroup 3 0x24000801b00222a6c00582bd11f2424c110853e8023001c00d800300120e2400881eb006a004c0dd8088802700046818be680231a7c00380030002291445482bd04da19bc47c88df212614fc019810f021609d442a802b002e14342288583058d003600a8c1280170004014400980ce021c000c00d0012006400081bb00250006009800700060044005800d003e19b40008021002a02ec0158bcd17b214b436488550fae1f8c22483c7003a031403e8bc2803f003400f800519c9007e00a800d182212cc00a800d1822004c003800300161974002802b17ca0de415e8109002a19c460884510d4600946798585083a) (ReplayFast.packedGroup 2 0x64033800300020032001c0050006000400380090712002c50084a3001e0d344cd808913ea00ac04884b300ee277a007c00f0005002e004838900060434005802b0002000c7f88ae08017000c08680090002143402d8a5680130004618400780060004003800919de2fa406f82bd102633da004c0070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37828 : (runProg 6 (evenMask 217) (s37828,get4 s37828 0) p37828).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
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
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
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
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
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
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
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
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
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
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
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
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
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
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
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
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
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
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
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
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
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
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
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
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h36 h64 h68 h78 h80 h84 h90 h93 h99 h107 h116 h117 h118 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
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
  have u100 := (R u36 Z1818 36)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s37828 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3778,(R (R Z7130 u28 28) u99 99),(R u1 Z3 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z4897,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1961,(R (R Z5535 u29 29) u93 93),Z1961,Z1961⟩,⟨(R u120 Z2856 120),Z6420,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4026,(R Z7356 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5153 u84 84) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2164,Z5710,Z2164,Z2164⟩,⟨(R u121 Z3059 121),Z6628,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4364,(R Z7647 u28 28),(R u65 Z424 65)⟩,⟨Z1392,Z5262,Z1392,Z1392⟩,⟨Z2344,Z5930,Z2344,Z2344⟩,⟨Z3324,(R Z6778 u68 68),Z3324,Z3324⟩⟩,⟨⟨(R u80 (R u78 Z690 78) 80),(R Z4755 u84 84),Z7809,(R u80 (R u78 Z690 78) 80)⟩,⟨Z1712,(R Z5380 u90 90),Z1712,Z1712⟩,⟨(R u57 Z2512 57),(R Z6142 u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3547,Z6913,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3824,Z7158,(R u65 Z23 65)⟩,⟨Z971,(R (R Z5073 u84 84) u90 90),Z971,Z971⟩,⟨(R u7 Z1995 7),(R (R (R Z5562 u29 29) u93 93) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2938 57),Z6480,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4160 u84 84),Z7508,(R u7 Z304 7)⟩,⟨Z1194,(R Z5182 u84 84),Z1194,Z1194⟩,⟨(R u107 Z2225 107),(R Z5739 u117 117),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6674,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z499,(R (R (R Z4406 u29 29) u93 93) u117 117),(R Z7696 u28 28),Z499⟩,⟨Z1560,Z5291,Z1560,Z1560⟩,⟨(R u126 Z2388 126),(R Z5984 u68 68),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3378,(R Z6818 u68 68),Z3378,Z3378⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R (R Z4785 u29 29) u90 90) u93 93),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1761 u100 100),(R Z5411 u90 90),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2585,Z6202,Z2585,Z2585⟩,⟨Z3611,(R Z6985 u99 99),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,Z7223,(R u1 Z40 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5095 u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z2054 u56 56),(R (R (R Z5583 u29 29) u93 93) u117 117),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2954 121),Z6532,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4212,(R Z7547 u99 99),(R u71 Z328 71)⟩,⟨(R u121 Z1276 121),(R Z5207 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u36 Z2260 36),Z5773,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z6726 u68 68),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨Z555,(R Z4540 u117 117),(R Z7738 u28 28),Z555⟩,⟨(R Z1605 u93 93),(R Z5317 u90 90),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2437,(R Z6016 u68 68),Z2437,Z2437⟩,⟨Z3433,(R (R Z6844 u28 28) u68 68),Z3433,Z3433⟩⟩,⟨⟨(R u80 (R u78 Z800 78) 80),(R (R Z4819 u29 29) u93 93),(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,⟨(R u36 Z1836 36),Z5457,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u116 Z2643 116),(R Z6268 u99 99),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3663,Z7039,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3903 u84 84),Z7262,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1113,(R Z5117 u84 84),Z1113,Z1113⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5627,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6574 u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4288 u90 90),(R Z7594 u28 28),(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1362 u28 28),(R (R Z5230 u29 29) u93 93),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2299,Z5837,Z2299,Z2299⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z6750 u68 68),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z4650,(R Z7758 u28 28),(R (R Z620 u14 14) u29 29)⟩,⟨(R u80 Z1649 80),(R Z5342 u90 90),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6080,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3509,(R Z6870 u68 68),Z3509,Z3509⟩⟩,⟨⟨Z859,Z4857,Z859,Z859⟩,⟨(R Z1922 u117 117),Z5494,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2745,Z6370,Z2745,Z2745⟩,⟨Z3733,Z7099,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3784,(R Z7134 u28 28),(R u1 Z10 1)⟩,⟨Z935,(R Z5058 u84 84),Z935,Z935⟩,⟨(R Z1971 u118 118),(R (R Z5540 u29 29) u93 93),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u120 Z2860 120),Z6432,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R Z268 u14 14),Z4046,(R Z7361 u28 28),(R Z268 u14 14)⟩,⟨(R u71 Z1161 71),(R Z5166 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2175,Z5715,Z2175,Z2175⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6638 u99 99),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z440,(R (R Z4383 u29 29) u93 93),(R Z7660 u99 99),Z440⟩,⟨Z1430,Z5269,Z1430,Z1430⟩,⟨Z2348,(R Z5957 u68 68),Z2348,Z2348⟩,⟨Z3333,(R Z6798 u68 68),Z3333,Z3333⟩⟩,⟨⟨(R u78 Z695 78),(R Z4766 u84 84),(R Z7819 u99 99),(R u78 Z695 78)⟩,⟨(R u36 Z1726 36),(R Z5392 u90 90),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u121 Z2541 121),Z6151,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3564,Z6929,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3835,Z7166,(R u65 Z28 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5078 u84 84) u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u71 Z2012 71),(R (R Z5567 u29 29) u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2942 57),Z6500,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4169 u84 84),Z7517,(R u7 Z314 7)⟩,⟨(R Z1206 u56 56),(R Z5192 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u107 Z2238 107),(R Z5748 u117 117),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u62 Z3181 62),Z6688,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4416 u29 29) u93 93),Z7708,(R Z518 u43 43)⟩,⟨(R Z1579 u29 29),Z5297,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R (R Z5992 u28 28) u68 68),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3386,(R Z6825 u68 68),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z746 71),(R Z4793 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u36 Z1768 36),(R (R Z5420 u29 29) u93 93),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R u116 Z2602 116),Z6214,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3616,(R (R Z6994 u28 28) u99 99),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3876,(R Z7241 u99 99),(R u1 Z44 1)⟩,⟨Z1080,(R Z5100 u84 84),Z1080,Z1080⟩,⟨Z2071,Z5601,Z2071,Z2071⟩,⟨(R u121 Z2958 121),(R Z6540 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4240 u117 117),Z7561,(R u71 Z332 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5214,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 Z2271 107),Z5782,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3232 u64 64),(R Z6734 u68 68),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u80 Z573 80),Z4559,(R Z7743 u28 28),(R u80 Z573 80)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5325 u90 90),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2441,Z6040,Z2441,Z2441⟩,⟨Z3443,(R (R Z6849 u68 68) u99 99),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4824 u29 29) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1879,Z5465,Z1879,Z1879⟩,⟨(R u116 Z2694 116),Z6280,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3672,(R Z7046 u99 99),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3947,(R Z7272 u99 99),(R u36 Z156 36)⟩,⟨(R Z1125 u118 118),(R Z5122 u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2140,Z5633,Z2140,Z2140⟩,⟨(R u57 Z3020 57),Z6584,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4294 u90 90),(R Z7605 u99 99),(R u1 Z389 1)⟩,⟨(R Z1366 u28 28),Z5236,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2310,(R Z5848 u117 117),Z2310,Z2310⟩,⟨(R u126 Z3302 126),(R Z6756 u68 68),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u78 Z629 78),Z4666,(R Z7763 u28 28),(R u78 Z629 78)⟩,⟨Z1654,(R Z5350 u90 90),Z1654,Z1654⟩,⟨(R u80 Z2489 80),Z6092,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3517,(R Z6878 u68 68),Z3517,Z3517⟩⟩,⟨⟨Z877,(R Z4864 u117 117),Z877,Z877⟩,⟨Z1926,Z5502,Z1926,Z1926⟩,⟨(R u62 Z2789 62),Z6380,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3739,Z7103,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3792,Z7146,(R u1 Z15 1)⟩,⟨Z943,(R Z5063 u84 84),Z943,Z943⟩,⟨Z1977,(R (R Z5545 u29 29) u93 93),Z1977,Z1977⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6448,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R Z272 u14 14),(R (R Z4127 u84 84) u90 90),(R Z7491 u28 28),(R Z272 u14 14)⟩,⟨(R u71 Z1169 71),(R Z5171 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2185,Z5727,Z2185,Z2185⟩,⟨(R u116 Z3106 116),(R Z6652 u99 99),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4392 u29 29) u93 93),Z7684,(R Z462 u14 14)⟩,⟨(R Z1443 u90 90),(R Z5273 u117 117),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u62 Z2360 62),(R Z5962 u68 68),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3351,(R Z6807 u68 68),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z716 7),Z4771,Z7843,(R u7 Z716 7)⟩,⟨Z1744,(R Z5397 u90 90),Z1744,Z1744⟩,⟨(R Z2556 u117 117),Z6172,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3570,Z6955,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,(R Z7181 u99 99),(R u65 Z32 65)⟩,⟨Z1027,(R (R Z5083 u84 84) u90 90),Z1027,Z1027⟩,⟨(R u71 Z2023 71),(R (R Z5572 u29 29) u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2946 57),(R Z6508 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4182 u84 84),(R (R Z7524 u28 28) u99 99),(R u71 Z319 71)⟩,⟨Z1222,(R Z5197 u90 90),Z1222,Z1222⟩,⟨Z2242,Z5762,Z2242,Z2242⟩,⟨(R u126 Z3198 126),(R Z6715 u68 68),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u107 Z529 107),Z4440,Z7723,(R u107 Z529 107)⟩,⟨Z1589,(R Z5303 u117 117),Z1589,Z1589⟩,⟨(R Z2426 u43 43),(R Z6000 u68 68),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3413,(R Z6834 u68 68),Z3413,Z3413⟩⟩,⟨⟨(R u80 (R u78 Z785 78) 80),Z4805,(R u80 (R u78 Z785 78) 80),(R u80 (R u78 Z785 78) 80)⟩,⟨(R u36 Z1820 36),(R (R Z5425 u29 29) u93 93),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2629,Z6240,Z2629,Z2629⟩,⟨Z3644,Z7003,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,(R Z7249 u28 28),(R u65 Z68 65)⟩,⟨Z1089,(R (R (R Z5107 u29 29) u84 84) u93 93),Z1089,Z1089⟩,⟨(R u57 Z2089 57),Z5609,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2962 121),(R Z6550 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4259 u29 29) u90 90) u93 93),(R Z7581 u99 99),(R u7 Z337 7)⟩,⟨Z1341,Z5220,Z1341,Z1341⟩,⟨(R u107 Z2278 107),Z5822,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3254,(R Z6739 u68 68),Z3254,Z3254⟩⟩,⟨⟨(R u80 Z579 80),Z4570,(R (R Z7748 u28 28) u99 99),(R u80 Z579 80)⟩,⟨(R u80 Z1635 80),(R (R (R Z5332 u29 29) u90 90) u93 93),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2451,Z6058,Z2451,Z2451⟩,⟨Z3488,(R Z6858 u68 68),Z3488,Z3488⟩⟩,⟨⟨(R u65 Z843 65),Z4831,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1897,Z5471,Z1897,Z1897⟩,⟨Z2723,Z6352,Z2723,Z2723⟩,⟨Z3696,(R Z7085 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z3994 u29 29) u93 93),Z7287,(R u36 Z161 36)⟩,⟨Z1129,(R Z5141 u84 84),Z1129,Z1129⟩,⟨Z2147,Z5642,Z2147,Z2147⟩,⟨(R u57 Z3033 57),(R Z6602 u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4311 u90 90),(R Z7614 u99 99),(R u1 Z401 1)⟩,⟨Z1375,Z5241,Z1375,Z1375⟩,⟨Z2319,(R Z5858 u117 117),Z2319,Z2319⟩,⟨(R u126 Z3306 126),(R Z6761 u68 68),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u80 (R u78 Z680 78) 80),Z4691,(R Z7778 u99 99),(R u80 (R u78 Z680 78) 80)⟩,⟨(R u1 Z1672 1),(R Z5367 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u80 Z2495 80),Z6116,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3524,(R Z6891 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z887,(R Z4879 u117 117),Z887,Z887⟩,⟨Z1945,(R (R Z5514 u29 29) u93 93),Z1945,Z1945⟩,⟨Z2836,Z6400,Z2836,Z2836⟩,⟨Z3758,Z7114,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3806,(R Z7153 u99 99),(R u65 Z19 65)⟩,⟨(R Z964 u84 84),(R Z5068 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1987 7),(R (R Z5550 u29 29) u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6464,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u78 Z291 78),(R (R (R Z4136 u29 29) u84 84) u93 93),Z7501,(R u78 Z291 78)⟩,⟨(R u71 Z1175 71),(R Z5177 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2216 107),Z5732,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u116 Z3117 116),Z6660,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u78 Z484 78),(R (R Z4400 u29 29) u93 93),(R Z7691 u28 28),(R u78 Z484 78)⟩,⟨(R u126 Z1541 126),Z5286,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2380 126),(R Z5976 u68 68),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3357,(R Z6813 u68 68),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z723 7),Z4778,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1757,(R Z5402 u90 90),Z1757,Z1757⟩,⟨(R Z2581 u52 52),Z6192,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3579,(R Z6972 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3862,Z7211,(R u1 Z36 1)⟩,⟨(R Z1049 u29 29),(R (R (R Z5088 u29 29) u84 84) u93 93),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u36 Z2035 36),(R (R (R Z5577 u29 29) u93 93) u117 117),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u121 Z2950 121),Z6516,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4192 u90 90),(R Z7530 u28 28),(R u71 Z324 71)⟩,⟨(R Z1229 u84 84),(R Z5202 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u36 Z2256 36),Z5767,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u126 Z3203 126),(R Z6720 u68 68),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z540,Z4523,(R (R Z7734 u28 28) u99 99),Z540⟩,⟨(R Z1601 u93 93),(R Z5309 u117 117),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u107 Z2432 107),(R Z6008 u68 68),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3425,(R (R Z6840 u28 28) u68 68),Z3425,Z3425⟩⟩,⟨⟨(R u80 (R u78 Z796 78) 80),(R (R Z4813 u29 29) u93 93),(R u80 (R u78 Z796 78) 80),(R u80 (R u78 Z796 78) 80)⟩,⟨(R u36 Z1827 36),(R (R Z5430 u29 29) u93 93),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R Z2634 u52 52),(R Z6256 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3654,(R Z7018 u99 99),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3884,(R Z7253 u28 28),(R Z87 u68 68)⟩,⟨(R Z1102 u30 30),(R (R (R (R Z5111 u29 29) u84 84) u93 93) u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2117 121),Z5615,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6556 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4272 u90 90),(R (R Z7590 u28 28) u99 99),(R u7 Z344 7)⟩,⟨Z1358,(R (R Z5225 u29 29) u93 93),Z1358,Z1358⟩,⟨Z2287,Z5830,Z2287,Z2287⟩,⟨Z3259,(R Z6743 u68 68),Z3259,Z3259⟩⟩,⟨⟨Z588,Z4627,(R (R Z7753 u28 28) u99 99),Z588⟩,⟨(R u80 Z1640 80),(R (R (R (R Z5336 u29 29) u90 90) u93 93) u117 117),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2475 u64 64),Z6070,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3500,(R (R Z6863 u68 68) u99 99),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z851 65),Z4851,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1908,Z5488,Z1908,Z1908⟩,⟨Z2738,(R Z6362 u28 28),Z2738,Z2738⟩,⟨Z3710,Z7091,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4010,(R Z7322 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5147 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2159,(R Z5648 u117 117),Z2159,Z2159⟩,⟨(R u121 Z3055 121),Z6614,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4342,(R Z7633 u28 28),(R u65 Z415 65)⟩,⟨Z1388,Z5246,Z1388,Z1388⟩,⟨Z2334,(R Z5871 u117 117),Z2334,Z2334⟩,⟨Z3320,(R Z6771 u68 68),Z3320,Z3320⟩⟩,⟨⟨(R u78 Z684 78),(R Z4719 u117 117),(R Z7799 u99 99),(R u78 Z684 78)⟩,⟨(R u65 Z1694 65),(R Z5374 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u80 Z2500 80),(R Z6130 u28 28),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3531,Z6897,Z3531,Z3531⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z4887,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1952,(R (R Z5519 u29 29) u93 93),Z1952,Z1952⟩,⟨Z2842,(R Z6410 u28 28),Z2842,Z2842⟩,⟨Z3763,Z7123,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3780,(R Z7131 u28 28),(R u1 Z4 1)⟩,⟨Z917,(R Z4900 u117 117),Z917,Z917⟩,⟨Z1963,(R (R Z5536 u29 29) u93 93),Z1963,Z1963⟩,⟨(R u120 Z2857 120),(R Z6424 u99 99),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4030,(R Z7357 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5155 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2166,Z5711,Z2166,Z2166⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6632 u99 99),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4371 u29 29) u93 93),(R Z7648 u28 28),(R u65 Z430 65)⟩,⟨Z1393,(R Z5264 u117 117),Z1393,Z1393⟩,⟨Z2345,Z5942,Z2345,Z2345⟩,⟨Z3325,(R Z6794 u68 68),Z3325,Z3325⟩⟩,⟨⟨(R u80 (R u78 Z691 78) 80),(R Z4757 u84 84),Z7812,(R u80 (R u78 Z691 78) 80)⟩,⟨Z1720,(R Z5381 u90 90),Z1720,Z1720⟩,⟨(R u57 Z2515 57),(R Z6144 u99 99),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3550,Z6920,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3825,Z7159,(R u65 Z25 65)⟩,⟨Z973,(R (R (R (R Z5074 u29 29) u84 84) u90 90) u93 93),Z973,Z973⟩,⟨(R u7 Z1996 7),(R (R Z5564 u29 29) u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2939 57),Z6484,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4162 u84 84),(R Z7512 u28 28),(R u7 Z306 7)⟩,⟨Z1199,(R Z5186 u84 84),Z1199,Z1199⟩,⟨(R u107 Z2234 107),Z5741,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6676,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z514,(R (R (R Z4407 u29 29) u93 93) u117 117),(R Z7698 u99 99),Z514⟩,⟨(R Z1574 u29 29),Z5292,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z5986 u68 68),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3382,(R (R Z6819 u28 28) u68 68),Z3382,Z3382⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4788 u90 90),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1762 u100 100),(R (R Z5413 u90 90) u117 117),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2586 u52 52),(R Z6208 u99 99),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3613,Z6988,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3873,(R Z7228 u28 28),(R u1 Z41 1)⟩,⟨Z1076,(R Z5096 u84 84),Z1076,Z1076⟩,⟨Z2058,(R (R Z5586 u29 29) u93 93),Z2058,Z2058⟩,⟨(R u121 Z2955 121),(R Z6534 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4224,(R Z7548 u99 99),(R u71 Z329 71)⟩,⟨(R u121 Z1277 121),(R (R Z5208 u29 29) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2261,(R Z5775 u117 117),Z2261,Z2261⟩,⟨Z3211,(R Z6727 u68 68),Z3211,Z3211⟩⟩,⟨⟨Z561,Z4546,(R Z7740 u28 28),Z561⟩,⟨Z1606,(R Z5320 u90 90),Z1606,Z1606⟩,⟨(R u107 Z2438 107),(R Z6018 u68 68),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3434,(R (R Z6845 u28 28) u68 68),Z3434,Z3434⟩⟩,⟨⟨(R u80 Z801 80),(R (R Z4820 u29 29) u93 93),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R (R u36 Z1842 36) u52 52),Z5458,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R u116 Z2646 116),Z6270,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3665,Z7040,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3907,(R Z7265 u99 99),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1114,(R Z5119 u84 84),Z1114,Z1114⟩,⟨(R u121 Z2126 121),(R Z5628 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6576 u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4290 u90 90),(R Z7596 u28 28),(R u80 (R u71 Z369 71) 80)⟩,⟨(R Z1363 u28 28),(R (R (R Z5231 u29 29) u93 93) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2300,(R Z5839 u117 117),Z2300,Z2300⟩,⟨(R u126 Z3293 126),(R Z6751 u68 68),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R Z621 u14 14),Z4652,(R Z7759 u28 28),(R Z621 u14 14)⟩,⟨Z1650,(R Z5344 u90 90),Z1650,Z1650⟩,⟨Z2482,Z6082,Z2482,Z2482⟩,⟨Z3510,(R Z6871 u68 68),Z3510,Z3510⟩⟩,⟨⟨Z864,Z4861,Z864,Z864⟩,⟨(R Z1923 u117 117),(R Z5495 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 Z2777 62),(R Z6374 u99 99),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3735,(R Z7100 u99 99),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3786,(R Z7136 u28 28),(R u1 Z11 1)⟩,⟨Z938,(R (R (R Z5059 u29 29) u84 84) u93 93),Z938,Z938⟩,⟨(R Z1974 u118 118),(R (R Z5541 u29 29) u93 93),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z2877 u117 117),Z6434,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4123 u84 84),Z7367,(R Z269 u14 14)⟩,⟨(R u71 Z1163 71),(R Z5167 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2177,Z5716,Z2177,Z2177⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6640 u99 99),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z450,(R (R Z4384 u29 29) u93 93),Z7663,Z450⟩,⟨Z1439,Z5270,Z1439,Z1439⟩,⟨(R u62 Z2351 62),(R Z5958 u68 68),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3337,(R (R Z6799 u68 68) u99 99),Z3337,Z3337⟩⟩,⟨⟨(R u78 Z696 78),(R Z4767 u84 84),(R Z7823 u99 99),(R u78 Z696 78)⟩,⟨Z1729,(R (R Z5393 u90 90) u117 117),Z1729,Z1729⟩,⟨(R u121 Z2542 121),Z6152,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3566,Z6931,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3840,Z7167,(R u65 Z29 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5080 u84 84) u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u71 Z2013 71),(R (R (R Z5568 u29 29) u93 93) u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2943 57),Z6502,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4170 u84 84),Z7518,(R u7 Z315 7)⟩,⟨(R Z1207 u56 56),(R Z5193 u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u107 (R Z2239 u99 99) 107),(R Z5749 u117 117),(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,⟨(R u62 Z3191 62),Z6700,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4418 u29 29) u93 93),(R Z7713 u99 99),(R Z519 u43 43)⟩,⟨Z1585,(R Z5299 u117 117),Z1585,Z1585⟩,⟨Z2401,(R Z5994 u68 68),Z2401,Z2401⟩,⟨Z3388,(R (R Z6829 u28 28) u68 68),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4799 u29 29) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1771 36),(R (R Z5421 u29 29) u93 93),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R Z2611 u118 118),Z6216,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3619,(R Z6996 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3877,Z7243,(R u1 Z45 1)⟩,⟨Z1082,(R (R (R Z5102 u29 29) u84 84) u93 93),Z1082,Z1082⟩,⟨(R u120 Z2072 120),Z5602,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2959 121),(R (R Z6542 u28 28) u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4246,Z7563,(R u71 Z333 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5215,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 Z2272 107),(R Z5785 u117 117),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3233 u64 64),(R Z6735 u68 68),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z575,Z4560,(R Z7744 u28 28),Z575⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R Z5327 u29 29) u90 90) u93 93),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2443,Z6048,Z2443,Z2443⟩,⟨Z3445,(R Z6852 u68 68),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4825 u29 29) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1888,Z5466,Z1888,Z1888⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6284,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3675,Z7048,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z158,(R Z3978 u84 84),(R Z7273 u99 99),Z158⟩,⟨(R Z1126 u118 118),(R (R Z5123 u84 84) u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2141,(R Z5634 u117 117),Z2141,Z2141⟩,⟨(R u57 Z3022 57),Z6588,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4300 u90 90) u117 117),Z7608,(R u1 Z392 1)⟩,⟨Z1370,Z5237,Z1370,Z1370⟩,⟨Z2313,(R Z5849 u117 117),Z2313,Z2313⟩,⟨(R u126 Z3303 126),(R (R Z6757 u68 68) u99 99),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u78 Z632 78),Z4668,(R Z7765 u28 28),(R u78 Z632 78)⟩,⟨Z1659,(R Z5363 u90 90),Z1659,Z1659⟩,⟨(R u80 Z2490 80),Z6100,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3519,(R Z6880 u68 68),Z3519,Z3519⟩⟩,⟨⟨Z879,Z4866,Z879,Z879⟩,⟨Z1928,(R (R Z5510 u29 29) u93 93),Z1928,Z1928⟩,⟨(R u62 Z2790 62),Z6382,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3754,Z7106,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3801,Z7147,(R u1 Z16 1)⟩,⟨Z954,(R Z5065 u84 84),Z954,Z954⟩,⟨(R u7 Z1981 7),(R (R Z5546 u29 29) u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 Z2914 120),Z6452,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z4128 u84 84) u90 90),Z7493,(R u78 Z287 78)⟩,⟨(R u71 Z1171 71),(R Z5172 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2186,(R Z5728 u117 117),Z2186,Z2186⟩,⟨(R u116 Z3114 116),Z6654,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u78 Z467 78),(R (R Z4394 u29 29) u93 93),(R Z7688 u28 28),(R u78 Z467 78)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5275,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u62 Z2362 62),(R Z5964 u68 68),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3352,(R (R Z6808 u28 28) u68 68),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z719 7),Z4773,Z7845,(R u7 Z719 7)⟩,⟨Z1746,(R Z5398 u90 90),Z1746,Z1746⟩,⟨Z2560,Z6180,Z2560,Z2560⟩,⟨Z3572,(R Z6961 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3859,Z7185,(R u65 Z33 65)⟩,⟨(R Z1044 u29 29),(R (R (R Z5084 u84 84) u90 90) u117 117),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z2024 u99 99),(R (R (R Z5573 u29 29) u93 93) u117 117),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u57 Z2947 57),Z6510,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4184 u84 84),(R Z7526 u28 28),(R u71 Z320 71)⟩,⟨(R u120 Z1223 120),(R Z5198 u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u36 Z2253 36),Z5763,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u126 Z3199 126),(R Z6717 u68 68),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u107 Z532 107),Z4442,Z7727,(R u107 Z532 107)⟩,⟨Z1597,Z5305,Z1597,Z1597⟩,⟨(R Z2427 u43 43),(R (R Z6002 u68 68) u99 99),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3417,(R Z6835 u68 68),Z3417,Z3417⟩⟩,⟨⟨(R u80 (R u78 Z787 78) 80),Z4806,(R u80 (R u78 Z787 78) 80),(R u80 (R u78 Z787 78) 80)⟩,⟨(R u36 Z1822 36),(R (R Z5426 u29 29) u93 93),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2631,Z6244,Z2631,Z2631⟩,⟨Z3645,(R Z7009 u99 99),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R (R Z7250 u28 28) u99 99),(R u65 Z69 65)⟩,⟨(R Z1097 u30 30),(R (R (R Z5108 u29 29) u84 84) u93 93),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2105 u43 43),Z5610,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u121 Z2963 121),(R Z6552 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4260 u29 29) u90 90) u93 93),Z7584,(R u7 Z338 7)⟩,⟨Z1352,Z5221,Z1352,Z1352⟩,⟨Z2280,(R Z5824 u117 117),Z2280,Z2280⟩,⟨Z3256,(R Z6740 u68 68),Z3256,Z3256⟩⟩,⟨⟨Z582,Z4582,(R (R Z7749 u28 28) u99 99),Z582⟩,⟨Z1637,(R (R (R Z5333 u29 29) u90 90) u93 93),Z1637,Z1637⟩,⟨Z2454,Z6060,Z2454,Z2454⟩,⟨Z3489,(R Z6859 u68 68),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z845 65),Z4832,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1898,Z5482,Z1898,Z1898⟩,⟨Z2729,Z6356,Z2729,Z2729⟩,⟨Z3703,Z7086,Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z162,(R (R Z3995 u29 29) u93 93),Z7289,Z162⟩,⟨(R u7 Z1132 7),(R Z5142 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2149,(R Z5643 u117 117),Z2149,Z2149⟩,⟨(R u121 Z3045 121),(R Z6604 u99 99),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4315 u29 29) u93 93),(R Z7615 u99 99),(R u1 Z402 1)⟩,⟨Z1376,Z5242,Z1376,Z1376⟩,⟨Z2320,(R Z5859 u117 117),Z2320,Z2320⟩,⟨Z3317,(R Z6763 u68 68),Z3317,Z3317⟩⟩,⟨⟨(R u80 (R u78 Z681 78) 80),(R Z4694 u117 117),Z7787,(R u80 (R u78 Z681 78) 80)⟩,⟨(R u1 Z1674 1),(R (R Z5369 u90 90) u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2497,Z6120,Z2497,Z2497⟩,⟨Z3525,Z6893,Z3525,Z3525⟩⟩,⟨⟨Z897,Z4883,Z897,Z897⟩,⟨Z1949,(R (R Z5515 u29 29) u93 93),Z1949,Z1949⟩,⟨Z2837,Z6404,Z2837,Z2837⟩,⟨Z3759,(R Z7118 u28 28),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3808,(R Z7154 u99 99),(R u65 Z20 65)⟩,⟨(R Z966 u84 84),(R (R Z5069 u84 84) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1990 7),(R (R Z5559 u29 29) u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 Z2924 120),(R Z6468 u99 99),(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4146 u84 84),(R Z7502 u28 28),(R u78 Z293 78)⟩,⟨Z1177,(R Z5178 u84 84),Z1177,Z1177⟩,⟨(R u107 Z2219 107),(R Z5734 u117 117),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3120,Z6664,Z3120,Z3120⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4403 u29 29) u93 93),(R Z7692 u28 28),(R Z490 u90 90)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5287,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u126 Z2382 126),(R Z5978 u68 68),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3372,(R Z6814 u68 68),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z725 7),Z4779,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1758,(R Z5406 u90 90),Z1758,Z1758⟩,⟨(R Z2582 u52 52),(R Z6194 u28 28),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3606,Z6976,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3863,(R Z7217 u28 28),(R u1 Z37 1)⟩,⟨(R Z1072 u117 117),(R Z5091 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u36 Z2041 36),(R (R Z5579 u29 29) u93 93),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z2951 121),Z6518,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4197 u29 29) u93 93),Z7535,(R u71 Z325 71)⟩,⟨Z1235,(R Z5203 u90 90),Z1235,Z1235⟩,⟨(R u36 Z2257 36),Z5768,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R u126 Z3205 126),(R (R Z6721 u28 28) u68 68),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z546,Z4524,(R Z7735 u28 28),Z546⟩,⟨(R Z1602 u93 93),Z5312,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u107 Z2433 107),(R Z6010 u68 68),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3427,(R (R (R Z6841 u28 28) u68 68) u99 99),Z3427,Z3427⟩⟩,⟨⟨(R u80 (R u78 Z797 78) 80),(R (R Z4815 u29 29) u93 93),(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨(R u36 Z1829 36),Z5435,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R Z2635 u52 52),Z6260,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3656,Z7026,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z88,Z3885,(R Z7254 u28 28),Z88⟩,⟨Z1103,(R (R (R Z5113 u29 29) u84 84) u93 93),Z1103,Z1103⟩,⟨(R u121 Z2119 121),Z5616,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6560 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4274 u90 90),(R Z7591 u28 28),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1359,(R (R Z5227 u29 29) u93 93),Z1359,Z1359⟩,⟨(R Z2294 u100 100),Z5831,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3260,(R Z6744 u68 68),Z3260,Z3260⟩⟩,⟨⟨(R u80 Z591 80),Z4628,(R Z7754 u28 28),(R u80 Z591 80)⟩,⟨(R u80 Z1642 80),(R (R (R Z5338 u29 29) u90 90) u93 93),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z6074 u99 99),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3501,(R (R Z6864 u68 68) u99 99),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z853 65),Z4852,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1919,Z5489,Z1919,Z1919⟩,⟨Z2740,(R Z6363 u28 28),Z2740,Z2740⟩,⟨Z3712,Z7095,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4020,(R Z7353 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5149 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2160,(R Z5649 u117 117),Z2160,Z2160⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6616,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4346,Z7639,(R u65 Z418 65)⟩,⟨Z1389,Z5258,Z1389,Z1389⟩,⟨Z2336,Z5898,Z2336,Z2336⟩,⟨Z3321,(R (R Z6772 u68 68) u99 99),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z686 78),(R Z4751 u84 84),(R Z7800 u99 99),(R u78 Z686 78)⟩,⟨(R u65 Z1695 65),(R Z5375 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2501,(R Z6132 u28 28),Z2501,Z2501⟩,⟨Z3534,(R Z6907 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R Z913 u84 84),Z4889,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1954,(R (R Z5520 u29 29) u93 93),Z1954,Z1954⟩,⟨Z2843,(R Z6412 u28 28),Z2843,Z2843⟩,⟨Z3764,Z7124,Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3782,(R Z7132 u28 28),(R u1 Z5 1)⟩,⟨Z926,Z4903,Z926,Z926⟩,⟨Z1965,(R (R Z5537 u29 29) u93 93),Z1965,Z1965⟩,⟨(R u120 Z2858 120),Z6428,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4034 u117 117),(R Z7358 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5156 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2171,Z5712,Z2171,Z2171⟩,⟨Z3071,(R Z6634 u99 99),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4379 u29 29) u93 93),(R Z7651 u28 28),(R u65 Z431 65)⟩,⟨Z1426,Z5266,Z1426,Z1426⟩,⟨Z2346,(R Z5954 u68 68),Z2346,Z2346⟩,⟨Z3326,(R Z6795 u68 68),Z3326,Z3326⟩⟩,⟨⟨(R u80 (R u78 Z692 78) 80),(R Z4760 u84 84),Z7814,(R u80 (R u78 Z692 78) 80)⟩,⟨(R u36 Z1723 36),(R Z5390 u90 90),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u57 Z2518 57),Z6148,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3551,Z6923,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3830,Z7163,(R u65 Z26 65)⟩,⟨Z976,(R (R Z5075 u84 84) u90 90),Z976,Z976⟩,⟨(R u7 Z1997 7),(R (R Z5565 u29 29) u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2940 57),Z6492,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4166 u84 84),Z7513,(R u7 Z308 7)⟩,⟨Z1203,(R (R Z5188 u84 84) u117 117),Z1203,Z1203⟩,⟨(R u107 (R Z2236 u99 99) 107),Z5742,(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6678,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R Z515 u43 43),(R (R (R Z4408 u29 29) u93 93) u117 117),Z7701,(R Z515 u43 43)⟩,⟨(R Z1577 u29 29),(R Z5294 u117 117),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u126 Z2391 126),(R Z5988 u68 68),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3384,(R Z6821 u68 68),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z742 71),(R Z4789 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1763,(R (R Z5414 u90 90) u117 117),Z1763,Z1763⟩,⟨(R u116 Z2589 116),Z6210,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3614,(R Z6992 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3874,Z7234,(R u1 Z42 1)⟩,⟨Z1077,(R Z5097 u84 84),Z1077,Z1077⟩,⟨(R u120 Z2059 120),Z5598,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2956 121),(R Z6536 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4234,Z7553,(R u71 Z330 71)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5211,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u36 Z2262 36),Z5777,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3230,(R Z6730 u68 68),Z3230,Z3230⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4548,(R (R Z7741 u28 28) u99 99),(R (R Z569 u16 16) u28 28)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5321 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2439 107),(R Z6020 u68 68),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3437,(R (R Z6847 u28 28) u68 68),Z3437,Z3437⟩⟩,⟨⟨(R u80 Z809 80),(R (R Z4821 u29 29) u93 93),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R (R u36 Z1844 36) u52 52),(R Z5460 u117 117),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R Z2665 u99 99),Z6272,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3666,(R Z7043 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3915,Z7267,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1116,(R Z5120 u84 84),Z1116,Z1116⟩,⟨(R u121 Z2128 121),Z5630,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3018,Z6580,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z370 71),(R Z4291 u90 90),Z7597,(R u71 Z370 71)⟩,⟨(R Z1364 u28 28),(R (R Z5233 u29 29) u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2304,Z5842,Z2304,Z2304⟩,⟨(R u126 Z3294 126),(R Z6753 u68 68),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R (R Z623 u14 14) u29 29),Z4654,(R Z7760 u28 28),(R (R Z623 u14 14) u29 29)⟩,⟨(R u80 Z1651 80),(R Z5346 u90 90),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2485,Z6084,Z2485,Z2485⟩,⟨Z3512,(R Z6874 u68 68),Z3512,Z3512⟩⟩,⟨⟨Z873,Z4862,Z873,Z873⟩,⟨Z1924,Z5498,Z1924,Z1924⟩,⟨(R u62 Z2780 62),(R Z6376 u99 99),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3737,Z7101,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3787,(R Z7138 u99 99),(R u1 Z13 1)⟩,⟨Z940,(R Z5060 u84 84),Z940,Z940⟩,⟨(R Z1975 u118 118),(R (R Z5543 u29 29) u93 93),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u120 (R u116 Z2909 116) 120),Z6436,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨Z270,(R Z4124 u84 84),(R Z7370 u99 99),Z270⟩,⟨(R u71 Z1165 71),(R (R Z5168 u84 84) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2180,Z5725,Z2180,Z2180⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6642 u99 99),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z456,(R (R Z4390 u29 29) u93 93),(R Z7669 u99 99),Z456⟩,⟨(R (R Z1441 u84 84) u90 90),Z5271,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u62 Z2354 62),(R Z5959 u68 68),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3339,(R Z6801 u68 68),Z3339,Z3339⟩⟩,⟨⟨(R u78 Z703 78),(R Z4768 u90 90),(R Z7824 u99 99),(R u78 Z703 78)⟩,⟨Z1732,(R Z5395 u90 90),Z1732,Z1732⟩,⟨(R u121 Z2547 121),Z6160,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3568,(R Z6949 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3841,Z7169,(R u65 Z30 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5081 u84 84) u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u71 Z2018 71),(R (R Z5570 u29 29) u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2944 57),Z6504,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4171 u84 84),(R Z7522 u28 28),(R u7 Z317 7)⟩,⟨(R u120 Z1212 120),(R (R (R Z5194 u29 29) u90 90) u93 93),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u107 (R Z2240 u99 99) 107),Z5752,(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6708,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u107 Z523 107),(R (R Z4419 u29 29) u93 93),(R Z7714 u99 99),(R u107 Z523 107)⟩,⟨Z1586,Z5301,Z1586,Z1586⟩,⟨Z2404,(R Z5996 u68 68),Z2404,Z2404⟩,⟨Z3390,(R Z6831 u68 68),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z749 71),Z4802,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1791 u43 43),(R (R Z5423 u29 29) u93 93),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2613,Z6224,Z2613,Z2613⟩,⟨Z3620,(R Z6997 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3878,Z7244,(R u65 Z66 65)⟩,⟨Z1086,(R (R (R Z5104 u29 29) u84 84) u93 93),Z1086,Z1086⟩,⟨(R Z2078 u100 100),(R Z5604 u117 117),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z2960 121),(R (R Z6544 u28 28) u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z334,Z4248,(R Z7568 u28 28),Z334⟩,⟨(R Z1312 u28 28),Z5216,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 Z2274 107),Z5788,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z3234 u64 64),(R Z6737 u68 68),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z576,Z4562,(R Z7745 u28 28),Z576⟩,⟨Z1633,(R (R (R Z5329 u29 29) u90 90) u93 93),Z1633,Z1633⟩,⟨(R u107 Z2444 107),Z6052,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3446,(R Z6853 u68 68),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z823 1),Z4828,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1893,Z5467,Z1893,Z1893⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6292,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3677,(R Z7061 u99 99),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z3986 u90 90),(R Z7274 u99 99),(R u36 Z159 36)⟩,⟨(R Z1127 u118 118),(R Z5138 u84 84),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2143,Z5636,Z2143,Z2143⟩,⟨(R u57 Z3029 57),Z6592,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4306 u90 90),(R Z7612 u99 99),(R u1 Z396 1)⟩,⟨Z1372,Z5239,Z1372,Z1372⟩,⟨Z2316,Z5852,Z2316,Z2316⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6759 u68 68),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R Z651 u93 93),Z4670,(R Z7767 u28 28),(R Z651 u93 93)⟩,⟨(R u1 Z1663 1),(R Z5365 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2491,Z6104,Z2491,Z2491⟩,⟨Z3521,(R Z6882 u68 68),Z3521,Z3521⟩⟩,⟨⟨Z882,Z4877,Z882,Z882⟩,⟨Z1934,(R (R Z5511 u29 29) u93 93),Z1934,Z1934⟩,⟨(R u62 Z2792 62),Z6386,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3756,(R Z7108 u28 28),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3803,Z7151,(R u1 Z17 1)⟩,⟨Z958,(R Z5066 u84 84),Z958,Z958⟩,⟨(R u7 Z1984 7),(R (R (R Z5547 u29 29) u93 93) u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 (R u116 Z2921 116) 120),(R Z6456 u28 28),(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R u78 Z288 78),(R Z4130 u84 84),(R Z7494 u99 99),(R u78 Z288 78)⟩,⟨(R u71 Z1172 71),(R (R Z5174 u84 84) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2187,Z5730,Z2187,Z2187⟩,⟨(R u116 Z3115 116),Z6656,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u78 Z473 78),(R (R Z4396 u29 29) u93 93),(R Z7689 u28 28),(R u78 Z473 78)⟩,⟨(R Z1445 u84 84),Z5276,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u62 Z2365 62),(R Z5968 u68 68),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3353,(R Z6810 u68 68),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z720 7),Z4774,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1755,(R (R Z5399 u90 90) u117 117),Z1755,Z1755⟩,⟨Z2570,Z6184,Z2570,Z2570⟩,⟨Z3574,(R Z6964 u99 99),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,(R Z7208 u99 99),(R u65 Z34 65)⟩,⟨Z1046,(R (R Z5086 u84 84) u90 90),Z1046,Z1046⟩,⟨Z2030,(R (R Z5575 u29 29) u93 93),Z2030,Z2030⟩,⟨(R u57 Z2948 57),Z6512,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4187 u84 84),(R Z7527 u28 28),(R u71 Z321 71)⟩,⟨(R u120 Z1224 120),(R Z5200 u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2254,(R Z5764 u117 117),Z2254,Z2254⟩,⟨(R u126 Z3200 126),(R Z6718 u68 68),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u107 Z535 107),Z4462,Z7729,(R u107 Z535 107)⟩,⟨Z1598,Z5306,Z1598,Z1598⟩,⟨(R u107 Z2428 107),(R (R Z6004 u68 68) u99 99),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3422,(R Z6838 u68 68),Z3422,Z3422⟩⟩,⟨⟨(R u80 (R u78 Z788 78) 80),Z4807,(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨(R u36 Z1823 36),(R (R (R Z5427 u29 29) u93 93) u117 117),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2632,Z6248,Z2632,Z2632⟩,⟨Z3649,(R Z7016 u99 99),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3882,(R Z7251 u28 28),(R u65 Z70 65)⟩,⟨(R Z1098 u30 30),(R (R (R Z5109 u29 29) u84 84) u93 93),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5611,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z2964 121),(R Z6554 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4263 u90 90),(R Z7588 u28 28),(R u7 Z340 7)⟩,⟨Z1353,(R (R Z5222 u29 29) u93 93),Z1353,Z1353⟩,⟨Z2281,Z5826,Z2281,Z2281⟩,⟨Z3257,(R (R Z6741 u68 68) u99 99),Z3257,Z3257⟩⟩,⟨⟨(R u80 Z584 80),Z4587,(R (R Z7750 u28 28) u99 99),(R u80 Z584 80)⟩,⟨(R u80 Z1638 80),(R (R (R Z5334 u29 29) u90 90) u93 93),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2455,(R Z6064 u28 28),Z2455,Z2455⟩,⟨Z3491,(R Z6860 u68 68),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z847 65),(R Z4834 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1899,Z5486,Z1899,Z1899⟩,⟨Z2732,Z6358,Z2732,Z2732⟩,⟨Z3707,(R Z7088 u99 99),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z194,(R (R Z3996 u29 29) u93 93),(R Z7310 u28 28),Z194⟩,⟨(R u7 Z1135 7),(R (R Z5144 u84 84) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2151,Z5645,Z2151,Z2151⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6610,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4316 u29 29) u93 93),Z7623,(R u1 Z404 1)⟩,⟨Z1378,(R Z5243 u117 117),Z1378,Z1378⟩,⟨Z2323,Z5862,Z2323,Z2323⟩,⟨Z3318,(R Z6766 u68 68),Z3318,Z3318⟩⟩,⟨⟨(R u80 (R u78 Z682 78) 80),Z4702,Z7790,(R u80 (R u78 Z682 78) 80)⟩,⟨(R u1 Z1675 1),(R Z5371 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u80 Z2498 80),Z6124,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3528,(R Z6894 u99 99),Z3528,Z3528⟩⟩,⟨⟨Z909,Z4884,Z909,Z909⟩,⟨Z1950,(R (R Z5516 u29 29) u93 93),Z1950,Z1950⟩,⟨Z2838,Z6406,Z2838,Z2838⟩,⟨Z3760,Z7120,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3818,(R Z7155 u99 99),(R u65 Z21 65)⟩,⟨(R Z967 u84 84),(R Z5071 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1992 7),(R (R Z5560 u29 29) u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 (R Z2928 u118 118) 120),Z6472,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨Z296,(R Z4150 u84 84),Z7503,Z296⟩,⟨Z1182,(R (R Z5179 u84 84) u117 117),Z1182,Z1182⟩,⟨(R u107 Z2221 107),Z5736,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3124,Z6670,Z3124,Z3124⟩⟩,⟨⟨Z493,(R (R Z4404 u29 29) u93 93),(R Z7693 u28 28),Z493⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5288 u117 117),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z5980 u68 68),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3373,(R Z6815 u68 68),Z3373,Z3373⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4782,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R Z1759 u100 100),(R Z5407 u90 90),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2583 u52 52),(R Z6196 u28 28),(R Z2583 u52 52),(R Z2583 u52 52)⟩,⟨Z3608,Z6978,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3864,(R Z7220 u99 99),(R u1 Z38 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5092 u84 84),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u36 Z2043 36),(R (R Z5580 u29 29) u93 93),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u121 Z2952 121),Z6520,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4199 u29 29) u93 93),(R Z7539 u99 99),(R u71 Z326 71)⟩,⟨(R u57 Z1239 57),(R (R Z5204 u90 90) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2258,(R Z5770 u117 117),Z2258,Z2258⟩,⟨(R u126 Z3206 126),(R Z6723 u68 68),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z548,Z4526,(R Z7736 u28 28),Z548⟩,⟨(R Z1603 u93 93),(R (R (R Z5313 u29 29) u90 90) u93 93),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u107 Z2434 107),(R Z6012 u68 68),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3428,(R (R Z6842 u28 28) u68 68),Z3428,Z3428⟩⟩,⟨⟨(R u80 (R u78 Z798 78) 80),(R (R Z4816 u29 29) u93 93),(R u80 (R u78 Z798 78) 80),(R u80 (R u78 Z798 78) 80)⟩,⟨(R u36 Z1831 36),Z5437,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2637 u52 52),Z6262,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3658,Z7031,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3886,(R Z7256 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1105,(R (R (R Z5114 u29 29) u84 84) u93 93),Z1105,Z1105⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5625,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6568 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4284 u90 90),(R Z7592 u28 28),(R u71 Z363 71)⟩,⟨Z1360,(R (R Z5228 u29 29) u93 93),Z1360,Z1360⟩,⟨Z2295,(R Z5833 u117 117),Z2295,Z2295⟩,⟨Z3261,(R Z6745 u68 68),Z3261,Z3261⟩⟩,⟨⟨(R Z596 u68 68),(R Z4636 u117 117),(R Z7755 u28 28),(R Z596 u68 68)⟩,⟨Z1643,(R (R (R Z5339 u29 29) u90 90) u93 93),Z1643,Z1643⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z6076 u99 99),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3505,(R (R Z6865 u68 68) u99 99),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z854 65),Z4853,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1920 u117 117),Z5492,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2741,(R Z6364 u28 28),Z2741,Z2741⟩,⟨Z3713,Z7096,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4022,(R Z7354 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5150 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2161,Z5652,Z2161,Z2161⟩,⟨(R u121 Z3057 121),Z6620,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4347,(R Z7643 u28 28),(R u65 Z421 65)⟩,⟨Z1390,Z5260,Z1390,Z1390⟩,⟨Z2339,Z5922,Z2339,Z2339⟩,⟨Z3322,(R Z6775 u68 68),Z3322,Z3322⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z4752 u84 84) u90 90),Z7803,(R u78 Z687 78)⟩,⟨(R u65 Z1704 65),(R Z5376 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2507,Z6136,Z2507,Z2507⟩,⟨Z3545,(R Z6910 u99 99),Z3545,Z3545⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4890 u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1955,(R (R Z5532 u29 29) u93 93),Z1955,Z1955⟩,⟨(R Z2848 u56 56),Z6416,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3775,(R Z7128 u28 28),Z3775,Z3775⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3783,(R Z7133 u28 28),(R u1 Z6 1)⟩,⟨Z932,(R (R Z5057 u84 84) u90 90),Z932,Z932⟩,⟨Z1968,(R (R (R Z5538 u29 29) u93 93) u117 117),Z1968,Z1968⟩,⟨(R u120 Z2859 120),Z6430,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨Z247,Z4042,(R Z7359 u28 28),Z247⟩,⟨(R u71 Z1158 71),(R Z5165 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2173,(R Z5713 u117 117),Z2173,Z2173⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6636 u99 99),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z436,(R (R Z4380 u29 29) u93 93),Z7656,Z436⟩,⟨Z1427,Z5267,Z1427,Z1427⟩,⟨Z2347,(R Z5956 u68 68),Z2347,Z2347⟩,⟨Z3331,(R (R Z6796 u28 28) u68 68),Z3331,Z3331⟩⟩,⟨⟨(R u80 (R u78 Z693 78) 80),(R Z4762 u84 84),(R Z7818 u99 99),(R u80 (R u78 Z693 78) 80)⟩,⟨(R u36 Z1724 36),(R Z5391 u90 90),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u121 Z2535 121),Z6149,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3563,Z6926,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3833,Z7164,(R u65 Z27 65)⟩,⟨Z982,(R (R Z5077 u84 84) u90 90),Z982,Z982⟩,⟨(R u71 Z2007 71),(R (R Z5566 u29 29) u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2941 57),(R Z6496 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4168 u84 84),(R Z7515 u99 99),(R u7 Z310 7)⟩,⟨(R Z1205 u56 56),(R (R Z5189 u84 84) u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u107 (R Z2237 u99 99) 107),(R Z5743 u117 117),(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6680,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z4415 u29 29) u93 93),(R Z7705 u99 99),(R Z517 u43 43)⟩,⟨Z1578,Z5296,Z1578,Z1578⟩,⟨(R u126 (R u78 Z2393 78) 126),(R (R Z5990 u28 28) u68 68),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3385,(R (R Z6822 u68 68) u99 99),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z745 71),(R Z4792 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1764 u100 100),(R (R Z5418 u29 29) u93 93),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 Z2590 116),Z6212,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3615,(R Z6993 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3875,(R Z7238 u28 28),(R u1 Z43 1)⟩,⟨Z1079,(R (R Z5098 u84 84) u117 117),Z1079,Z1079⟩,⟨(R u120 Z2070 120),Z5600,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 Z2957 121),(R Z6538 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4238 u117 117),Z7557,(R u71 Z331 71)⟩,⟨Z1296,Z5212,Z1296,Z1296⟩,⟨(R u107 Z2269 107),Z5778,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3231,(R Z6731 u68 68),Z3231,Z3231⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4558,(R Z7742 u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5322 u90 90),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2440 107),(R Z6028 u68 68),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3441,(R Z6848 u68 68),Z3441,Z3441⟩⟩,⟨⟨Z811,(R (R (R Z4822 u29 29) u93 93) u117 117),Z811,Z811⟩,⟨Z1871,Z5462,Z1871,Z1871⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6276,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3668,Z7045,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3931,Z7268,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1124 u118 118),(R Z5121 u84 84),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2136,Z5632,Z2136,Z2136⟩,⟨(R u57 Z3019 57),Z6582,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z387,(R Z4292 u90 90),(R Z7598 u99 99),Z387⟩,⟨(R Z1365 u28 28),(R (R Z5234 u29 29) u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2308,Z5845,Z2308,Z2308⟩,⟨(R u126 (R u120 Z3301 120) 126),(R (R Z6754 u28 28) u68 68),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R Z625 u29 29),(R Z4658 u117 117),(R Z7762 u28 28),(R Z625 u29 29)⟩,⟨(R u80 Z1652 80),(R Z5347 u90 90),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u80 Z2487 80),Z6086,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3515,(R Z6875 u68 68),Z3515,Z3515⟩⟩,⟨⟨Z875,Z4863,Z875,Z875⟩,⟨Z1925,(R Z5499 u117 117),Z1925,Z1925⟩,⟨(R u62 Z2781 62),Z6378,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3738,Z7102,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3789,(R Z7145 u99 99),(R u1 Z14 1)⟩,⟨Z942,(R Z5062 u84 84),Z942,Z942⟩,⟨(R Z1976 u118 118),(R (R Z5544 u29 29) u93 93),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6440,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R Z271 u14 14),(R (R Z4126 u84 84) u90 90),(R Z7379 u99 99),(R Z271 u14 14)⟩,⟨(R u71 Z1167 71),(R Z5170 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2183,Z5726,Z2183,Z2183⟩,⟨(R u116 Z3105 116),(R Z6644 u99 99),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z460,(R (R Z4391 u29 29) u93 93),Z7682,Z460⟩,⟨(R (R Z1442 u84 84) u90 90),Z5272,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 Z2356 62),(R Z5960 u68 68),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3341,(R Z6802 u68 68),Z3341,Z3341⟩⟩,⟨⟨Z705,(R (R Z4770 u29 29) u93 93),(R Z7827 u99 99),Z705⟩,⟨Z1743,(R Z5396 u90 90),Z1743,Z1743⟩,⟨(R u121 Z2548 121),Z6168,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3569,(R Z6952 u99 99),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,Z7179,(R u65 Z31 65)⟩,⟨Z1023,(R (R Z5082 u84 84) u90 90),Z1023,Z1023⟩,⟨(R u71 Z2019 71),(R (R Z5571 u29 29) u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2945 57),(R Z6506 u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4174 u84 84) u117 117),(R Z7523 u28 28),(R u71 Z318 71)⟩,⟨(R u120 Z1217 120),(R Z5195 u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u107 (R Z2241 u99 99) 107),Z5761,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨(R u126 Z3195 126),(R Z6713 u68 68),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z525,(R (R Z4420 u29 29) u93 93),(R Z7715 u99 99),Z525⟩,⟨Z1588,Z5302,Z1588,Z1588⟩,⟨(R Z2423 u43 43),(R Z5998 u68 68),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3412,(R (R Z6832 u68 68) u99 99),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z751 71),Z4803,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1819 36),(R (R Z5424 u29 29) u93 93),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2626,Z6232,Z2626,Z2626⟩,⟨Z3642,(R Z7002 u99 99),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3879,(R Z7248 u28 28),(R u65 Z67 65)⟩,⟨Z1088,(R (R (R Z5105 u29 29) u84 84) u93 93),Z1088,Z1088⟩,⟨Z2083,Z5606,Z2083,Z2083⟩,⟨(R u121 Z2961 121),(R Z6548 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4254 u90 90),(R Z7578 u28 28),(R u7 Z335 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5218 u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 Z2275 107),Z5821,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3247,(R (R Z6738 u28 28) u68 68),Z3247,Z3247⟩⟩,⟨⟨(R u80 Z578 80),Z4566,(R Z7747 u28 28),(R u80 Z578 80)⟩,⟨Z1634,(R (R (R Z5330 u29 29) u90 90) u93 93),Z1634,Z1634⟩,⟨(R u107 Z2446 107),Z6056,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3447,(R (R Z6856 u68 68) u99 99),Z3447,Z3447⟩⟩,⟨⟨(R u65 Z840 65),Z4830,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1894,Z5468,Z1894,Z1894⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z6350,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,⟨Z3689,Z7082,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3990,Z7283,(R u36 Z160 36)⟩,⟨(R Z1128 u118 118),(R Z5140 u84 84),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2145,(R Z5639 u117 117),Z2145,Z2145⟩,⟨(R u57 Z3031 57),Z6600,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4308 u90 90),(R Z7613 u99 99),(R u1 Z398 1)⟩,⟨Z1373,Z5240,Z1373,Z1373⟩,⟨Z2318,Z5856,Z2318,Z2318⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z6760 u68 68),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u80 (R u78 Z679 78) 80),Z4674,(R Z7769 u99 99),(R u80 (R u78 Z679 78) 80)⟩,⟨(R u1 Z1668 1),(R Z5366 u90 90),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u80 Z2493 80),Z6108,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3522,Z6888,Z3522,Z3522⟩⟩,⟨⟨Z884,Z4878,Z884,Z884⟩,⟨Z1937,(R (R Z5513 u29 29) u93 93),Z1937,Z1937⟩,⟨Z2825,Z6392,Z2825,Z2825⟩,⟨Z3757,Z7110,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3805,(R Z7152 u99 99),(R u1 Z18 1)⟩,⟨Z961,(R Z5067 u84 84),Z961,Z961⟩,⟨(R u7 Z1986 7),(R (R Z5549 u29 29) u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 (R u116 Z2922 116) 120),Z6460,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u78 Z290 78),(R (R (R Z4135 u29 29) u84 84) u93 93),Z7497,(R u78 Z290 78)⟩,⟨(R u71 Z1174 71),(R Z5176 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2188,Z5731,Z2188,Z2188⟩,⟨Z3116,Z6658,Z3116,Z3116⟩⟩,⟨⟨(R u78 Z479 78),(R (R Z4399 u29 29) u93 93),(R (R Z7690 u28 28) u99 99),(R u78 Z479 78)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5285,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u126 Z2377 126),(R Z5974 u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3355,(R (R Z6811 u68 68) u99 99),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z722 7),Z4776,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1756,(R Z5401 u90 90),Z1756,Z1756⟩,⟨Z2579,Z6188,Z2579,Z2579⟩,⟨Z3575,Z6965,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z35,Z3861,Z7210,Z35⟩,⟨(R Z1047 u29 29),(R (R Z5087 u84 84) u90 90),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u36 Z2031 36),(R (R Z5576 u29 29) u93 93),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u121 Z2949 121),Z6514,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4191 u90 90),(R Z7528 u28 28),(R u71 Z322 71)⟩,⟨(R u120 Z1228 120),(R Z5201 u90 90),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2255,Z5766,Z2255,Z2255⟩,⟨(R u126 Z3202 126),(R Z6719 u68 68),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u107 Z538 107),Z4516,(R Z7733 u28 28),(R u107 Z538 107)⟩,⟨(R Z1600 u93 93),(R Z5308 u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2430,(R Z6006 u68 68),Z2430,Z2430⟩,⟨Z3424,(R (R Z6839 u28 28) u68 68),Z3424,Z3424⟩⟩,⟨⟨(R u80 (R u78 Z795 78) 80),(R Z4809 u117 117),(R u80 (R u78 Z795 78) 80),(R u80 (R u78 Z795 78) 80)⟩,⟨(R u36 Z1825 36),(R (R Z5429 u29 29) u93 93),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2633,Z6252,Z2633,Z2633⟩,⟨Z3651,(R Z7017 u99 99),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3883,(R Z7252 u28 28),(R u65 Z71 65)⟩,⟨(R Z1101 u30 30),(R (R (R Z5110 u29 29) u84 84) u93 93),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2115 121),(R Z5613 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6555 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4271 u90 90),(R Z7589 u28 28),(R u7 Z341 7)⟩,⟨Z1355,(R (R Z5224 u29 29) u93 93),Z1355,Z1355⟩,⟨Z2284,(R Z5828 u117 117),Z2284,Z2284⟩,⟨Z3258,(R Z6742 u68 68),Z3258,Z3258⟩⟩,⟨⟨(R u80 Z585 80),Z4624,(R (R Z7751 u28 28) u99 99),(R u80 Z585 80)⟩,⟨Z1639,(R (R (R Z5335 u29 29) u90 90) u93 93),Z1639,Z1639⟩,⟨Z2459,Z6068,Z2459,Z2459⟩,⟨Z3498,(R Z6862 u68 68),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z849 65),Z4849,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1902,Z5487,Z1902,Z1902⟩,⟨Z2735,Z6360,Z2735,Z2735⟩,⟨Z3708,Z7090,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4006,Z7316,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5146 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2157,Z5646,Z2157,Z2157⟩,⟨(R u121 Z3048 121),Z6612,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4330,Z7629,(R u1 Z405 1)⟩,⟨Z1384,Z5245,Z1384,Z1384⟩,⟨Z2332,(R Z5865 u117 117),Z2332,Z2332⟩,⟨Z3319,(R (R Z6769 u28 28) u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z683 78),Z4706,(R Z7798 u99 99),(R u78 Z683 78)⟩,⟨(R u65 Z1692 65),(R Z5372 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u80 Z2499 80),Z6128,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3530,Z6896,Z3530,Z3530⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4885 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1951,(R (R (R Z5517 u29 29) u93 93) u117 117),Z1951,Z1951⟩,⟨Z2839,Z6408,Z2839,Z2839⟩,⟨Z3762,(R Z7121 u99 99),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R Z7157 u99 99),(R u65 Z22 65)⟩,⟨(R Z968 u84 84),(R Z5072 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1993 7),(R (R Z5561 u29 29) u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2936 57),Z6476,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4158 u84 84),(R Z7505 u99 99),(R u7 Z303 7)⟩,⟨Z1193,(R Z5181 u84 84),Z1193,Z1193⟩,⟨(R u107 Z2222 107),Z5737,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6672,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z496,(R (R (R Z4405 u29 29) u93 93) u117 117),(R Z7694 u28 28),Z496⟩,⟨Z1553,Z5290,Z1553,Z1553⟩,⟨(R u126 Z2386 126),(R Z5982 u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3375,(R Z6817 u68 68),Z3375,Z3375⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4784 u90 90),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1760 u100 100),(R Z5410 u90 90),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2584 u52 52),Z6200,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3610,(R Z6982 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,Z7222,(R u1 Z39 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5094 u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u36 Z2048 36),(R (R (R Z5582 u29 29) u93 93) u117 117),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u121 Z2953 121),Z6524,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4200 u29 29) u93 93),Z7542,(R u71 Z327 71)⟩,⟨(R u57 Z1245 57),(R Z5206 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u36 Z2259 36),Z5772,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u126 Z3209 126),(R (R Z6724 u68 68) u99 99),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z550,Z4528,(R Z7737 u28 28),Z550⟩,⟨Z1604,(R Z5316 u90 90),Z1604,Z1604⟩,⟨Z2435,(R Z6014 u68 68),Z2435,Z2435⟩,⟨Z3430,(R (R Z6843 u28 28) u68 68),Z3430,Z3430⟩⟩,⟨⟨(R u80 (R u78 Z799 78) 80),(R (R Z4818 u29 29) u93 93),(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,⟨(R u36 Z1833 36),Z5454,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u116 Z2640 116),Z6264,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3661,Z7033,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3895,(R Z7258 u99 99),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1108,(R Z5116 u84 84),Z1108,Z1108⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5626,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6572,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4286 u90 90),(R Z7593 u28 28),(R u71 Z364 71)⟩,⟨Z1361,(R (R Z5229 u29 29) u93 93),Z1361,Z1361⟩,⟨Z2297,(R Z5834 u117 117),Z2297,Z2297⟩,⟨(R u126 Z3291 126),(R Z6747 u68 68),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z599,Z4647,(R Z7756 u28 28),Z599⟩,⟨(R u80 Z1644 80),(R Z5341 u90 90),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R (R Z2479 u16 16) u64 64),Z6078,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3506,(R (R Z6866 u68 68) u99 99),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z856 65),Z4854,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1921 u117 117),Z5493,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2744,Z6368,Z2744,Z2744⟩,⟨Z3715,(R Z7097 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4024,(R (R Z7355 u28 28) u99 99),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5151 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2162,Z5709,Z2162,Z2162⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6626,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4350,(R Z7644 u28 28),(R u65 Z422 65)⟩,⟨Z1391,Z5261,Z1391,Z1391⟩,⟨Z2342,(R Z5926 u99 99),Z2342,Z2342⟩,⟨Z3323,(R Z6776 u68 68),Z3323,Z3323⟩⟩,⟨⟨(R u80 (R u78 Z689 78) 80),(R (R (R Z4754 u29 29) u84 84) u93 93),Z7808,(R u80 (R u78 Z689 78) 80)⟩,⟨(R Z1706 u99 99),(R Z5377 u90 90),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u57 Z2509 57),Z6138,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3546,Z6912,Z3546,Z3546⟩⟩,⟨⟨(R Z915 u90 90),Z4893,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1957,(R (R Z5534 u29 29) u93 93),Z1957,Z1957⟩,⟨(R Z2850 u56 56),Z6418,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3776,(R Z7129 u28 28),Z3776,Z3776⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37828 ok37828)
