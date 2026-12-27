import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s38526 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539297) (lf 8191246156226359771144) (lf 57349)) (node (lf 11068532865974057410602) (lf 7084324429206577840156) (lf 999890383721447462) (lf 11068532865974057410602)) (node (lf 1062970472097415308) (lf 1117009263874179126) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 61030076801067) (lf 1130494775062216712) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1155211) (lf 1026906486276390940) (lf 8781541968785162420236) (lf 1155211)) (node (lf 1515669) (lf 123155772080156) (lf 107759119499332) (lf 1515669)) (node (lf 52232775721031) (lf 7896161332227578953792) (lf 52232775721031) (lf 52232775721031)) (node (lf 974931) (lf 1130525562596212762) (lf 974931) (lf 974931))) (node (node (lf 1220629) (lf 105562444922938) (lf 7969741119849947774998) (lf 1220629)) (node (lf 14161584323) (lf 1080976068271767592) (lf 14161584323) (lf 14161584323)) (node (lf 1117012018962530504) (lf 8265105227498765598796) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 17249018097) (lf 1130512370872401982) (lf 17249018097) (lf 17249018097))) (node (node (lf 10671579287) (lf 117657073041494) (lf 11812012080) (lf 10671579287)) (node (lf 48933703852103) (lf 7822338316140471222316) (lf 48933703852103) (lf 48933703852103)) (node (lf 1859683) (lf 9150611998930776129622) (lf 1859683) (lf 1859683)) (node (lf 3359035) (lf 7969669054559328321544) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1204359) (lf 3309935) (lf 666609716033650700) (lf 1204359)) (node (lf 3288719403) (lf 85767947239452) (lf 855780693203468336) (lf 3288719403)) (node (lf 16040714439) (lf 126450951569462) (lf 16040714439) (lf 16040714439)) (node (lf 7315693613) (lf 1130494775330652172) (lf 7315693613) (lf 7315693613))) (node (node (lf 112711552966797) (lf 112159514787880) (lf 93468420816916) (lf 112711552966797)) (node (lf 34638576115739) (lf 954857684640038952) (lf 1071975465952673872) (lf 34638576115739)) (node (lf 119311441649815) (lf 7896125307828606435400) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859763) (lf 16846094424) (lf 1859763) (lf 1859763))) (node (node (lf 5838921751) (lf 900825483422728203) (lf 882787995705966614) (lf 5838921751)) (node (lf 97926681079912863791333380) (lf 7114276904) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6241869909) (lf 1035940071595622476) (lf 6241869909) (lf 6241869909)) (node (lf 3547567) (lf 1130525565549002822) (lf 3547567) (lf 3547567))) (node (node (lf 12013854883) (lf 136348770959450) (lf 13153992772) (lf 12013854883)) (node (lf 99135754527527676485877828) (lf 117659287601196) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13134604255219359170628) (lf 15435874394) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3195205) (lf 9127460872) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 93467883945996) (lf 10000343173)) (node (lf 16040452267) (lf 8412616103305648078876) (lf 1071964475802632260) (lf 16040452267)) (node (lf 6107603027) (lf 1035937872303685690) (lf 6107603027) (lf 6107603027)) (node (lf 131957436235982) (lf 1130507970007253012) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1433739) (lf 900814492802809900) (lf 7010555462912068419604) (lf 1433739)) (node (lf 96111964126363120197550110) (lf 131948911968296) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 48934106603593) (lf 8265105225299742343240) (lf 48934106603593) (lf 48934106603593)) (node (lf 136356019618006) (lf 1130500274902138922) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 1269787) (lf 1008916276754251848) (lf 118757591285786) (lf 1269787)) (node (lf 125908377182341) (lf 1117019159478976552) (lf 125908377182341) (lf 125908377182341)) (node (lf 1826911) (lf 1008922871206723668) (lf 1826911) (lf 1826911)) (node (lf 3293463) (lf 138004682096744) (lf 3293463) (lf 3293463))) (node (node (lf 88859811084653856798556166) (lf 15301959780) (lf 14899019870) (lf 88859811084653856798556166)) (node (lf 58829979607107) (lf 1116987273641803820) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407143526599) (lf 9150621013826612281444) (lf 131407143526599) (lf 131407143526599)) (node (lf 3457357) (lf 7305676339897124077576) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1630343) (lf 774704907143184412) (lf 7231889365801174908940) (lf 1630343)) (node (lf 106114751766673) (lf 8855392004271011168284) (lf 8781532989073698357310) (lf 106114751766673)) (node (lf 102762974708232082422267924) (lf 126450951569466) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13577312605488510992464) (lf 137998776270870) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11879456909) (lf 116557561364534) (lf 84672461881366) (lf 11879456909)) (node (lf 106115691389105) (lf 12885426216) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510288969) (lf 9150620998433449492552) (lf 6510288969) (lf 6510288969)) (node (lf 1007707) (lf 96764875636784) (lf 1007707) (lf 1007707))) (node (node (lf 10478164998020038606860) (lf 13690830859) (lf 909811792493494298) (lf 10478164998020038606860)) (node (lf 118211393167559) (lf 94564040261676) (lf 118211393167559) (lf 118211393167559)) (node (lf 1008928926440472734) (lf 1080980466318524500) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3457321) (lf 7010429355525432049672) (lf 3457321) (lf 3457321))) (node (node (lf 58827831894059) (lf 16644104312) (lf 101166210678822) (lf 58827831894059)) (node (lf 44535388872717) (lf 1080969471201902646) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129454243881) (lf 136355548954736) (lf 62129454243881) (lf 62129454243881)) (node (lf 3539287) (lf 7231979435594699227144) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 286727) (lf 3457381) (lf 8191264170624869285896) (lf 286727)) (node (lf 11068532865974057410572) (lf 8412490002516081475612) (lf 101166478917674) (lf 11068532865974057410572)) (node (lf 6376005711) (lf 14362001462) (lf 6376005711) (lf 6376005711)) (node (lf 109412288176133265261609002) (lf 1130507969201946632) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1155085) (lf 1116978478555529244) (lf 1071933684510752780) (lf 1155085)) (node (lf 65425170161703) (lf 8855473069064303984668) (lf 972886377069412422) (lf 65425170161703)) (node (lf 65427317907527) (lf 8265105220901695832128) (lf 65427317907527) (lf 65427317907527)) (node (lf 811091) (lf 16845717546) (lf 811091) (lf 811091))) (node (node (lf 10537312403) (lf 116557561364538) (lf 7969786155846221561878) (lf 10537312403)) (node (lf 15235342531) (lf 1008922871206674472) (lf 15235342531) (lf 15235342531)) (node (lf 52233044189211) (lf 112157300310092) (lf 52233044189211) (lf 52233044189211)) (node (lf 17248952513) (lf 1130525565012131902) (lf 17248952513) (lf 17248952513))) (node (node (lf 14966579351) (lf 1035945571099918422) (lf 1507408) (lf 14966579351)) (node (lf 48933166964745) (lf 918828889097732140) (lf 48933166964745) (lf 48933166964745)) (node (lf 15504023779) (lf 1080981565830152278) (lf 15504023779) (lf 15504023779)) (node (lf 3522875) (lf 6272586614173472079880) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335435) (lf 3441009) (lf 7453160222693544607756) (lf 1335435)) (node (lf 3154468903) (lf 10469457948) (lf 8191327243009885143088) (lf 3154468903)) (node (lf 62127843418185) (lf 868406) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175177901) (lf 1130512367516958732) (lf 16175177901) (lf 16175177901))) (node (node (lf 7527046286980976582794) (lf 125353654517800) (lf 108861583835156) (lf 7527046286980976582794)) (node (lf 94905178124558541550665754) (lf 1116987273641295912) (lf 1071975465952804952) (lf 94905178124558541550665754)) (node (lf 135804653068487) (lf 8486421118188385828936) (lf 135804653068487) (lf 135804653068487)) (node (lf 958565) (lf 1130496976098770982) (lf 958565) (lf 958565))) (node (node (lf 963857191810515078) (lf 1080969473014235200) (lf 999881586957221910) (lf 963857191810515078)) (node (lf 117111747289283) (lf 1026943867054456872) (lf 117111747289283) (lf 117111747289283)) (node (lf 6510321741) (lf 1117004865827848268) (lf 6510321741) (lf 6510321741)) (node (lf 3227913) (lf 1130522267282505802) (lf 3227913) (lf 3227913))) (node (node (lf 1417379) (lf 123154631311456) (lf 13288210502) (lf 1417379)) (node (lf 119310502125765) (lf 1008900881645305900) (lf 119310502125765) (lf 119310502125765)) (node (lf 15369789637) (lf 8855464099248444571744) (lf 15369789637) (lf 15369789637)) (node (lf 3260743) (lf 6272640657369000624136) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1155205) (lf 3187075) (lf 108861046964236) (lf 1155205)) (node (lf 8781505959783715651750) (lf 109961632350236) (lf 111063023091786) (lf 8781505959783715651750)) (node (lf 14430150867) (lf 13690830906) (lf 14430150867) (lf 14430150867)) (node (lf 1080995317645164718) (lf 1130525562193559572) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1695879) (lf 1080958477897957420) (lf 7969849205141493235732) (lf 1695879)) (node (lf 105565935485086) (lf 109955995090984) (lf 105565935485086) (lf 105565935485086)) (node (lf 66526963769431) (lf 1026930672914874440) (lf 66526963769431) (lf 66526963769431)) (node (lf 1693419988264583256) (lf 1130512369530224682) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 85232590831888008332066826) (lf 1026930675532202056) (lf 7010510430214329516058) (lf 85232590831888008332066826)) (node (lf 8412670170696942895236) (lf 868392) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 53332690001951) (lf 8486511196778003169364) (lf 53332690001951) (lf 53332690001951)) (node (lf 3162395) (lf 6124949611188743929864) (lf 3162395) (lf 3162395))) (node (node (lf 1035923583015338118) (lf 15436144742) (lf 7453250308979743342630) (lf 1035923583015338118)) (node (lf 99740291233317385788735498) (lf 136350985551916) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1108016365720846534) (lf 15301689444) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3244369) (lf 828759097586614280) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4899282953) (lf 864776899690758172) (lf 8191120057635816423436) (lf 4899282953)) (node (lf 864788446912544912) (lf 8855401011470265925660) (lf 8781541996272953114686) (lf 864788446912544912)) (node (lf 119311307530389) (lf 16107044922) (lf 119311307530389) (lf 119311307530389)) (node (lf 13577312604388730732592) (lf 16845586458) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1812111379) (lf 123154362794038) (lf 8191048005539336503318) (lf 1812111379)) (node (lf 1153027620231119024) (lf 1008916274136809512) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 119311441764553) (lf 13422641224) (lf 119311441764553) (lf 119311441764553)) (node (lf 1007677) (lf 1130522265537675312) (lf 1007677) (lf 1007677))) (node (node (lf 86321998758028) (lf 1008922873824018516) (lf 96768163708966) (lf 86321998758028)) (node (lf 127008023044291) (lf 11543199788) (lf 127008023044291) (lf 127008023044291)) (node (lf 53332690018385) (lf 131955623329876) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260715) (lf 7969660047360073564168) (lf 3260715) (lf 3260715))) (node (node (lf 90068884532267569981440010) (lf 85765799608348) (lf 7969849215037097885734) (lf 90068884532267569981440010)) (node (lf 100344827939107644646129676) (lf 963880277192015926) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 66528037642341) (lf 138000118751274) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473755) (lf 7969849198544423469064) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 548899) (lf 3424615) (lf 8191327221019652587528) (lf 548899)) (node (lf 15906218155) (lf 85765799723036) (lf 891806191687614506) (lf 15906218155)) (node (lf 7449731147) (lf 737334) (lf 7449731147) (lf 7449731147)) (node (lf 7584194667) (lf 137997836746760) (lf 7584194667) (lf 7584194667))) (node (node (lf 42333143932933) (lf 10470121500) (lf 82473304375316) (lf 42333143932933)) (node (lf 11437512780695877238806) (lf 10469851164) (lf 8191327255104513048646) (lf 11437512780695877238806)) (node (lf 103367511405016791359471638) (lf 125357211287616) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056439) (lf 2056376) (lf 2056439) (lf 2056439))) (node (node (lf 117108525670533) (lf 125353654517818) (lf 101165136740374) (lf 117108525670533)) (node (lf 1613893) (lf 1117009263874179112) (lf 1613893) (lf 1613893)) (node (lf 52232909840411) (lf 1008918473831350348) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195139) (lf 1130512371275055172) (lf 3195139) (lf 3195139))) (node (node (lf 2886000675) (lf 14362402902) (lf 15973417070) (lf 2886000675)) (node (lf 44535120437257) (lf 7896161321232462676012) (lf 44535120437257) (lf 44535120437257)) (node (lf 15504007331) (lf 136353804124246) (lf 15504007331) (lf 15504007331)) (node (lf 3375425) (lf 693629114774667272) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597603) (lf 3391859) (lf 6125012663782550487052) (lf 1597603)) (node (lf 7449468967) (lf 864776897476165660) (lf 891817192172601406) (lf 7449468967)) (node (lf 101553901350691461298487368) (lf 900825483422728250) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1080994217999302828) (lf 137998105378828) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 647199) (lf 131950724382760) (lf 122055723565076) (lf 647199)) (node (lf 4094124077) (lf 112155286749224) (lf 4094124077) (lf 4094124077)) (node (lf 9076798002144061571270) (lf 112163608428616) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147479) (lf 1130511269750145062) (lf 8121147479) (lf 8121147479))) (node (node (lf 1543675913) (lf 12886040640) (lf 1071939182069088278) (lf 1543675913)) (node (lf 125907840344261) (lf 1117015860944044072) (lf 125907840344261) (lf 125907840344261)) (node (lf 6241755165) (lf 136353133035596) (lf 6241755165) (lf 6241755165)) (node (lf 3162383) (lf 138003205521488) (lf 3162383) (lf 3162383))) (node (node (lf 1876141) (lf 15033524320) (lf 13556645962) (lf 1876141)) (node (lf 118760746303684) (lf 1026915280154820652) (lf 118760746303684) (lf 118760746303684)) (node (lf 61029942616135) (lf 126458870415456) (lf 61029942616135) (lf 61029942616135)) (node (lf 3424585) (lf 7453232278088559411208) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1613957) (lf 3416479) (lf 130851279847436) (lf 1613957)) (node (lf 62126769446957) (lf 918820093004709916) (lf 130854232637520) (lf 62126769446957)) (node (lf 14430134419) (lf 14362001466) (lf 14430134419) (lf 14430134419)) (node (lf 62129856946257) (lf 1130494776001740822) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7600842271574581133446) (lf 11543863340) (lf 891794095449096212) (lf 7600842271574581133446)) (node (lf 105565935485086) (lf 131948912001064) (lf 105565935485086) (lf 105565935485086)) (node (lf 8120901719) (lf 123158724870216) (lf 8120901719) (lf 8120901719)) (node (lf 141303956054201) (lf 1130525563669954602) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 711654513434574986) (lf 13422878792) (lf 828755800259641370) (lf 711654513434574986)) (node (lf 56630687899719) (lf 94561892745260) (lf 56630687899719) (lf 56630687899719)) (node (lf 12913153249393756454942) (lf 123159530176596) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3375389) (lf 7305541231908302716936) (lf 3375389) (lf 3375389))) (node (node (lf 57727649128487) (lf 136348770959466) (lf 7010555472807673069606) (lf 57727649128487)) (node (lf 927853687049044106) (lf 125351036928054) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1108016365720617126) (lf 1080990361923174502) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3424597) (lf 792708308187611144) (lf 3424597) (lf 3424597)))) (node (node (node (lf 900799099506311300) (lf 954848891969896476) (lf 792710507210866700) (lf 900799099506311300)) (node (lf 1080969475564863632) (lf 1026906483659063324) (lf 972881980096708670) (lf 1080969475564863632)) (node (lf 119311307415701) (lf 7896107289032050409536) (lf 119311307415701) (lf 119311307415701)) (node (lf 1153054011731837104) (lf 1130500273828397082) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 12013707411) (lf 9329000502) (lf 104463671476246) (lf 12013707411)) (node (lf 1597507) (lf 1117002666804314152) (lf 1597507) (lf 1597507)) (node (lf 136903762043081) (lf 7896161338824648720460) (lf 136903762043081) (lf 136903762043081)) (node (lf 14020074998952721350716) (lf 1130534360165761072) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 120956816359564) (lf 116557561544788) (lf 11140923430) (lf 120956816359564)) (node (lf 8486466154191170060422) (lf 7527172396562072010796) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1585320401323098192) (lf 117654858448982) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3178801) (lf 6124994647185017716744) (lf 3178801) (lf 3178801))) (node (node (lf 95668988559498) (lf 1008892084880736284) (lf 7453376409769309945894) (lf 95668988559498)) (node (lf 130305886871693) (lf 1080973869248479286) (lf 130305886871693) (lf 130305886871693)) (node (lf 66527500738601) (lf 138002266234954) (lf 66527500738601) (lf 66527500738601)) (node (lf 3277151) (lf 7305793433487435923464) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1204357) (lf 3441003) (lf 1071931485487693832) (lf 1204357)) (node (lf 130304007577741) (lf 10469425180) (lf 972878686393663536) (lf 130304007577741)) (node (lf 13893198023) (lf 1035953265466703926) (lf 13893198023) (lf 13893198023)) (node (lf 7584194661) (lf 1130534357481406472) (lf 7584194661) (lf 7584194661))) (node (node (lf 81000834017453136398098442) (lf 9328607272) (lf 7969669061156398088212) (lf 81000834017453136398098442)) (node (lf 34638710399019) (lf 94561624227880) (lf 972888577166475338) (lf 34638710399019)) (node (lf 122610110881991) (lf 9150666030031676768320) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056419) (lf 16845979722) (lf 2056419) (lf 2056419))) (node (node (lf 1237015) (lf 136348770959418) (lf 7305766419586253045782) (lf 1237015)) (node (lf 42336097181701) (lf 117654858416168) (lf 42336097181701) (lf 42336097181701)) (node (lf 104576584825608357357895706) (lf 1026932872340865100) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3350935) (lf 1130534361507938372) (lf 3350935) (lf 3350935))) (node (node (lf 1400995) (lf 125353654517850) (lf 122058542137406) (lf 1400995)) (node (lf 57730333810761) (lf 8855392013067104190508) (lf 57730333810761) (lf 57730333810761)) (node (lf 59930162520133) (lf 1080989262411497562) (lf 59930162520133) (lf 59930162520133)) (node (lf 3506497) (lf 96766150443016) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409359877) (lf 3252619) (lf 7010456379322219577356) (lf 1409359877)) (node (lf 12819243183) (lf 7527172387765978988572) (lf 104465953521726) (lf 12819243183)) (node (lf 101553901350691461298454544) (lf 12885426234) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13503521126143398363182) (lf 1130494775867523092) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1302673) (lf 1138728) (lf 7010510426915794632724) (lf 1302673)) (node (lf 4094009373) (lf 123151745204264) (lf 4094009373) (lf 4094009373)) (node (lf 9076798002144061472918) (lf 8412670170690432434248) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986667575) (lf 1130522264866586662) (lf 7986667575) (lf 7986667575))) (node (node (lf 153937533648916) (lf 954873077803057163) (lf 104463939911706) (lf 153937533648916)) (node (lf 125907571875973) (lf 1117018059967332392) (lf 125907571875973) (lf 125907571875973)) (node (lf 14832804045) (lf 963886875604074580) (lf 14832804045) (lf 14832804045)) (node (lf 3293455) (lf 1130525566756962392) (lf 3293455) (lf 3293455))) (node (node (lf 1368103) (lf 1117018060974129252) (lf 15972810832) (lf 1368103)) (node (lf 118760746287240) (lf 1035922479409578028) (lf 118760746287240) (lf 118760746287240)) (node (lf 65428391780423) (lf 131956428636256) (lf 65428391780423) (lf 65428391780423)) (node (lf 3342667) (lf 8781397851398063046664) (lf 3342667) (lf 3342667)))) (node (node (node (lf 581639) (lf 3539325) (lf 7453232280287582666764) (lf 581639)) (node (lf 91882494649641645491191824) (lf 954848888949997596) (lf 7305793463174249873470) (lf 91882494649641645491191824)) (node (lf 46734814781461) (lf 737338) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129856716849) (lf 1130507970141470742) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3288473609) (lf 109960491499574) (lf 8191327227616722354196) (lf 3288473609)) (node (lf 1441187619047702576) (lf 918839882200645672) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 66526426865737) (lf 9150611991234194735176) (lf 66526426865737) (lf 66526426865737)) (node (lf 136905708208312) (lf 1130507971886301232) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1286173) (lf 1026932874555457612) (lf 999900282681540634) (lf 1286173)) (node (lf 98531217821735768226848774) (lf 1080958476085542956) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123160269340878) (lf 9150611997831264501844) (lf 123160269340878) (lf 123160269340878)) (node (lf 3162407) (lf 630578721601978376) (lf 3162407) (lf 3162407))) (node (node (lf 1333122667058085896) (lf 1117024658312331376) (lf 855785095410728998) (lf 1333122667058085896)) (node (lf 1679437) (lf 136347495383094) (lf 1679437) (lf 1679437)) (node (lf 57731273498697) (lf 136354877866086) (lf 57731273498697) (lf 57731273498697)) (node (lf 3359063) (lf 101164197216264) (lf 3359063) (lf 3359063)))) (node (node (node (lf 106507) (lf 85770967400476) (lf 101164465651724) (lf 106507)) (node (lf 1466515) (lf 8412724189696705167388) (lf 891820483728162884) (lf 1466515)) (node (lf 972894631594852500) (lf 8855337980866691924032) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 140753663525040) (lf 1130512368456482842) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 14161207443) (lf 136348770959414) (lf 122055857782806) (lf 14161207443)) (node (lf 5570617411) (lf 112156226453544) (lf 5570617411) (lf 5570617411)) (node (lf 136904298930377) (lf 954875278302806092) (lf 136904298930377) (lf 136904298930377)) (node (lf 2105581) (lf 138002266783818) (lf 2105581) (lf 2105581))) (node (node (lf 6375596059) (lf 14228185172) (lf 104465416306736) (lf 6375596059)) (node (lf 44535120453701) (lf 900814490588217388) (lf 44535120453701) (lf 44535120453701)) (node (lf 1153045214564942040) (lf 9150593984532266614870) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3359031) (lf 7010438362724686807048) (lf 3359031) (lf 3359031))) (node (node (lf 33538124898317) (lf 1116978477548240924) (lf 1071947978161913894) (lf 33538124898317)) (node (lf 990904631520952460) (lf 1117004865827602486) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129453998121) (lf 1130488177992351752) (lf 62129453998121) (lf 62129453998121)) (node (lf 3440993) (lf 882780300735184904) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 155653) (lf 3375461) (lf 891787499989942280) (lf 155653)) (node (lf 11068532859376786292748) (lf 7379472334386467536924) (lf 1071947978162110502) (lf 11068532859376786292748)) (node (lf 1695823) (lf 14227767350) (lf 1695823) (lf 1695823)) (node (lf 61030076604459) (lf 1130496974085505032) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1269899) (lf 85771235967004) (lf 7969903243938975268876) (lf 1269899)) (node (lf 12349489300) (lf 8855464061865049227292) (lf 972885278631592004) (lf 12349489300)) (node (lf 52232775720983) (lf 8265096213702441074752) (lf 52232775720983) (lf 52232775720983)) (node (lf 974899) (lf 137999044902938) (lf 974899) (lf 974899))) (node (node (lf 5704425491) (lf 109960491499578) (lf 8191102048734865047574) (lf 5704425491)) (node (lf 15235326147) (lf 1117004865827602472) (lf 15235326147) (lf 15235326147)) (node (lf 1117015867454570696) (lf 8412679180088710447180) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 17249018081) (lf 1130514569895690302) (lf 17249018081) (lf 17249018081))) (node (node (lf 12819095707) (lf 1008923973335646294) (lf 130853695766576) (lf 12819095707)) (node (lf 57729796874311) (lf 918828888023990316) (lf 57729796874311) (lf 57729796874311)) (node (lf 6913040483) (lf 125358687682646) (lf 6913040483) (lf 6913040483)) (node (lf 3391803) (lf 8191029983444245594120) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335431) (lf 3342703) (lf 82472767504396) (lf 1335431)) (node (lf 3288719399) (lf 1026906483658801180) (lf 8781505959779352690736) (lf 3288719399)) (node (lf 16040845519) (lf 1080990361923141686) (lf 16040845519) (lf 16040845519)) (node (lf 7315497005) (lf 765688910721662988) (lf 7315497005) (lf 7315497005))) (node (node (lf 6346382602072256233604) (lf 117656804573224) (lf 96766955749396) (lf 6346382602072256233604)) (node (lf 34638576050203) (lf 963864884028997672) (lf 130849266532432) (lf 34638576050203)) (node (lf 135804250415255) (lf 918844281186779208) (lf 135804250415255) (lf 135804250415255)) (node (lf 1728691) (lf 16846143582) (lf 1728691) (lf 1728691))) (node (node (lf 84023517546408279781031942) (lf 105562445135936) (lf 882787997316579350) (lf 84023517546408279781031942)) (node (lf 112713432342723) (lf 131948912263208) (lf 112713432342723) (lf 112713432342723)) (node (lf 6241869901) (lf 8855473095452583051340) (lf 6241869901) (lf 6241869901)) (node (lf 3383707) (lf 138001997692998) (lf 3383707) (lf 3383707))) (node (node (lf 15235080355) (lf 1106010) (lf 122058944790596) (lf 15235080355)) (node (lf 99135754527523827993837576) (lf 94565114265644) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 13134604257418382426180) (lf 868442) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3162439) (lf 118756383326216) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1122437) (lf 3473785) (lf 12349177868) (lf 1122437)) (node (lf 12819226791) (lf 8486403079600620503068) (lf 108863999836230) (lf 12819226791)) (node (lf 5704933443) (lf 109958276907066) (lf 5704933443) (lf 5704933443)) (node (lf 131957436235950) (lf 1130512368053829652) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1695883) (lf 94567328858156) (lf 7969786154746709934100) (lf 1695883)) (node (lf 11732417495893935505438) (lf 136347495350312) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 66526426882133) (lf 963880278534307912) (lf 66526426882133) (lf 66526426882133)) (node (lf 2039929) (lf 138001058709546) (lf 2039929) (lf 2039929))) (node (node (lf 50031738724379) (lf 1008916277022687304) (lf 122056126218266) (lf 50031738724379)) (node (lf 8412670172896167502018) (lf 15435874344) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 53332690034775) (lf 1117009263874228308) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375385) (lf 5534653800828964536328) (lf 3375385) (lf 3375385))) (node (node (lf 88859811120685952419553286) (lf 126453166194790) (lf 15972810856) (lf 88859811120685952419553286)) (node (lf 99739700883462732043010058) (lf 11543593004) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135805726941383) (lf 126459138850916) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490125) (lf 7453250292487068925960) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1122313) (lf 85770967105564) (lf 7305676342096147333132) (lf 1122313)) (node (lf 132504104607917) (lf 9150539909450900865052) (lf 7969885257028256448574) (lf 132504104607917)) (node (lf 102762974726246480931749908) (lf 1080990361923141690) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13577312605488510992432) (lf 1130525562327777302) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11879456905) (lf 117656804573238) (lf 6125012669280108625942) (lf 11879456905)) (node (lf 141300197744825) (lf 918844280247222312) (lf 141300197744825) (lf 141300197744825)) (node (lf 8120967257) (lf 126457259802696) (lf 8120967257) (lf 8120967257)) (node (lf 1007675) (lf 138000521101360) (lf 1007675) (lf 1007675))) (node (node (lf 10478164998020038557708) (lf 963886877550231636) (lf 84669375315994) (lf 10478164998020038557708)) (node (lf 127007486189767) (lf 1026915279751823404) (lf 127007486189767) (lf 127007486189767)) (node (lf 122609909481630) (lf 1117009263874359380) (lf 122609909481630) (lf 122609909481630)) (node (lf 3522857) (lf 7305577260705321746440) (lf 3522857) (lf 3522857))) (node (node (lf 58827831861283) (lf 16643981323) (lf 1071957877524906022) (lf 58827831861283)) (node (lf 100344827939109294114947140) (lf 12885426230) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66527500755017) (lf 137998776573974) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359067) (lf 7305766411889671651336) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 286731) (lf 3506533) (lf 972852292208951304) (lf 286731)) (node (lf 11879686315) (lf 774704904928591900) (lf 972878685991010346) (lf 11879686315)) (node (lf 7449747535) (lf 125351037190198) (lf 7449747535) (lf 7449747535)) (node (lf 109412288176133265261412394) (lf 1130511267736879112) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 24740152582149) (lf 1116978478823964700) (lf 8191327223218675843084) (lf 24740152582149)) (node (lf 11437260579116744491030) (lf 9150620974244193681436) (lf 999907975236288582) (lf 11437260579116744491030)) (node (lf 52232641372183) (lf 117660629778496) (lf 52232641372183) (lf 52232641372183)) (node (lf 811059) (lf 11812118576) (lf 811059) (lf 811059))) (node (node (lf 117108525670547) (lf 117657073008698) (lf 855785094336987158) (lf 117108525670547)) (node (lf 14161633475) (lf 1026937269984591912) (lf 14161633475) (lf 14161633475)) (node (lf 51133398212635) (lf 1117004865827717196) (lf 51133398212635) (lf 51133398212635)) (node (lf 17248821441) (lf 104461859881022) (lf 17248821441) (lf 17248821441))) (node (node (lf 14966841503) (lf 1035945571368353878) (lf 14497022040) (lf 14966841503)) (node (lf 57729259986953) (lf 8855355984270085161004) (lf 57729259986953) (lf 57729259986953)) (node (lf 15369789635) (lf 14362165334) (lf 15369789635) (lf 15369789635)) (node (lf 3244351) (lf 7010456377123196321800) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597579) (lf 3457393) (lf 675616915288408076) (lf 1597579)) (node (lf 4228243499) (lf 7379562406379015110684) (lf 972874283515314224) (lf 4228243499)) (node (lf 44535388905489) (lf 1117024657037197366) (lf 44535388905489) (lf 44535388905489)) (node (lf 15906676941) (lf 1130514566540247052) (lf 15906676941) (lf 15906676941))) (node (node (lf 7527046286980775231620) (lf 126450682626059) (lf 111060607123476) (lf 7527046286980775231620)) (node (lf 94905178124558541550600218) (lf 11543085096) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122609976533143) (lf 918844282260521032) (lf 122609976533143) (lf 122609976533143)) (node (lf 958549) (lf 1130500274633703462) (lf 958549) (lf 958549))) (node (node (lf 117657878806662) (lf 1116998270033264704) (lf 82470352060438) (lf 117657878806662)) (node (lf 125907840311491) (lf 1035951066443415592) (lf 125907840311491) (lf 125907840311491)) (node (lf 6510321693) (lf 13691076684) (lf 6510321693) (lf 6510321693)) (node (lf 3178765) (lf 1130525565817438282) (lf 3178765) (lf 3178765))) (node (node (lf 15369347235) (lf 15033171975) (lf 118760544075846) (lf 15369347235)) (node (lf 110514274869385) (lf 8855446056262632734764) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676933) (lf 125359358771296) (lf 15906676933) (lf 15906676933)) (node (lf 3293511) (lf 828753600028393480) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221601413) (lf 3219847) (lf 111060070252556) (lf 13221601413)) (node (lf 1450033) (lf 7822338307344378200092) (lf 111063023288394) (lf 1450033)) (node (lf 14295916739) (lf 1008922871206674490) (lf 14295916739) (lf 14295916739)) (node (lf 131407076245678) (lf 1130534358286712852) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433759) (lf 1116987274916986924) (lf 855765300040679444) (lf 1433759)) (node (lf 12886466734) (lf 116553870164008) (lf 12886466734) (lf 12886466734)) (node (lf 6510288983) (lf 1117002666804461640) (lf 6510288983) (lf 6510288983)) (node (lf 1693419988130267224) (lf 1130514568553513002) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 85232590957989897477251082) (lf 1035937874786959432) (lf 7305658335394219212826) (lf 85232590957989897477251082)) (node (lf 8412670172895966150788) (lf 1117024657037197352) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 52232909938767) (lf 1008922871877861460) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195163) (lf 6493884492663606050824) (lf 3195163) (lf 3195163))) (node (node (lf 126455045701766) (lf 15435874315) (lf 8191120071929467584550) (lf 126455045701766)) (node (lf 113813212455107) (lf 109955995090998) (lf 113813212455107) (lf 113813212455107)) (node (lf 1108016365720846502) (lf 9150666049822886068324) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342673) (lf 7010555456314998652936) (lf 3342673) (lf 3342673)))) (node (node (node (lf 79791760605864921497911300) (lf 900805696441352220) (lf 7231916387398939181068) (lf 79791760605864921497911300)) (node (lf 1080969475564880044) (lf 9150548916650155622428) (lf 104460584615998) (lf 1080969475564880044)) (node (lf 117112149942421) (lf 16643981370) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192107185) (lf 1130494776270176282) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1812127763) (lf 123154631229494) (lf 91269531746326) (lf 1812127763)) (node (lf 140750441922744) (lf 1026930672914726952) (lf 140750441922744) (lf 140750441922744)) (node (lf 136903762043093) (lf 9150666034429723279432) (lf 136903762043093) (lf 136903762043093)) (node (lf 893021) (lf 1130525564072607792) (lf 893021) (lf 893021))) (node (node (lf 120956816408724) (lf 1008922874092453972) (lf 12349390886) (lf 120956816408724)) (node (lf 127008023109831) (lf 7379562415175108132908) (lf 127008023109831) (lf 127008023109831)) (node (lf 12986944728738600517712) (lf 136353669906516) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3391789) (lf 8191020976244990836744) (lf 3391789) (lf 3391789))) (node (node (lf 783720904639398026) (lf 900805692213231644) (lf 8191210143922015158310) (lf 783720904639398026)) (node (lf 100344827939109294114897932) (lf 109957203165238) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129454227529) (lf 138000521404464) (lf 62129454227529) (lf 62129454227529)) (node (lf 3490139) (lf 8191210127429340741640) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457383) (lf 972852293282758664) (lf 77978150488493595035746308)) (node (lf 130303739125901) (lf 900805692213346332) (lf 972870984980430890) (lf 130303739125901)) (node (lf 6375989319) (lf 1035951066443415606) (lf 6375989319) (lf 6375989319)) (node (lf 7315742821) (lf 1130522262853320712) (lf 7315742821) (lf 7315742821))) (node (node (lf 42334217805837) (lf 94567328481320) (lf 6124994653782087483412) (lf 42334217805837)) (node (lf 11437512784544503480342) (lf 9150666010240467468316) (lf 972886378143219782) (lf 11437512784544503480342)) (node (lf 122610110882003) (lf 1035933474525855808) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023651) (lf 12751642686) (lf 2023651) (lf 2023651))) (node (node (lf 14295474325) (lf 9329000506) (lf 972878684648833046) (lf 14295474325)) (node (lf 42336097181763) (lf 14227767336) (lf 42336097181763) (lf 42336097181763)) (node (lf 50033349713947) (lf 8855446073854818779212) (lf 50033349713947) (lf 50033349713947)) (node (lf 3252619) (lf 138001863278660) (lf 3252619) (lf 3252619))) (node (node (lf 3422871587) (lf 14362001419) (lf 107764890763326) (lf 3422871587)) (node (lf 57730333745221) (lf 8265096202707324796972) (lf 57730333745221) (lf 57730333745221)) (node (lf 1035953273856082082) (lf 1026943867054456922) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3408193) (lf 8191047997842755108872) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7158066364012550996100) (lf 3424627) (lf 6272586616372495335436) (lf 7158066364012550996100)) (node (lf 7449600047) (lf 8855301932278463594524) (lf 104465953325118) (lf 7449600047)) (node (lf 101553310987325458780586000) (lf 1026926274868150330) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1957999) (lf 1130534357749841932) (lf 1957999) (lf 1957999))) (node (node (lf 81605370723245044590002182) (lf 136348770959400) (lf 9932963860) (lf 81605370723245044590002182)) (node (lf 4094124061) (lf 116553870131240) (lf 4094124061) (lf 4094124061)) (node (lf 8191327264458147414166) (lf 7896161336625625464904) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147447) (lf 1130512369261789222) (lf 8121147447) (lf 8121147447))) (node (node (lf 5972877333) (lf 918844280247222283) (lf 91269800181786) (lf 5972877333)) (node (lf 112713432342661) (lf 15033172008) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101305045) (lf 963886874530332756) (lf 15101305045) (lf 15101305045)) (node (lf 3211535) (lf 138003608223824) (lf 3211535) (lf 3211535))) (node (node (lf 15369347205) (lf 1035953267949748324) (lf 13556842570) (lf 15369347205)) (node (lf 972888033719779464) (lf 8855464070661142249516) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 61029942616103) (lf 1080987063388291168) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490121) (lf 7969741112153366380552) (lf 3490121) (lf 3490121)))) (node (node (node (lf 73735) (lf 3441021) (lf 6494001588452941152268) (lf 73735)) (node (lf 62126769446953) (lf 8855355975473992138780) (lf 118759604682840) (lf 62126769446953)) (node (lf 963886882651390098) (lf 126450683035706) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 62129856946225) (lf 1130496975025029142) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1140957193) (lf 3892756487) (lf 891794097059708948) (lf 1140957193)) (node (lf 12819218590) (lf 136347495383080) (lf 12819218590) (lf 12819218590)) (node (lf 53332287332425) (lf 8486529204579442917448) (lf 53332287332425) (lf 53332287332425)) (node (lf 140754200477912) (lf 138000118644778) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 86871888846986) (lf 954875280517398604) (lf 765696604417376282) (lf 86871888846986)) (node (lf 98530627489893313900199942) (lf 900814488306368556) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 12913148743045081579550) (lf 8486529211176512684116) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3440925) (lf 7453115184498247565320) (lf 3440925) (lf 3440925))) (node (node (lf 57727112241161) (lf 1106026) (lf 7969786164642314584102) (lf 57727112241161)) (node (lf 113263389532298) (lf 126450682773558) (lf 113263389532298) (lf 113263389532298)) (node (lf 9076870067985174806694) (lf 15435907174) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473749) (lf 855785093397463048) (lf 3473749) (lf 3473749)))) (node (node (node (lf 109960357789828) (lf 954848892238331932) (lf 8781442889593360089100) (lf 109960357789828)) (node (lf 1466419) (lf 85769021243420) (lf 8781623061066245931070) (lf 1466419)) (node (lf 121510330671253) (lf 8265042170506912530496) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507124990128) (lf 138001058578458) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 14161191059) (lf 131948911968267) (lf 111060741341206) (lf 14161191059)) (node (lf 4765294659) (lf 13422362664) (lf 4765294659) (lf 4765294659)) (node (lf 123709622493385) (lf 954875277229064268) (lf 123709622493385) (lf 123709622493385)) (node (lf 2105595) (lf 104465953628222) (lf 2105595) (lf 2105595))) (node (node (lf 1302559) (lf 1080980467862077524) (lf 111062083518506) (lf 1302559)) (node (lf 8486466157489772093574) (lf 7822320301741961707564) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 123710025212121) (lf 14362034262) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244337) (lf 6272568599774962565128) (lf 3244337) (lf 3244337))) (node (node (lf 1417261) (lf 1026906483658653724) (lf 909818391173873702) (lf 1417261)) (node (lf 121509793800333) (lf 1117002666804314166) (lf 121509793800333) (lf 121509793800333)) (node (lf 57731139051561) (lf 1130480481410842632) (lf 57731139051561) (lf 57731139051561)) (node (lf 3318163) (lf 7453367386077380771848) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3457387) (lf 81373255860236) (lf 1335429)) (node (lf 15906218125) (lf 864776894657544220) (lf 101166881767472) (lf 15906218125)) (node (lf 14966972619) (lf 125351439925302) (lf 14966972619) (lf 14966972619)) (node (lf 7584194637) (lf 1130485979237498892) (lf 7584194637) (lf 7584194637))) (node (node (lf 95118293082253) (lf 105562444922920) (lf 675621314945531924) (lf 95118293082253)) (node (lf 34638710399003) (lf 94561892663336) (lf 1071967769371410506) (lf 34638710399003)) (node (lf 135804653084887) (lf 131954281152576) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056403) (lf 958544) (lf 2056403) (lf 2056403))) (node (node (lf 3691175955) (lf 1105978) (lf 7969849206241004863510) (lf 3691175955)) (node (lf 55531042054213) (lf 1080981565829988392) (lf 55531042054213) (lf 55531042054213)) (node (lf 104576584816600607743361050) (lf 8855464088253328293964) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3449251) (lf 1130514570432561222) (lf 3449251) (lf 3449251))) (node (node (lf 1466531) (lf 126450683035659) (lf 12751536190) (lf 1466531)) (node (lf 48933703852041) (lf 9150539918246993887276) (lf 48933703852041) (lf 48933703852041)) (node (lf 59930430971973) (lf 15301640282) (lf 59930430971973) (lf 59930430971973)) (node (lf 3522881) (lf 12349145096) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630585349) (lf 3375481) (lf 7231817308207136849932) (lf 4630585349)) (node (lf 16040468655) (lf 7822320292945868685340) (lf 909834889216999492) (lf 16040468655)) (node (lf 101553901350691461164236816) (lf 918844280247222330) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13503516619794991923246) (lf 1130496974890811412) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1433745) (lf 94567328596012) (lf 7969741118750436147220) (lf 1433745)) (node (lf 1564735) (lf 125351036895272) (lf 1564735) (lf 1564735)) (node (lf 9076798001593970114710) (lf 954873079279550536) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130791) (lf 1130525563401519142) (lf 16712130791) (lf 16712130791))) (node (node (lf 1261056275651919880) (lf 963880280480464968) (lf 107762474844186) (lf 1261056275651919880)) (node (lf 125908377247941) (lf 15301640232) (lf 125908377247941) (lf 125908377247941)) (node (lf 14832803997) (lf 8855401042256591503444) (lf 14832803997) (lf 14832803997)) (node (lf 3326223) (lf 1130534362850115672) (lf 3326223) (lf 3326223))) (node (node (lf 30239724216359) (lf 1117018061242564708) (lf 122060286967896) (lf 30239724216359)) (node (lf 1663051) (lf 8855473077860397006892) (lf 1663051) (lf 1663051)) (node (lf 61029808136231) (lf 136354475212896) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375437) (lf 6494019600652427411464) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1122439) (lf 3383707) (lf 747674510937079820) (lf 1122439)) (node (lf 91882494649641645491159056) (lf 8265096193911231774748) (lf 882809985938522174) (lf 91882494649641645491159056)) (node (lf 51133264076869) (lf 15033172026) (lf 51133264076869) (lf 51133264076869)) (node (lf 62129722695761) (lf 1130511268676403222) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5435957257) (lf 112155286749195) (lf 972858890352525332) (lf 5435957257)) (node (lf 175926223028284) (lf 954868679756480552) (lf 175926223028284) (lf 175926223028284)) (node (lf 5973385289) (lf 125357748158536) (lf 5973385289) (lf 5973385289)) (node (lf 140754200232120) (lf 1130511270421233712) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 15944730714125) (lf 112159515033676) (lf 101165405372442) (lf 15944730714125)) (node (lf 98531217821735768159698950) (lf 1116987273641377836) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1008928926440472734) (lf 125358553464916) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3227943) (lf 81372987424776) (lf 3227943) (lf 3227943))) (node (node (lf 1333122667527872520) (lf 16107233392) (lf 891813892429758502) (lf 1333122667527872520)) (node (lf 44535388921925) (lf 475190) (lf 44535388921925) (lf 44535388921925)) (node (lf 57731273498665) (lf 1117024657037197418) (lf 57731273498665) (lf 57731273498665)) (node (lf 3408215) (lf 972878683709308936) (lf 3408215) (lf 3408215)))) (node (node (node (lf 221195) (lf 85771235835932) (lf 972878683977744396) (lf 221195)) (node (lf 1515699) (lf 1008892085552283676) (lf 7969885260326791331908) (lf 1515699)) (node (lf 990909030104334484) (lf 109964048269376) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 958515) (lf 1130514567479771162) (lf 958515) (lf 958515))) (node (node (lf 12013756563) (lf 1105974) (lf 10067181590) (lf 12013756563)) (node (lf 6644359235) (lf 1008918473160097832) (lf 6644359235) (lf 6644359235)) (node (lf 9150593986187843240136) (lf 8855392030659290234956) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 2105565) (lf 16845832272) (lf 2105565) (lf 2105565))) (node (node (lf 4228112407) (lf 14227767307) (lf 108863462883376) (lf 4228112407)) (node (lf 48933166964805) (lf 8855337969871575646252) (lf 48933166964805) (lf 48933166964805)) (node (lf 140752589668572) (lf 123159664394326) (lf 140752589668572) (lf 140752589668572)) (node (lf 3408183) (lf 7305586267904576503816) (lf 3408183) (lf 3408183))) (node (node (lf 59926403964941) (lf 10469310492) (lf 8191327237512327004198) (lf 59926403964941)) (node (lf 1062962225558880396) (lf 13690830902) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 66527500509225) (lf 9127763976) (lf 66527500509225) (lf 66527500509225)) (node (lf 3473761) (lf 7453376393276635529224) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 286725) (lf 3391845) (lf 8781541966586139164680) (lf 286725)) (node (lf 90673421238059478307651596) (lf 7527046286976412385308) (lf 828759099868315690) (lf 90673421238059478307651596)) (node (lf 5436465227) (lf 117653784674358) (lf 5436465227) (lf 5436465227)) (node (lf 58830516477995) (lf 1130500272620437512) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1400971) (lf 1080949681536499740) (lf 909804097522712588) (lf 1400971)) (node (lf 34638307680295) (lf 125354795368476) (lf 909835983359918150) (lf 34638307680295)) (node (lf 48934106488855) (lf 9150539929242110165056) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007715) (lf 1130534358689366042) (lf 1007715) (lf 1007715))) (node (node (lf 5704491029) (lf 112159514787898) (lf 7453250300183650320406) (lf 5704491029)) (node (lf 13624729795) (lf 13690830888) (lf 13624729795) (lf 13624729795)) (node (lf 1117015867454554312) (lf 117661435084876) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 17249018049) (lf 138001460625470) (lf 17249018049) (lf 17249018049))) (node (node (lf 14966579355) (lf 1026938371845161046) (lf 12752191550) (lf 14966579355)) (node (lf 44535120453641) (lf 8265060173910305767468) (lf 44535120453641) (lf 44535120453641)) (node (lf 7181475939) (lf 8855473100950141190230) (lf 7181475939) (lf 7181475939)) (node (lf 3473723) (lf 675614717875765256) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597575) (lf 3375473) (lf 828744804203675660) (lf 1597575)) (node (lf 4228259887) (lf 85769020981276) (lf 8781541988576371720240) (lf 4228259887)) (node (lf 1071978770998051014) (lf 15435874358) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175177957) (lf 1130496974353940492) (lf 16175177957) (lf 16175177957))) (node (node (lf 7526974222789667537028) (lf 9328869416) (lf 12349243412) (lf 7526974222789667537028)) (node (lf 32439015923739) (lf 1026915279751708712) (lf 999917871512141912) (lf 32439015923739)) (node (lf 122609976631495) (lf 8265060189303468556360) (lf 122609976631495) (lf 122609976631495)) (node (lf 1126035161941164210) (lf 2056296) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 118208171532435) (lf 1026926277485690944) (lf 909809593470238742) (lf 118208171532435)) (node (lf 117111478853827) (lf 136347495645224) (lf 117111478853827) (lf 117111478853827)) (node (lf 6241869853) (lf 126457528238156) (lf 6241869853) (lf 6241869853)) (node (lf 3178761) (lf 1130534361642156102) (lf 3178761) (lf 3178761))) (node (node (lf 12013887651) (lf 737291) (lf 13154189380) (lf 12013887651)) (node (lf 99135754527527676485877768) (lf 11543461932) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13134604257418583777348) (lf 16107044954) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 3211591) (lf 122054918258696) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221568645) (lf 3506553) (lf 104463000387596) (lf 13221568645)) (node (lf 16040452263) (lf 8855337961075482624028) (lf 108864000032838) (lf 16040452263)) (node (lf 5704933395) (lf 13422362682) (lf 5704933395) (lf 5704933395)) (node (lf 1080995317645164718) (lf 1130514567077117972) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1302663) (lf 1026915282369413164) (lf 792714905257377812) (lf 1302663)) (node (lf 11732417495893667069982) (lf 442408) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 5973401685) (lf 9150548940839411433544) (lf 5973401685) (lf 5973401685)) (node (lf 13872496543863466164312) (lf 1130507971483648042) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 50031738740763) (lf 1026930675263766600) (lf 6272640667264605274138) (lf 50031738740763)) (node (lf 7822338331541218279556) (lf 131948912394280) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 53332690034767) (lf 14227816532) (lf 53332690034767) (lf 53332690034767)) (node (lf 3490073) (lf 5682227753418909384712) (lf 3490073) (lf 3490073))) (node (node (lf 88859811120685952352403462) (lf 1080990363735162982) (lf 828755801064947750) (lf 88859811120685952352403462)) (node (lf 99740291179273090748661770) (lf 9150666019036560490540) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 135805726941351) (lf 1080989262411546724) (lf 135805726941351) (lf 135805726941351)) (node (lf 3178833) (lf 7969759126551875895304) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2751537157) (lf 85771235541020) (lf 7453250294686092181516) (lf 2751537157)) (node (lf 132503030833297) (lf 116558702215196) (lf 8191246185913173721150) (lf 132503030833297)) (node (lf 102762974726248130400518164) (lf 15435874362) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13577312605488510795824) (lf 137998776467478) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 96766755176584) (lf 9060433974) (lf 828747003898052630) (lf 96766755176584)) (node (lf 141300197695665) (lf 954873077803057192) (lf 141300197695665) (lf 141300197695665)) (node (lf 8120901705) (lf 1080973869248757832) (lf 8120901705) (lf 8120901705)) (node (lf 1007725) (lf 972874284387729456) (lf 1007725) (lf 1007725))) (node (node (lf 86322065875085) (lf 963886877818667092) (lf 1071941381092147226) (lf 86322065875085)) (node (lf 127008023060679) (lf 94565114003500) (lf 127008023060679) (lf 127008023060679)) (node (lf 1843297) (lf 14227947604) (lf 1843297) (lf 1843297)) (node (lf 3162411) (lf 7453151213295266594824) (lf 3162411) (lf 3162411))) (node (node (lf 90067113590792198824411146) (lf 16644137080) (lf 7305766428382346068006) (lf 90067113590792198824411146)) (node (lf 100344237589254090412032012) (lf 918844280247222326) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66527500754985) (lf 137999045009434) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391835) (lf 7453340364479616499720) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 286739) (lf 3539301) (lf 999873890375827464) (lf 286739)) (node (lf 97318390292621) (lf 9150359765465805717532) (lf 101166479114282) (lf 97318390292621)) (node (lf 5302214727) (lf 126450683035702) (lf 5302214727) (lf 5302214727)) (node (lf 109412288167125515646877738) (lf 1130512367248523272) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 42333143965709) (lf 10470088732) (lf 8781623033578455236620) (lf 42333143965709)) (node (lf 11437512784544503578662) (lf 126454307012636) (lf 108858631127110) (lf 11437512784544503578662)) (node (lf 103367511432038939215151174) (lf 12885639232) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 679987) (lf 11812167728) (lf 679987) (lf 679987))) (node (node (lf 14295408787) (lf 9060433978) (lf 882806692101259286) (lf 14295408787)) (node (lf 15235375299) (lf 1035944469373550632) (lf 15235375299) (lf 15235375299)) (node (lf 52232909905995) (lf 13690945612) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162371) (lf 138001460822078) (lf 3162371) (lf 3162371))) (node (node (lf 999903581552459926) (lf 1080981567642140758) (lf 14899675230) (lf 999903581552459926)) (node (lf 48933703852101) (lf 9150503889449974857772) (lf 48933703852101) (lf 48933703852101)) (node (lf 15369789603) (lf 9150666042126304673878) (lf 15369789603) (lf 15369789603)) (node (lf 3277119) (lf 7305604282303086018568) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1335443) (lf 3482023) (lf 675616916899020812) (lf 1335443)) (node (lf 7449468971) (lf 8265006121918684200988) (lf 8781623053369664536624) (lf 7449468971)) (node (lf 62128917192781) (lf 16107044918) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906676909) (lf 137998105182220) (lf 15906676909) (lf 15906676909))) (node (node (lf 253969) (lf 126453166161960) (lf 9932767252) (lf 253969)) (node (lf 94905178115550791936065562) (lf 3892756520) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 135804653068439) (lf 8855355999663247949896) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023543) (lf 138001058676774) (lf 2023543) (lf 2023543))) (node (node (lf 117658348609670) (lf 12886007872) (lf 8191327228716233981974) (lf 117658348609670)) (node (lf 125908377182403) (lf 123152416636968) (lf 125908377182403) (lf 125908377182403)) (node (lf 6241820749) (lf 9150666036628746534988) (lf 6241820749) (lf 6241820749)) (node (lf 3195149) (lf 138002266128458) (lf 3195149) (lf 3195149))) (node (node (lf 1876131) (lf 15033491552) (lf 122059079008326) (lf 1876131)) (node (lf 119310502125705) (lf 9150593961442522431532) (lf 119310502125705) (lf 119310502125705)) (node (lf 129757741859012) (lf 8855473106447699329120) (lf 129757741859012) (lf 129757741859012)) (node (lf 3342663) (lf 7010510420318724866056) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1220741) (lf 3375485) (lf 118756651761676) (lf 1220741)) (node (lf 35737416605737) (lf 8265060165114212745244) (lf 118759604551760) (lf 35737416605737)) (node (lf 14295916691) (lf 1117009263874179130) (lf 14295916691) (lf 14295916691)) (node (lf 1974385) (lf 1130488178931875862) (lf 1974385) (lf 1974385))) (node (node (lf 1695903) (lf 11543830572) (lf 7453367392674450538516) (lf 1695903)) (node (lf 12886466718) (lf 6040272936) (lf 12886466718) (lf 12886466718)) (node (lf 66526426882121) (lf 13422510152) (lf 66526426882121) (lf 66526426882121)) (node (lf 141303956299961) (lf 138000118448170) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 85232590957989897410068490) (lf 109960491778120) (lf 7453232287984164061210) (lf 85232590957989897410068490)) (node (lf 8412670172896167501956) (lf 16107044904) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 52232909938719) (lf 8855446078252865290324) (lf 52232909938719) (lf 52232909938719)) (node (lf 3244315) (lf 7010393326728413020168) (lf 3244315) (lf 3244315))) (node (node (lf 126455515504774) (lf 15436177510) (lf 765703203097755686) (lf 126455515504774)) (node (lf 113263389532354) (lf 112155286782006) (lf 113263389532354) (lf 113263389532354)) (node (lf 1071983720075411622) (lf 131956697071716) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3375445) (lf 7969786148149640167432) (lf 3375445) (lf 3375445)))) (node (node (node (lf 79174032212100) (lf 900805696709787676) (lf 7305703363693911605260) (lf 79174032212100)) (node (lf 1080961229026328720) (lf 117658213859356) (lf 1071961172301447230) (lf 1080961229026328720)) (node (lf 121510599237829) (lf 7527172407557188288576) (lf 121510599237829) (lf 121510599237829)) (node (lf 141303419363505) (lf 765696606900404250) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10134659219) (lf 125353654517814) (lf 96767089967126) (lf 10134659219)) (node (lf 140750441922736) (lf 1035937872303685672) (lf 140750441922736) (lf 140750441922736)) (node (lf 123709622509769) (lf 131954818023496) (lf 123709622509769) (lf 123709622509769)) (node (lf 892989) (lf 138000521297968) (lf 892989) (lf 892989))) (node (node (lf 120956816408716) (lf 1026937272333533268) (lf 104464745218086) (lf 120956816408716)) (node (lf 7896134315035445444742) (lf 9150449846254446313516) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1585320401457348696) (lf 1008923970718351446) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3457325) (lf 666607518621007880) (lf 3457325) (lf 3457325))) (node (node (lf 95669055742090) (lf 918820090991149084) (lf 855775195645329446) (lf 95669055742090)) (node (lf 121509793849541) (lf 1026930672914726966) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129454227497) (lf 138001460928574) (lf 62129454227497) (lf 62129454227497)) (node (lf 3162463) (lf 855758702970912776) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 1106053) (lf 3359083) (lf 999873891047030792) (lf 1106053)) (node (lf 11879686285) (lf 1026906483658768412) (lf 1071950177185366058) (lf 11879686285)) (node (lf 7449731143) (lf 1117015860944044086) (lf 7449731143) (lf 7449731143)) (node (lf 7315742797) (lf 1130525561388253192) (lf 7315742797) (lf 7315742797))) (node (node (lf 81000833945388945089052676) (lf 9060139048) (lf 6493929535256949604372) (lf 81000833945388945089052676)) (node (lf 16711688377) (lf 131951865233436) (lf 999907975907491910) (lf 16711688377)) (node (lf 119311441748167) (lf 126456722931776) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023635) (lf 16845881406) (lf 2023635) (lf 2023635))) (node (node (lf 14295408773) (lf 131948912001035) (lf 101165136936982) (lf 14295408773)) (node (lf 46734412161093) (lf 1008923970718318632) (lf 46734412161093) (lf 46734412161093)) (node (lf 104576584825608357357961290) (lf 9150593979034708475980) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3260675) (lf 1130522266879852612) (lf 3260675) (lf 3260675))) (node (node (lf 6644097059) (lf 14362435670) (lf 12751339582) (lf 6644097059)) (node (lf 48933166948361) (lf 8412670155297269645356) (lf 48933166948361) (lf 48933166948361)) (node (lf 1876069) (lf 1117015860944044122) (lf 1876069) (lf 1876069)) (node (lf 3440961) (lf 91268592222216) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1089541) (lf 3506547) (lf 6493947545257412608012) (lf 1089541)) (node (lf 11879702699) (lf 9150449837458353291292) (lf 972881985465417790) (lf 11879702699)) (node (lf 101553901283135817486237712) (lf 105560230330426) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129856929895) (lf 1130485979774369812) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1187979) (lf 1105960) (lf 130851816718356) (lf 1187979)) (node (lf 4362575917) (lf 117653515976744) (lf 4362575917) (lf 4362575917)) (node (lf 9076798002144061571222) (lf 954873078205808712) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986798679) (lf 1130514568285077542) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972877321) (lf 918844284475113544) (lf 93468823470106) (lf 5972877321)) (node (lf 125908377215173) (lf 1035953265466703912) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101305037) (lf 8265105231896812109908) (lf 15101305037) (lf 15101305037)) (node (lf 3244303) (lf 16845176912) (lf 3244303) (lf 3244303))) (node (node (lf 1876101) (lf 125353654567012) (lf 14496235600) (lf 1876101)) (node (lf 110514207752328) (lf 9150611975841031946284) (lf 110514207752328) (lf 110514207752328)) (node (lf 57731273252903) (lf 15033253984) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195211) (lf 8191102041038283653128) (lf 3195211) (lf 3195211)))) (node (node (node (lf 188423) (lf 3473789) (lf 828753600296828940) (lf 188423)) (node (lf 91880723694654925561987088) (lf 9150503880653881835548) (lf 1071978769453793374) (lf 91880723694654925561987088)) (node (lf 1744981) (lf 7114276922) (lf 1744981) (lf 1744981)) (node (lf 62129856913489) (lf 792716006044074006) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3288473613) (lf 9328607286) (lf 909808493958610964) (lf 3288473613)) (node (lf 1581121) (lf 475176) (lf 1581121) (lf 1581121)) (node (lf 66526963769429) (lf 1026930673317609544) (lf 66526963769429) (lf 66526963769429)) (node (lf 140754200477880) (lf 1130534359763107882) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 85772310036618) (lf 112159514902604) (lf 792718202181648410) (lf 85772310036618)) (node (lf 98531217785703672605851654) (lf 1026915279751790636) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123710025162959) (lf 1026937270387376212) (lf 123710025162959) (lf 123710025162959)) (node (lf 3490077) (lf 630578719991365640) (lf 3490077) (lf 3490077))) (node (node (lf 57727649128457) (lf 868363) (lf 8191147093527231856678) (lf 57727649128457)) (node (lf 112163810721930) (lf 7114014774) (lf 112163810721930) (lf 112163810721930)) (node (lf 62129454243941) (lf 9150666050922397696102) (lf 62129454243941) (lf 62129454243941)) (node (lf 3490133) (lf 882806691161735176) (lf 3490133) (lf 3490133)))) (node (node (node (lf 109960827576452) (lf 963856091224653852) (lf 882806691430170636) (lf 109960827576452)) (node (lf 3959873587) (lf 1116978477548650524) (lf 999903577860980798) (lf 3959873587)) (node (lf 990910679573217476) (lf 8412616123096857378880) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1153054011731837104) (lf 1130507970409906202) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10403111059) (lf 131950724382774) (lf 10066984982) (lf 10403111059)) (node (lf 6644342851) (lf 954875276826345512) (lf 6644342851) (lf 6644342851)) (node (lf 136904298930389) (lf 8265096220299510841420) (lf 136904298930389) (lf 136904298930389)) (node (lf 2056429) (lf 138001461477438) (lf 2056429) (lf 2056429))) (node (node (lf 2080595991) (lf 1080980468130512980) (lf 130853293113386) (lf 2080595991)) (node (lf 8486466157489704943750) (lf 8412616112101741101100) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1153045214564942040) (lf 8412724221582542372950) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3309873) (lf 6493929528659879837704) (lf 3309873) (lf 3309873))) (node (node (lf 33538393350187) (lf 1035913683047612444) (lf 8781559997477323096102) (lf 33538393350187)) (node (lf 130305886822541) (lf 13422362678) (lf 130305886822541) (lf 130305886822541)) (node (lf 66528037642313) (lf 1130484879457419272) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375457) (lf 882780299124572168) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597573) (lf 3211631) (lf 7231790286609372577804) (lf 1597573)) (node (lf 1062946280693907596) (lf 900805692213379100) (lf 1071957878195994672) (lf 1062946280693907596)) (node (lf 16040714443) (lf 1080989262411497526) (lf 16040714443) (lf 16040714443)) (node (lf 7584194605) (lf 1130488178260787212) (lf 7584194605) (lf 7584194605))) (node (node (lf 112710479126669) (lf 109960223064104) (lf 84672327663636) (lf 112710479126669)) (node (lf 33539064422427) (lf 864785690750451752) (lf 999917870841004112) (lf 33539064422427)) (node (lf 122610110881943) (lf 136352327729216) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056371) (lf 2056272) (lf 2056371) (lf 2056371))) (node (node (lf 5838659603) (lf 475147) (lf 8191210135125922136086) (lf 5838659603)) (node (lf 55531042086981) (lf 1117010363385823272) (lf 55531042086981) (lf 55531042086981)) (node (lf 1810525) (lf 9150611993433217990732) (lf 1810525) (lf 1810525)) (node (lf 3482023) (lf 138001997496390) (lf 3482023) (lf 3482023))) (node (node (lf 1859747) (lf 9329000538) (lf 130854635290686) (lf 1859747)) (node (lf 57729796874249) (lf 116559775957036) (lf 57729796874249) (lf 57729796874249)) (node (lf 107598678076773038304280644) (lf 126450951569498) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3547567) (lf 104462731952136) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3408249) (lf 7453178237092054122508) (lf 4630683653)) (node (lf 11745452199) (lf 900805693421453340) (lf 107764488208452) (lf 11745452199)) (node (lf 1728595) (lf 954873077803057210) (lf 1728595) (lf 1728595)) (node (lf 132507192058063) (lf 792714906532446228) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1695889) (lf 900814492534374444) (lf 747678908983590932) (lf 1695889)) (node (lf 35738356244535) (lf 126450682740776) (lf 35738356244535) (lf 35738356244535)) (node (lf 1777753) (lf 9150539933640156676168) (lf 1777753) (lf 1777753)) (node (lf 16712130775) (lf 91267720347686) (lf 16712130775) (lf 16712130775))) (node (node (lf 153937533648904) (lf 109960223211592) (lf 108861986488346) (lf 153937533648904)) (node (lf 117111747289221) (lf 126450951569448) (lf 117111747289221) (lf 117111747289221)) (node (lf 14832738461) (lf 9150548947436481200212) (lf 14832738461) (lf 14832738461)) (node (lf 3227927) (lf 138003608305758) (lf 3227927) (lf 3227927))) (node (node (lf 56628540153895) (lf 15301927012) (lf 14496366680) (lf 56628540153895)) (node (lf 58829979623499) (lf 126455380754476) (lf 58829979623499) (lf 58829979623499)) (node (lf 108203214782563847118798886) (lf 1035953265735155812) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391821) (lf 828755799051681800) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1237127) (lf 136348770959367) (lf 8781397853597086302220) (lf 1237127)) (node (lf 106114751783085) (lf 8412670146501176623132) (lf 7969876249829001691198) (lf 106114751783085)) (node (lf 102762974726248130400632900) (lf 125351439925306) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129722695729) (lf 1130512368188047382) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5436219409) (lf 112159514787894) (lf 8781650059574266019860) (lf 5436219409)) (node (lf 175926223028272) (lf 1026926274868150312) (lf 175926223028272) (lf 175926223028272)) (node (lf 8120901717) (lf 1035937872572366920) (lf 8120901717) (lf 8120901717)) (node (lf 2056315) (lf 1130512369932877872) (lf 2056315) (lf 2056315))) (node (node (lf 33537051025421) (lf 1117004867103031372) (lf 8191210137324945391642) (lf 33537051025421)) (node (lf 118210990497987) (lf 11543167020) (lf 118210990497987) (lf 118210990497987)) (node (lf 123160269340830) (lf 8855473099850629562452) (lf 123160269340830) (lf 123160269340830)) (node (lf 3309863) (lf 6124985639985762959368) (lf 3309863) (lf 3309863))) (node (node (lf 1400875) (lf 16107044875) (lf 909828290939273254) (lf 1400875)) (node (lf 44535388921869) (lf 900825483422728246) (lf 44535388921869) (lf 44535388921869)) (node (lf 66528037642343) (lf 16107044970) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424599) (lf 101164197412872) (lf 3424599) (lf 3424599)))) (node (node (node (lf 352267) (lf 1008892087766876188) (lf 101164465848332) (lf 352267)) (node (lf 12416606357) (lf 8855446047466539712540) (lf 891820485338775620) (lf 12416606357)) (node (lf 990910679573102740) (lf 8486421113790339317824) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1007735) (lf 137999044706330) (lf 1007735) (lf 1007735))) (node (node (lf 14161240211) (lf 442379) (lf 828753600967917590) (lf 14161240211)) (node (lf 13356277955) (lf 1026932871938015272) (lf 13356277955) (lf 13356277955)) (node (lf 1008925627905638600) (lf 9150539935839179931724) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1941725) (lf 138003608961118) (lf 1941725) (lf 1941725))) (node (node (lf 6375596055) (lf 14228217940) (lf 11811815472) (lf 6375596055)) (node (lf 57729259987013) (lf 9150485875051465343020) (lf 57729259987013) (lf 57729259987013)) (node (lf 140752589668568) (lf 1026938369899003990) (lf 140752589668568) (lf 140752589668568)) (node (lf 3424567) (lf 7453160220494521352200) (lf 3424567) (lf 3424567))) (node (node (lf 33538393350157) (lf 774704901438930972) (lf 972868785957175334) (lf 33538393350157)) (node (lf 1062970472097464460) (lf 1035944469373550646) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 61030211084331) (lf 9127813128) (lf 61030211084331) (lf 61030211084331)) (node (lf 3490145) (lf 891787498379329544) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 548869) (lf 3424613) (lf 909801896888844296) (lf 548869)) (node (lf 11068532865973856059404) (lf 774704903854850076) (lf 909828291207708714) (lf 11068532865973856059404)) (node (lf 5436465223) (lf 117654858416182) (lf 5436465223) (lf 5436465223)) (node (lf 109412288176133265261609034) (lf 138001058430984) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1663115) (lf 1080949681804935196) (lf 8781559983183671934988) (lf 1663115)) (node (lf 34638307581975) (lf 1035913683316555804) (lf 8781560015069509140550) (lf 34638307581975)) (node (lf 52232641470535) (lf 116561118134336) (lf 52232641470535) (lf 52232641470535)) (node (lf 1007699) (lf 16845684774) (lf 1007699) (lf 1007699))) (node (node (lf 5704425477) (lf 116557292929082) (lf 8191120063133374562326) (lf 5704425477)) (node (lf 14161600707) (lf 963886874261880872) (lf 14161600707) (lf 14161600707)) (node (lf 52233044189259) (lf 1008918473160212556) (lf 52233044189259) (lf 52233044189259)) (node (lf 17248952545) (lf 1130522266477199422) (lf 17248952545) (lf 17248952545))) (node (node (lf 12819095703) (lf 1026938372113596502) (lf 13289062470) (lf 12819095703)) (node (lf 57730333745223) (lf 8412634126500250615852) (lf 57730333745223) (lf 57730333745223)) (node (lf 7181492323) (lf 126458199326806) (lf 7181492323) (lf 7181492323)) (node (lf 3506491) (lf 84671522357256) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1204363) (lf 3408241) (lf 7231799293808627335180) (lf 1204363)) (node (lf 7449485359) (lf 1116978477548388380) (lf 972874282441506864) (lf 7449485359)) (node (lf 53331750395977) (lf 131948912394294) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175177933) (lf 1130507969470382092) (lf 16175177933) (lf 16175177933))) (node (node (lf 7527046280383705464964) (lf 123154362794024) (lf 104463537258516) (lf 7527046280383705464964)) (node (lf 94905178124558541550665770) (lf 1080958476085461032) (lf 8781650096957661364312) (lf 94905178124558541550665770)) (node (lf 118211661586583) (lf 8412634141893413404744) (lf 118211661586583) (lf 118211661586583)) (node (lf 991349) (lf 16846274670) (lf 991349) (lf 991349))) (node (node (lf 86871553228934) (lf 1080969471201902603) (lf 972859988790345750) (lf 86871553228934)) (node (lf 125907571876035) (lf 737320) (lf 125907571876035) (lf 125907571876035)) (node (lf 6510321749) (lf 1080976068272013388) (lf 6510321749) (lf 6510321749)) (node (lf 3211529) (lf 138002265931850) (lf 3211529) (lf 3211529))) (node (node (lf 15235113123) (lf 1138778) (lf 130855037943876) (lf 15235113123)) (node (lf 99135754527527676485861384) (lf 8412724198492798189612) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906676963) (lf 16643981402) (lf 15906676963) (lf 15906676963)) (node (lf 3227975) (lf 9127657480) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000375941) (lf 3539321) (lf 107761535320076) (lf 10000375941)) (node (lf 16040583343) (lf 9150485866255372320796) (lf 1071965575314260038) (lf 16040583343)) (node (lf 6107619411) (lf 112156226453562) (lf 6107619411) (lf 6107619411)) (node (lf 131957436039342) (lf 137998642053140) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1433735) (lf 94567328989228) (lf 855785094202769428) (lf 1433735)) (node (lf 11732412989545260630046) (lf 105557411708968) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332287348809) (lf 117661166649416) (lf 53332287348809) (lf 53332287348809)) (node (lf 1693419988264583272) (lf 1130511270018580522) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 85231410240267290920763402) (lf 1026930672914726923) (lf 828753601236353050) (lf 85231410240267290920763402)) (node (lf 8412634141899923931268) (lf 136347495776296) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 53332690034719) (lf 8412724220483030745172) (lf 53332690034719) (lf 53332690034719)) (node (lf 3522841) (lf 76974940848136) (lf 3522841) (lf 3522841))) (node (node (lf 95668720124038) (lf 1117019160754192486) (lf 7010528451209908797478) (lf 95668720124038)) (node (lf 99740291233317385855918090) (lf 131952938975276) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407143297191) (lf 1117018059967381604) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211601) (lf 8191120055436793167880) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2751602697) (lf 85771235573788) (lf 765688907835981836) (lf 2751602697)) (node (lf 132504104607889) (lf 8265105201110486532124) (lf 891817186803892286) (lf 132504104607889)) (node (lf 119311307530437) (lf 868410) (lf 119311307530437) (lf 119311307530437)) (node (lf 13577312605488242360368) (lf 1130534358420930582) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1204243) (lf 9328869430) (lf 7010456384819777716246) (lf 1204243)) (node (lf 106115624272048) (lf 963880277192015912) (lf 106115624272048) (lf 106115624272048)) (node (lf 123709622509781) (lf 1117002666804592712) (lf 123709622509781) (lf 123709622509781)) (node (lf 1007709) (lf 972874284790382640) (lf 1007709) (lf 1007709))) (node (node (lf 121506572230797) (lf 116557561413716) (lf 93469628776486) (lf 121506572230797)) (node (lf 118211393151171) (lf 1116987273641410604) (lf 118211393151171) (lf 118211393151171)) (node (lf 53332690051153) (lf 9150666041026793046100) (lf 53332690051153) (lf 53332690051153)) (node (lf 3195179) (lf 666607517010395144) (lf 3195179) (lf 3195179))) (node (node (lf 90068884532267570048622602) (lf 774704900767809564) (lf 7453340380972290916390) (lf 90068884532267570048622602)) (node (lf 100344827939109294114947084) (lf 954873077803057206) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 57731273269289) (lf 2056309) (lf 57731273269289) (lf 57731273269289)) (node (lf 3440987) (lf 855758701360300040) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 548883) (lf 3359079) (lf 74773770665992) (lf 548883)) (node (lf 11611234445) (lf 94568469331996) (lf 7453340383171314171946) (lf 11611234445)) (node (lf 6375989323) (lf 7114276918) (lf 6375989323) (lf 6375989323)) (node (lf 1941613) (lf 1130514566271811592) (lf 1941613) (lf 1941613))) (node (node (lf 42334217707533) (lf 10469212171) (lf 1071933684510949388) (lf 42334217707533)) (node (lf 11437512784544503578646) (lf 1080949679992946716) (lf 1071965570347958342) (lf 11437512784544503578646)) (node (lf 103367511432038939215151126) (lf 123158187999296) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 111830139851395718072385586) (lf 16845766704) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10537312389) (lf 9328869434) (lf 891813891356016662) (lf 10537312389)) (node (lf 8338874188302428700867) (lf 1080980466318344232) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 52232909905947) (lf 8412724216084984234060) (lf 52232909905947) (lf 52232909905947)) (node (lf 3187075) (lf 1130534361105285182) (lf 3187075) (lf 3187075))) (node (node (lf 1335331) (lf 1117010364392734806) (lf 1507432) (lf 1335331)) (node (lf 57729796874309) (lf 112161729380396) (lf 57729796874309) (lf 57729796874309)) (node (lf 15504007363) (lf 131955757547606) (lf 15504007363) (lf 15504007363)) (node (lf 3350935) (lf 7453178234893030866952) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3359091) (lf 84671790792716) (lf 1597587)) (node (lf 4228243495) (lf 8412580074508629049372) (lf 1071953475720249392) (lf 4228243495)) (node (lf 62128917192777) (lf 16643981366) (lf 62128917192777) (lf 62128917192777)) (node (lf 15906480301) (lf 1130525561656688652) (lf 15906480301) (lf 15906480301))) (node (node (lf 385055) (lf 9329000488) (lf 118757188632596) (lf 385055)) (node (lf 4362575931) (lf 109955995058216) (lf 4362575931) (lf 4362575931)) (node (lf 135804116066455) (lf 9150503904843137646664) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147495) (lf 1130507971215212582) (lf 8121147495) (lf 8121147495))) (node (node (lf 963857191810515078) (lf 12885426187) (lf 972859989864153110) (lf 963857191810515078)) (node (lf 117111747322053) (lf 1080987063388209192) (lf 117111747322053) (lf 117111747322053)) (node (lf 6241820701) (lf 131955086458956) (lf 6241820701) (lf 6241820701)) (node (lf 3244301) (lf 1130534361910591562) (lf 3244301) (lf 3244301))) (node (node (lf 1417349) (lf 15033171979) (lf 13288407110) (lf 1417349)) (node (lf 119310502109321) (lf 123156845821996) (lf 119310502109321) (lf 119310502109321)) (node (lf 1892455) (lf 9150621011627589025888) (lf 1892455) (lf 1892455)) (node (lf 3408201) (lf 7305658325498614562824) (lf 3408201) (lf 3408201)))) (node (node (node (lf 13221666949) (lf 3391869) (lf 9396092940) (lf 13221666949)) (node (lf 62125695672361) (lf 8412634117704157593628) (lf 12348883024) (lf 62125695672361)) (node (lf 14430134467) (lf 14227767354) (lf 14430134467) (lf 14430134467)) (node (lf 62129856946281) (lf 16845553686) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1695919) (lf 11543085067) (lf 882786896194338836) (lf 1695919)) (node (lf 105565935485086) (lf 125351036928040) (lf 105565935485086) (lf 105565935485086)) (node (lf 5973401673) (lf 9150593976835685220424) (lf 5973401673) (lf 5973401673)) (node (lf 136905775325369) (lf 1130522265135022122) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 87421711769747) (lf 1080973871060746312) (lf 8191102050933888303130) (lf 87421711769747)) (node (lf 1630279) (lf 16643981352) (lf 1630279) (lf 1630279)) (node (lf 105784551419033653416149022) (lf 9150593983432754987092) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277083) (lf 7231754255613330292744) (lf 3277083) (lf 3277083))) (node (node (lf 26940786663433) (lf 131950724382826) (lf 828759099599880230) (lf 26940786663433)) (node (lf 927853687049044106) (lf 6040272950) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1108012517094375590) (lf 136354743648356) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3391829) (lf 8191147077034557440008) (lf 3391829) (lf 3391829)))) (node (node (node (lf 900799099506311300) (lf 918820095219302428) (lf 7453277316283856453644) (lf 900799099506311300)) (node (lf 1080969475564880016) (lf 1008892084881145884) (lf 8191327250706466537534) (lf 1080969475564880016)) (node (lf 121510599237781) (lf 7822320312737077985344) (lf 121510599237781) (lf 121510599237781)) (node (lf 140753663541484) (lf 1130496975293464602) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10403094675) (lf 126453166161974) (lf 12349259798) (lf 10403094675)) (node (lf 140750441873584) (lf 1080973869248479272) (lf 140750441873584) (lf 140750441873584)) (node (lf 136904298930391) (lf 136352864600136) (lf 136904298930391) (lf 136904298930391)) (node (lf 761917) (lf 1071953476190060592) (lf 761917) (lf 761917))) (node (node (lf 990878240020267148) (lf 1026937272601968724) (lf 122056931524646) (lf 990878240020267148)) (node (lf 8486430125394151096454) (lf 105564659515436) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1585320401457315920) (lf 1026938369496268886) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522861) (lf 82472499068936) (lf 3522861) (lf 3522861))) (node (node (lf 94569476931722) (lf 954848888546983964) (lf 8781505954281794551846) (lf 94569476931722)) (node (lf 130305886871749) (lf 109958276907062) (lf 130305886871749) (lf 130305886871749)) (node (lf 66527500738633) (lf 138001997799494) (lf 66527500738633) (lf 66527500738633)) (node (lf 3244383) (lf 8781505937789120135176) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 1138821) (lf 3391851) (lf 8781650052977196253192) (lf 1138821)) (node (lf 15906250925) (lf 1116978477548355612) (lf 855785096081817648) (lf 15906250925)) (node (lf 7449862223) (lf 15033172022) (lf 7449862223) (lf 7449862223)) (node (lf 7315742765) (lf 137997836943368) (lf 7315742765) (lf 7315742765))) (node (node (lf 81000834017446539126980612) (lf 9328574504) (lf 7010438369321756573716) (lf 81000834017446539126980612)) (node (lf 16644571321) (lf 136349911810076) (lf 1071965570348154950) (lf 16644571321)) (node (lf 119311441748119) (lf 12885770304) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023603) (lf 16845946950) (lf 2023603) (lf 2023603))) (node (node (lf 954848892909928580) (lf 131950724382778) (lf 1071957876451164182) (lf 954848892909928580)) (node (lf 55530505183301) (lf 1026938369496236072) (lf 55530505183301) (lf 55530505183301)) (node (lf 104576584825608357357961242) (lf 123158993305676) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3318163) (lf 1130525565414785092) (lf 3318163) (lf 3318163))) (node (node (lf 1368227) (lf 123154631229530) (lf 118760007204926) (lf 1368227)) (node (lf 57729259970569) (lf 954857686116761644) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731139264581) (lf 15033172058) (lf 57731139264581) (lf 57731139264581)) (node (lf 3473729) (lf 93467615510536) (lf 3473729) (lf 3473729)))) (node (node (node (lf 872488965) (lf 3539315) (lf 828747003226963980) (lf 872488965)) (node (lf 11879702695) (lf 105563585773596) (lf 999903583229689918) (lf 11879702695)) (node (lf 101553901350691461298487312) (lf 1116998268757737530) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 13503521126143666798638) (lf 16845537300) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1187975) (lf 327691) (lf 6494001592850987663380) (lf 1187975)) (node (lf 4362575901) (lf 6040240168) (lf 4362575901) (lf 4362575901)) (node (lf 9076770979996205891734) (lf 8265096218100487585864) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986798647) (lf 137999850012710) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972860937) (lf 954873081225707592) (lf 12349292570) (lf 5972860937)) (node (lf 117111478853765) (lf 1080989262411497512) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101304989) (lf 8412679184486756958292) (lf 15101304989) (lf 15101304989)) (node (lf 3260687) (lf 138004682096720) (lf 3260687) (lf 3260687))) (node (node (lf 125355869618308) (lf 1080989264223535204) (lf 852048) (lf 125355869618308)) (node (lf 118760746303624) (lf 125355869110316) (lf 118760746303624) (lf 118760746303624)) (node (lf 61029808365639) (lf 9150666047623862812768) (lf 61029808365639) (lf 61029808365639)) (node (lf 3244363) (lf 747672311913824264) (lf 3244363) (lf 3244363)))) (node (node (node (lf 319495) (lf 3506557) (lf 7010510422517748121612) (lf 319495)) (node (lf 91882494582086001678942224) (lf 112160655638556) (lf 130854232637544) (lf 91882494582086001678942224)) (node (lf 51132995625029) (lf 131948912263226) (lf 51132995625029) (lf 51132995625029)) (node (lf 62129856913457) (lf 1130500273559961622) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5435957261) (lf 109960223064118) (lf 81370840432660) (lf 5435957261)) (node (lf 35738356260913) (lf 900825483422728232) (lf 35738356260913) (lf 35738356260913)) (node (lf 6510288981) (lf 8855464086054305038408) (lf 6510288981) (lf 6510288981)) (node (lf 1153058410315055288) (lf 855780694075883568) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 86871821664394) (lf 1008918476045942860) (lf 909828290133966874) (lf 86871821664394)) (node (lf 98531217821732469624815622) (lf 94565113970732) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123710025162911) (lf 8855464092651374805076) (lf 123710025162911) (lf 123710025162911)) (node (lf 3522845) (lf 8190984947447971807240) (lf 3522845) (lf 3522845))) (node (node (lf 1333122667527872550) (lf 1138794) (lf 8781442903887011250214) (lf 1333122667527872550)) (node (lf 113263322349706) (lf 131948912001078) (lf 113263322349706) (lf 113263322349706)) (node (lf 66527500755045) (lf 131956831289446) (lf 66527500755045) (lf 66527500755045)) (node (lf 3539285) (lf 891813890416492552) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1138699) (lf 963856091493089308) (lf 909828289194442764) (lf 1138699)) (node (lf 1466531) (lf 10469720092) (lf 1071961172301643838) (lf 1466531)) (node (lf 990910679573217428) (lf 900825485704495168) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 140753663541424) (lf 1130511268944838682) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 12013723795) (lf 136348502523958) (lf 118757322850326) (lf 12013723795)) (node (lf 5033746499) (lf 963882476215304232) (lf 5033746499) (lf 5033746499)) (node (lf 136903762026697) (lf 8412670172889455689804) (lf 136903762026697) (lf 136903762026697)) (node (lf 2056413) (lf 138001998348358) (lf 2056413) (lf 2056413))) (node (node (lf 4228112411) (lf 1117009264881107028) (lf 12349472816) (lf 4228112411)) (node (lf 1646665) (lf 8486403088396713525292) (lf 1646665) (lf 1646665)) (node (lf 123709958095064) (lf 8855446079352376918102) (lf 123709958095064) (lf 123709958095064)) (node (lf 3326257) (lf 828744803935240200) (lf 3326257) (lf 3326257))) (node (node (lf 26941055131661) (lf 1080949679992406044) (lf 91266445082662) (lf 26941055131661)) (node (lf 1062970472097464516) (lf 1035940071326974006) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 66528037642281) (lf 1130485978969063432) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408225) (lf 7969876220142187741192) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 7453151215494289850380) (lf 1138823)) (node (lf 1433647) (lf 918820090991296540) (lf 855780691592855600) (lf 1433647)) (node (lf 14966972615) (lf 15301640246) (lf 14966972615) (lf 14966972615)) (node (lf 7315693645) (lf 16845471756) (lf 7315693645) (lf 7315693645))) (node (node (lf 112710479093893) (lf 109960491499560) (lf 91269397528596) (lf 112710479093893)) (node (lf 34638576115755) (lf 900814488306286632) (lf 118754235842640) (lf 34638576115755)) (node (lf 135804250415303) (lf 7822338331533634011208) (lf 135804250415303) (lf 135804250415303)) (node (lf 1859795) (lf 14496522328) (lf 1859795) (lf 1859795))) (node (node (lf 3691241495) (lf 1138746) (lf 7453367393773962166294) (lf 3691241495)) (node (lf 97926090784102505085681668) (lf 14362001448) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510321755) (lf 125358016593996) (lf 6510321755) (lf 6510321755)) (node (lf 3514795) (lf 1130522267014070342) (lf 3514795) (lf 3514795))) (node (node (lf 11476983971) (lf 136348502523994) (lf 111063828348996) (lf 11476983971)) (node (lf 57730333745161) (lf 8265105209906579554348) (lf 57730333745161) (lf 57730333745161)) (node (lf 13134604257418583777378) (lf 1080990361923141722) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3178821) (lf 108860778528776) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9463472261) (lf 3424633) (lf 91268860657676) (lf 9463472261)) (node (lf 12819226795) (lf 8265042150715703230492) (lf 107764488405060) (lf 12819226795)) (node (lf 5839167571) (lf 109957203165242) (lf 5839167571) (lf 5839167571)) (node (lf 132507192058031) (lf 1130500273425743892) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1302667) (lf 900814488306286603) (lf 828755799856988180) (lf 1302667)) (node (lf 34638576148527) (lf 7113981992) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332287348821) (lf 116561655005256) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577781975) (lf 1130534359494672422) (lf 16577781975) (lf 16577781975))) (node (node (lf 153937533632520) (lf 109960491647048) (lf 111061009776666) (lf 153937533632520)) (node (lf 125907840311429) (lf 1080990361923141672) (lf 125907840311429) (lf 125907840311429)) (node (lf 1008927826794610844) (lf 117661971955796) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3277079) (lf 1130534363252768862) (lf 3277079) (lf 3277079))) (node (node (lf 88858040197222780681601030) (lf 15301640203) (lf 130856380121176) (lf 88858040197222780681601030)) (node (lf 58829979639883) (lf 1080958476085968940) (lf 58829979639883) (lf 58829979639883)) (node (lf 108203214755541699262988326) (lf 8855473108646722584676) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3440973) (lf 7010528434717234380808) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1368199) (lf 85771235426332) (lf 828755799320117260) (lf 1368199)) (node (lf 132504104607919) (lf 954848890023739420) (lf 882809987549134910) (lf 132504104607919)) (node (lf 102762974726248130400632852) (lf 15301640250) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129454063665) (lf 1130514567211335702) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9731940489) (lf 116557292929078) (lf 1071938082557460500) (lf 9731940489)) (node (lf 175926223011888) (lf 1116998268757737512) (lf 175926223011888) (lf 175926223011888)) (node (lf 66526963769417) (lf 8855473093253559795784) (lf 66526963769417) (lf 66526963769417)) (node (lf 1007723) (lf 1130514568956166192) (lf 1007723) (lf 1007723))) (node (node (lf 10478164998020038606868) (lf 13691314252) (lf 891797393983979546) (lf 10478164998020038606868)) (node (lf 127007083520195) (lf 864785690750566444) (lf 127007083520195) (lf 127007083520195)) (node (lf 123160269275294) (lf 126458065109076) (lf 123160269275294) (lf 123160269275294)) (node (lf 3408169) (lf 6493920521460625080328) (lf 3408169) (lf 3408169))) (node (node (lf 58827831877675) (lf 16107266160) (lf 999900283486847014) (lf 58827831877675)) (node (lf 42336231399437) (lf 105560230330422) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454243913) (lf 16643981418) (lf 62129454243913) (lf 62129454243913)) (node (lf 3490135) (lf 1071957875511640072) (lf 3490135) (lf 3490135)))) (node (node (node (lf 614411) (lf 1026906486007955484) (lf 7453376395475658784780) (lf 614411)) (node (lf 1466517) (lf 9150593952646429409308) (lf 972885277557784644) (lf 1466517)) (node (lf 1761367) (lf 112163071557696) (lf 1761367) (lf 1761367)) (node (lf 974947) (lf 1130522264061280282) (lf 974947) (lf 974947))) (node (node (lf 7748434236364146507923) (lf 1138742) (lf 7010510428015306260502) (lf 7748434236364146507923)) (node (lf 13624713411) (lf 112157300195368) (lf 13624713411) (lf 13624713411)) (node (lf 1117015867454570708) (lf 116561923440716) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 140754267504860) (lf 1130511271360757822) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 6375858207) (lf 117656804606038) (lf 122057602613296) (lf 6375858207)) (node (lf 40136939708425) (lf 109962706092076) (lf 40136939708425) (lf 40136939708425)) (node (lf 140752589652184) (lf 8855464093750886432854) (lf 140752589652184) (lf 140752589652184)) (node (lf 3522871) (lf 675614716265152520) (lf 3522871) (lf 3522871))) (node (node (lf 11068316686594672508940) (lf 774704901707366428) (lf 8781623047872106397734) (lf 11068316686594672508940)) (node (lf 8707854107422429315212) (lf 116555346772022) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 59930564976683) (lf 16845438984) (lf 59930564976683) (lf 59930564976683)) (node (lf 3514795) (lf 7969885227341442498568) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p38526 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e949cd8e892622073c6ff42598c86192c326840304b14c46123822300ae4dd4201864b0c8e16bc32693112791504e34e869b2826061c0c1828101fd504e9f99411848e0b4a9f9d4112737504c9cd8173059a03bc00c808302a6016c37b93ff02e14e6e02d81732736006409393f2a82b033c16953f3a7e6393aa09cdff039e2aaaa08c24b0ee94e6e02d939aa7473b2c98b8ec8a7434dd49d18b488eeb500c75393670d321a443ba93a51bfe073c9d08e99262e174c74b85bb16854e8603f841127423a24a07c085047e07b40f99374a81b06442dd81c4a81720e43ad54099ca638ec0988e028eeb016c02b8227008601b405c80bb01be0b3c9cb8e1f1d3a0b5498d80790eea07dc744540790721ca2a02ce0f262e3832a01d3671d0d50063018eb4a7ff037c03653fd9d6a4c5c75953af80aa02cc9d78122a7f7037405953f990b61e029fbc0cd05a54fd698b8f1ca7e705d473453f19d6a16ec78d53ef90961cb29b9d37304ad4fb67358e7b0b764c5c73c52d18d1e1bc4968882ea7d73c749f08f32a7d3167c9c1c68f2706200a9f3c6351b454f9602480a2a7c7212c3b353ada75a1d6a9f0c41f27754f7e02580a6a7bb020401f80a2a7b7017403793ab8dee00fc020816e8e33104420a8f1a8e2f1eb405987190e751c3e3ac875d0e1e1c5c39287ab27551c4e38993d98e6a02ca631d3a5044e4e9c7378ec91d9a380c20a86591b3e318c0a293d781661cc439a870f0e261c943d393aba75601aa9eac0b306aa1cd49e9c8390f4d083e10781eca7a3015c02c8eb2a79f01f411393cf081619646e88d9f18c6077c12b87710e1e1cc43ac80b32792051473553cf9d6e3c749e484150eba1c5c3d5835506b20bdc23f8f27279b106c2b153cb831e07c29e4c19103814f1e2dd82f706b54f1637982ef05954f0e17b848b06b54f062dd8354a77f00b40f853bd847e07c29ddc4ab0ac54ee676f93171db94ede98b8f20a76b39e498b8e7a8eeb0374205877484b3096405953b3808201b29d8c05f26c94ebe39e93ad90721cd23bac0b30cb2096639c82590e2e1dd29d5c00706a94ea63018e5ea74f01ec03e8e6ea74b037406c8e108e9f207c3a753a383be2b529d0c60316914e7e17082caa73b12c409453758446015c9ba82d505954e6e9b4806ca733212c3a553978dea0874042823f272b06640f8539390921e8a9c8c40700b205e405987310e6a1c3c38987c50f4e10cc2a18352a71f212c399538d8106054a9c5c6f305960b4c11c82eea71302e4134538783060b329c2c0ed024d4e0e42d882ea603021c9805381807e01b240bc851102d4dfe3ae80b30e2e1ce29bec08302ae4dee00c802d036d4dde0419376a6f306440df537781ea055a9bac25526e702cc3b888490e614dc6209840f26df3c9498b8f2ea6db031406382d2a6d7010c0365369817202ec169536780be090c9b2c197038d4d8e02d80729057017c121819703911c7638e882aa6c31bdc34d833508e90b36041815685970b3406582caa6bf091c32580cd059d4d76197877f8a7211d2390c7210efd068e27586d6834306840d186a4a6b713dc36946c988be1f54364871f8e3e21129acc52b0ad94d5e04e8400a6ab050c0af5337a66e1e029a9c6b506a212329a8c7fd0e3e1e6416d534f8e021b4a3c8c19b00651c8e3918790a69b11242759348a697112429d9349822611da9a3c7910ef3216c3bc53458f9e21443fb53438d4e1b229a0c121051d20ce419868e8ea71d4c3e8c8410fa11f8e3f1885b0ea14cfe07d86a48e8b1c7c3a2533d80d2133c7c047eb8fd61ffc3c3533b8f9a4ce642d87e2a66f216c41d53358a6e05b23ecc85b0fb14cce133825f01a14cc635c84cb265f0484247532d8d324b5238dc6f110a61c6c403859ea65708f40f553298a7218ac19d83f6a64f13d438186d2a64b15ac991c83f10821fe2990c5ad0dfa11d298fc6ab098210fc22e531d803200bc1a2531b810a066411f81eaa633016c071806c879f0c141e75317810e106418283d699ef2bd467e85f119ed4c4e989900b07063ffa98ac7030db54c4e986900f070e3ff2988c2570eb221243b8530f817202f42af530d87320e04801530b8f52207c39f53098186032401953078d521694982c6f1100e2104429419b83360674352530380c210641b6530188360f5a97fc6bd0ab14bf603086d30d761af41ba52fb8cde19e411d92f98846034297bc53507f94bd6349869f09690006003800107060d4c9718434a5e71c1436d52f1880a10da977c05b00d91fb642487eca5db03b408b52eb8a6a1002974c4f90db54b9e31786fea5cb016c0718070a5c71e8c970c8490f8912e611d8648879f021c20c83ce896712e434a84b28abb383c2888e148ab315740668558a5bf113c22892daa5bb1bc416c884f10a21e4a96dc1b5035a00ca96cc6b309c61b2296bc69b25ab14f437f52d38a2a1bc43f192d190b62132967c6e10c2a0ef430552cd8d4e1b1c2cf92cb907a20164288804a5931b842918623258f0804962c6f10eda20b442a52c38c5e4b0629a86fea57f1b8429183bd0a354af628f8516a5771a9c35884d10d914ae634f86950b9e172412281c6a56f1a9c35986c8a56b112c2268032a567185c5a252b18dc609d415e82af054d4abe28f86e10a86111c28a52ad837a075a362c6a70d894aae214842f1a29) (ReplayFast.packedGroup 6 0x3b5257cd46b0232061c1608e3715f23aec7848e81291e3b441518e910822105478bd3b71e553a46a478ed1032238dc740807b02e6033405f805301661ccc39a884b10721d9c3d381e90c063cac98b83d71e420bc417f85bb28ee3c5a57cd46b023205cc029841728da2be4a39807b01661cd441c87a727823a1c06593cb1d22073ca3153cb819602fc9e54e91882e05cc029807b01661cdc40f87f10de6061c176878b0b7652547488e990a225242a4ac5af082e05cc06680cb018a02fc7818f011d8a14440f8803106ea11fc2a94e9180f6105c6468e910a223b7aa39ce371cd12be671b8af91cd151b620b946b1c6e05cc06680bf00a651b43ba945d274e39bca0d80b30c064c5c1eb873527da39e417882ff107239dc3d39476a8db2be4a365425a8ba3b32a10cecb0a2236829e0c0cd019602fc02983bb07ae00c417882ff03e23b1c754937f27452be6a358af8a6ff16eca3b4af9817e033408c8187082e05cc029807b01662be41eb82f1262e1cd441c87a71d0e3a7474b8385278131562dd8eb697bf0a2414292d095f33a5474c82a30c06144462a478ba6fe070208cc1191c9d1dce3018da2858304640c48e4e82333a1c57c87730576046471b818d02e60a1c11794252842014c5ef94730eb620e43c582c128cf0a8ca364ea188221054a374bdf850e5094a1082bb0de60bb46468ea117bd50861178e3702e6032c05f9421058b1d6c41c878b0589509671b8e69039e0a1c747946d05462f6a3b9c7731d293a46118805301b202cc3988735109220e43b8875b04b6070431a8c968ee7032ca128ea315f23a1c066947105961dcc111822904623a3c7448ea72636098c32347739c6e39a403d8173019a032c05f80531d220b8474780d928ce3a9c32586470b5e193412d877310721d6c0e093c92795524e0f88e88a8cf3a3c20b940f27423a2257cce372926509457c8e68a84b062c74a4af99d0e51c4065811929263a8c16a8e87019a02fc37b86f505965254a1282230452519c76281f128b200c471383d71e0a0ff478183dd0a222be2a12d42501d601ec0b980cd019603140298f0501b6102405987310e661cd4424884b10721c94388874b0f6a1d6c0e085af0c963c3c2dd8f01262e3c0c288814902b2526c178800706de0ddc035549b817202fc0298013078600d401b83d9014a389aa4cc11308f520c642888310d1d5256a1280eb02e6014ca4a81bf0eba1fcc3a0812309163c0498b8f030a223042a4ac0cd019602fc37b86f5044608a476c8ec503e251640188e2707ae3c141fe8f0307ba2ac2a49c2d51d0e38dc1438c110f02524c7348ea1158a074c79e4ea1850e08bc08c8063292a3a82a4bc191054607cc0f2549581d601eca4a8e971d3a05cc05c80cb00a6036c1c2840701664ebc398873508fe212441c85590f8a1d6c2b294730872073c326826f1d1d525603d817300a64c5c24c8e990ab20efc1de85651d3a036c05987310e6a212441c87c50eb610cc0349472a9270aec08c8e370a820632a48cc11057a3162a47c0cb017e4e52a12c0cb017e063c0c89424a91b11fca45c5650ab152262d7864aa90f5174769548582862a42a41d45d1da95206a1d8e70a86701f47444e37a6ee50cc71b8e90844308ac1108ed8a8ff0a04175547d8b8e192aa3dc64b0b8e3c72a3cc2331da94d9606580c526c951de1bf8354a8eb16bc0e45473819602fc9bc81bf27974f2c7445371882e4dc29d6d3ad038551c60e98ea4a8df3a6498b8e96a8db5174744546b81b63a72a34c1d31e19519e76c82871cad519611c9416a71f004c059938f0e21518e7609461810a4e52a2fc23b0c95516ea2d8e84a8bb0664a25545b85463b52a2cc081041a07b2a2bc7330165515611d866ea8a73b041518ed8a8a3021411e544fa8720b7aa26c0e104d1512e042943ca86704c47274ea1a8663a82a24c51f088e150c28b54478a8636aaa15c05f2855511603e81e4a887075c3b08842a88318f437986f50cdd054e04186f7046e09a405c80e102a60b340778170a87f0ad412682dea87b08d40f8478390a21e0aa0ec2cd01de4ddca0e8e4e9c6f0a0471b543b81c2085413453e58102038410a93e4a87320fc3ca423d833e08f40f85437846e071aa11c6c713a71bc441e8851109d1d8641687608eeb1dd44e9878128460aec3798c2905da39a49bb8e4f050e50ac7435435803200fc0b88154a867393c09a8dfea86302e406293b2a85f1bdc379857a8d931a9c22084dd0a421b2238fc71f0fa950ae11b9364a84f4c8c2b647758eea30a23f2c8510fc91dd6a158c9713a6509ca178e691d2a4ddc1708183270e4da41698019048e01b4727811f283a1dd4702542f9cd24fcc74a54278d3a509c77a542d84a60b62a15c2d505963a5241fc841107d50a673a93771cb11f3e42887cea84f0a0c9f98e72a84b07c4762478185aa1e0463354238f0230d2a10c05726f206fc9e58e6e8f0330a415e8c968e470b643918780a83f020c0f781ed005a032c166537783024ddaa0ec1311c6d506e73786031cf515762ae8df8a78b1bcc37a842327354c46988824b27894c469889402a833061c169541783060b4aa09c0df27b94fce0779386a74b38dc734815b1c3d4c4698893f3048e092c021805b0de61bd403680bd273719e4323537580ba061c0935311a636504c9c393a727e6)) (q (ReplayFast.packedGroup 6 0xf641788e909bd353640438de9019e087c1e983d707b20bc4a559451272152aea6c80871bd2033c1eb8031043e52ac11a81ef29be53ae06c80db1dc5537e5ef869129b24c5c34c85d3010e0f5c17f83d326e205e403d805301661cc4424872529aa1bdc37986f5080219d405094eb0286319c632863518d153560298ebf1e4a3bc478c81cf00760dfc03554aba9b2021c6f480cf07ae0bc41e983d9043e4e46a5b8e91a9aa3b326f4d4d917be52ac7489451296e5144a3c80870a12143c766829b017a4e4214dd4511d9a4dc403d817900a651e40598737103e1e3476a86f30dea0a6c150867529be3b02150d45128f20b0c16a86f30dea19bc137429ba8a23b349b8807b02f2014ca3c80b30e721fcc410873510721e9c76a8de90dba0a8414d94ed0b5e53be02f81cca9db18ec31c861105f552ae06c80d301b63b3477194591c593a465ef94d9010e3a449ca94aaa9d72a5454894e78c6a2a32a55cbdf26e201ec0bc82bb1e42014c05987390fe6208439a88390f4e1a44a6c93170d32174c284850f0dba52dc6f48ea90b76374c632863905420a6c3088ecd05f7014c1c2941906b20beca554e91810e3a42329c47f0259065605987390fe6208439a88390eb61e2c0e18639032a0a2432992d0a743073c9d054e1a7e23192a6fc65918d152961698f02a8df0364206946e97bf2f7c751548f83a61e2aa03c40500a60bdca03541980a6501e1c28354a7bf04641694edb83e64f7a389c05308261c4c02987a70eb60d541bf8eb11db606440e781c097bf5064123821f019e03042888bdf29723c0c782939187a60f5c1ec82f129a92f7ea0c82450476087c06780c10a12143c2888179272201ec029948f17be4c5c1e983d707b20bc417f94a50b5e190432694dd1d6e3b8c78e8f13039e0364209803b06fe501c05954dd82f201ec02980db081253540598f110e620e4442494d38f8a10d2a52c17900f6529475b8ee31e3a3c4c0e780d908264f5e1bf93d6a94b05e403d805301b61024a6a8eb31dba06446f8c1cf0f152f7e02986dd1be23c9c76f8eb501b610240c881cf01661e2c39887330e6a16bc424884b107219043b887670eb6193412b81e9037e185c0fa858717bd523ea0c8241018e1444a69541982321bdc37986f52832191ca6c808707a6523c1eb547586fe3c4aa0cd39128ea1444210841d1e365064a52547582321bdc37986f528ea021c20e83d307ae191ca47c02505fe53740685475a91e08aca73851102f24e4403d8053297a3c9c07580db081202cc39887330e6a212442588390f8a1d2c3b387a70eb6051ca3a86470c9619342d794e91e3651f475a828703220712a3acf270812030c06480bd08423c6c1c2947529c20792a47c511291e537c043841d004a0f5aa73c05d2722046437b86f30dea537c11594e7010e10741e983d701a2191c17f94dda9ba1002a73c51102f201ec0298f2701b6102405987310e6a212441c87c50f4e1d6ca7386470c9619342d794e91e3651f475a8f2d03a64f22a74c40901b6014c1c284390a860d62a73c07b0a223c9c06d817900a61024059873510721e9c399884b0ece1d2c02e8119018602f42108f1b070a51d40f294e1028e039c00794e586a6538e23f8128a8eb014c0c7801103220d54a3a8eb4a9c3056437b86f503e6538405180a900960fdaa70c6f70dea0ff471580931891537e288948f29b6534ea6993a2a91f518476553919d46523c03d94d9010e10741e983d707b20bc4a6f821f048e3c149c894b8a9bf1bd4a6c8087083a0f4c37b83d705fe100401294dea9b3144474c548f8a220a8ca6c8023003e009406380c903e2523aa6fc1190de6191c06894dd81c219e2a0ccf03048e5062a6cc2a329b2533ca5b54db810a09040f88031083a0f5aa6cc2a329a5535e1208ecca9a7144408c86f70dea5344043841d07a60f5c1ec803105e20bfc20094d329aa3b3412081f0a9ab01ec9c8c0db070a4e42a69c21f044a03440f880e11d81534676594cf810a09049ca54078e6a501c03554cda8a23b32a65cf3f0916399aa5ac69b0d220d3c25d94b4a9931dcc78154c788164fd2a62d39f1d85530e1518c58a9831cec05954bf854651daa5ece630a22397aa5dc4051e6d3c3ea3c8f0ea9733c0478493170a223c0aa5bd3a30a223b42787cec5045a3c3aa4dc3d729360bfc77f54b59ca63b44a59c48b1ae552c662c82a31ca63b442458552a95f11c428254ad87b210caa55c48925a152a62d781cca94f006c0e454a58d361504348834f0976316462885110916397aa51c77528363a12a50c6030791527e2888a76a93b14442a95479845651e2a4dc73510721e9c178803100a60dfca3a8354a92b10542038f36a92708ac744548f87ae3b2aa3bc60318cd51ce11582a3001e00440a683c103d151be0ea838b27af014c9eb546d89164eba9e5c24f04a22b8208cd36502311c6638c8f25081a3cba9e0c6f30dea19e2160c221044a3b1208cce8705823a8c71b81191cd14ed69d38e6f03221e2a57cc40f08264ed208cd471023203340658af90c9616bc0b9805300f64f04a35878b081e104ca3753c1819602fc0c7819129254ede1c28438823304640c393b7045e3a529dbc119030e3abc11582251d5251747554af98232061c57c8f219e4208c41198eae9e433afc1178f0e95f32be47534e91a72a) (q (ReplayFast.packedGroup 6 0x157c2b2808707ae0bfc17883d307b20eec9d18ec704aa0dfc3d188490f8a10cc7664193841e064c20584111e4d064e107823302ee0b0c03d811900a602cc3988735109220e43e287a70326514476581c31d924f8420f8e530ac6126409a8ece8387514402982f703863b347608659070a10e4a46835284ab0464029856308fe0d4c1c28ecc838708dca28805f1d9a52a4a034193841e08cc03d817705860464a5d945d0ca606540c98f1b27c2107ca6b8e5e83270b0c0bb807b032a144c2858192832b046475993e1083e39442b18499026a3ae20c9c0850466014c059873510721d6c39888490ee2046436e9461018e033c2b194f727c2126477481cf033207bc0f9825504ae0b5c3c086350f16070c0c982871bc60652774cee9026a395aa7bc0850e6a20e43ad873110921dc4119811900a63b740e794f703e607bc016818f037e0a1c0938e5ca9ef08cc12b86591e39194e042823300f605dc02980b30e6a20e43ad87a702320d3c6f88eb527e23b7c0e781c10386063c008828703e20d6c72f80c70ca537c603d805301661cd441c87a702320bdc6f89461019e158c23f8353070a3ada6f8c2f7010a014c059873510721e9c08c85bb280e0d6c23f8563019e07c4771818f1be153d637b86f3083e158c9c8855ea97708cc03d817700a602cc39a88390f4e04647658ea929763b249f0841f29ae394aa5dc5bb280e3b32107c2c327be3cbca5d8ed5010a08f475f82bb1e4205dc03d811900a602cc3988735109220e439287a729063bc40e7820f1e4a4f8420f8e6729af158c075828708fe4eba107c2f7041e51661c28f36841f021408c805306a601ac23f80370ac638cc067820ea7bf0464211855f0aca4f7ca28824528fa191c76494f50c9a516476987a3071621243e284391d994f7e08c84230ac64f7ca6e94d729ea4f8424c94ad1d9e04d472954f5a9da3c6c2028f1ca9db10342038f26a9bb08941178eaaa9af04649ef842302ee01ec02980b30e6a20e43d3875b28b2535c76494ab04825222a6bc4230ac611fc0bb807b27c252b4754937f1ca552b637986f504824e6aa55c0531d663b2476e8085048207c40e7818f0381516608c84230ac611fc02994d105ee0d6c1a985af070a535c32553df88464e862b1855f0dee1a6434886f30476192c2e79391893215fa9bfc0eb1d230a1c9d74de98de61bd432c867518d1379ea54941885870b0c7514bdf8ba614262dd8c60858f08d4a2c42c3a8d637a45ef94d9058e0b0c753822d26e205e403d805301661cc439a8739109220e43f987c50f4e208428493671db252e478286378cb21c4c31b450997be4dc403d81791bd2536416382c31d4e08b402980b30e6a20e43d3873110921f142848ded262e319c74b8713810e014c1c2850f0c6a379a287c385010e014c748450980f605e411685090a1e0a9414e87131bdb3c146f5d39f1df51c4e98b8e9700a602cc39888490f8a1cd441c87a7010e0e1438985b90b6e19446f3c439086a150c1ec835305e20f52328c6910dba1bcc31a865119d24b4435386ab1bda377c6b2939f09ee1b5a389c05301661cd441c87a70e721fcc41086dd1bce53b2161c17900f60a8c161806715a90b0e115937100a602cc39887350e6e212441c881f0f8a1e9c3c6942b1bd60b0c9bf86f30dea19d43898ee2a6ff319c98b808726e2014c37986f50cea31a431a86591dba0e14748d41906b20bc42a194ad07a937ae9b8822b00a602cc39b881f0f1a1bcc37a8ef10cea0b0c389cc6904a62b5217dc0bd04dd0b1e6f494d917be0bec163871301b2036c78282391dc51c4e5ef94d91bd20bec1638ea7010e033c1eb82ff05e2087c98b937102f201ec02980b30e6a20e43d38deb04724e8438985bb280537ae5ef8ea700a652e4757937f1dfd0b1e04380cf07ae0bfc17883d307b2087c34893170d32174c9b8817900f6014c15182c70166036c9fa8f370c77315463242c7843e1a4434c85d302f21cdc40f878d0c760b1c6328c670c6a537456a81bd1d6d18ee39b881f0f1a1a4434c85d327be3afa17dd46b1bd22f7c748869129b24c5c34c85d326e205e403d94ab27424e449b8807b02f23a9c116805301661ce43f988210e6a20e43ad87a70e6221243e285090a1e1b74a7a85bb279253a4632863b039e1844152829d1bd60beaa7ad4031d5d4e867808eb327423b72a55cbdf26e237a47488ea70d22536498b86990ba64e44a558c6529e23a5aa55c07b02f208b402980b30a12143c152829d29563ab277bcf01059e0b8477b54aba9563a5a756c1191d5e3ab416754ab8e721fcc410873510721e9c11681190dba16eca7682d31bd94e4608c82d31e093a465ef869129b24c5c34c85d31bd205e403d82a3045652ac6328e9101b64e42748d37100a602cc39b881f0f1a3a4416354f385fe03842004e918d224c5c34c85d318ca53c47488eb2a9e316ec74354aba956537e06d8f36a9573afc1158691262e1a642e9937100a602cc39b881f0f1a4f7e63282c71d2306f456a4de9823237a474894511d8a4f5e12182d29d232f7c6f48ea729b2021c9b8817900f63a449ef80cf043e08fc11a83d729723abc76c82ff0b7603640e793d71dfd4f7e74893df29b13ab61708eaca7bf021c9ca53919d6e16ec78e4e919bd23b149ef8bdf1daa3aa411894b729b2021c06783d307ae) (ReplayFast.packedGroup 6 0x4b8c21c43cd882a0d3c3988735109220e43e287a708660d4c1ac83d905e20f349f845b7870a064c1a782a503ce3a9c20a82c30232157c2b2856308fe01ec02982f706a61e8c3d3884910721f1439a8433077a319c118c1450166087c1188eac854b064c16186f30dea107c2118ea7054a3c0439485b71dba19d49b386591d66073c5a645b78232033c0c982c3083e3bdc152c1930586108c753841f0d321a441528f050b6e3b8c9b38eb70ba616ec2dcc1cf168516de08c80cf03260a9478282cf05c23bea152c1930586108c753841b0de61bd439682a50cea16dc9b38f031db2180c32c8ddc8b6f0b0c21186f30dea0a9433a8ea70e5a08b41c2841b083e100c03d814100a61a6434885d30a26180c28580b3028a319a289c11900a63b7c75a93f1039e4f3a285c73510721e9c39888490f8a0e1402982f7280e0d4c2dd847f1d56156432c8780854b064c161841b054a3c0c9cf8ef8854b0a9416184231d4e51dc39642a58586106c067819302325294201807b03260b0c2118ea70e5a08b4029814501661cd441c87a70e6221243e2829d054a0e14289850b05ee501c1a985b70b7211fc2ac85650ca210e2396c1930e5a51449b38ec48e5b0b0c21186f30dea1cb433a83851d4e106c20f8403019e030c0a086990d22174c39781ed03e61e840a287c798ca16ec6f48eaa8f43089c03d80531be23b7c75a81cf0cb24dca113c22704623aaa397c05300c63b0475481cf0b76318a396c1930e5a5144a628ec48e5b0b0c2118ea70836107c34c86910ba61cb4a70872f0f420b1c744472f8dee1bd404483dd07fa3122396c1930586100c067807b0232050c397872d0f420b1c76282cf05c23b0a3d0d45d1c491cbe161841b28ba3b2a396c03705ee0f7404a872f0e5a20e442587a70f8e083a3b2c2870eb3180c5ea4729883e3c720c9d46b03251c9e02f823701a106567938f370c06065216bce2d058e3b320f3c6990d2252320cac34f0d321a445ef8eb683270b0c08c819304560a8c0ca83bb0836157c0f38f3b05ae3cc49fa843b8de61bd42058eb126dd0b5e04382c308360f5c17f93171e2237bc08c855f0aca0bc41e983d900f61b7475982d727423b749fa81cf032200ec029839100d61c9439387291092212c41c87590eca1e843e481c103d2079418f83210876161c30b81f50a42175438d42d787760b5a79dc1e7058604640ca841b0abe064c37986f5082a101c79b8f3b048a3cc49cd4f3b810e106c1eb82ff05e200bc012811927423cea78ac38906fe3c5279dc07b0232014c75b8ee31e2606440e7803b06fe01ac39288490e1a004c07581271cc1079e1618119032a106c2af85650ac611fc04383d705fe0bc41e983d9262e064c115817700f6014c05987310e6a212441c87c50f4e079c78893f5072210ca798c08707ae0bfc01283d30dea08dc06880e125d5079e029820f28ea0d4a0cac19305460b0c08c8195080653b40f38f1b27c23c8c7948f2f08163c9a794c24528f93c8e72f8eb5050e2f6a0f3c2c3032a53b420281190806158c2a081191e3a12649f581351e6106560c982c30232079c0ca94bf1e364f8420f8e5f0ac6126409a8f28832b079c0c9822b00f605dc02980b30e6221243e282c302324edc2b1847f1e763c8c0ca92f126fe3c6c9f08e5e9e4704642af8565048a3c8c9e24f3b82324edc2b18f25291e126409a8f3a9e4708dca3d947d0c8e193421c839d1e454bc61618119276e157c2b2856308fe064c115807b02ee014c059873310961d9c39888490f8a0a8c2a08195032207a41de937f291e5164a5386410c9a4bc49f5d3eb1cc1529e02985af0f16073c776c1d31dd9516611d9458a91f3c949f08e66a6ff05dc03d937ea8b34edc02980b30e6221243e2811928b2523ca7a8f24a92b0a1c46a548f80a6192c2d7948f1e69516608c93b70abe15942b192f1086619341cd86471e76126479253b7883e108c7924de3870a3c9a0f3c19303ce52fc74c47818aca10e20f3c2c30de61bd43c08de303ce3cbc2118eb1848a4e6a0f3c193045601ec0bb805301661cd441c87a70e66212c3b3874b05860464a3981e7019e09142b1847f28b20d4a6f1c78103260a8c6f18eb51dbe073c56a4de3832608ac03d817700a602cc39a88390f4e1ccc42587670e961cc442487c505460b0ca398de31d391e060c9822b00f605dc02980b30e6221243e282c302323ac411b81e71e5e108c323855f0c9a3c9c2b293b683cf017c0c9822b00f605dc02980b30e6a20e43d3873310961d9c3a5873110921f1415182c3023251cc3c08385280e083c1a985af07b20ef41ee847f294e244c0f3856303e602f421180a71c653ac61a782c30d321a447588f2f0846523611d8eb98b9e192a758c193045601ec0bb805301661cd441c87a70e66212c3b3874b0e6221243e282a3058651cc6f1878104763cda6f1c11900a60e141078353077a11fc0f485630322108c75f47818232014c329856308fe0d6c2d7864b1e6d194e2118f36841f014c1c28353291a10ca0c9c177058601ec0c983bb041e0954a6d949505af531c9b7425587764e8c2038ecc841f046420d856308fe021c1eb82ff05e2009401893170576014c107823d29b607c4790823501661cc439a884910721c943d394d504aa53dc759425580a60d4c1ad837f0b763ac2107c1190836)))) (q (q (ReplayFast.packedGroup 6 0x3ab2763c37700c201ec0bb805305e20044732c36f0b5e01a43c54e2f83263994a6193170e6e207c3f8873310961ed40bb819300f638bc2a88ccd0ad251749d18ecf07860ea41ed8ec69c631a643488f250ba6368462c8da3134618d41518da51d9208d45ef4773832604640f3823b0c8e192c03093170b5e2f7c3b98e3129863aa2718c177032601ec08c8053045e02cc399884b0f6a3bdc1ce8f2d1da60f0c1ee82a31c62243c77cc0e101a13bdea388eb180a602cc39888490e4a01ac002878a8ee71dcc7434bdf810a07b413280d08ee700440bb807b00a608bc059878b0e66074c4258f2d0e961d9ca399486812f0b0c0c9807b00a6030c067840317be3c247808179262e10847818f211d4e02cc39887331092212c39587b51c5a001c04b87731d89025e16381ed1c4e07cc1ee80969c5b52841e18ec507ba0b1c7134c6380a6001ca34806a97bf100c161819300f6014c0bb8e2d1e4202cc39987371096207c3da87f118c64c5c7588bdf29863ab637b86f51c5e154421383c31a1a4e8c16383fc9c5f3cac76883c3058e0f747174bdf8586014c0c98e2d080601ec0bb8f2101663ab463181190e66212c3a58737103e1fc47438eb107360ddc39c87f31042032437b86f305e2003c0a682a317be11fc1b885af0c7210bc2bd8d9697bf05dc20180cf0192030c9bf85531cc63b4479c81f109422f7a756c73310961d9c3a5817700f64dbca4194731d593ac60c986f30dea39947568da3199a0d8c6d086350cde3692756c73310961ed43a58177080602f4061819300f64dbca4183c305460f641ed83dd02963c64719815900960292732c73310961d2c0bb819300f6003ca33814c98c7064c62c82a318c538b60bb8403019e030c03d841d08423c6c759822f01661cc4399884910961cac3a587670f6a37c41e1800728e6388676482c703da38a40f980969be308bc05e80c300f60f641ed83dd1e2238a4163804b1d92525c0534def82ee01eca398c63a8ba3b22161c1930d321a441a782c303ce174c6318eaf18863a9a631c34f0586079c790840700f6014c0bb8c63016537b6a5083dd1bd33aa41638e209bc716d47a04c63880e0e141a781e70e6a20e43d3873110921f140c98ea718c6021c1e983d707b20bc421a93e72831318e2038c6329e25062631c2f71d311f1e1a7835306b20bc417b872927e23cba161c34f03261a6434882c31e123abc0bc87c71d4e31562e98c438b7636823e3c407032601ec029841d1e060bdc3e394070b6a3c323e3c7a50f4e212c41c87b50e6a0f0c05983dd0452389c1638ec48587101c03d805302ee1f1c79080b30e66212c3a58c4308fe3154064819302320b0a62ac07b02ee014c0598737103e1fc406780c303264e54a584c438e6a20e43d3873310961d2c0bb8385080e064c03d805306a60d64007814d054653c4a414bdf805a04a23e5c0530e661cd442588390e961e9c11883528f8f05dc203807b00a61f1c059822f1d0d1f1e20e80c9070a101c0c9811900a61ccc39a884b10721d2c3d3823106a6506423f82c30f5b1eb42da8ebb091639423d6cf3d0916399239dc0c9058704a40bb80cf018601ec01680e703e20534152c2a31d1108c60bb819300f6003c17b814d054653420c9d46b032608c41618119054a157c2b186f70de64e4478e41938e764d9c0c9473b84620b0c08c82a50abe158c37b86f30e763a9c0c9877727221e8637986f50cea3acc76e81cf0cb22d323bbc23905a51cee16182a5079a064c328c6f30dea18ee123939a832708c41618119054a158c0c985b79e024f8424c8e59026a3c1a1e6c119274108c60c983cd04624d9c78243578de61bd47584231879a08c415282c300f6014c1ab8ea7082a16dc11387a710721cd405981450d220d3c34c85d30c750d5e1e68231054a1eb43d0840d06ae0dfc6f1808707ae0bfc7894357854a08c41e682c30232158c23f81930ca21eb408c80530c8e192c32685af1e0a3adc771873b059e073c1ab82d50eed1eb675b82231dc51e861e6823105860464152856308fe064c0298f05048e0b3c323864b05aa19342d7873b1d6e3b8c1ad81cf0eef1eb412d878f0eed1cee17882f70e523c9a328c2471e090f3611882c302320a942af85650ac611fc0c9807b00a6101c1c283cd28a2142c75393671d8a3b64116865908721f2c3c7873b016605146f4450b848a19421e6c385080e08c41618119054a157c2b2856308fe064c03d8053043e3a9c11387a1028a02cc28583cc8f431a441a786990ba61f1a10fc385080e014c328821f048e09047628eaf1db206440e787a106a60bc417b87291e051e863d187ab10921fcc3e2875d0872070432685af0c8108c60c982311bd91cb61698e94846308c411b811905860a942af8f310326529402982a5058604642b1847f0abe15941188237070a1944753840700f61bdc37982f706a61e8c3d3884910721f1439a843307ba0ef439680b3028a310c3c0c4ed0afd1cb6a28822d1c4a275c07087268ca3101c323864b0c9a16bc328423184623a722dbc415069e04642b1847f00a616dc17882f70e524fc46f183588e53021c1eb45b7882a04642b1847f00a631541ad4231869e0a940f38ea729e2014c15282c30232158c23f855f0aca064c1a781e71d4e0e142db83cd082a1a4434c85d300f608c4632465186b2) (q (ReplayFast.packedGroup 6 0x1e0978385012e01ec08c8053044e088405987310e661cd4424884b10721c943a587670f4e1d6c118850b05463abc0e78eb126f201ac2d780070c960d4c063847f024204b472c450b812e1bcc37a86790e7508c603d8053012e0884059873510721e9c399884b0e9607740c9811928a624340a680e7001e03ac1a994e31cad089e04b8227046253741118eae8463089c097838500f6014c059800329b60904a448230800701ec02980b30e6a20e43ad873310961d2c39888490ee21c940c98ea91d8a073c758806b0b5e000c0028641029a06fc32682bd04b5089e04b8ed91d82536c120850a825f064c04b812f28a2089c9b386f30dea19d4631c72f0f97144c753473b832601ec029814d18ae000c006806b049e0792397d45318b1144e32c8da4844f033c08c84230e76033c08c82d3044d0a96775848b1cad089e20e80cf012e01ec02986f30dea089c11082a4844f10740979451019e025c03d80530de61bd47628ec1044a0a92097c385069e025c0c981410d321a4437986f5025e19d42e9822702f23a9c6d286591d563bac39685bb083636743018512844f033c08c82d3025e1cbc1c28097044e064c3e58c6329863aba631c07b039e3ac42dd8ea68f97530c76c4227844e3a9a397c097019e030c0a08385025e4e541a786910d32174c37986f50cea1cbc76a412f819e0464211812f0e770b4c6f8412f819e0464169812e84b309640ef8c588e5b033ca31412f8846033c0618097032604bc75d8eeb1e12073c9ca8ed103870a8c566412f819e030c1c281c3272a04ba285c09700f6014c37986f529ba0a9605982310b5e19e432141c3883a02f406780c3070a025c03d8053044202cc3988231109216bc3e286430c9a10d46f783d91d5e3c0c76c83dd07b6073c9b98e271db63bfa097c41d012e064c03d811900a63b04762822501661ccc3e5884b08fe122c3a5873b1ca5025e08c8097046e04bc20181c30a1651ec9b88ea708220a92285c1c30806103420982a59e663c9c798855e8387100c203840b080a38bc9b7855f1e523cc478d412f825e37ac0e141cd88463cca0e1c12f1e0a064ca61812f299a025a097c097046e046409781770e5904be0978097023208dc169412f812e070ca288193039a04bc04b8f291d2d0a6e1c2811900a6158c2af847f0aca142a0e1c12f012e08dca28805f032601ec02982a51e1e02cc399884b0f6a070c7628ea705363c0c043949a854b0a9474a47b787ba2552152c097046e04bc32585af28a20e141a7819300f6014c0318ded1d1202cc1518231121e30fc1e983d706460ed2097c097046e0464169812e85370bdca50412f825e025ca288c63032607360e18ec51e023a9c98b94c88387025c0c99451054a3162097cc63012e064c03d811900a60e140e1817702ea37c47538e5908363c0c17b8e2d0f6e20e43d3812e8387025ca288c631e1e064c03d805301660734399884b0f6a070c7848ea708363c0c17b8e2c8387025ca288c631e1e01ec02980b30e6a20e43d3873310961d2c0e6823700be064c0e182a3029a003c6f341c3a8a23b4420d873510721e9c39888490f8a5144a4181c31d9507361c28c63012e064c03d811900a602cc39a88390f4e07340978541069e1a4434d84bb296639620e6c07b00a602cc05e819329861cdc40f87f1012e08dc0c985530aa2121c2b3829a825f08dc02f9437039a00b42d7812f08fe0d62631c09728a2064c21184211be2318c710cf0129863b226f8c17702f23c226f7c1932985318e20e809728a201ec0298c63016637b6a498e9498c7025c11b805f295208c639a88390f4e1ccc425874b280e50641188f02812f04643bb809698ab180c76143cda75a02ca04bc097079a3c122dbc0610d321a4417885cb06e90f3604b819318b20a8ca12420f8b6a3cd204bc097041e100c203840b080a0f349b7420f841e3abc04b81930232318c2b183cd1d4e16dc34c8691069e3152631c19300f6107c211841b1e023a9c78185bb05ee501c7168c538f4a1dce42587b4841f025c08c820f0806101c205840527424dba107c09702321bdc379820f0ac6157c9d08f21272204642b1847f274201ec0bb805301661cd441c87a705861ccc42587b50ece1d2c39888490f8a157c2b28eb31e4a4dfc72e849d1e3e0e6c21983d90ee63c6c3e3c08707a51dce0c9807b1bde0f74a508e29058e3b22161c053070a1f1a107c177012e064c03d8053083e108c20d8f2101661cc439987351092212c41c87c50f6a1e9c1618eb31d6a3afc17b8ded041d0b0e03d817700a602cc399884b0f6a1d9c39888490e56106c20f80cf0186064c1618385276e3c6c6f883c70786180c0038e20858701ec0bb805301661ccc42587b50ece1d2c34884230d32107c2e9841b0192064c1618f1b1be237bc1e142c380f605dc02980b30e6a20e43d3873310961d2c0c9811905860a8c0a68c5301ce003c07585bb06a6538c73342c3a9065174a5d4097832601ec02982c3012e38bc3b98f091d5e3c040bc8061262e3c0c7188f211d4e02cc39887331092212c39287b51c5a0bc40088c6306ee3992718c1190476191c3258bdf0b5e3c34762839d04523bda717c409080a3c5a3b9c0970586064c08c87731e4238c4743931700f605dc02980b3032638bc76394c30e6e207c3f8873310961ed40bb819300f6) (ReplayFast.packedGroup 6 0x3a1411981cd28a24e9c737941b0c0217f420d81dd1d0202cc39887350e6e212441c881f0f8a1e9c3c687f10e260a842a8855305320a7c2b38489090e4b420e6c0031d0a0d3c3ba86990d22174c73585bb28ba506c20d8da10327000c7428e6b0b760d3c34886990ba608cc06d840300a607742128e811396054e05987310e6a212441c87c50f4e143a006c72f0476000c08c86f703260a6c0c9820f0006089c0e6800d0476191c001811900be3ca439393331cf209940a9400d8476064c323820f0232079c03093330019073611d8647069e07340f342278dee1bd40418081010e38741fe87b71cf50736001805f02321c9c999826502a639a20c9c20f00061a4434d84230842096c0c98e7d039a4ddc1138e6084b7000c21080c30e59064e00184230842107410786910d36064c73d8f2b26ee397c113c4bb2965064e11394510006108c0ee84030192030ca35823b0232064c9bb8157005a03bc0e485af00ce08ac11ec23d1ca5064e11394510006108c0ee8403017a030ca35823b049639bc115819300ce0f641ed83dd0b5e39dc70e86430096029c1319480844f000c21181dd083a100c061946b047604643d08eb5044e39ec795822f00fa096a3d0c0030846077420180c3047604643d0937702ae00b40f887ad04561ed61178ea88f5b0bdc03f838528d6014c03380b30e6a20e43d387ad06a51e86001842303ba100ca358e6b045e019c2da8e82841f083c397c0030a1750a473a808302320b5e0ab80ef02623902107d46b0476000c08c86f70a16083c14dce7d043f020c9c68157004203bc16b80d0841f51ac285800302321bdc10f820f1e5239e4041938d02ae1c9c07782d6841f51ac28581e7262e087c11d86470c9616bc107822b00fa000c08c80532742077471780b30e6221243e2829b1d6a3cb41ce8ef685371934a3580030eea0ef421a839d1d49087e11d946b0a16191c326864b0b5e083c115807d0006014c1a78407070a079c14d81dd0166087c3988735109220e43e287a729d210d47408f2b07b2020c1e9450b8006108c0ee8421083a100c061820f045608ec08c872f0a1639f49bb81571cc203bc39dc1311c8d1cbe001872d823218ee73c937702ae397407785b78262390a285c0030232087c73d937702ae397c077843b826239121e3c0030846077420e84030186046410f8e7b1e563ad412dd37702ae397c073828728d9083e107945104b50b5e070817084b7000c7378255a6ee394c041811902ae03bc11ec1311c7508c61a98225a7261c92107c23d0476000c08c820f03ce192c3238061069e16bc5ef93a31d9a3aa4769807f080a08bc1ce94f503ba3bda107c23d0476000c061841d084610841188225044e0774117820e847b034c06d82d6841f01fc201823b0006014c059873510721e9c10f8e7d039a083c9bb93c31cc1089600181191cf2089476442318006046473582251d51089e00181191cf63b2c112d3bf02ad087e0018775077a064a0eec17b02fe398c9bb8e80832701fc1c2805300ce02cc2d787310c86212432694d280cf014c03f8717280d003e7578ea70d321a442e98f010b763672001c1930006019c593400da9223232001c193001a000c0078b26825f0464a08400380063c146f78003299a04ba0e1d4011d7d04be0018eb7001a064c0e78b26812f07bc0f99372801b000c04b8ee28007025c0c981190006100c203840b080a38bc9b7843b0ca24ee4097931727c23c0c75a800d27bd04be2058407080a4dbc0c98eb31e023c6c0e794db03860952006ce5f000f0a8c1438bce8007025c0c986f30dea000c33a800d1d4e001c32c8b23001f073ca014007800e025c001800d26ce3a9c3d08eab001e3b0411f9462801f4c5c76f81930c063bb4590400d8006003404b86f30dea19d40c987ca801b025c37986f5000619d400381931db23b74778872f262e021411e8edf001e0774775800d025d077608c856309561264774412f82ee01ec029823301661ce43f988210e6e207c3f8873310961ed400181930aa611fc2a88639085a16dc1e1400f812e0774396400d9b4618d46d240038232504400380970326000ca28835708423882001c007025e046410f800302ee05d46f88f0127763962001c007025e087c04b819300f6014c0018f011d5e4c5ca5681cf04463c0c76280b303221ccca53884b0c9619043a587b5018202ec326937303e607dc7138049014e028c1ec8159078e077c0a54003812e1bcc37a867900f6014c003812f044a02cc399884b0f6a1d9c3a5873110921c9410f80970326190400182a30e76053462b800f001a10a4a5383c327f9000e003812f043e191c1208003073a3b4a10fc097032601ec02980cf084610846f88eb31e0208bc0e780b30e621cd442488390ee21d6c10f85af0c861934a48825a843f3acc02993c9295504be04b81931dba1084a56872e800f025c0c986990d221bcc37a834f000e19d409793671d4e174c2898c431d5504be04b86f30dea001c33a8193025e5144631412f812e1bcc37a80070cea04bc0c9807b00a63c8410f80b302ee3a9c2898ed8843f1bcc37a867502321cd441c87a7058611fc2b1821f0a26532c02e847f023204b4a65421f869e1a4434c85d31d56310c7784007825e025c37986f50c76025c09783570232001c0bb8df10ac6157c23f8565043d))) (q (ReplayFast.packedGroup 6 0x39ac9f6841501b2073c9da81930e520bfc73b837f1d621c3c00581c08327000c742841507764fb473593170d221a642e9841b038639f40c9899a81cf4c5c001811900a61074a6d8729005e0bfc1668e771ce239e473593a700760dfc06c81cf00d61c9442487310166101c73e409781ce025ca288433010604640ab80ef26ee0a7c073809728a210cc041811902ae03bc9bb80030eea5144107806304ca180ca04409781ce3c8400681f51c6e000c08c8e85086639c473d8e791cd601fc208809702f607749f08e4c812f073c06c808500061dd402980b30e621cd442488390ee21d6c11e8e4d050e0f340df8635031e025a11ec1cf01b20214001823d005a07bc0f982570cb239f211ec11900c2049a0fac0e703ea514411ac2c30865083e1078e66843f3b7c76086031de107d600680e71c6e0d3c34886990ba6000c7428e6b0b76000c2dc8e70838702140018053019e07c40c7878b0382077438783850911039e006821f06ae08d410f800d03ea4ddc12c800d043e08d40fa808326ee04640ab80ef04b6087c00686f30dea039c33c864081cf087c08c81c30ac611fc006823503ea020c9bb94eb02ae03bc12a824101ce537402985af0542073c11e93c900fa06443ae94a70fe61d041528e5f050e048a152c405044d0a8600682859cae04c471f41c3801a087c11a81f501064ddc08c815701de096c006821f046a07d40419377023253ac0ab80ef04aa0904a6e823d050a070c14f4285a78219020e1c19100fa529c20781c284ab1bcc37a939a83eb537400181191cf639e473581f50ac612ac24c8e4d026a39fa0fac003295a39bc0c887750bfe181403f8e71039e03646f280530dba07747408af90f1602cca5387350c8220e4326875b26e64de40fa81df0d6e0a1462c850d0a0e4b4211ac21f001a0d5c10f81cd26ee096400694eb010604640ab80ef046a090412a829e84b305ec727425585ee103403f94dd010604640ab80ef26ee014c05987330e6a212c41c87110eb6095412c825b9ca204c471c4259810604640ab80ef01ce4ddc0298191002600e471f8e35039e0a1c9bc4235869e1a643488eb8843f04640618421039a4ddc0ab80ef0876003406780c3023207340ab802d03e2088407793770006108c0ee80c9043e07242d78234844308841608ec0846b0a8479a8ecd1e4e3b8c03e946e843f030c08c81cd02ae03bc9bb8227043e0a7a113c73b1cc1087e17b8403001a5374001842303ba51ac02980cf018604640e68157005a07c49bb80ef047a01f4059873510721e9c3ba838505420f1c1a985af2922096415241cd800639a2006c0030232003473a942901060b5a006c00d02321bdc37a81cd044e514411b821f0866021c1e983d729e61c9a113c1cd000604641138235010e4c5c1eb8e79005e055a11ac00d039a046412d821f046a0b0e041811902ae03bc9bb82c3053e020c08c815701de4ddc00187750c0608f2161c0830232055c077937705350a2631a8b4c844f003479081cd0006046402982270ac611fc16183bb010e0f4c1eb83d9006200bc17882ff059a39dc7428e6b27da00ec1bf841506b61e8c3d287ab1092212c3f9879f0e221d74190831f287a000c3ba86130b0a379402986dd274e39bc0c893c9281a004c0e98289050a11149f442c382320034a0e825ba8ba10ca113c691001a1a641a785d31e420734001811900a6077411383bb010e0f5c01782f105fe0b3473b8e8527da0dfc20a835513961e9c41c873528d602ca113c691001a1a641a785d31e420734001877502321a6c38c825b090e4ddc10f84bb046a089c03e82c30c064fc479584251cbd0b0e041811902ae039c9bb800303ba399ca658ebf050e537c9d7425b801a0d3c38c800303ba3c840e687750232014c06d850f01064ddc0ab821f01de08d4113825b00fa02cc39a88390f4e0b0c14d848b2751143e06d834f0e32000c7428e6b1cf616ec033421f8dee087a219c003294507360e684330192121c061811902ae00b4a1b4487800639f2219c003039a122406780c3001a04642438e7d26ee055c01680ef03e24fd42194489819e030c00187750232194c20d8e7d1e4e055c301802d03e23b32243c691001a1a641a785d3039a000c34d8f371cfa3adc79985bb26ee398425d84258916361a113c6910d320d3c2e98233044d07360e6800d019e030c08c842526ee055c01680ef03e210cc98b843b8b6e3972219c0030eea08f414d8603053d109600187751cf23a1498b945d28350a8606d840300ce0a7e21d8e5e839b003471b81cc8387398c0988e4882a7033c061811902ae00b40f880ef26ee000c3ba81530836070c0bd8e671cbe083e3018e52838751e40018775041e08cc0e185bb0537399c132c1311c95083e1a786910d32174c06d840300ce3ad41078e5e82a74ddc348834f0d32174c06780c30232055c01681f128f2039c017838501b6100c001877500a6077421283d507b2096c0a994b500fa02cc39888490f8a10d46d086351d4d096e1a786910d32174c79f8ebb1cc616ec1074153a8f20e1406d80030eea014c0a9823300fa02cc3988735109220e43e287a708661c4c2a18e671d223afa119ced50b763aa20a9c34f0d221a642e9947901b6014c113807d02a5089e7548e53041f0a1c61241cd81b6100c05e80cf00061dd402986dd1bca) (q (ReplayFast.packedGroup 6 0x101405980dd1d1d02c601f80df0102016c37b86910dea1a6c9ee80a702d64f6c1fb80ed075e0eac9ce400d8de6001c37b86f507fa05b40068423015f157c2b1857f093a02ba006c6f5043a3a241518ea30a2228846238b610126387a003c0070006022c6fc4007800e00340018e09017203149b5408b80864c62007d4312749003674c945d0116001c00680af01620a8c74380b9018a000c0078287270237da007c6f70dea003c1fb804b012e0eac97240b18172031400193811c0502be37b86f507fa3a24151800f1c9e0a1c743408ba8ba001c0c48075815e3a22007cbd5179e0ef45e6400d800e03340f3800d1e063a9c007860328ba3b12007c6911d5e03340f38ea71e0216ec0018e090d32174c37b800f18c2050c543943102d5003674c8007019a079c34886990ba6003403a8089058e022c05880d9297e37a206cc28704420a8c72940b1816202b6151875881171a4434c85d31d7e399c792945b050e378c5e940758d221a642e986f70dea0ff403a8e870dea1bdc1fe811901ce036203acebf1cce3cdc7199483050e0f741518bcc801b001c06681e7019602fc0c4808b015a003403a8ed0801b00340f841198dea1bdc1fe82871cc2386c72e83dd0b76349206cc0d91819039e2dd8f1d1c520f745fd40d998420ef45fb400d81c60032045c6910d32174c0018e011c3238342ae8c42800f5174003400d8046006c03640078d321a44003800d294605dc0ba8df11e063abc7628ea71cb24f8430185d31e02003c2dd814518c100360458e7502f607740068e4c811705dc0ba8df11cb200369f080e6800f4e9c06c8007294604640a9800d1d2900d69c88562801b0a8c791800d069e0a8c0df80e3039a0a8c46988d5179e2f541df8511041e180c1e080eb1d7e3cfc9db81910ac611fc9bf81230e7e1cf440f88390e2a1da43a6801303ca051c01a808b03e605640518e3282a7046400394a30d22000c34c85d3038638247818eaf1e023a9c02d80e30b76180c0a9800e83871a4400386990ba60464a5180d90546070c75a8e5f1e5e4fc41438bd28387046400394a301b2070a110c2871cba399c107850883870a8c0e181cd839a07d6a5f8ebe839b0a1c72741c38d221a642e98bd517a6180c75f8de31e4906fe0018e011bee1d9470c4119800e528c06c8ec51d52394c14380b1069e53d4a5b8c1081631a643488ec90ba608cc61240079cd2036408c80b100c20d3c21094f5000d064e151891e800f08ec37b86f5000e038c068808107fa064c78194b91e0a1edc7134193854623544878913120a52f41de82871d6902c674a80e70161055e2888ea2800f000c7008df71c12157400341198476000c37b86f51c063b147658ea91ca6016c071828702321084068808111e2239c1fe83bd11b9046672986910d36039c76484bb1da2122c2888c0481b3036408c94a282a731840a18a87275601b2056c2a328ee02b479f41199d32036474481191d2904be3018ea6823352fc75340d99cd208ec744805d000603640f393e10232385407180d1002e000c70a805d00d90466a6c8c5905463a5206cce8908463a54058ce99015f3a8c056c5112985025e0018dfe80eb1a643488ec90ba608cca10403b808a01d2006c00d045608a4757400d8f6a3b12005c5111df9000e00580d9023200ec043800302ae00bc1eb841b0325000e0058003023200340a98e6e801b00340018e711cd6073c01d93171cf20eec04b80b1015a02bc029812f1d4e4fb49e4870f070a39f2097c12f001500ee00581190076020c0ab802d277a00ec11a800b001a064c211865083274ddc04b8e4f02fa3a8a01dc00b023200ec0a9c23f05a500ee00581190075039e21181e6812f0464005946b27ae38dc04b800d262e002c00180530d321a447358e791ce2073c11180e71d4e174c20a85bb276a22aca0740978016025c06cc11927ad025e0058097039a5194a7540979c6e00340018e711cf639ac04b84051cf9025e0e780031cf601fc0058119281e00eea088432801b002c08c87768017000c285800d000604640298097010e4c5c005805f28a2088401d80d9015a02c40ee841b0ac61ca41e9825908fe0bc417f83d926ee12747388e791d0a3c541a98e7d0f464b840df40d9a62e021c1dd80030232014c34886f30dea1a6c0a9936f277239e49d180d926ee055c03e802f07ae0f54201841b07b202cc78e86751e2e12ec39886590a2621246c787c50a8610da0a9c0870232014c0c9815302ae53ac01780ef07ae0f5420183d9050a0a6c0e194330165070e39888490f8a089c0dfc3850cb210d20a9c0030232014c7388e4d274e3a1406c841501661cc439a8739109220e43f987c50f4e20840a9872905e20bfc73b837f06a611fc24585631d01064e001811900a64ddc73893a71d0a036420a80b30e621cd439c884910721fcc3e287a71042054c394802f05e20bfc73b837f29c9054e0018e85082a39c406c86f30dea106c73e86751d0218dc289403b883a0d5a005c097262e0034001811900a6002c05680b103ba106c2b1872904b211fc17882ff26ee127473b8e711cf239ac78a803b039e08c4035400b812e4c5c0438003023218ec006809729ba039c98b808702321a4434d800b26ee055c01783d702a6106c7308eb71e6612ec143848b1811002ea6e80e70776000c0298e851ce2) (ReplayFast.packedGroup 6 0x1e3e07d81508f1b06dc13b82828f17062c2b04789805e03c4079800f0b8317042e186a48efb164c3524771810205ba3b7c53b0dfd1db618483070d491dae36e83448ed314ec0b6476785ca1bfa3b2c26d0e120baa3b1c189024d0b669a382d88ebb005c977475b847609a23acc6270dfd1d5e29c86fe8e7f062c39f475589d211249ae474d85e60d4a3a5c05106891d2636e83488e8f14b41e84741838200441aa473f848e4be204ac3e101291cf629c84768e7709ec3524739817602e4167473784361bfa39ad3f907811cce17e83448e6300c41a3472f833606da396c2fd001d1cae210872785fa0a8238cc04325dd1c5628983d08e274c142d14711866218ac99685ac8e1f0bf41a343738e420dca386c2fd06911bc61e8851305b51b7618183010d491b2e02092ee839b0a040e64067881a019a363c0590e1d000620380008d1f103c9e1465387364c32035c05300d5182e36f860a8c1b1b7c30646098dbe1822303c6df0c0d146637085188a2b1b8428a45a18d5216822d1c6a90b45051e03d8146829301ec0a4414d80f605321aac05906a90f1603f83c486a701641a9435b80b20d6a1acc05906b1071602b81c48383015c0e0412380aa048a1e1c07f0785025603c8094813301e404c44618d561182232c6ab08c9118e355846288bf1aac22f43c980fe0f22328c6a70d8d0a9e37182a68a371b8428d45178dc2145a31dc6e125790ab637182ac85571b8c15542a98dc60aa231bc6a70d951176355845c8b4b1aa42d2459d8d5216722cfc6a90b3d181642088328c03210440845fd90821f722dcc8410f6116de420877c8acf210440343c790a20f1a2aec8510f791546428876a86db21241b645138f3a1e6a287c79d0f1114363ce876e8a171e743b145098f3a1d5a283c79d0e8d12263ff87fc890f1ffc3ef44458ffe1f5221dc7ff0f8510de3ff87b2886b1ffc3aa4433905a206a212c82d1025104641687c0880b20b4404436f90b60dba201c85b10290f5e42d880e87ab1e3c41143d3903e1fc2009c84b00250f4642c86f0879b215c37843c7909e1bc21e0c84d0de10efe42a86f086eb214c3784373906e1a3a1b8c8350d1d0dbe417868e80271c44009436d8e1a004a1abc05f286d0c7e370944885af1aec9ad42c78a764d320d1c6bd03450b0e042932a8157020405540a78102029a0e3c05f038d0b0604383d0854b021c1ea41cb80be072a0e4c05f039107c604281f083d702140f541ed810a07b20f7c08503dd0a86030836e824f0174093412d80ba04b2052c0810149028e04080a281530204054412b80ba04aa094c05d025101c602d807082a3020c0a841558106055214fc06106e10a6e0308372850b01841b6400b8776002a132c0032809096e35d934e84b30c14981425780864b9212ac0031c3109260018e14847b000c709423580063842119c0031c1d08c60018e0c8453000c705422780063812110c0031c05087e0018e00841f000c6fa41f5800637ca0f4c0031bf107960018e0883bb000c70b41cd9eca056c7a941c380ba4e120dfc281240d0656416876c82af1c1c33c41538e164b020a5c4f1028b1af436940b3a096056c855400f80c20dd2005c00728ca51740a5800b001e001c9cf8c0f025e00fc9b6936900e22c8405981451b3a06f474341458d321a442e5400f828a39a2005c14b1cd2001c11c82d3273e1bdc0b680970016003c539400b800e0b4c0c5800a8297001c9cf812f029600fc9b6936900e2054c059c03f000e08e416980cd017e0b2c9b486f70dea079c32383ab04c602ca0a9cc551d4d052e003939f1ce61bdc003816d028a4e7c11c82d3025e03341658ec30c063a9c3238263001e28840ef8a06828b001c11c82d303164e7c00540e79b46521463340758f1e1ee2036c72b10921d22003c007012e0514073805b0dee01b49ff80b900e905160779431059904be0018e0681cf010404186f7286902ce1fb80a680eb05c49c640079cd23a540038e9880e7065c0db4007800e025ca288e89054602cc03a805f00da1bdc37980b9017a158c2af857f09da01ca059c6f70dea010401f93ab008a4e941ff8a21144a0ef450f40b186ca12da057c38327a9001e73480071d2902b602d804300e100366d186351b41001e74c800701960034057818928c23a1c7448ea71c9e0a1c05640af8162039a003ce99000e00340578e8f01620364a6e817700f65184067856308fe3a1c7538ea11c3e015c06a80b326fe1cd4727883927c21e9c9e38e96816302c406cc06f012d02c6a3080c701761bdc0b680971d46527c9d993a4815f001c00694dd02ee01ec124814501ce025c02d80af0102037c068841f27a23a24151815301621ccc425876701b206440fa40d9825e07a2057ce87000e003437981450dee3a2407380af0322015c15194dd02ee01ec20f814b10961ccc06c8153832a3c720a5c2a300f61d9ca5f81e503ee38ca0a2c21f28a6319a006d4cf001a03340658647000e4f02006c00d1d31046639b80b281cf001c04b806f0dea087474482a31d1e055c5b081f71c3d00360068e86816310149fd406f807e016c9ff400d800e025c02d94dd0dee1bcc00680df007e02c4211855f0ac615fc276806e8163037c02b817700f63a24151819101ce1ccc425874b0ece07940f993dd016205640a5814701d652f2073ce9d01b3))))) (q (q (q (ReplayFast.packedGroup 6 0x185c703915103f640da46cc08505621a9c3718df511e20f440ef850d241a17dc2fd85e511ea236447786250b1216b4198820701262372717c52b09aa0ac435386e31c5e0f1c41e92b7112d38be30b88ae816337bc14a89e51c5e397405888d09c97189c72349758c2a231a058c8ff12ea392c0608029038e0b840d88e5901613826298852512a902c63598e0f050202c441e88051c2e220430c8e091105392e0608029038e383c47a8e0f05c20a04040808302d2221c70bce0b1c020a8c70a49878be24b324bace0f0dc60204042821d0c1e1bf4317862d130e23d44e786b304ea25d2702c4f308e925d64db85850d4e22c41408e090be2200c202836f108610f436284bd09ba11dc4ba49878dc61a9c70b89871c9619fc35988dd11da219470282b30a624c12725c6e3016220f44028e5f1c12256472588809cbf1b8c441895b1c970acc7254987915e22a444b85850bd2252635992cc81634d0c32884bd0bd217742fa89b312924aec26e8987016225ba72ece2f052a279446a88bb0d66383c48b8e5d107a38c444c4e5d9c5e22ec7078917050237bc14a89e511aa396443386b3018202040428029100a071c44c85f71c62210c3b08e5d043a092c17081d71c023854143909102b6408a707c081010a098c7074e5d8c1e18b431489131c12244272cc2811caf020404181689ca71bf410e4e2f9c5e247a3b4c08101061da2728c08101064cd2058c4490d7e02c2727c53309ce206a3aec0b50eb9393601481f3002e06da70ac0831c2a38023dbc7b706e9392e2988e369c5f37bc14a89e51c5e392c72682811c162242726c1df1c0d392e05a801701060a0497790e1213a04c47c34e498dfe18940db4e47810e02041fe4e378d4e38da722c5850b3d390e0ef89d69c83077c7054e3f85a60bb2705c0851c1638fc0ad90a09c7f020404290409c77030405f80871c730b4c0034e3793a638c62fb86509c0f381c4414e2f8102020c99a8e311c5e14f470b47fd8a4e1ff2718c2b10dc6020404186231c6238dc29d8e3502d21b8c08087fd11d6265c35986c89c6f38c431182b10dc61a9c040808302de04040898e350ffa23ac3e2c4dd0f8a0dd23fec6a709aa0f341ba84450ff938d635388e112d638ce4e992d89c630204041851d0a5a14a40b7811312d538be15886e30d4e020404188dd12ae4b6441f8e2d06ea1474293816f0226254a716c61712b538a61de85149c4f135c710c44108bd387e35c93409c3b10fc262845e9c37077c1de920f220a0a1c8e44e19877a183270bc08101060a040b74e159c260a1c8704e13810644ca708c3bf0e3a198239ac6e3010a020c1568e6d0e69383e314821c9c1b0efc202859c9c1702140419134926324c447f47dd843a03043ee4e098b0a38123eec0b504dd1e9e20687a68c13077c3ee8608834f1b8c15881a69c0f050c4ce4e058b3e380e2f885e91161380604080831bff37fc89c428f8d660a3a6ffd0a702b64112498c2bd126137e610b826c851f0a3c9a18df78e42211a6fac61711e137ce38f845e9be31af436b4def804e02fc0934ded818202d41364deb8e3a0efa3e8c7d106e937a6420845c9bcf1a9c362883d100a0f1c342859e9bcb056c8264237846e53ba6f1c04b014d0a9e5858af5062e2b920d3c61703be0f049fc82a6834b06940d386a49b3b4abc264854318a71f943fb856c8793103417b835b18a60f22631c5ef0bd2337a630c5dd0bc6175c66b4c578bd2169462ad2cb0ca1311e22784a906121a92149c05d0525310e29b84e708924d22610c5850b45303e0288748981b0f741ed901c980b0ad412892dc97ef198c5efc71d10850a4e03084b285170a2c3418292828f05d4075814697a708e41344bcf84720b425e6c489079903ee07d82cc858b014401941c58456064414382c503892d8620a85b106a906060c080f502512c8624c841f0535213e20c884e84330864138c0e1014d09ae13880bb04d52be629e80a102e12a1e21184b89443160c2cf4a1f887e12fc22f499b8e0a1bfa486c5330dfd234e29987b2915714cc23a485b8e021b5242cc0ef02a1215e197847c90ab1a4437f485388ea214634f85ac909f0c14150484d8ace2062425c7010dfd0d36312867886870d0c00e834c90930bfc1a24841888a0f3241cc7030dfd20de34986d2906b147c2b647b58c261ed2419c7cf100a1674344845c905f0cec23d460b8c2e0f04201860a905b112423c4823866a11f2410c70b0ae9207e383857e9037112423b48158e0e1bfa409c70b05d5204621a83cc901f1fdc2b54809866a4c823e8c7d108bd201e11f82ce8fff1c2437f47fd907e117c34093428fe710b430d83e68fe3044423d47df8b1a162c01947b98a561ee23eec40307811f5626a845d062210023d8c5210f611f2ea1c82da8f8b20fc95b4785832a1e123e1c9d30d891f0627b934e8f7b01fc03c87bc8f6b01fc03e87b48f7b10b41f347b980f601e415b81608f6f20fc9a147b58b0a18323d9c70b0dfd1ec6220851a8f5b08fca0b47ab85fa0ea4142417f8f8e1ca417f92ea82ef05dc0ba87aa82ef05dc873817d22b905de0bd817702fe43a23d5c17902ee44723d3c2f7071608961aa822500d5048e02a848b0d1e4c2c09147a38a6e05c23d0d04b07c2467a3ced0870b7641fa3cdc62f07fd15f605e80bb0c8d15de2be86fb0aed) (ReplayFast.packedGroup 6 0x12f4030805b09fa0ed418888e911be10fc23087cf0fee149c2b640119dee3bec09888e3113a12f4030805b1276260c27b83b512c60c44293856d268a1192002c011000a089277dc0c5019201742b090f89def0314064805b0ac23e92471c0c5112a03242b088e29de3018402e805b1f0a0e0c7bd4eed80c20e74775c385235d3ba6030805b1f4e0e0c7cf4edd8c4a16b2769c6210b493b0e13182ee928304847bb411b823e046c9c747258e4a4e4c1a948e380c2016c4719295073a4002471c38507064052451c62d0dfd2276471806100b6227476189411146017c8fd81d325492506451805b1d864042471c8a3112a3b0c030805b20220e1494848a7887e1172451c06100ba016c47188a71d8612cc45184c7113b0edc44e48e391c60a5476948e392823b740e78135016e031c02e90f921da238c9a7826e9dbb017402d8f6f00b63b4c09982811eb52506030805b1dba238c1db89409dbb017c02e805b1db9262612982de92d31af44c44941928226244b448959d86225276fcf7502663d7a4a0c9411306138449d49418996133c4a0498980c2017422484b692d325a426d84d7128125a64b484e1126d238e06480c50d7a158244ac895253a0174894806111c6121494548e3912a3b7c02e806109660324063805f1146238c0de898904b61aec771c6470ba13b7e02e805f00b647ec76ecfb5026a440a76dc98911c606f44514ed380ba3b4c8c58ed9826a43ba44acec311293b5602e8ed11da7016c7cd4ed1a14a04c48774ec3819203142af4895912a016c80680611d8647048d6838b11393b3e02d8fa4912b032406284f10ac2017487c8ec311293b360e093309d930e2c8954ec79f2a07447cc4ec583a607548b44ec380be016c8b78fa503a64702760c05f00b642cc84f81d31eb53afe8628f5f03a642da75dc061230d2256451812111293ae6030805f0d8f16242e741c18fb21fd2074c6c7038102569a382da80db035c0bc815b0a22025403680e89d4f00fc7534eb7803a00940158031256a11e275ad30905413ace21082a09d6346040e791709d5f02f405d864a9d5b0bfc16040e981d2056c0a44eab8342071a0a6c51102993aa618686a48cef013c1a3834b08e20eda339c6730df219da753c0df00e13a9620e830d05813a8e1df84330c0d3a8621987e892db25b4082887e9d3b1f8c0b04e9980824d8a74bc4f726b93a5618d8e918b0a1672747c5370af53a2637c82ec9d0f186429384d30bd63a0e18d883288b31a2422c85a287d70ae41f54e818dfa39fe0b6816b008e029a73ec5890b5939de1f1843b101521262d6805110910fae3118093077e10441f54e758c5e028410e4e73864e0ce40194e71809602aa736d2411fbe0dfc92349df8d7a389a478c9df018200a40e381591c1e02c447888f5116239a44e248f193be056470780b111e222b406180c1115e191431a925691e3277c0ac8e0f0162030c0608087010a23c4906924b0c8a270c301925691e3277c06081591c1e02c40618645018200a40e38e6911e2495a414c567105123c631a88f09cd306f48f049df82b226ee70789bb13bd27662fb85dd115926ee4dd88b90bc227324ddc1591c1e26ec35d89df13ca17dc45c49bb82b2383c0588e271376276445885f1036226da4ddc159137617a42fb81b1115126ee0588e2702b222cc2f681b11375399e35d8e269ccb1a9c26f852b0f6d398e906907d03ee486a0acc159123d390e3ec848e82b305644688e51112202c44d381431c86021404191509cc304847254e338a5e041470e41599c6605644f24e5d8202117a719c0b10e0a38cc72e86d49cbf160c35492d09cbb1af44ca4df189e237c2719c9b11c65392e725902b07b6409a725c3dd07be4482719c8ff08fe02c46f780c3018202fc16985611c6538d635d86d49c6702140419159246e0a8c09091069c5f0bdc9c749b19362150c4d34e2d8052071a713c7050da9381e13682ee91d71a8c1414735979a15b2287c8411c4d0a1e2778df082b3056447f41fb8a6a392a0accdef1c7602c4468815911d61cd44488e0703f6234c4cb41fb8d4e030404080850052020c292814304ea0ac43719151206e43940fd83d10a1e0aa414381c7228d381e4688159016223ac448827505621a9c371860f0df2269c292814307a2143c154897d85760baa39ac8d102b202c4475889113ae25f40ef861704ea0ac40408027002e0214297873520be056c08b90be91d71da47288087010a23ac29e8957132e26a40ef83bd240d0dc61b88df5888a1172475ce5112d623ac3598081010605bc08086c9132d236631286fe82b323440ac88d91bea0ac435386e30ed221ec28f92d9107a0f1c441c617110537d646c88911bea149c28f89669beb159415886e31c0e13546fa4e079c6a185c4b84df585621a9c371808701024adc41e83c70c1e188c71688e18a7a0ff246ec6231c59236615886a70dc637d4432876911c2149c1e684450a4e020404181690202389c4734159816205644738143010644da0acc8d102b214ac46c86a711a20ac437186211c65236629582b10d4e1b8c71980870102183c31186171c5a27044b8853906760ffa0acc52b11a20ac435386e3016213540ac88d90d664d0c41e83c70c42270246ccdf5020a1ff20acc08509aa14ac0ac82b10d4e1b8c04080831c5e236495b883d078e)) (q (ReplayFast.packedGroup 6 0x4d5a9dec31d063632aa9ddd3470f8d4ee630f831d1bd129be290852714dd4ede290852d1a194ed62b38794a76701441a453af888237a29d6c31d10654eae0dc85ce9a0f148429685271a0d4ea65ae812117414cee9ce933aa74f10743375349a692202a9d2c52d077d4e8e1348672a7430f5c41d539da8aa19e29cdd45f0cf14e56289943e9bd31aac6f453938fae141c09f539182424e163eb850702714e06319866ea6ff01240554ea985820c2e1858ea8a6f306f482e53738e0219ba9b8c5cd285619ca9b7c4c309aa35d29adc61326b54d1e06780bd268d4db61258678a6d74dac310861f17114dae5d886231a314d6e30b8615170d4d1e1349346949b024c1e6843b07d1292e526935b149614a452d535b8a5614c467a4a4d8a5a149c2978a4ca6ab0124052534d8c2a184c68e5349888a11929a3c41d0ce921064208464a68b1afc2e45341876201141db533b883a192a533c4c314cd4cd636f85850c261c6a844c2470ce93a8e36f85850c263a8a839d08920e6197c847532b8bf6178c59a45d38d7e174a3f8c539067a1fc2991c2bd0f954c4e03689508fd71fac1564ec58d623b12986c02d005e07c40678728a5c7032c06692e2901f1f9440752bd8c324af2985c44f00654c0ea279342a5f317c45a4430d861a1ca23eac53d107a1f3c3ea52f18d7a12c2974c46325cb111440552e383e200c439452e1866239f296cc4c30f6d4b5e2448570a5a3107432352bd8bd24a761e3883d0c6d4a562c4920ea52310bc5e6528b902e492e4138660a483071c2e6520f8d761722903c4c909be32ca782c4510d49194e7828652a35b11043d8933b08b9467e419883ca30f15bc3fad3390fe9457608286c8a2b31c1c2bd5141a64618da40cc6351abd181630288190c1944f60638032a25313e42ba4333866610023e5c7cb256d0b0e13182c2a24318641e850e786363082824c83d0d8924de03689369e8f134c26a84bf19893c5e12086469d8b13243db43eb8a620faa758cec51d613c562f28e68838b05ec0e2412382fa048a3c4c4210f11019e06d80669e03184c8244ec385663d1a74ac38b1e0105e678a8f16829b05e40a64e858c263a52631c5d718c51ef630d87bc9cf7189c33c468f80b21a3a702c5331c0923a629e88e89cf31c247614c218c26308250fc527143d39be38192e89cd701ec03f8e7b262e39e403e8e6f28a239aca6d8e850d321a44873510782aa00bc9c680cd0e52060c0034e39818e031401280c90e5238e2881c6a725b143be0c28f3e92d313ac4b442878e060a1a4bac62312e943a6371891e84270fc410990e9014e006c00e81eb019e0b02874c0bb017a07ac01882c0a1cf16ec2e989caa1cb107c24c87aaa1af10b42b550d389e615d2868c83f0ca1251e27c84f5128e0c7449c50bf89d211d2855c06306220ed2510c5db0c422882850c5db0c4242760ec8a210ebf20143af5087832e072a074c66917be18da002c00501d141fe0c5855ea0fb29b41598c50a0bf1f3c22f504da496495c301920ca0930c746105045a08a412430d86191a3141268228dc50c3e349a822c6110c2a184c68d4de59bca450281bc53308ed401e2f59006a05717ac2ef85f51b81409e1c28190a03b338c31a8ce89e273c4c2ee85f715d93c4e57885e119c13c1678293128ca73c14807865320253c167898f04a02b401c66c85f715d5401e2fc85f516713e7e18e831b15c53e1e2ea85eb0bd23382630ccd918c2334a7b2c6190b4a20a43314f63833206da7afc069169d3d1e29293549e83164401942c38e1219d20cfc19f05853cfe07e82cc9e7b106c2af4f3b84d218a413746438a6e1c1c78846418c82033c3214f398096028a79bc07b01d605d49c74f35898a132c2688d4e9de3187c2ce43e58a520f92764c61f2599089629e817080db017402d822500da3bc47bf406d80da089402e83851d913cce29c847a8adb1484220845c844b15b4112813100b63e825e6cbcd0ae1004e00994569e630b7c2b884890f313cbe1288f2b856a0b7a0c8c19107220e5c9464191a4f20e7493e406d80da01848d7839d2351004e03e8191002501b602d80611f3d00f601e806c9e5314142818f278a72112423d4f25871e3ff2791c06100be3c8635f85ce9e030e0c7804f1fa5ae14f423d45d1908618da112c22505023c7c79085d100b63d9a790cf1f00b60e141c18f6c9e3f018402d8f1f21a23d8c1ce90d29e3f0a041124f1d80c2017434f869309753c1e2a18990844b016c78382251e3a3f62112cf07070a0892783c0612486016c0308f071fad3c761c5924e9e371a8c34b84ba9e331ac49a14f179e2e49ec1cf927c9e2f0e541cb92929e2b0dfc1c5838925053c4e1c4838507164a7a788c6290dfd3c3e00582329e1b401c1ef8f549c4314847104f0780c23c1a784d1891e0f0e148c34f059e0a0e6c1ce92929e0b4a241cf928c9e071b141b7883a9e030df47fa4eff8b0a184c2cf4efd8d3e1a4c25b4efb8b06167277bc37f250117461c590d68b9b174434985cc9ddb14e440d4ee9a27a056c82449838b521cea417c4490a7220ba474c62f01421002471c53b2931235e7ad889d9e8e056c7c34895837a43f2008c89d112a004427889510adb3bb4774422580c2016c7eb83831fb9004644e88e31df60044090822509ee235a112cefb0022048477b8131113a) (q (ReplayFast.packedGroup 6 0x3cc3524fab9f56473c0e98fc88f3714f43cd555b9e262bbc66f85e519d5556637d816aaaaf278445a85e51391555661682bd18d1554e07b84b6aaa32cc40de8daeaa9f186c3e14fab83a207547d5554d837a0762aa5c5370f65552626d8ccca7874edc9e14d3389ba34caaa3c049014d551629b84bd0e1615faaa1c41f076d54d626e95349a67134469943cb87964bdaaa0c3fd079705fc1e59300aa7f13742728b72aa7b13742728cbaaa771614966553989ca54de26e8cbe972313742688b90aa6b134469c55338d7e172aa97d5332a5d330ea9a84db098a330aa9acd39099e32eaa98d5312a67136c2628cc6aa6332fc2678d3eaa5f34f42678cbc8ec712dc3b184b0aa5b0edc9a092eeaa571ac46c755298d6630b29aec537065e4d7422595110df20fdc9808576917b01b445e552785fa0a7aa92c5850c0d548e2ec8dd4aa4317bc2f885e915dd547e0909112a9bb13b4a6e551d8dbe3592a8dc541265f10fc99755199a7e2c4c35885d0aa070c74a81551789da207a0a2c70309de0512a8ac5410aed544ea63856caa2314dc2bf53fb89f2207a72ec521087e1ae409093fb091e05043ed816b0f9e3972a87c29505d5543635d9508aa1714dca8353bf863617ac9df55098e0613e436955078e0613e42bf5505817a158aa81c31b195d540629d84769aeb13446ba54ff899234da762c6a71d8953f6384933305dd53ee25e92b6a9f31a7c225940ea9ef1afc3528f418b1e3d02a7ac627065e0fdaa79c5f1166553c6194847aa9db112440d847b09d253ae0288347130f00c40db45d18b0a184c4c3459f8ba2167aa74c4c909aa2e42721ce431075534630994d0a9cb17c458f54e398420ef440193390a315386274881aa9bf17c455554dd86ca0ec2a6dc6270801536612781daa9af0c749a48f00a9ab4b942b645d1880a17424a4c585129139167228636a9a717c4a684b978c42184c5cb54d18d8a391641e88051c89533e14b8282a7f71ae49fd54cd8d7235ea9fdc12127f5532e27b8ccca9934b9478053fba7f6145aa63d2e51841531603481daa987365c2908d50a8e751cc6dc54bf8a4e147c6a254bd886e202aa5dc4eb103552e61ed8ef0a96f14f4a564c538a3e132c62992aea69f1af4278934ea96b10b45e654b389e21b62a58c13122112ec65d886110c2e184c5d954ad8c4e212a925c12100d204f42b888018a0e20023afc75f03b520a64148668a3ef06f48fb4e879d0e492aa55c5870d6e18d42dec1bd0b794fee9fd848ea953107418587289d433a8430354a7877a0f8aa52c80b086e0e9a9b5c6dd068d4d6e9ad936aa94719e404583b4a66b1aa499a54a1863a15b497285a4a93f0c749df549b896a12dc20f855ea93309147554cb389c2132c6594cc189b6131466040e9885e03a2a4bc0f902553b36766856aa9271aac9ca549184a62daaa47d3fb255d52362719482a72b0ad49ca83d0a913106c3e35487849e198aa42d2b7182d520e21685f7049e03a2a40c3bb07ed51f663d82b516fd51ee382829528f31b5436d86bd09f951de223854326614ebe73985ac904b0c549d743d787ae2092a3ac52d1a2551ce31a8db0a8e3065c2e7546f8df20bbaa36c6df1bbd51ae36f83c6a8d31624a2d5467828205aa6a0c6bf1a81518e12281c6a8bf0d941db436d86da1e7c190545b86ca4d1296cc6b125b135061b285ce9a0f341c6a05325a64a4d0a5c0cb810c4618545cb4b8199f2185c5c051ad877a46b2a2ac441257d501e00d8031068935066a08cf38a52147c6794d4199ea148c6a04ba98dbe501a5c2cba90c2a185c5c24ba99a22188c5d45207a62e12c27a3cd5109be32fa266c4e31aa1131e2668f47240e131a8d6c52123591336266945b28a9133669a8d4f099a32daa2dc4c309b23302a2cc2850b99203e28f880ea8ab333c2608d78898f34f42638cbca8a71acc3578c24a89f109ca0e480f863e150c40754498d4e1edaa1ec51f0ad61fd428c543989a213946605437817a156aa1ad1990ad246523b8c0830ee150a606780bd04d9509e19d8eaca843508430a94258c2e2e3aa10cbc30c4634aa5dfcbbf0c2e18445e3541d8a86203c9574b899712185430b861117152f065e086150c2e2e325e0cbc10c4634a2a0dc625109550662c685891d69504622484eb08e9503e2e785cb281b108414252e18c564b82a04c1410a35501e3708da2a80b1b849d75401878e1e4c16f4d27a8260ed25dfcddd0c3a2f0a5c4cb891a4e188c5df53ff85fe0a925c4c61b0c3a2e22978c44925e14fee2fe87e697634fec30e861917614ff63598c28a7f737143108bbe808f011c05153f5888e14529f8c54318114bc627592f0a7db011c9f5c0e1014536569f58d950a4a29fa9f5c51f0a5629d29f4c539013e0cf420053e7a7ce147c2948d0ca7cf345c2918d96a7c317bc26f92cb0b3d1f0e35387c2870f0e641c9838724f14f7ea139342a7bb0c4423d53db8be227ea965d2cb0d894f5e2f88b04a7ab1acc76453d18c4a39f29e7c6bf0d494f2620e86729a1f343c294852b149d27c629889f09a1f343c2988a78a78f4f1c68b853115014f1e294852b14ad4f166d585291a3d4dce3129372a78735142918cfe858718a41614a5994b2147c2928a5a94b335042958a5898ab184c62a8e90a78318841e353bf9d2237d66fa880a94df14bc53753578a7a) (ReplayFast.packedGroup 6 0x184c748460b8a521ef208dc05502350fee36f860a87f30fec37e83f8aa7b010c3c853c18d524f02a02c52306e94eee027931d022d4e6e13c8282a6bf1774aa747538a4a1104082845f0ea63b0a9a3d39b0cdd4c6e041808102d90f96040808707fd05e60bc8ff707ca404a988c4b7060212d297bc2450ce144f606f80a6a0f7162c19685ac9f771484a024ed1818244f24a1c4e309ca250a231c44108c502760d8809c9d8b14a47624eb9854a001a61ec5b515d91dc6ab08c9c8e73127c3b6455d889e0c3a269c1b50ab9027661e8739097a134c9e88051013a06b408984770ee21a5475c92b4813b134c61e809d1da24f44312958510292f4e0b8816d021241ea269d5990e7212f461e809d0c4a134c76887072a8215d2269c739263602743128fbb09a61c1c40a81b527764d8c00381f517a64c441134fbb8e724c6c04e86251da21c1c40a8003036a4eeca9e936326be001c11981f52b2609545e9860326223eea768cf470e7133d62718cf48403077c1004cf39da23e6a39cc62519e61c1c98d809d0e724bac97b832b268e1ca239cc62519e61c1c98d809d102a4eec003873917a602b4acdc227262207d2679ccf32b3330f4089809d02e1486622692daa4170cb4225847a99e74c6c6798c9d1ad636ec5a786ab0a4e2f24a368ddf0c2e4e52782c6bf1e0941ee041803299e7027467995932b360a0428292532416486483d81f72b31566e04e8c3d02e155f6043957cab332aac2fd8b7eab13149c2b84cf3987a4c6c04e862517a651fcacd9599000e1bfc1fe959f19e619b49e89371263a0bf496d4cf387fa56742c585ad04ae0bf467995890a0a194aaced59f2b365672acfc0b5018209a2aced2db021205c2accc6252b321ca42c5832b0b59566e05b80c704d15666160858b109154ce2e6953304b1565e2fd85e316855166a999458a8ff033ca3f558f808a4d8a61ecc3d0df60d320edc24d03b530f629e85370a761474acb8ba9187a563aacbd31b271214ec29e86fb013a18941408169059a4c749e8875b0cdd4e260659388ab2b0abc5b44bd38e722f4a3adceaf0eb5563602885aca8ff02f4134531b813a1c2498d853728fd4c6e04e958d0e1214eca3f5311a6364c440fb8220ab2706640f7547f82da05c49f9947eab2318948f6c7090cf130f68f684d309ba564461e558d9e8e5632ac8c2b10d4e092ca9e8b8103be4b1a61ecc3d1895563604e81b526c65634ac7c50523155636282828102d2562e9bb9576ab0b38e40b681710106541407793f3009e001cabec2ff006530f626a8c3caaef55dc857409d813a3a9c0d880490e121894abe80970dfd55f6384853d2af3029c05d80b901c238faabbd0f702623e8a11fc23f03e15416018802d059a4e1c06694a98e52001aa26c281025d4e8e05c95049c37090c0e4430d848e192a180c41f0541053e0a7816a813b06c4a26809d0a7a012470d830101021894989953f0b5a1a4c34c83f7061a52a406793a2aaeb55f45e4556198d60af4617544d809206c418093d12b0a029aa13c2cd02d53c26353929c9c370c04312858b0b5922f630b8b488b8b3c247cd43e586fa3ffa180c62506021c1c0d8944c8603012c04083e503e6171445e93130102012c1809576898f558486443018b8a0f940f995750c4a00bc17e832b0602378c05c80e10cf21bec70d84c7059a05ac140918a9c371afc3b145c587ca07ccaba85890c4a012c04084bd0a0a14ec19d832d08e2119c6f180b7017602e405e80e10e7219cc33c86f303da509c0b59579006654fc07a86a50d5a1714ac58c2f18d6377c6988e1b1b4d562e3539343107a2ea40f9942127ce0f1cac3c2b1056a30e245ec33b065a378c05b81ad2ac5157696d953f2b0d0f961f281b1117a0204753855d25b60424025953f299d157617e865316fd0f96aba85890c4a012c1888081011212f4282833b065a119c0d88de3016e038433c86f32a7e1a943568bc9268620f42ae8baf17862e3c5d283bd07c955e601682ccaaeb1894abc81f32aea1c1ca26c679273a5132ac3c109050555d6abc81f30102012c0d6958701c209a405380c7065654fcaba8032ab0f55e40f9804b2b0e141475386731d5e029c1958eb30ca63d1cac4c1f3197e51f46748ce315e6334467785270dbe185c35785e50f85561e19d8de32b0b0384ac1ceaf0ce5560667185e515e555fe17e953ea9872b1456a82bd15c150e62719438987b137c61e54bfa97e530a07cc0f90d4955f66ef81df18d555e60258081036255e407080a704d20cac06395769faf0e0c1ce8fd6aaf7124c24d819aaaf306c4339804b010222f475780a7065655de96d953f2aeb0424a675573821200caa9fc27704f200ca679cb69175e2f245b794210dc60abc67987b78d4e514c3db44978946125c35251edaa7e134a8eacbaf174a150c5d04fcfa4423fb40e791ec9f6b3f3c8ea81d51f693f3e0e881d31f9d4d7e9af8006aad71a0422e43e58a5255ac1f255718bca2d22ab7c4270ae155b668b83bd1b2d33ce2938cf2aad70fa4213861519d155a615e82af0f953c1e4d68f071345559e7ee91e1a436073c8f05565829e05a2ab1c53b256a00cc0858476902b14dc40a4f4789a613747a344d399de35ac2698dbaaac3446c0988fe89967135c659555f8d821a92470c0a111c1557615782aca39f14dc41c40f181e2)))) (q (q (ReplayFast.packedGroup 6 0x5647078e2d0c8e173208cc1b12b3d035603a80d50362048a06ac0c1016a23c413440919dd242a203ac17b0246021c0408077010a020c347875d06aa217447c89d1125637bc48c88ed057a3e2c7df8f4d1fca3f2c7bc81e103be078c06a840d05ee05d4075807502324e3c1de874f01220522456c52b17990d56091875d115a273406080c30c9600a40e4835511dd22b606088ac91db02140418fc113163e321aac5b506a922b62c486bb2762173a347c081010a0564316821c8793475c2da922487870204041816911da220470b891086b726cc4e641238eba048a1accf3b0cdd048e09188ad06b20d5606080c30c96030401481c9010e3ec404283551f7216c44e143598b6a27321aacfa90c063ee20e6c0c301823b8a091c12302f7030405f82d2828f11c41a441238b5e22b4043808100ee021404189e51bde048c0a68177028e3d0c7b98f831efa08ac20982f71efe02be02c80d7015d053606180bf0abe05142b14147925237bc09185af01020214041814d1eae3e4c7e382a302f61e949cc814702b60a047b5417b810e402417b840d06aa0e0c806414d8b5e021c0158017010a020c209848b029a3e3c7e182a302f60d6c1ac82f306ee3fcc1a492f1132905ee04180871f1e02043d29399039a051a0a6c5af0102020c34787a5273205ec1e18f45054603ac0a6417b8d1e1ea41e9848b082605ec0428083293a3e221e1c5af0d1e4f4c209817b00b201dc041822b02364f6406b8f90824716bc043808100ee02140418f4d1fca3e2c7df81231ef2046c7f54123810e3f940408f4d0d7600ac00b81232a1a4c9c1a48e951fc20fe41ef89348247030c05f855e823705d407582f7081a122c28881230d1e0f243d293990ee605340a483c303c2078c0468091023524a635d80c3018200a436a87010c8e490247ac0bf004e049c2f685f3125223d448b894f057a052c7bc81211319232646489cf03be245a456c8ad129627924c5c2a31fc5252e0418f8d010a3f040438ffb0186030405f86bb131602c40608029038e3ebc0418f8d010a3f0405f8027024e0b247bd8fe305465252456c94b115926ce4d985db0baa22c24d9c9b70bc222a24c5c6d50e061c04323855f200a4004301899c9297030c06080290c960724477d0050b663eba456c9c7115a26cc05f80270be617b44a589c5269e04a44c58f7b024223ba42bc4f710ad583e31585acac1b18a4425560b8dbe185429883c6a5974b2c3de560994c6149c53f560794ee14ac6cb560581c20292b01c2b90a560f1ab00c6fd0cdd57fe04582ee98af186462b4d038c32186c681467189c6352231fc63f0ce157f60ef82ac8b7b1adc2de55c9ab9208dc33855fb84a657e615e95f78dc60abc96e5553aaa61d8aafac2431d5508061588200abe720cc824473180361cc2af8c2770d4957be01881c6abdb06c41354669885219a2ad1c539067611d2414c8290b4944f60de95a297332a841298b98807f00fc89e55eba9520bfc00355e99c9e14cc27395e7809e11d2714c4471c5156663598e30a463108caee5137a26e410a8ecc53b08f542fe22490be987f48c42da91d89877077c61d83bd187d090612081f0a5371adc0de95988e474ac415e8722a50f14e423e51f5862e3bc28f9c6ab0a5e0f1a8f8d13b23e64a142dd929aa27744ec8f885b123e944ee2da85b3250d411e89d815b208d44de0ad9136abcb579caf28b39169617545a04bdf97be19a2af3d5e72bd22cdc2ee8b34abd3175c2f48b3eabcf17942f885f71b7d5796af28dcb0bc23702af2c5db0bda3752af1c5f31b9538b671680d0abc3073c82d55df85020bbaaeec2470c8d576e299857eabb300ac1a354e38a46538aaebc5f113ed400680085111ff50c0e1818346800b074c2da8004abab187430c8b7497d31acc3588be8aba71acc3588c08a86b0064a1a42a984ea0aa2ae8c1890259573e03e807b206557369d4809317f604846825435805e0d1aa18c7030afd15aea1a9196883303b4a188126882f4ec402180bb25dd102e20c8305001d015e20b840b0ad5015602a80570521572e076812aab930914a7755c7830e04b2ae2c4dd0a5e512241ac54310691c7e38f8f188e6b14ac39a54b38d7a52caae1c5330e0e434aae0c52f020a1192adfc58f06d2173a6f3c5e90c321aa46f3867f0cfa1c6a9b6c7d70a264db416f55bd8d461a5c25a55bb9736135c5d655b989c613745c955b78a721002adac633058556ce22884b6ab630acc1e355af84c656b638482eca53b1a9c29882b725394a2e9458606a40f4c0490355ab80a255f2a2bc6e327df0acc5e651e180c63eac8f04dc78b7616cc9224d298c362bfa04ccdc70c3e34a203ac2f7081a016403f81752982515c03a93e327de0f0ca228143013156a6313862f04d5569e0d081caab4b003c01881caa357103417b8352a2ff45fc8bd848b21d93a1e21786191d0d1ebe3e787aea1ef018402e90f7091646aa87cc3350c5a39f2767c05d1d9e42c409890f8a1af14a486b55a384ea0a32ad0c3351db94c169828ef0a7bf149c26a93de97bf2f7c328559d82623e9a6f9cdf30d89566613a82bd05195586312954f866a39f20bfc7c70c4e05faaa0c18b05a544a629a91289b3b147c6ce479b81421e6aa83c5352a0d54963099524a9eb14e4a7a4a6f8e163a3a52cca6f14b13a463808e7a8f7b) (q (ReplayFast.packedGroup 6 0xd6c1de82af21d21a9c1e38793029a0b6a057c123015d0d6e484890512221374a6b41bf923e06c44688001002e0204014801f00562f4c29e81b1078614dc874808302d2044c080885d006e1a9c15882f7037e254c287895685ef259c3fe8996837f077c0438085077a02040008083037e05a20fdd2b7266e4ac20f0c017005206da091c0371c1e0d6a057c037118a17c44494001800202bc01b840f109600dc043808303c217c445288af024622620f0c0870106266448881231369035e0ef80b2815f00040d880af1122021c04180d7171e231c45d8123877a050c89f40d7810e020406b81230126078448983bd209507860408083028640ba091c90503be256a06bc085010602cc4828143226902ce0438081010a020c049906520660ef40a18912815f0204042887b12aa230c0498123208101de383890c8003189c0fd8037010e02041fe83f90a720c44430833100021d3c41180370f56184c874885d0d4e219c1df840518410006043808107f207ec31383fd0a7221841988017004e045c1ec864d006e1b0c041807710f6259c4cc810510ca02cc2f885d7215a406c1d483af09fe035c0488f5b08fe00043d34077810e02041fc833106ee005c013862707fa14e408b831121d207ec1ec885d0c9a00dc36180831122219470580b3075213fc048847f081a0bdc8d587a527a61dcc3e483c50bfe219c03b896b086204148564077806e1a9c040807701060f1c7dd87f7121225bc9ac9457028607842eb8547015e40ba433c2b705720acc48089bb1175218600b8027022e0c4401b86c3010200ac04189430a0a0d2443281b110f6219c43088730562220c7dd48659bca42ba42ec01f010200ac00b80290a3a21745e9887b0a46147c43781fb10f9217629585251c1207ec4cb40b3810e020404180b3227d216e279881e909722042f8885e9047137443947ab89ba25c23aec33510a238123a7c4dd12dd1a3e29c833b07c9145e19a90be8a2314cc2798822881f00dc4ac85f111410fee2799036878723744ba8b8e86b724942f8889a8327064c01b42c9816a005c97780370d4e030413682c9114a22bc45888991126077c4ec85f50562227c97088a1077a4b24291865707f50b2601b80850bee23247de81d52409064e0c988a90bee26da0c9ce03006f00dc4f24191877a185475085148233189c3374037806e030c0158027002e00a40c88eb5001e4d3c278814b0df604642248475066a0d6a08cc017004e00dc061802b0322003c0148eb50296064c0608705010a02d49a781c925de0b244e688b90bc204644648f9683231aec0c881930daa39640c841938df64c6a0c8c0c3005600dc0c982850d76064405f8027078613ac224812729350f0e06081cd0052071c2078017032602d40388081010622e408c889d11210b2605a80c104de005c0138117017e020404280290362087437c8127038e0b241e188b9023223d2207c017032602d403881cd018200a40e38027002e045c45c81191eb50d560e981d5216d064e0c981cd852a399a0c9c03706ca1aec0c880c3018200a40c984f70f56073437d86d5038e396406080bf0592020401380170106045c1aa8dff081e24c446a440f810e02041fc80bf004e04a470a8e170166242c730890486ab030405f82c9004e04a4434887710ce219415e81e3824243c20e6c03703220d940c983ad0326005c01384f7017e0204014801f00562f4c08b812901820b240e381cd10be226470b8896839b078c0608029038e064c00b80bf0102007c0158bd309ee12f40618561039a3ed208cc1d30231078e71d80c1016a09bc79d884a839b26c44c0890b10ee1d4c4b241938186030405f80b5002e00a412d856104de4bbc0e388b91f6a26c44ca4191806e030c01589e5028a0a14a86800e82ef1aa475141758c5e4b520a6c087010a020c8b982a3227d046e34b86a10b9103ae30e8c0480eb04c486340538716064201bc075006e014c44c805301d6046c72c885f112e226c06080bf057a0b241408e008233009c00b81170102046406080bf059237bc434886710ca0af487f81312171014e0a680eb003e02fc06180b5018238b40e9817505a2021c042808300a645148e491c70a22243c49182bd11cd014e075801f017e030c05a80c11c5a074c0ba8def01060b440bb8053010e020403b8193229a452c81890e32292103c1c580d3091608ac38b91aa832737bc07580c1017e0b440ea81d3003e030c05a8e2d010e064c8f390ff23ca4744288848b071609bc49f934f130105d606080bf05a2021404191cb23d6064c8a7411b803e02fc06180b5018238b40758087010201dc0138085010605d40e686d50d7a04a42b1864b1172074c8e291df21fa477482a914723b6478c2d8811a839b030405a870104de478445c41758d76216c0e640eb8162399c4784037923201d445981d313a203ac02980c3018202fc00f80b5010e020404280831c5a37bc05891dd20aa451c8ed91c521fa034c01b840d05ee078c0f08f3681d722cc4e8807503a6014c06180c1017e007c05a8087010201dc0428083125638b447c89191bde0b2415e91c72292415c8f390ff23ca078c0f080d3006e05d4075840d1c5d05ee2238516829314ac15986e32801048e48781df13390466709909f01ab056c81f4075824601d406a80c3018202fc00f80b50232) (ReplayFast.packedGroup 6 0x14e40c88009011a18545d4851d097a123466884e91af61ac4a24853305722ebc0d88dab29a62cca246c19100122ea42998539011a185428e86fb0dfa12f424685450a8e13a43fd82b9174206c46048d83163e1acca6947fb8d4e0efc5e694490866265433f86072702363a2a3c4bd0c2a151c33ac6b317e918e657985f119b5151e28e944905722dfc0d88cdb29a62bca2a2cccd09d235ca246c6150d6236742468d9b29a62c9a246c15d1d8902366868d17196213a46ce8d0480132ea429c8009011a184ca1081b11a3d023629985391a2e11b425e808d1a3e16141f393e0811b14e428e86fd011a0f543e183e78d662fea1eac539057206c45c7408d8bc616b42c48d2480131a9c5d4846d0a3a12f430a808d084e00241ea8d9b179a057615c81b11749023630a85330a3a1bec37e808d085236e40ae8dab0b0a17bc18b91f51006202c201843b0c0e0fa431980930cea2ebc131929d191d0576299808d085236e430a93d11b62178c0ae86af0a3a0ae43e1408d8c2a02321eac61513390236299851d011a0f8c1f38317012636ac0aec1b1175d02363df883f290900265d4846d0a3a1bf425e84270ff617ec00485ef0b0216b459d4009884e1fec2f185f50c2a1a9c004848d07cd002630a8093011a2f3403c82b302ba15c4a1e87f70a8e151440b86070c1a08b431c881d07aa4f8ca60800928891fee30a86a7091a0f9c3fd868113621b123fdc615179a05742b887f5257d123620887fb0ae1064629c85330a3a2a0452b8a9114ee18541de89a9152e123454285850322292421385ef062e26620c8c5330a72295c53b83bd1502147437d86fd097a13a453684470a8650740c8842d0c6619bc54a448d8a6626a454b853914ae29dc1de8a810a3a1bf44d98a4909d2553c5368a8d088e150c2c3848d032126ce4d48a970a6614e452b8a810a3a12f421389fb0bf618dc4d8d2d7108926a629c8a5714ee0ef42998a810a3a12f427b84eb1492513c536499d8bde0c5c2c289999cee47d24cbc251049a2d3239dc73b0da92656216891f1a0926364c685d50bbe2baa4c6caed0bd62cd2456c8ad205626342f785e31b7d2636815898d1b951f2634887c8931b165481595228e2f00c40f7448d89921ac422392af0a861f9c41f85fd0d8a16c4246441589aa1f0a179c2f3082a1c5a4c5c04326c5260637182b3289125d629c94ac92e3189c38392c083af1d840eb496f8e1218a4131867892d70c747784967867a3cca4b2c6852599256e37d840092b31a0433e852f0fa1255e31b81390e8a21124aac4ed28bd254e91c920d0546456a4a7c3650d8d252e3598c1092870d949a092ef28bd24ae17f8728924b14bc49249298a5e28f2492c1050fa1248e5e28bad085a2e32489cf35122613742718d348ce31374338491f8a86314a48bc6f905d1244e79a8d791e6a135c69e49118a86363a487cdab0c3236e2486c1850599242e44983911ffd242622495a2920b0ae43118a4c91f30cbc94348f5866a11e434f8edc91df1a4c34a880891db17c458a48e78a0611da470c43f063a14b422e48dd856a4f0246ac08b0cf12346a798daa91935824297852b1a9d231e01992b506524762462c6fb11871be41fb48b38c5e2382458c6fb02e122be98b83f8915b31846318f8719d522a626484d51901229617e82848f9318bc3d9406b870a01aa144c28916911d0602292ee84471c1cb0040dd8446101c1c185b501ba1f249e9940b0e810f4e1e9855291430de43a64723855e1c8a44fc421001d226e0e98c3c9133071c016812a81f303dc07c48978e0e19e437e881e8c93016c07180d0858b1b7416244398846191a06dc0bb017a1922035c0db00d5037606e865f0871026e04d81709127224c7fb838524fd224e1bc837f201522460268116910f13742718d46910744dc8524881992a319415e8c2490fb307c64882bd18bd21ee24f84950d4921de5b78b5d057a2da2439d18b1db23e6a437d2b7183d21a66438c8f09aa3272433c135026e4242430caab0bca2ef21f6c3ed0ecd217eadc95ba90bb3034867484b909643541ef902090970f841ed901e85e70bcc5b04849856e3a6c4564823904621247a581d11e9121260e981d520a5208e83895e11eb11ff67d595668f5706149c647a79d623b1c7d343559d7e0d547b681cf21790d561aa81d11eb91e9609b889c8ee7300c62782bd190d1d3e6288c09057a322a347cc7b056e0abc50e45ff856a0adc501450f870a0de47fc443184ae19e2207c38f251110364248342878b0ef40499082878711249e7435b8d4e4b72164c1950409064e29494b4806f10b42b8401f887e130c22f40018592064c0d8835b0002007c01b435b800200dc48b85f71131007e00f85f70102020c0b4885f1126390445742c9832606c4000828105910bde315868e832700040c941bf879a053621a815e82471104057c10508bd007e040808302d2221c4648e0a800302bc4ce80370002005c0408029003e00ac5e98537015e26a429e90e9010605a4089810110ba1a9c09181b1122625c41e188c70562143a091c0af006e26d42f888ae815f06fc72681bf0002005c0408029003e00ac5e9853d10ba00dc057840f0102020c0b481010226005c014801f00562f4c29b853d06b60abc874861505ee1854040808302d2040408980170052007c0158bd30a7a))) (q (ReplayFast.packedGroup 6 0x32c05c81870eca4e2279dd37702d12b0e55c8ac309aa2aca79cc07d00f2418a79bc7070a6a19e41fe80e10f5d2ed6296831d269225aa0dfc2b7037d120624084832231106e0c2841b059a00bc3944b8d8d2e1a842e547af87fa3ce41fb44c1898234743118bb48983188430f8b8c8743130498f87af07413cd630f8e5e8ea7135c3a943a58d5218641d2490989d62422046c6e301193a1e2f58e869e5b005caec4f17a7b62a12495c41d125504d67b08135212d0b3e167823921113be61808efc9dd306ac9d74eb19d6228da771c44911553b6629586f09d8f0af43784a7d8a5214c453e4ebf9bc22d3c1298c9c9d630af450c4ea3a1663a86ace90fa9d373a6c8be865723713a6e32f8655230533d626e8cf49d2f36dc26b8d668483184c69541a58d421a5c34e86a3034a514412085ca9cef14e43ac4e618d7230ba4e6c61f1399048e2908122801314ec00440dd83a20372287c3830a1d080630b82009c53148c7144e5d89e64d724e1c70b13851f2629a87c89143101c4504e598a7253c2726d3972b35215e29c88569c871afcadf4e41883a3c5a717c703225138b603c95ce9c3f1124af44e178d221a6432085cf08424c5caee80068c93108c0f39317000e002c11d8f2d00020d3c132818b0c91385616680ef220e1bdc71c8083005e52a40b882391df1384e2628e5c9c1f1abc9af4e0b80b654f2704c6ab25b10dc635583709c07184c9df4e018c26527a6fbc6232905379630f94a09b7f1874a464d9daa7254ba3c0c5350f011fce29487f29a6b162ca0c4cc18bde4caa485c2fd060e11ea461c70927391e460268790912714d4461857e86c718f41b193708713242c449838907020dec7fa490b921633041ca838d1ff9330693c839b1fe1242e485927a996f18ac19883f6996714a418e84d52be53206271914126b1318e8cf8636806f14a401b472589d61c92630c6bd09d61b4a629c6290edd30f615e8a0098433a5c34a87c0981b04844ab4c058242449a5fbc6b722792f4e384826706992f362138bada3ea0c5ca524b618d764a543638b35848a4ec2526c6b127bd290e1dc872d076d28f651093b5287d286e2c486c70b92091421c4a0184ea387a3e8c6ab0fa127fe385951093b3390c36249cf97ee19424e6c52d275924963558924938f0484262909889630d9435f8449096127160828df2938714dc2bc49bb857218741ba49b78d8a37dc70f49b58e0e14d42bd49b386224f42485c90b251126c64f585e1148526ae6ec8de10c6a377a4d4c2b9012614c44ced2c50411266635486ab197126562c881f090930cc476e484189ba34fa40eccb3198232dc2678d34828f013c0a344b7896e03b43b1481182420a42401c5e129551fee090911a8ff308e413680b90eed1f9e16592168f7f13d498a47a188964862392c449103611d40278347005e0bf43b142f38dc609d4418405980b20bca35ac4c91e3119b625f88e08cd733bc66884c9198d180699995ac893b12740c045fd848e55022dcc023002a06da2b7c4230619159e336866b0dfd1536382950e8a97152c50082af13fd152e15a82b11435151e15c82b316cd1516030957e891b1aac42044339fea0f747f943a79c96447a153c3a7054e2bf2215c76d05090f9e00d802d022d0a9e15383a7062a2baa1f1c10f02123d021eac04f0e910e9e7cf82a6874b1b8cad843138e520fe2115c22b045e459a0c8c2bd18f501ae03584070e4903ce079930a82bb187c30a8dc8811b0acc4088ec28027413c1ef91a4801314e4004808d002605740c883bd1b4e13ac6b941918a720024009815d032211b42378533062636446dd84e919de109c67791b10f8e033405e9317054a00bc00e90ad234246a40a880a500e20dfc44e4313811a14e4004801302ba18540c8846f0a6613dc2758d7b198e109c25e83130df60a5418cc2830d2e1b52189cd7b17522124645415d9a6213ac68240138a7214cc25e80131a1a345c223854317f64cc42fe87f91069004e299808d0012004c0ae83bd0626247c6dd431389ee247c668415da996369a009c08d0c2a11fc0c88ba908de14cc28e84bd06ee057428180131b2e109c60881211b2e0c4c14a884919190c4e1419111045b09e40954013877a111c1d385430a9a152c6d880130a36050c62d411d8eda0a7a009c6b506a2161c4d789ab0c2a1f9c3f485b90bfa180421984910c0e183408e822d166601a42f383a3074a16fc18983190856004a1d3c4471c521f9c3f285fd0fee4d4c6d884270add0576046846d0a7214cc28e86fb0dfa185425e8e7d02ba55b46d58317074e0f8c1f48429011236e4337863d0f8e1e821d3c5850f7e159c8fa85f316650576213815d1b36161418b8b2700d217cc1d394bd1de105761de8543230e4aba046c00908da14e429986fd097a36d46958da31bbe13dc2758ce90ab2362c2138543088e15bc3fc85fd26a6374c73e8dc9062e468a004c5390a6614740048db51a56368c04687f9107e440c614408d897a55bc41a8ce909d2362a004c191175214e4004808d07ce12f49a185330a7255b45d4808d1a1a1a9c25e8845107e122441a8d0509d232c40ae8d1f0b0a184c9f0415d8a722ea428e83d506ea06c4a10408d877a12f45938c11077a147430a85330a7255b43599103289220f4422815d100a12246cd85710b0a17c4a5c40098a66) (q (ReplayFast.packedGroup 6 0x8c00f89ad132223ec3599103107a21143e787e50912015c2a082931e3a13a42de89791346138c091856d111a0c4429e895f1bca26f40d88edd119a36fc4ed405789c614749929359111a14f429d895f12f2268c220856d07b61452011c0570046031c030805b004a0afc19786771da90afe0118057003e032406290bf0ac23c1c8c640c7802238e408f80230362031a011c05700be016c01187a6823f1c2446c4023802238e4030805b002a008c3b3892d0769015e00f854f09fe11fc25e89ad06ee018402f805d00b60afc78e89e111f625e495b86b30a4e20f4421883b108a1f3c2128779091216f42dc863300ae174c4e481bd10e216fc875916f0ae23e5408f82f902621ea436483d28b7b3c8caab45b9a56e20ec3bc8843084a1d8441e85270d663c74030805f0b7206f479089c88b731f3c030805d10e216f44e486bf097610f42dc845e90e3017c02d86890d16117c14881311f2916e602f805d03b204c487542bf803e26b42a089e1057e23ea1a9c2e30dfd0afe35993df12f10a3631387fe837709d40dd82bf05190be6450835305f211722a7c05d00b621cc00f89ad080e138c26b8976803f007c2a7896f0021153e030805b004a008400a854f0a3a14cc29b85351fe6045c25e84ed0ae6114c2dc83b5062216a44448ed51c7209ec35286ad268620f43e78907170221c2483c56d114e25fa438c8711302241a444c8f7131e0484444454f803e00443858e39002a008c72440c7818e02dc136854e927b0a0439b87a2803f007c47d493789ba04145da4885888224922a7c05f00b61ff200fc01f0a823fcc25e84ed09e6278435992b710761f644c8932f12f1101e02e805b10e9007e2a780110e16007c1498885080e263a442c29300ba016c4c884d110eb0a04abb401f897a13b42798937256e20f43e7801f12c600445378875024625fa00fc4bd256e20f43e78121003e017487d401f89e6004438585f712e6007c7478884926f13b44c78121126d24ee0829092926f13cc444c97700220174010801514de222408b81052121153e02f805d00b63fcc276893b0a9e263c09090fd1eee074c88a454f89e613b425e837700be017402d92b70a9e24dc09090fd03a63dda49dc0110e1638e406380b70ae60bbc6fc86fe926f12f495b84f309da0ddc02e854f024244522a7c8450e8a20f43e78963126e24ec2a78eba9277047c09c493780ba016c0808cf28a9f15948c684130a9d24b619a8217036d246e2a08e1290ff10fc7014371887e0dc2435c5db1df51fbe26288a6880f00444e1888900ba008400a8fc312ee045c08289c684d352c4861401180b602dc06388b5002209a402f87a686974c9c27a8695206d004645a89371d820d2c7ff81b10022101c4b685f1111204144bb440780221fbc0d88fff00ba016c49b8f6f2aee092c036892d080e251443f89b909d20adc98186b11309101e45a89371d820d2c2f889e08697017402d8ea080230174203805b069624dc7b79577135a246c03686cf002221ac4b487c11276150c49e486b8696004445a8407126e3ffc760886b269e3c1a7ffc0c70fde031449b943b00420b340b449378502246a1a5c4070c5238e440a84071c7225c43148077116a018402d80250042005408b8ec1069621ae036886b020a24da1a5c3b503620d2a3f7c8b500be016c3d34407916a017c02d80c7016e09bc3d34353880e0d4a3a6c5dd1ffd153e710854f0fde4f4c3a6835308861182801c0a702d13dbe02e805b1eb7219c7b781331eb540060898fb09fff1abc3088635139d3ff637094048907120c88e4fbf8c5a473a659c61f19651c7e261871f0a5e3efa7fdc61f0b064c127f9c06100b60eda48dc92d018e031448d82d12309246e47d82bd12353f9608988eb23b13f1e35d86d69f8714cc8694fc18a6615d2330c6110c6a19827dfc4c3114d3ef6241911a90b714cc42d4ef785620acc5064dc19dee3ef46e085f319c13ef62f385db19b13bde5788b390bb22d02287c50f201e3bdc946411b8d421a5c34e86a30b9e526408d4fb980a21e327dbc2b10566280a5a8c96f1f55143e813850f200528465a882b91421214e19a84f70da61be437d88529f6b57240de8fb68cc7176c95643d790060f5c3314fb18a7611f27d7c6930d2a13dc404401f8a5e041400f4b9f81e211ac3c84b93a9d22e7c2618b928f7b1ef442695248cbf195432f922c88a714cc229450d8a1a08027d5cfab2a42405466b85fb166d3eae7d58ceb2bc62d2a7d5d007202a17b4578440f86fa103a7d4d28325260de494f4f9f80f201fc81e4f97a34e0f848284f93978e3e461268c9a9f1f4e8c2bb4013802646ca7c6c24d04a62f126acc6a90d5635627c5c07d00f201fc8324f8984a609444f34f878c52055a449d31711253e0e279853308f93dfe95a847a890b002423d4483890a122c2419262890b4994242926e9efb135458743a79c960e9c81483e122493dee31792ea962b130c26a8b1495bf2d2c554825115bd3dce21185629b67470c8d785bb22e127c629489f080eb01d47e94d13a8e636ca53eca7d14a614ac6894f6b8d4e508a3c7c1830f1d3ac67588a289ebb150c6634f599eb227e42eb89f49eb3176c2f88a8a9df33be497a4569a36e15a48de4f57854e48fa7a6c045069522b645692529e934a8432b92269e8735ac26b8dba8ecb) (ReplayFast.packedGroup 6 0xadc8f9478781e64f3a33ac44f1289146626e89c485530c742d2414d829a33ba147c4e71dc505365fa86b30ab61f1414782bf19b6292433a8bed029a334429589d317d5053662282750cea29243848533055212f40a682bb09a2331c72789cd1dc604042ba8ccd0a82155429295eb02be1d4499c93f90a320ab4788897116fe30ec674414d8cea292462284d1029a331a154ccdb0d6625fc4028af319d217c477f414d9c9e273408082a9199a1e1c292814c8ac311042b04bed997e336c26e8a49197e1acc4bf87cf024633324bfc83d12fe1b123e2c28f0ab606445fa868f0d4e0afc66d8a4918f61f1466889d31db11f1652486b3057e1f1425e8be71962187c2988beb92fe3daa5f3c707136d274e3098ce8939b050c66649b78a6a15fa3e5c1910f8b1f2c63d4293803e204c3bb818b14dd0a3e14787c505261a9c6228cdb17ea33a43598585268620f4179843d0a76044c23d8311259625fe2f88af290e30ac49e0428f851e156c3e28bf5188a336c674897f05765514438497f906656bc1258b7f15e617c4219487184ea1acc6218af3198e17c44db47c597ea1acc6228cdb197e09d426e86a7057e2bcc67485f10b0a1b1441e883108823332147c19117ea0a3c3e24863822625b481b428f988a31ec1478cd109c655a2147cc45051e1344431428f84ea0a3c09088639886331a3e2cbf5188a336c65f8c7b055e1a9c15f8ce90c261f142908ccc8ab733bc17ccfab17ea1acc17c855b057e336c6768a490c323dac2928ccc85f33eac5fa82f9022614ec2ad886310e212f423b8fb112fe206c4c7869b07ea1ecc335487199da1acc66d82bf0c321f0c4388cd10a3e3332438c1130a76310c663816b0242060487d486397ea0be42ad8c45022614ec0c88863097a25b423b48638d6614ec362883d0f06519c154455b8ab619d2419c70b05d9156e17c8769022614ec5fa86b3188a336c67682b116fe26e41888c5685f333bc7d582f92a6e2fd435989990ab6336a17cc2f90ceb31141598a4885f33eac67786752a6e0be22adc2bf19da32fc66686c50c3214844e942f990661acc36282f9197e266415f8ced0ab6333217cc83d0fca1f3c15f8cb9199214842208e210ada3c2417c8101062205bc438483393320afc5f88bed10c64af233accef2a6e336c6228ccd197e19d441e82b10f9e1bbc3768833139a11047108311020232c441e87e516fe05be29e816e8b7316e46518a3a8ceb19d4328486397ce14845f542f9907e20f44cc82bf05f20f1c4318cb51ffa327a438c8712baa335a651c52f0a4a32d20c8cc0d17ba30340c88c30981b311415e8bf48fd7077c3f54b9f88de0a0a5bdc6a91c1918160ef86048fd70ef422381430fd6146a526c051112928fe12689a893c3179466949db9d3a146a4e4c44912890b6616c8c3c938f225423b49c3948e138c51f49bd937a14c42958ca4937b28fc2948a38937311ec4d6c44d089606bc4d1c1a90065267e08d82828eff50d416242f985f21dfc653499182e2012c10c498f8a7605c21efc3df131b26341ee83db20e9263691d83e120ed005600a8f0d07b60f847a943dfa0f249241ef923c930b08ec176497f8a7611dc23e844b068e012c0b84095857a0254500472383be1c8a4bccfab24a525de13d8fb892e74ddc0b5496d82261a8ca67496981c202a2331ca21049a20342858662802300445cf496380223dfa3c8c0110f21257e0088ee88f4300443d040f3802203ca4a8c0111e81251600894f687c700441f1460180221802162c011058924b600895aa918f004446347df80221f7a494c0112af9134e00884d2920f0044ab148fb802254fa47bc01129f923960088e728e7f004439f48df80224cca466c01125f522d600892da9143004496f40d180220342019c0110065225600892b4911b004495c486b91c24b94435488984a621e615b82de8eff187c30c8cac825333ac65781290efe333a2ffc5ff14560ae45b548718c4218645bd48638a4214b465147bd863a28e23d4cde90d0251223cdc52d063a32cc33f86811bea3bc23bfc42d24fd1ad64e690488cef0c4447445d38d6651220b7c0a10f3605bc1dd94088b7f028c00e93008b7b18843098b788b731484494459989ba2492219c4331dfd158617985990ad9156e29092bc8a9f1acc7b5451594420934219c50d101910962f885d715d9101e1de87bc87a717b44c642f98c36187c66b42bf8dbe33a2149c4e319a104a665e950319b103e64b592e511c103264c68aee818f4d442b840c58c564baa05bc6e125a501b6194877e80c30044087957280bf1c1c337405d81f204a200ac4331e9d00460088015052a01b44a8805d002200543828df11cce017c76d916a80bb23ec09080150022399c4e488b500be017444a405b8a56379a02bc4d1181900f633e86871be50096343905e804718ac0a94015802a22d2010c6fb05dd007e38582ee802b4c4c02d8057003e26b435a884509121d14264847f0046018400a84ff11ca017409084072225005628e89ad0192031405b805d004a008400a85390a760294160815110f223949ac812121ee04e481190f321c215c4236803d208d018635a8845091220ec3ec84c90a86111c9ac9331149a218c29d88de80b7015c23f8023003e26b406480c500ba23dc2658121133e156c2a1912d09fe11bc767405793c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17fe319860889871a9c9a18f3110790cae261832a8bdf033c14243eb8a76044c9058fff08ed0cae1f58a5307d60cac36186a7000217bc312809d27a23a5483d83411fae06b44e68895135217fc3a58a13147e40dc25e87ca947f2fa4361809d057e26f4335944894270afc5a98bdd14262f9451f8aae93530cac2f793d1068200040d688950c4a41ec4e688fb07d63a547eb86c3013a16243538ab713521acc5ba84bd0cd61afc71c49a98d86027435389a89faf3f5c5b8861516f13f5e30b8623195526a615f8bef16a6284c5f286171352092cac84f258c7a19ca771c52b14912dd69a1883d057e3344524960316fd16f62de8b750c2e3352750c62f0ead17d69d1857a87d70fac2fa4e958b1240821f5c4c307d5014e0298e951e4a3fc2732cfd71fb20e2c92143eb86560fac2f78ab78e0e14cc312907b27a200040d686ff0c7e27343488e4f20452a8e72682ec87d70fac35985ef0656162481086c3013a17ec5d4942113f62ccc56a8aab056239921f5c5ef06564f44188858920421b0c04e86a717f6305c50c8b5d1852109c36f83ea8e3f0a5c269432b86561c7c529cffd19d91ea6082901a8e3f0cac2fac5f50bf62d3227dc52f0a5a294a195c5ef03620cac58985fb197d0cae26e85ef06561b0c04e84fb0bfe17ec79044fb8bde0cac3a593d106221b0c04e84fb0bf61c7a27dd5d3268620f43e784fb0a5e27ea3a5c1ad27a2014400085890d7e40cc75082cb2bd61a9422882c489f713ec343845c89f71ea44538aa30c2e2c6226cc8bd15550cae26c84c3065632fa261c1b10bdd0cae26c84fb0986331c2f786250e1206b431f93d10d8602742c48e43207a1d2c1958f4689f717bc26c93d106221b0c04e84fb0e3d1fae13a87ea8e3f331c38f8a4889f717bc3128709035a18fc9e88ee300a2162400086bf156e390c81e9033116a1ca422886a5043e3c3c0e8822689b313642fd8b1289b317ec26c8ab70e1217bc9e880510d86189477181ad0c7e408c27d869102a60d1417e85010ca513ee38484fb0ca6170c3374fbb868a2b3617e86528c7f50ac31f81c6956f25bc2f785890d7e3a849e8805106221b0c04e8ab7159a40cc195876b068a57ac9b38e428657189419587291e6d2b362f78ba927a20c44361809d14b22d243598acd13ce512430b8aaa93cf0acc15889e6959b2a6c4f48acd0c2e0ae47dd4ab7957e2a64556861705623eec55b503f8e0e39ea0fdcc911b922edc62f81df03f540f631e836b0b9940ce000811b06d223ea818c47912c614cc2814efb8b523bea815c32b2c1d03c60788116a0532c342f28d5c954f2eec2f285dd154d409e024804d02e1408e2c486c7202b0bf4a074bbba02a2eea786c8490662162c78650218676583a80fc58b08964c8280ac6110c3a2ee2806c6df1ba535368068d4d0a5233ea806c52728e9402636f8ddca00b13742718d4c9fff113445a4ffd8bee2bca7bed31707612c3658685dd161d2c1e26e84d1160d27be57a853113dd36b629689ec8c7336b47be85dd0c722caa7becf7d165d36b62fb85e51b5a13546ae495f8c5a257a7f9c0cb017209b27e1c6df169137e66fc85f70bca35742938dac9e27000445a4df99bf217745958527161937e65978527161d2a9e9598aa699bf2d0c2ee8b4c9777374430b8bba967f2cfc3618f1315de179466f4b3f8bf617d42f18b3e962b2c546fc4a1ba1ca286a7cac3df15c53dfe4fd85e515193dbe0ca87d29ecf00641a08ca29e83273423d4ca3a0f600042d6869f0d321a4c6514f318dbe0f1cb059424913b02441c58383113a3d9a791c10b23b13c864fd82b715c13c7600088e50fbe16b244fc89f0cdd352626e84e31a9217945844a678d4e13542618a6713523402644c6f31e1e0d32641c3ab082e1b1a5c2cd51099234fa454c8a91912130c6414b81970a13545c04a6794ce296a786c3f9062651fc9e44f0781464f94ac14a039406188c51c474b8e963b7277dc4670d493be69aa821c90a30cec42895a29de30c4c9d383f88b1b16344e64ee98a8636c2771c2572b213b6e2c58ef89dab565cac04d3789a2137469b4ecf9ce200fc1dc4c478a5a51225afc707195a189c99d8f368e6b150c39a4301988e0c0239ac2b70e6918e626a8b0c8a97152c31c82b305722d7a760c031003a06da660cbbd05623192575caeb167617946e14aeb8bae17c45a149e189c62342212ccc1084a33044f08aea9d771c240008cad1cf618f446f4ea18c7a0dac2e44e9d8e12000446f863f01a116fe31385bf1e6d39ce293852d15f5392605c94369c731a9437b84769c270cdc70983b89c3f0cdc1dc804108f9384e02084789c1b105c1da4e0382ba347a6a3cb130be2356a476c8ed1bf217c4a7f8d469bf32c1c2648b0891db4dbc26184d511d937ceac38de7a9be2eda6f2d5eb000e0ed4037817e9aef2b842f88c9099af1ac4669d4e51b05332634f858f1973273423b4cb587c60a0a4e6c115139918e615b854a8bdf18e42fd85ef167532ce58285f11a3d32b63838118994b387c6524ca7abce11da652c3471dc5328e3c8847a98771394663484189a221025f8c4d109c635ea5f6c0ef02a925fe4bf85e90be22d32438c6e310e12fae27184d11aed274e31189a8939b04340194925887e249232ec61b0325196e32d865d1e61271636f8dc892ff37342fb8b3a8f8b) (ReplayFast.packedGroup 6 0x163447a47cb8f9611ea42cca8d23e6357a40fcc1309aa2ff2261c4c305722182261d42128a61edc26195712019046605b8d49023202dc19582d1103e3c34418c0491e0d046608c80b71a91046605b8119103f292c3f5d453268620f45d486a71efe50844c083c70f1f0ae45b442d1816e2baa0c1c78f030621641414119816e1c2419586271cf619bc9a3841d15d60cc49f283f8816f0cac08c885b065602dc08c853b0d86000416884bd156e044c3f5847703f625b240ac53b089d1fae7d88de3131d1f860898fe50e970a0c2e0c337064a23ea168c119016e14ec195811329c2574cab082d126b62ea42e088d1289214a49eb93c4889f1afc1b284e9089212dca7042d1816e0464313832b065e4d5c9f494f525de0b4208cc0b70656113c31292e106c64f4419382c10232055c045942b1912205208cc44f06564b8468381188d0731fc15e8c488b8f347c2968d5a889f1a0c08c80b70656113c6a3852d1965113e22785c68d07046446885271a8d165e3b282eb031612ea08cc0b7023214dc38385970c4a0d3402f8e8f2856192437f4597816e046429b8597097a207a2cbc32b016e046450985970b8e4d6c36182970596136491a84ed19ae1a0a2e3c707195a2f9c73d863d09da4e242b18e8e8b2f046405b832b14de150429b951719ae284c3538de71a8e334c52d843f147e048413a848f0fb61f842a887cf10621c8445382910b2e2cec6e481d10401113e53787070c4e32b473d92d51d7618f4324818b0b8e37921adc44f0ec50ce6351955283cf305c26a8c02834f018447d828282330ce408c8ba9034e2e040f3874b11522c545c982b5049a0d6c46e8b568f13561caca8b6e834f0ce408c80b706561b0c00081a727a20c9c38f41a797524d6c26c81a70d661a0e2e094488c7f062c0c384b28673046405b832b000207ec19c862506c64f4474e83271bc606b445a80612ac90ce62e083388c0350ac2e645c19bce0ac452d4339800207ec5d4811926b60cac51f89430ba507ee05d80b9017a0b4c30041e794a6234208cc11906564b846f9811906564b8426c81a71aee079c46841a78d4e26a454c8aad034e0ac434189e083cf351c26a81fa8233189c05b832b0e12230c08c8e7b0c7a4b5419c939f295200c41af81c703cd0ce6045812e82930524532852d14ad0526297853119fd02de05b851d06560524ab083390c4e0cbca7a840128260b4698b83b48293052405b851d0656170431292e106c64f44525870702ae4e749c482d12bd623622e0c0b71e2e14bc6a34149865602dc0a49561172e0ce642d8d0f0be205fe4f88afb0a5627b20a4c709016e147419586c3029227bc2f8817f0c4a0d8c9e888d92b222354af5939f025d05fe0bf8cf70a6229720bfc52f0a5a293a0a4c709023239ec31e826702fe296205bc0b70a960cac0a492e1284202dc3a595d306c655843128ba90b82055c9c4833928911706ae986c310d2512442f8b85162a09345334339897a158c2bb40b7865605249e88625035a0c44ab087090c7e253c05b833917220ae41588a2886731bb4ae99343107a41f43e788a714ca260462740b782920cacab092e100024f441888339064e0d8c160862517a63a740d687090c7e253c33788fb1ce21b0c353878905024bbc5dc81571912092c3f584bd1a6615dca9685410b8210f4a1084d1016e362c1de8d048fd71fac5078a9114ca28a453682011ede229a3f5cbd10fd6041480d84652b9a4e125dcc4ff122614fc11e87fe8f1306b431280cb28c20cac5e9800111f63c74361828325de0404076812f0f122ee40ab952d049612f45ee8a0f14322a4452b8a2914da29dc0ef8121077a44125eed42117a22f7423287eb989e33fc5ce8d651a7e1fac6a24bdd8fa61f5c0ca850702724ea4ae6820897a32f6c6148bfb180630440a191ac9773244c5e984ff047a1e24a9648dd857a1dcc26a8c5a83f71acc5d49449256e20f40fd88dd0c262f0a5abc77309aa305a434c6c317c61acc434944892b325645aa861316ad256630b86211835136643e85f11aee296c15e8ac482933c5c195895910b613642a58a130d4e35dc4688de714b62ee43788149057a09345624bb98c422b0e30b8dc892b3256426c854b0656284c56181570c1e1bf46a38e092a2e334a4acc4d90a96092c3538d771bce351c26e810526064ff430b8958912322441414ac39aee23446a384d514b64c8c51f4a5b95aa17c462f49e194261b0c4d48a990c2e307ca2485f1158523b626e8a5a89b33c5c47684d90656216c19584d9172e4d6c5098a3f0d662784a2444d989b223b615c8de691234dec44844d9947e1acc4768b5309b217c408286c91b3523b65098a3f06561a9c1e3883d11da2ee40ab86fd29f6207a5dcc6b304ce512425e952d06ca34dc2f884d1163d23b65098a3f0d660cac9bd9449097a23b435f83650ec61a7c2dfd471111905fe3138f3702fe16fc4da4943897a250c4764aad955a17c45e84b978e12189c73d81190a720cbca7a82670c7a1ca4200801d01452e5618e8c7e96eb1b7c6144b53972e2e5430b8d54957f1b7c54849ef93de14bc6d6494f8d7e253a54ccb550be22a6255bc32f1efa53d2529c4d51a8d28fe56285f1183d284e36f92f9138926a660d85f1157d0cae1958ed48c0b09d430247cb821a328a3d4c0930f51182631186151771)) (q (ReplayFast.packedGroup 6 0x259c47d4815897a15fc4894787824234e238fc71f14e6148c528471f8a4a14c468445dd866e0c944e6889507f50caeae98f6a85a311d423e844b1399009619581b10bba0b440128c690cbf0ac45e345dd804a17dc45445d785622aaa227c9e713d20ae454d43758cbe3d22077c5370f4603bc0b6416f862205ba1a7c34f14460ae45b1434f85620acc504406180c2288c15b8c3286570b444bf41938b020d3c9d54061855e0acc517402580c22dd401285f70bba2af419580250bee018422782d10bba1e1c0c985d7102a4b845598ab10a5a1c7c1ba481589ba2aca3eac7c71c1a10742e64193889e0cac01285dd0bee1e1c03086a715722af427192e11f86064c55845d389c635d2030c061089f00942fb85e91675018601285f71f86174c19580612a9e1bf428b833525c200942ee85f70f0e113c00081b50bfe06b444a8809097a05fc2fb83748ba7174c01285f71f85174e195806125c200942fb844f0ba639cc584852915e9174e19580250bba17dc3c3844f0ba51e864a7946328d1174e35383c7107a174c26e91031611018601285f70bba2cf436f832b05a21e1c2278b2b0d660004271806128920cd429585ff11b91e1e3088b3d25c2239231cc4d119e1113e449832b089e175e00083350a2238140868461889622d2227c0250bee11847e1844e88c317dc168832b160e1c7c26e8b0c889f00942fb832b0ba6113c9708b130a5a2c12227c5f705a2337a030cdf90c725122012c2d106560094030878708c2175c40a952b089d1186359844f8f0e0094030853b05a20cac0008113089e41145d8832f1371113e19582d1004a018423087870a76044ca708beb13c2230c36f94490a3e113a3c3c001004a018419583350bff044c3d091d888c30184012832b0d860f8e27989ff10c5037e017812a80c30094168806113ee23544f086b30dbe137406f88c30a4e440c2ff94490c1e2ec44c080a10faa11046cc40df804a0b4436195e5065600042308a3f09da0d944aa952d01be15f43d183e3268917fe4f086df05a223543599045188e293a230c2d109ba23541958025256e21143a2883b0fb220f43e786b30d86579421f8121091e12442a0834f023629bc14b828302021184855813a889f36642f88b2280c30b44195844f25c201848028d4d05a2224c0d8900928920b44804832b0d4e19fc359952b184e2d645eb85ff28d11c7e276946906ca15f4a964271a04e085610a827080c30b44a94832b089e4b842c4802500021b0c44981b513de40240308297050606b40848f1d0dea1e1c4b6944909f734bc2968d6880c300943858061097a5442030c0250e160b44000832b00c2113e168902911a227b426e86b30dbe224c2278df92891113e4f686df05a2234435984dd004a0cac00086c311265124296844f0662583c31586990b16054c38f40618a6e01843d98e7d0d22320c5378a1b047901860d681b503624b842d5806109f51f2e07e83071169018614095df00c2204c11c826d01c60d7c1da44fb8f46029c10c80bb01720b4c744430780620c1c446444f960217946914025889e0094168832b066a06b40da8001112a38143e5880909d254ac25e889309f6512436f89ec8f97147453e862b0f95202619a84791012162c4e649ed85a22d142f28dd089f70cac19a81b5000206b444a8e0511260b442c492e1101229f425e89ec804b113c44982d1065654a40128a61151e237426e86df25c213eca24402585a254a42278893142640a429784dd020a571401293429427113c44982d106564b84509894312d9284e16884fb2a5227b24a1c94f166a51a2449c2d10656224c0d88aa691274b84232c1b117110096012883c889f0b444a1846514260b444f086c32bca0cac3538533089e28fc95d883d2c16224c527cb010be2346a51fcb1b0be235fa509c2d111aa278436f86b3118614ac2719449130237322cdd5c705d512c627484b088cb0b44509894313ee137416888d50d66041416892b722ba20f43e7845f08ca1a1ca24859b1b31284e16889430a5e27de6ab85f1161d27c6550825115b527be00089a886eb1a9c1ba883f1e3251243598ab493db4024a2448c3918636a24f0c2d11b8a17c45a249a982360d7c47d498185a217c43098b4491bb23742ee85f713e9224e279832f11260ec24b6c4d109ba34ea4a1d5d71505214631588508baf30742eb8c2290d321a452f852d14a121a6297853119f113ee27d886891cb184469448dd93ee179454448d191a22b0246acc1d0be22b02468c5e51845230e2f88b2e90d333ec2988a6090c313a441644d98d461a5c7558b8c8627190c14b8ef485a302dc0d880b712de1b0c14b84d9023f0b2c8c240d5a13e035489941198662212473d93e50b160c4a05bc0b702320b443128861065604641688869023e50846838ba9016e35243db8cc10bca22a655582b115a921a631280010a76568419a8f670d3e3c8c3ef48618e0e017c0ab9347084629bc3ad475d8c2e34822b7c6a104ee09e4261c8e51db9047e168811906561b0c000853d10921a642c5811f0e3d05262b7867282330cac08c82d10c4a1d7405b8b5f02921c1c02f934708463dfc2bb84bd09851fae26e8d5a8b1b13746af411982320cac168858d097a0cac08c80b710c24f1c3f548618c4e1d5429c832f29ea10042058d268b1b000431295a120f6) (q (ReplayFast.packedGroup 6 0x2d7a4b3c96714d713842678d7894d3494492486032411259e281898b12ce29a442890071ebe404a534d2ab1ebe402a530c62b0ead259e5a580691f450dd61ba92a92456196494f429b819e2982130c2610535122e80e8cec8537250414a8e670c8233b480e8cc7052a288c88b854d12ce2d1492a829b0916491a530c0bd1c0d250627a83d284c30a54733854d052a1c145a2829b05de1fe413080ad0b8924464888db88f931a842c78591030727341414147aa621f240a38501030633145238cbd020a250450b8bf302420a0484c49418a02220e6628a232a3e2fca0c1c7c9028e14040c18d6b142e3644308843f110604844a04a17aba215da4a0cb4f267a3a6484c8105152d220e50b810511062f6244dcb03077a2c920c1c7c9028e2a4c6c68d67020a38cc3eb850718562d2c09080690275051e14a8183028e399c7138641203a1a5c92b8283009a045c017829f248e262c8438fdf1136478a0a3c183052a288c73392f31c4e190434886970506262c0268117005e0a7c4a083450046051a4a0ce6d128218d46c381211849250688a910d06fa443a464c4291759060e676870b1ad2060c534852f020a2c6c4a08d7f0be623224a0c2950e162982464c31b26923a120c1ca951ad20a545118e330fa61f343b087790a9a0bbc0c1823907ce3a640e3916b1192399c3209191169a16cc03489411845232614a82ef0496153415d94c515a2280456047c9903a2e4c14a8b97172223245358a7f152e1f245a74b91903a33145238cbd17e638cc082939094ff29fc5988b911c66041403487d70a0e04ea464c8c91a9e34f46008b11085e492a535cd7914d61f2458e4b97903a2d2c6758a931b1a359c0348105272638ca5c9cb9319de2e5c5c984fd103a49342178dba972f37845c9c4fd25e52e460908c14971b077c5cd4b85884e34b2488c9111b492d1606793f692cf062ca0a878a83071c142a6818305dd200664b896710012cb6141804d25d907060e0947696330cd40da954f0dfa0a045c249679bbe0a544b384bd25e5259e14a87051be2259c5119113185204846c549679bba2a4414a8e670e0a37c427c84f714c2259a587d24723c616d492b4967961e15346b289670576374c0828b2d1b922c646334b2d980e2f5421f88829633220c1d2843f0ef62fdc58c48838a5e1b8c15987d08307060c9f28882951f0dfc8af4801992e20046ef84bd07a529c61ef8caa9003325c0d18dde8f0f050c3ba43a199ce376c2fc8b468347377414a92f319d20a5438288010742399c36a86910d2e0a0c237847103461bfc10b898b210e1ff4434842f1659068e14a83a10e0a1b5434b8801050611c4348846f0dfe1e1c08a8e670346262c0db8031053e28967328a248f0f18ac4c5878710d3493c7ec8397247920061d0947a8f9310bc03481052b12200409f4787885e10a468843a1852a0e8497943d3852a4bca1d0c295050e13d41d08c271ac22a3c6c48ce514e214bc21f812108be1f5c283813b00d22d121d0c295050e13d451187c9074233e45ff8cbb0f0e10a488843a1852a0a1c0e687c909ea21a41e983a10e0a29860d887f985de1fe417543a19b7a34646be8cd514c2177c214831507410f4e2ca93bd06860f4c91f47c989ea14d43e4862b01cf1ecc07387748f931c1414a86d50d2e1f244484b838baa160c5da4a0789a2360a502ca050a62148c5034a05940a14945c141999cea23a44598199261a24b2482c311120929ee601852f1431259e4b385270a5e29ea5c2c1ad12c51f7604280810fb915863e7856082df38842b6810102dd29e66c9852514f126ce4d988a68817102c1d94b8194a622d25b2cf83035217725afc86305052d6619d85fe96af18441954b3d8a66145a595c35d07652c8e25e83ea899b13742664b158c2654ea454c8a905052c3e30c8dc894fb2adc53e4b0d8c2e3912575c58907852b6e090813c95730da42828762882b0ac420a43398a0a0ce255bcfe50ed20cb42694ab58352069a558cea71d3205c2556c297231d2a9e3618297154300948c74a9b865a23ea54cc2af056a2a6a085c11102161f7a541c8e9125222ca53ec1131f723f92539c52b1e1101de03b869b025e11ec7028e9894e30414547403d820a14bc01e91f294cf14942918a5694c336f41a88cd4830304b40c095cb0172400a431c6a310c5297e2c48eda85f31b0c17c4095855e02523cdc4d50f3510962128dc094bb1ac473046e58cfa1b922ffc7690bfd1f863b487e087d71da41f54a5b8dee5612529c58b2055294603d8f9e949f1a9c6ac47258d7a1c92482c53112091056293841492cb1844945400587160012035c38500d51b963728964947f14b47004a31ab9625ca517d5cb2229289691f924506f2493a511d5cb273604aa505ca0b05720ac451249fd856627f2505cb650566282a50dca1b186a0acc5184a1b856e0abc5124a138c5201da504d2671fda0dfc92f48938d4609f444949f79226494a4f7cba91e1127b60d7936a93d31afc1b2844909d21d8a4f3c5dd1c0927865fd853114312606353858518aa115c1b7497f8502258a4b6c131225d259e6a5852b14bd25166ad852f1509239614093dd0b4923766da85271ac923562a2894491a3581c28f85251501230e28f852b14e122a635188939cb2218a446ca150a4a302a1adc02f06d20d6a431c277139a) (ReplayFast.packedGroup 6 0x7be0a380d70a661c2c0108c07021a06940f788ab0896056445a88ab0d2a1c2c36b853307fd07be0a380d70a66301c23484f500421c2c0d2827f17720ffc0d681ef10d2556c0ee87b30b4e557a123d04d14e107be01080d70e1607bc0a3853307fe031460381150b1216b437a86a510d2156c2e1856725a208ec12382e88acf0c3c7ca81831bda1ff22add53314e24134534898d004a32ba1ffcfab03ba1ecc31883f904b20986029855a84bb1904029848b2ab6495a0d2d3e505dd035e06b81470e12069428185c9047a39dc010825d00a253ac0d6832d02b2060a12ec0d7028e1c240d2850300422f741ff811527a201cc0db8ec1033a503c34a84750dfa19bca06893e834b4bcc06b8e670042051c71386970d26421c141847108de3b7476089031cce0a7c0298e270d22159c8c785b119c5035e1308147034a097401083ff00a2549c2f781ad10a20cb406b81828bdf172445643ff97ba173408a81ad203e23c40c1425d828e09841ff85c90042097402885ef035a0cb419d818301860a1406bc65301ad17be1ff89788b9329ac335425d8bde0984010814717ba0454086827f04ba06b42c485ad26421bd42e4425d828e2f7408a83ff1f5601cc12e87fd0c02494a2f7c021028e37b43e485ef00a215f4441c1ad065a060a2bec1b700e600c45c9857c8bdf051c0108ded0f9209841ff8bdd022a17bc0d68895264117be7d581b700e6097402980310bde15f2323c05108e21e3221cd5270ca5098628181a584c2051a010c147034a00840d887bf084a07744698217122e20ac0a3843917d5180627289848873549c3df83fd8b8a05320d2c021035e06a40d881471cf20ff4043825903060bfc2e681a5042e421c3fe805315e50ff601081b108720ff41e985cd084a549c329866b0c82122c95445cd87a610941ef41a58a0606943488e268873051c0d88021042e08dc78781a507a610941ef95270ca619ac45643df97d20976335897f0ab24a920d2c5031c4e266c34b8b9e8043051c0d28259004239e40d781a9010e060c17f8895115613d438587c903623eac0ee88d3042e245c5dc9533048e2d7a010c1a50042098c12e4021828e06a40d7808703060bfc44a83fd0041060e47d818284bb097412c92d10c0106964b783df035e06c40a38647034a1be43178917068e0bf45dc8883133e173412384391f81267e238899e91070f7c32381a50df206bc0d8862f17720d1c17e88830ffa194c5794883839a140a0d2c01f035e051c1fe88830506069408d821d01021512441c3ff035e06a40d88bfd068e0bf432982f90cd6220a5fec4730652391c4e6464787be51bc5fe45c98d2a112c44a8b252612030432385c8980f23ac23d4bff90d205325fec3df003e0f7c0d781a9028e0ff45fe8081112a0086010847497fb0874a288beb8ffa21a457943ff8e0a3f1a1fec9030a050f7e0d481b1028e098c10b825d27ca399c7d581dd11a6140c1ef83fd0506071c34b86a1202a046a1fec217035e06c423983fd068e0bf449f43df828e399c2818fab27ca0ffc1ef8cb117d32eb4535d43914d52f76475847887ff14e41ff45b18b6216cc2da92468b63476c2d891e2944b28941ef8cb097af0afc4f58ae5153e2b8c5c8c6ab13a5253602680f0927f194c0a6493580a60532481c2950e0a0bba436d40d0cdd1e46941927f073a3fda027c04f0691051e4c5814684d31e440e782688f2342ec0989100828f051c384879110da0a542808d9d12060bb4ae39576920721b414a8d9d0a021e4448185772ba255da481c14704c621b414a8d9d0a021e44abb812b025a46f401780cd016e0a143298b90918302dc523486d8f22288c6794791828e1c24140827f144639e417588910c4a21cc38485011cce2d149a343a184b23c3a0d1c04d03361a943c8858b036d035e4a689351206230443680d7127d051e0a38cc303460f4c8de8025074127be50589ee97ab4ff43e141a3828e12f40d18500930f261c1a44bd188021f1a5dcd42b26ce0ba20a3c1470d86367428080252379180e30192a8976b00bc00e8116959b2b341a44bada0264a0c1c8929e972f009492941c59f8a3ecc7c081c51fd12e4e067823b28b12d7e2c785cd25a20c3a2bec1b704da00c40ce80bd0afa5162592c76d261210aa496c92d05fe06b41a44b1d8d5602324bfcccd1eba3342287cf4f1eaa0de47a8405380a6143a4b3ce4d05d113660a3826112ce14cc4bf84bd09b22c74140847c963b12f4299898b114926162678b1c914b2084329841f114916fe34f86950b7d25fe0a3826112ce14cc26c898b130a25fc485850e963718c49f583f892170a0423d890b0d2a1a7c14f8285281e033c9d8497f80023eac0d681b512fd26164c589850d361a4434c869d220e08f40ee82351c7611c47d58383065a08c445a829f050a503c07f80cf11312616299870b130a0bf41428ad1883e15ea4c2c70b0a661bfc2d5853313161c2c37f8ad1130a4b0c10d82171e5a15ec07282ed0e7e4d9c2e6498580a214cc38580730b9a15ec918898508712b4613d898b0e162b4496186c113d92b46028865308ce06dc360819a95834a5c9428603242108a611a822906f208c226cc98b025e259c38585c509b221a64348ac1073a0e3c7ea4ac19fba0e4491f44d9aa4e0bf4142940d019e107c7e0847109b20a0a53fc4710652)))) (q (q (ReplayFast.packedGroup 6 0x50d4a75873102b60b12181c28104f6006c224847b0d7e002423c8e3900a20c0a094c343025113667828675006511a6843865308da1ffc2348069038a07d41c591a888d31e9c0e28fa088a7212c42e90cc8873159c23c43ff884a014c17c807717e6051c8fb8ce087bf05e41cac3df072a0e3480743df9ff20e6c94042ff87222a3a14fc6130c222cda138c02f0691083e0298b45054107d68db81c5838a109c2178b00838b2cbc2148afa829f1264029407785f22bc2010c4e509c22cc200dc98b003600840a781c500ee1c1414a81f509fa14f4409857b0bfa399c59085c5091646420fac76914fe3f9203bc01b038a0a5403b81f5003e14dc13887a283eb006c08781c500ee0a54409801f047214dc10a941702d901de00d81c5052a053c27e80771fc907160a7801b038a140c29b801f10261404089946502d507160a7801b0a0207145ac801b029e14040e28503022614ec0b587a30e1600847d581dd2a960fd479990ef0af5071600d814f0a02044c28187a30e1614ec0fa81b1036a07120fac01b029e1404089853b0a061e8c38580b100423eac0ee81f50e6e53aa0fac1130a7626e481381c58bea029a0a7c3d3029e288c439414f803627fc14080b10036071429e80210b9207d45c0814f025a55da0fac5c91f5646f20e2c01b038a07bc1f5802100a2367411e85ab2a963eec98e812b041d07be0a483431e5a1cc40898a4d08ed07160e2801b2002367401081ef13fe06c4511815909a6294c0bc8b9703e907be0e2801b2002367411e80b102f20a0414f853d00462e040a7812d03dd0a7e00d81c5036a06c48008d9d02f200844ff8181041f46f401281f5998a2fcc0a38c0483df15644bf9011225a04c486c41c5803640046ce80211f562eb40a6412982f20be409441798f2205e41c78391202505e68058397253d051e6758caf085a333a010c01b0e1200840a38179052a07143128ab71c4e51e434891ce838b008400d814702f20a540288e67038a13f41a18349003e204ca5b803105fe386c78741c582920a543b4811314fe0a0ca75869d2c1905e600d85010a06044c3d1809d009605e4089853b02d61c2473b8af92a0a06da0bcc1130a7605ac04e943529d64e1cad7414787a6051a0a4c53b0a7a0d0a0a3c0210e12006c0a3809d0292044c0f784768293006c04e80210e1236741a1823d0eb1051e010801b0a7614f404e83428043051c010801b02920a547f284fd1ca2204c8ac818b168a23da0a4c70900361404281809d0ed2044c8ec87a313721a5434d869f0896409c73b86ff00e6456410c940f02920bb20a3c01b07a6051c04e8bfe828f006c01083d3013a1c2416a82811f62367411e8f1126f63b04095814d02f22eb414f879108d216bc1cb82e1285651740e24021803614ec29b84fd003600841e9809c804325bc1e9801b0a7614dc40e86fd0e123b0443681790299006e4c58021028e006c384820f050209ec0fa846d08ce0f7c19d83ff11b24ffc88380072b8e03fa1efc14700420a540fa8503041e014400d870912de53ac0398e77207e32b4324942e83eb083c02880210502006c384814703ea11dc34d844b1cee23641a341f58042051c107801b0e120a5437e85330a720f7c0d6832d036221b4738865303e90f7e4b794ea841f006c3848021052a051c14083df0a6611ec34d844b11b2083c0a643df80420a0400d8709052a051c2818eb708f211f434f86fd1dba21b42df85cc841f014c142841f22b107be34d844b00a239dc1a3415ba7fe001c9cb936926a9035e05e87ae8037008414a80d7003606b40a6401b828e008406b8031035a0a040ce819702b61cc429c801b08ee1a54a0784388037051c06b81ad02b61cc429c8021052a3eac0ee81a9097a119c1ef819b0c1e07bc35686c5107a20144728b3b0d82065c0ce801b0afa1e9a0adc021052a035c0d68fab0502051c0ad847d175a14cc2e4415b828e008414a84d881af008414a8453029a051c01080b101ae114c028889505020a5419d81b10b5602ac0ad83df206e07d62e491bd0ab225fc808908b03ea2b8c54f809313d507d60ea81d324520d5c8fd415ba20e07a40fa820f03ba00940ad8a4688a7051c01080d70162114c0288281112a156c23b85390acf1c3c329455b828e008405880d700a22254236829508a63eac0ee83df0c1e09ec0db862f13da1ab425e81ef0d8a20f440288e510861d8410b8b3b0f4e06e40ecc06903b1114e229802503dd114e06b814700420cb41a080b1139a16ac44a829503ba0f7c81b85c923790f7e0108295028e140c23687b284c344ac1c8912281af00840588295028e0a0406b8019003a06d47d5826108f211f422983de84c3008414a814701620a0406b81b50a0614cc485826089b3140c299890b00a507be16a84d91001035e44a90308043262c01040779c4e4bcc34b84710505008601081ef028e035c299870b00ee576c238864705061a7446c407781ae1c2c5dc81ef028e14cc03b88ab0d2a1a6c34f844b0dae2364a07829f126901de0f780d7028e13d4434814d0a66189403b446980a6503433943ff91b20cb478981dc83df00840a381ef00a205644418021028e035c0f7805107fe14cc3858bb90f1a06dc235819d0f7e3eac0ee819b114a0be43608af10afa1ff21ffc53308e20a0c0ac869d11f629fc3d9832d0c61) (q (ReplayFast.packedGroup 6 0xa5400d839f0122141429b870b106615ec249849b2bea101c002839f052a006c04885051066552c058864303f63a049bd9386812311244714005812e02ac17280b1052a006c00280b7041e08bc9948b810c56008c19f81ad1e8e09e43b3850508d20fcc14081b10b76194c0488865237a10344d88a44845f001405582e5052a08bc11e92c30c5e1d5c282423d845e02dc0588295003609ec140805126f606dc4c389c9033a109424b8ea2845f02ac00282e5052a26dc117862f16a21d5c130422f816e001400d828100a23bb44c3420f87de0fb205bc00501560b940588295003602dc5c08a5300462984b0784510a0a4f94349920707f102de00280ab05ca0a5405b92c30c5e1d5c069c505041d02de00280ab05ca0a541cf828127ca3b0479483f90a6a4c042bd4013a532180c909400581a606c4002801301aa034c05580b1052a006c738827b036a06b42d585a908d21d9c43d849708da4c747518155045e0e4c05b955a845f227411785fb060508be4fa85e313f1035623893ba8027034c0d880d3000a02ac17280b1003609ec0da81ad08d2004c24f887b0eda169c1508eb30acd004e05580d3035a006c058827b036a11a44b4800505ca0a5406a942900a6556c11784970b160b04009422f852a006c058827b035a06d4234955b031b0a0475140d592d2189476e80530cde3a9400980b719dd004e0098cb081a7001405582e501a60d0c23686ff042e53aa069c005052a006c14080d316a2053402984a11d45034e055828104f6006c00280b1052a4dec76080d300a6127c24a84a1093221ec0cd80d51f5608f206ac59305c20dac46f81550319034e14a814c800b02ac17082e501620a5400d83df06a609ec14093e5285606d40d681b10b5616a423487670a3a16ec32980d32ab6024400291bd1c9e15dc543843881a7194c28e80ab28564f94140827b05c20b9405882950036099c04880050aee155c4664091a6ee1eac2594005858a3d1c4e184491c72235c06a8dff01221e94433822f203612b485990b101a6104c00245bb85fa1cac15085678cde50a21c9c393148d10e62dd8b7e881b46f443288c086a70f7c05580b1052a006c13d8281036a06b4234815b06a615dc2ab855511be12e4aad848b237a437c09b901886a7056c00d80b107be09ec0d681b508d20a0441680ab05ca0a547a385b106a623621efc29500360a041cf834300a2112421c814c873f0a541074393995e32f43d48b7c870b155c2aa88de86a720b429f42c5857e219450e8a03148e3edc3db40ab812e02aa0fac051130d02ae055828104f602c414a801b03ea06d40d6862b105e008c23485051e8e421c8f691bd105e2cfc162955b073a46d2162cf691f9a3ecc0e88b11020a27e20fac295003607d417687091f560b141a984a1029a3e9c77591b686a707d4140829505da1c24171cfab1d450b1614a81f505da1c247d5870b01560a0400d8eed04c33d1c8de41f5815609ec058829500360b8c0fa8535258605349bd89b70af6126424d957b058a014a0fac2e301560a0413d80b1052a006c0fa8f290a0a11b402887571cee4b9c7b181b707de3eac9bd819d139221ec320814d1f4e01a45a48ac1070a46da0fac0ab05020a5400d8eed03ea00640178349041f056c0a641f5852a02ac00d82811dda3d1c1a941798ca61ccc0adc3df02f20e7c1c983991fe903961d3813308a502ae140801b02b6393c385827b01620a54176936701ca06d40d681b1015607d4234959104c24dd4017931d041d0c065788aed15c62bbc2278e0e841f083c2b3426181ca06c400d829504f60a040ad870b05da4d9c0da80ab03ea02c40d684692b22393c2b38301081a127c3b5823d004a1e9c5a7423d847a09847c2440d803609ec0ad80e5036206d405581f5016206b4234829505021c2c17693672b22159c72780530b5616a498e840d02aa1732180c5770602194a2e6c5cd0bdf1e9c57945cd8b9a2cfc44e8a8b0bce27e22e6d1b3236e17341ee87a71609173680d959d205916ee2e687a50122035480d90b50b76024c65445cd9476137452340e582b61c2c17693670502006c727829501ca25bc20340e58502006c0ad8e4f0e160bb49b380b1052a4dfc07284079f56101a072c70b05da19e437e867301ca1cfc2bd4407868646943d382a6847b46dc8d2959d07223db20adc29502b614147a3823d080e06d4ac885c38b623eec0bc45b1aab646f2203c425237908f614a815b0a0a3d1c11e827b0162006c203857d836a156e0d684698b121362203c29502b614147a38281025225bc9bd8f470a0a1c241768353a6ea55da0adc01b050209ec14a815b036a06c405581f515d6421c203855b0b5616a42b3835305da1bec40d887b08d10d4e14a815b0362006c13d81b5015607d45759087080e11242ad85a90ace1a942d5828106a611b432984af2aee1e9c01045678c82122c579955b245e40640e792028ab7006c1408501905a11242424407ab22056a181c5e7151507d63798aa282b70a0413d82950036056c8438425060606a428083110ab6101c3d381f4880f122c17c8cd91996339c2038cae8ab71c2431486788a0310940ee8449105a11ec37e86fb0cf20ffc24f887b0eda164a181c42503ba421c22494eb1d8253b441686fd0df619e41ff849f10f6066c2c9415b803609ec05886bf0606) (ReplayFast.packedGroup 6 0x91c1fc4087802e0204043815907f206c4386424785fa1c3415081b128510716079806b0042001400d86bf27ca013413f81c503621d2445741c584fe1afc0e240f3800a03cc38482ef000a01ac079801b0e121414175863f0eed08f613f81c5912209fc45081a30d4a03b42828a5e82532ea452c81c51692514c14f94d10f8627cc1598ace81e701ac09480f3000a14147a386530431053e7d5814e838b2d2c5888b31167226ac743414f8a0a3d1c9294129802e00ac0ac81b1069224d2079c01b00d600140948283009a0f9c079412980361afc19c40f38d7e03cc28284b680d70084002801b0a7201ac06a81290506083c7934129803604a44278539051a04540868b81029e0a8475a80bd03521ebc37c829a829f14e419483f70df218bc58d82ee82530da409440d581aa0562094c7c910c60f0a035c021000a01ac47888a9000a008403588f1021a2e0400280210a720a340359087029e04a4329414f9f5601dc17c8ce11cd22fca094ca7f00a501ae29c801b08921afc0cd806b02360a0c1e181150f9206dc06ac62f1c8d01ae417827f15d50086002801b13be0084125806b000a03540a78237047a0a0c478945d04f20714427820f025206c4a1484b910d209720e2d45d046e092c12381b5036250a40e2892d0972171412ed55b17ae413466e8ce71e2a2fba0e2d42900a6556c25c81c4847b00840a7806b01aa0014026823d022e04a40d8802f28520a82123c34307fd08f62828f4727760e2410cd55b24a5053e06a806b000a006c35f814f05061a8c13c82770479053e010806b0036053c2c4804d04fe06b40d88ded09b1053e06a806b025314147a3812881ab00140a780d5050623c413c825d029a086410788688433001406a814f11e20a0c13c825d07f90356035814f0042001400d8115021a03540d88ded0fbe09fc0d88ded089222d4196932110f608620e2c48b24ad035613f806b1f56008408a9605021a053c002801b01aa213c0e2820b03523ad43b682fd06ce127c25c815b048d0716a148ec105410356035814f004250ac1ff80d5127d053e002802100d6053c1418279023607140d88ded04b90716141814d10d201447968544829f001400d8115021a09fc4e48aeb1e5a2ffa010c02100d600140a790870ffa07140d8825f14960afc5728af115d21354180414f800a053c141827704f21a5c351802100d608f600d85051e8e1d8c0948369036206d40ac8032829f00840358005029e08f20e2cfab06860a9c03b81c5250108f652585051e8e4eec1f3815b0252072c15f81b10ffa0c020a7c01b0d7e008403585051e8e04a42c4894c804300140108b4505cd00860358005003600841418277029e06c40d7823d029a060c11790870ffa097e0e29188845f0da408d414f800a0a0c13c8159045e097476082a1029d097645a907b0dfa482a117c005050609e400d811b06d2083c45a8bfe804309fc086811500d6001400d822f03622d440d4823d1392273484387fd00ee0714010929f08e21ce41ff423d810a02d4a378ef8845f001408681150036112403581591392068c3498219054221ec17e93211d8108660a788b5065a09720a7d08729d60ffa035c06b000a277c00d40b783161414ade406b80d61c2429f88d9029a0d0c0a7406b80d61c2400280b7019a1ddc17540b780d6001400d844904ce098c0ac825f0e12034405b82830d2e165c10785010035083e0288544816f01ac002826304be099c0ac80d10eca1c2443980d508de23645ff406b8e12001417740399f560772002c097000a0a5400d803900d6310c0a98023029a02dc53784990936014c1fa822503eb09f41ea40b78e1614f42bf406b8072001429e8295003601ac05b833b0a0a3d1c140958b02d502de315853d0bfe1414140816b26ee02da048c091029f14140ad406b800a00e40588295003601ac0a78505295e11243f8889315f24dec463819d092e001401c82950a7a0a34171414f80d600e4002801b26960a0457c81f480d70a5401c80050a7a0a347d5801b012214141304039800a02c400d803905ca01ac0a7822f263a083c29b857f14de124c24d85570432509a107c00500720b94035814f045e0a54282820e845f16ac3b7420f80360a54058800500d602740a7934b280e3d1c13d81b508d2170a0a7c01b0162001401c806b029e27fc53785372a96124c24d8219041e1e8a10cc109021e09f43ef86a4829f006c14a8005007201ac14085ff0a0a053c37e8171041f409c10c414f836a085479d80b794be16b2035c039000a01ac0a483430ece044c4c8406b852a006c002803900d60b9429b857f029a053c53740ab870a29ba035c01b000a024414a80d28073001405580b7007216acaa54039816e02ac00280b1052a006c13d8281036a06b40d885a909b2421c04e80390a0a21ec24b853b02e2378c05d80bd0c8a3ab4035955b1d4501ae751802500d617e42f38dd480d700945a38b41113644ea01cc47f26963eec7a383452ab60bc417e90db253e48ac809929323fa00e40e7806a83f7436c4b69012816f02ac002801b016e552c13d85a713fe29bc249849b0d4902de00280ab016e17fc0588295003614147a3827b036a06b4234815b0b6102de14a809c815702dc14a8fab000a02ac0a48343022605ac9bb8ea2816f001405581490e123c44a7540ab800a))) (q (ReplayFast.packedGroup 6 0xc74ab586b48153139c05444c38242130a300cd832a3629ba2fec31d062e32fa2fac43f0985178e1588bb68b9b134461d45c589e615fa085c69f021647622e1c00705c204ba2ddc5371cfd139e38585330af615fc27393a28b6306f46af45a78e9e06441a888808b2f19f486845679626159c6af459389da27fa2c5c3fd16b9159e6018d6907fa35922adca19180624dc26e867f0d69153e2a7878f14510dee1bd8f6a8a9f0ac41598a0e8a8f13446c7454583a6474a207c40f15bd141659884d71621140636e849689871ac44ec44b98bda3bfa256c62502ad127e037808b0439126e4fc8b0301262aa224cc2b71db1103e7c68c991f1a103a123c6ab048e3b82101c24f04050f0e30e83c2892f066c3be44958ed2044c4dc8337064a268a249c275056257f2237cdaf0bc236da14ec7e5102e0f1c14e94548713044c29d838908db4dec234c1712a8e02e4a1342158092085222cc3e300090a7614e92ce88a718d41de896487130014089853b07d613a41c44439878e1dec94d436786ce3c2204cd34d01310d9e1b38f6a884b138c476441394220ac44fe440f849e2db2206c40d14ea148c52a440d8a621494685440b908a122401b4407836a26a21ffc61d0c322a921fed5992742200a1f9c37700090fb618e8ffa830706bc0d4818287ab06b41ea43e795522e444fc43df8c2e18121eac7df09850f0e12789ce873f06f4090893a872b230c53c4389835a06d44b18895066a239a025c171009605aa171c389146a0acc61b42a185c60a82046c52501190e4eaa18a42871b1aa4389438b89d211243a5847887130adc1578a26870f428c7cc813121d90e0627f89f6859f062c167437b8cfe06921b4c40b07ed0d9e35786b3103d0a866d4861d174d012e02582a086a71a9c26e84411e050cfe61c82b3146d097e7ce813121e1086610c8b6d0432097a19cc627065e56da194c31d25d225aa191ce8d078d0c1629693b8860702841918f7a802b114c00a8131074d0c066c88121185d0a7e23b881b0d2a53e214dc29f05350be64bf919885cb0b9450442f194761ef452042e585ca3f841c5925885cb0e5c1be8fe2809f2ed402742e38c4218645d542c5822a0712153c34115350a860b880a701720b3214fc2b1056a30da14dcb67055e2db2143cd63171a313211ec191091649ca107c20f047a372a13cc3bf091a37a4202845884db316c64782bd182d09866b488191ac9097e15b8a0c84bb097c1c3825d25020e0493e425f9f52103c93f838324f509761c6837b2519091e6a78d67085a33f211ec6190c3e34b211cc54f183d08ce46581df1231051e955814684330ae415a8a34841f186c30c8d1c838b22544f341a58d521c6a0d1c9ab24a905e62208e5e829f511c6cd414d885a203a094c4dd0c71045e1588c6681df0ac43e840ab8df605b2048c0910c3a186c30c8b86812302445d986231a35024630f8621171501de6dd8da70a86364203ac4d109c63402010c5431a09006ea298650800b262c0108005003601d440980772716155c53740778042006c03a8005003e552c10b8e51003e02ac409823913fe09b40708a6f0f4603bc249849b04fe068a03ac0750362001400d89df0042006c03b801700561da40a68349012101de0a6807700e903ce0d481af034d01de0108005003602440288ab505fa171203ac021000a006c03a807713be027203bc0050036277c03b40d584fe1a9203bc1590042001403a84d3005e006c4508b81003a00840028ab700363d1c282807702f2086203bc02f0d7e2ae203ac021000a01d4141810f0226006c4ef8505029a2b340ad40758d2e09fc4bb8021000a006c7138091029900e603a910a8043001403b801b00420a1c06a81b112de00e206ac00500ee1a4434d80210e16006c0d28087262e259c1758597271501de010870b000a0bbc010870b00ee03cc0da801b000a098c0ac82eb12e204a42ad8777000a0a0c0da801b0042098c06a8117005e4eec4b480cd05820a845124129800a098c00d802101aa04a413f8cf282532cb43b28279024d03ce03b8263004225c4a75801b000a053a03bc0210e16001400d828702524b0c0d88bb91f5607143fe807701e60d0c7ab40f389ce03cc32941c5800a006c0108287025206c438592c3042e234c1a18bfe829f0a1c5ff4129800a008438587f881ab1c2c06a40f389ce0a3c17e8ca481ab139caed4021800a04bc01040d38dee1bd400395eb17a1021e00382331c9a50ac0054021800a006c4ef802080d72c4c56a8b33164e1d4c4fd40218042021c313806b23d902de77b8547144d01ae04380f300420014131815900d6213c069828327ca02da069c06b010e098c01086270e1203cc9f6884f0b760fe205bc20f07f101ae043826302b21c24079806b000a006c1b588df0eca034c14180b705d5034e043800504c6056400d86bf00d608f2043c0f300d60084002808701aa034c0a782830d42083c843960f0ffa3eac03b83950251053e002804d109e053c17e870d054218ac0d880bd0f5e1bec14d414f800a0fe446281a481a7008404380d501e601ac002801b06d2053c1418279041e034a06ac0850102056472980d4829f006c0358005009a09fc2ad814e810f03cc0358021000a021c0e2828327ca09e410783f9060a034e45a80d2838b008403580f3010e071442793e5009a) (q (ReplayFast.packedGroup 6 0x2946ff8a488e1b262c84384fd000a1c3c96182cb01924f94386938d073e0334754470f9316421c13580c98f4e0324751470d832237fc52289b123351bb608e80528dcb1aa43558b0a8daf001414b86ad0d9e13d4843898b04f604740298559000a25fc16581910c4247ac7f581d324e91ab61408005052e262c0ad82a70d5a1ad640e855912fe46ea356c98b142e19d2340c12b0ce90a9e23c847d0d2a1bec369423d800a0a5c153823c8cff25fc0f388671f490a9e38081b1000a1ad211ec681047a001414b86d10d9e0a9c27e81b504f619fc3b542a7854e3bea11ec2810d02549cac78005052e1ab4a9886530596190411e46ad8c82549cac7834b0ab2194c245897f202e437409b92a68d030a040d88005052e1a0436886cf131609ec35686b5a6e61d6c1a646ad823a014c0d681b50d5a13f42b2848b0c8200140d8826b023a421c165819124ee49b48f7922301ba49a2356c00912c51a0600282970d021c0441b8edc8d03262c0ad8641000a0a040da81ad0d0a122c16586808d0b225423c4681832254c4939467f8c564b0233acf5b2aed0e7e00a8be515c628e464f8ca9073e328231fd0ad1f4204c487a4621955e2b5c564809515cd068e320855900ee068a119c23313a11816af281dc8beb3a6c8db91c30cb246022e8c53d05190f9e58183e7162106ce320825482170cd408585ac835706ac0d980328b3f4e24a3f85628ac32f1454989d31a590cce9d183328233189438483310e22528c1b081188ab71b8439a44e78c3a37aca4344df86220e32264cb4f0bb6376218fc31f0fea20d2261cde90d122dea13cc6a904f10cf69728e32860b1104182411180da241c19e811108f9115e39e834708f109e613c86850d0e37d42d143899a620c746b541f79356423c90a81f7245d051e0a38db7170a33aa199d3cd0f5d087604280810439090606580cd0c95036602b8aa6813f14f404f8332812306142b14057804a0014361805701221c24120853708b2164cae98a6f102a1b1441e88050f9e036477f845681b3189c4b880d9079509060488709000a015c3618241097a130c3b4853b0226039c23b898f07121a6c39b4241800a015c120853b02265384ae986c5107a20ec40287d90ab5039e3848627065e3c7a048c0570122551402b86c301ce02442ca904508b218dc2cf883d0b0a1f3c22bcd6509ce34aa048c0e7012206bc0d4800500ae130c3f087690a76044c44a896329c20c44ae98c570ca220f4402845711c9130e266824181ce18dc41e88051dfe090222bc61f1a5d02460738057012214dc813870b0ff20a04abc87a283cf21d4439409182b21b0c073805708ae0e242ca8091048225240f3445780ae1b0c0738595012205642cf858507120902073c05701ce028429e8af902da04240878083050203cc0188a8286f70284317870b2586296c97540e780ae14f400286c301ce1c2c22c878114de2054ae985410d8a20f41bd84c9100a3b4c77f85611b1630a422b84c286f7039c02b800514de150438587810a7a1b0c22c8815173a2e849d485f481cf039c41d883d00ae001426f84bd06f61666197900086f71b0c42f81e706f61acc13a8871175213244c088dc89bf039c41d87d9107a201400284df0eaa156e77f8d8b185236d4a3b8da289bf039c41e84c909be15842ad8b5c8ac3201477f887118cd156e35994d11785137e29388dd161a2eba264c8051dfe3592073c6370ca21acc07343a58c4e1c24996437b89c6137462542418c0a34aa073cc1703ce137c2648bf50eaa3022057c6210349015e02b8aa680b70a5c0c14057804a090400280570d021accae98a190eaa29ec601805b03ce18dc41e87cf015d016eae9870b0f01015e328883d100a3bfc120805b0c5e00140738539065e1d541f289b9020230a402b8d8a81cf194441e80e700b62a4446e896f1bba0e9463340e78482016c3178535162a039a02dc55b06f62c5402d437b8cfe19f43598b5d182e286420986210a56069202dc55b000a09042b0875517e20dec5058a911b6a016c6ee437b8ac2156c00282410eaa2fc43848e7711a2319c548837b13dd1586505855b14b2194441e86c30d522ea47b593c1173a217c5ae8b690ac22e922adc00504821c2c2ad86df0c26171458a86810d66286420985991805171629a85c48ab70014120870b0a6a2f0c54893fd0c420ae437295c50b8a35921bdc6130c421e1c5d142418c7e4f5c31f82410dda1742120c55b06f6090431fc0250c7d0cfe33a833e8c7f1b0c31f8aac8d47323c15b8a8086f74f1c1bd463f8ab61a8c31f86b50cfe161432886ad1bb918fe60b863f1b691ad630f84e30b3d1ab6271840a8d4725bc30f855b278e153c1bd45d197f61acc96685851a55156e2ad8bfb160a1acc2e88d2a8ab72a9c012855b0d66001430f8ec90ca2161441e88050b4a0c7438f837b141606a40d78d6513ae07122adc0050c3e27841bd8413035206bc47f81c50ab51a5e3f58f088b2f1a9c3c987950b2e0f1a33ac2b7055e28a2335c093077a4212036c44b00d9062e7d78852806b4c5c003841f20fe1bcc37b818b0069192629b816a84ff09fc4bb452f898a249228cc52f0a310df629289da80b30df402c45918b223322323c16d27e605c231fc58527a918e612789d28c0b36d43cd8d648c07187c30c8d2e86f71b941bd44e78a5a) (ReplayFast.packedGroup 6 0x172c80e41c786ae071c11382450cae0952005c01d00e204bc240801d00e200c4241821f00162b241d084668017007403880310902120c10f86990d2212149cf944b1e1e002c0f28221262e09940c882a30b9e16d4131877503be2dda242c481003a01c411381d115e5120e37986f506ae4bdc0e343a18d321a440dc81d11c86173c1d082268903007403881dc88db0014165446797962b240de8c4080e33a9c03880bd26d2034a226c98b03b908be0028aa6805700ac11784d8850b162435d940f2762033c1228285252910ae35d842a878717dc1e1442b8e02107600a86d487c313347a1439fa3363e740e9916c86ab1894383866f083a3a947568edc868f001414b430b9f9e0c2c0ea81d323a10c2e7e581d11f590c1e03782ed05f71be44ad42f9850222c2056d30f0965006608e84f1015a4d8c05c8019024d0bc66418e7c85cb45e40e8916c809714eca808fb1089a012a153c5db0349053e0a78d82853f227c1da426f9d6619ba134c331013908f62fc866884371aac9d241ef866a17fa0f3c2cb000d00e61658038833b13cc47c419b86ca1afc25b418d89c613745844155895212940cd41518d7a1b6208ec12b025a006405c92ee809f032c0274111899613146a840c98902120a027c0b904dd00560028297009e1aec00a86990596001c12c920f0b9e107412295ef0e5100560028297009e1aec14080151cae04442c4827b01921a9437d87cb02d504461408005052e005402781511cae1aec13d815500a204440db8073033a04720aad1d9054e1a7c36880c882a3001414b804f0d7609ec607898b002a0a040aa84fd0da6056c37d8a3102a105560028297009e0a0400a8703019206348e7869f0a6e1aec0f3827102a9079e318821b02e1063634f86bb0a6e190c0aad0270e5d035e10b826a802b001414b804f0d76035c36880c90d3e16242c7801502aa01441a38ea10e5d05561408005052e013c06b86d101921a7c2c484850029032613d86bb0e7604742df93b1019e10aa00ac27b000a0a5c02786bb181e035c27e827b1316001414b86d1097a0a0402786bb01920964215876d281a033c05e80cd276204b40f3851d0a6a088c9aa80df0bde1e9c00a8af515fe2bf4580887f15ed03260278005052e1aec14080d704d216fc11e8ba9000a0b2c27e868f133206440f785b9019209c49bd872f0b7a4b740aa80491bfe0632134c4fd12e207bc11ec98b00a507be25e8cdb19d232fc05295131999079e568842a831b3e2452240d78502001414b804f0d7609ec36986fb01ae0a7c1538477032e01442df844d1649035e0028297009e1aec36987030df61be413d898b01ae1ad4607815a81af09ec35d81b11cfa2d840da876b04b2035c21541518596064409a4149aba215d208ec6a5060e503a06fc0cf05f5032615f8c7518f231bc5158c710c3214ba027c005009e262c1658007077607942d38264809f013c013812b002e4d8c000818c809f001414b823d009e1c0414080c9296e037c629853b08d9037e0278005052e032411e828104f61c0406f86cf09fa14dc321816b1d82125c8778e8e81bf013c0028297019252dc11e83431316056c06482811316421c027823d000a0a5c0c882cb01be20743108fe923d2074c93840dfa96e14dc321846c81930a0413d804f047a001414b80df0d9e032402886dd0e9225d41a340c9823a262c002814909ea014c0644149823a262c002814909fa25c44c590870e0200140c882cb02a24dec7888629044619e49f281e71bfe03f439d8ea526ee0e7a0f3c2f12325054600284fd059625c40c8898b210e079c9bf8af323261e9c178938902a237fa0f3c12b09fa25c44c59087035206bc31480330cf20c2c9f2839e81bf0a044c58005052e013c380823d0d5a549c06f897529d63c4429986530191037e06f86808193064416580c882930b2c17288810ee61d3c43e83510636176493e4135898e04d409b81331ef103262ac82f8814b336c2fe8cb0809f08f40028297009e0294ac7952700a204444c381b7019206742338652822309ec02881a902221b4436781750efd04460a481ef022205d4366874881930014579828100a2421cac7829704d64dec4c381b7025609a40ce8466814b001414b898b04f602940278281000a03249bb95d12b8e064432482f88193013c14080c907c200145799087052e079c36884fd02ea0d521f0c53b13710d56843800515e6262c8e7821b042e122c320882303220b2c658926107c249b20f3c98b054e0d5440e81e686ab262c8e7821704d1032611e828113160014064426986aa07ec1348133026e3dd40e88f7084d309a47d9845783a23f320fdc1fb026604dc7c240a582b61b3c376404f847a001414b80a52b1e549c027805104f6115c3a486cf0ca5115e13d80a500a208f402795272b1e001414b845703522254280865288af001414b8051036e067422b84678da21b3c233873a88af563c32942718e064b0a06fc01904e1013e052958f047a001414b80df009e4ecc13d802f0dba04ac367867481bf0294ac7823d000a0a5c140805104f60d2c06481a9112a140422b80df0cfd140636785008cff156433f40c9a10e09ac9bd812b0191029611e8005052e1ab436786d7131609ec08e805304f60a0427e8005052e1b3c368870d26ee04ac09695c7032200649bd80b92586))))) (q (q (q (ReplayFast.packedGroup 6 0xae1238011095a00ac3838e8f036225a48218247002200ac3838e8f0aee13e40d88aa100a100ae0d880110aee13e414b8625002215dc27c824710b612b43838e8f09da15ec4b486f700be08ec13382e101620d5459a802b28ba022c02e8051152e0414143904080bb009402e85af27a20d8c1d480d102e6466c8db822b236646bc0338fa680bb04040e382410d8216a402e8ea28057021c140802a810f091c00884ad0e0e3a3c2bb84f9050225a480d8051952e2f240498d3080570094859401183620044015859f095900ae13486250e0e19e404580111ee6091ca4480c127461cfc0038707031200ac2b9813505d500ae31287b28023091c3128707291203040088555268d004635f93d10b12155c12386250e0e233433c80e101c6021c4aa802b1c9e41ec008402b80a216241a29407005503060d8824729120a7c0a280c1000a02740408aa704890306312805f00262554060429f818602fc2b142698c4a017a123c9b5048e0514a8380150999091e3838247013a09a42408781038d091e4da86250e0e0f2c9f28678848b0004465888b13a2257433589a0844f1a4c20e40c18182030c32541f797f610b461641ed96ca06a416241eb91d60fea0e8c1bd22d5071e1a6808b0c4a3b74a518309053d021e9e88691010e320c12b41ab8d3e16a423d416f888205ba0c6d08722d5055673e8b6100a21cca099c3a916c103d631a825307ad03b62b491c08027063400940dd9bb21dc40aa40438d5e0912009c01300864bbc05a80dd01da0ec41ae88b481db03d4009804325de02d43ef80dd12be02ec0f681c7082e253c05e86450172022c037806b075a13b409989ab01da074495140ed9356248c0fb8f9701d904ce2d686f91c7e2a9a07ac01300864bbc05a87df01ba16b437e85170df2071c20b894f017a01ac6ec80f5075a22d43e3855c81eb00942bf867123790376009804325de02d419388b48027105c4a7804300d6004c1d5818d01ba03d4977829701b606aa07acaa71bb10376021801307560ebc0c683350662105c4a7806b00de4bbc04580dd01ea4da417340f59bb2514c06d8281026605a43d180f5015904ce099858d06e904ce5448d5d22ba367a06ec04325de036c05e808b00de00bc20b82c123e203740128db281bb26ac6d980ed026607441e483dd0aca420406e905c835706ac8b54133826603b40e8842d07ba30ac9bc8b4a83a347e42da928e8357371c587418d882e253c02192ef0116560a0aacc3f247104ce2378b3081db2c0c2f08d2c8027105c009894f008601ac977808b017202ec0d88eaf0ce603b455389ab081e4872076c2d305cd004e009804325de13b42748417129e01ac14b8bd300864bbc05d80bd0c8a0a5ca5f808b00de12f403181b105024da41768307116203b42fa8de081db2ea4a298b89004a1b14784884308261d8407682b914ae2a544fd8dbf150103b6555954d1779004e1d8836108a200bc20b894f00d6004c25580ed01ea022c2bb806f052e11e40d881690e5256441fc8ba902aa0f848de401387620d8420b894f00d6004c31293470e120a5a009c1b10025039658985b11805004e20b894f08a204cc25a802f004e00b4035828110124c0400989ab1bb21904037808b237e0fe48e1818d01ca34b20c6c5e120e614143d1849a802700bc22884b5008600b49808641004a4bbc04580bb03d6159c26e837500263772099c3b1082e253c035869311de12a476e85ad2c1e15dc32086fd0c5a0a0401f81711752022c0aa813313561a9c8de885f084a33d44e9885f031a093c8024133a1be44c409992a882ab19040128dd9135605540d5849b0a0a42320d5c5e103a23a5c8ff415587ce091c2f0856080d713c40a586bd0de601ac0aa84512b6603dc35285a907610556035814509e2052c37c815503563bf405687410b5906ae0aa804325de02e4093415580d613c41db41519f66115c809406b82aa052c37c84f102a201ac97a85ad075604d6140867480d701ac278814b06ca4c5c1ae86f30d7a054425393772b4e09ec0a5870509e2530c35e88530ee6051413686fb0de64d3c352813501da06c44b984d70b52231476788651d6104d66f786f30e0a382c0d5826b0f4d01ae035934f09e2052c1b281550d7a214c3828145059604d40d884a504d60eac843830a826b0b2c5d48641297e04d450d8e93233646746ee864f0bc21bc464941358596190409a9197233a098426b8d12826b0b2c3208611233a0984a3994e70c6a1aac19f8ed9192901ae35e8853028a01ac0a5870509e205441658155094a0eac1408227026912960a886fb0df216b4140897325e9089e0a586f30d7a13c40a884a7130505560da814b0df213c40a886bd0de60d7425289830b5a055425581450502089ca4d42e585ca466a113c0bf030a089c019425784ae0d32266c62526e61c042118e35268d131e3548619078112ce3808e34890b093c2f6843289071c1414a88551c4d1206970809c88cf19dc2ce43a1a5c60b3218fc53b022626e2151ced72bed0996265831e84c71dc406c887c84ab1aec36942458d6e30ba114cd431a160c5466540c981923ef2113c69f0d4203fa10fc52b0ae1071e3ef960e80e32b0c5db400b803a01c400581c708da001a0e3c01d005e00c498b89290451002e00e80710062002c67686990d2207740e38e1704aa) (ReplayFast.packedGroup 6 0x1a942af807900fe01f483280cf0846107c4ca89cb0f3a072482c410f821e39ac05081650e02314ca5f807b00fe01e44d2896112f61ec43f48411041a0fa418e81f0841b187c0f8c1b1137d059608789af13ba02840b2842d12c1059603d807f00fa45848a9820d1c8245548b2865722c5043e0878701135e02844b08165124e2454050807b00fa1b8c15789dd12c214a4305861b0f7610449fc83bf0cf60ab20cfc9a502db4fe499c807b00fe01f428d891d125e1a34aae4167a6ee0f3c35e8f1b09763aa40668f3e82cb275403f80790fe61eec20193f90c3601ec03e860d123a24bc345955c821f059c087873680a71c0c29b8053021e1cdc381810f02ea14dc7df81651f160f3c79c870300f201f4a4493ff20c2419c2ba837909f2251c4994165821e08448e7410f80fe01e403e8e6b021e38940cd8e2a821f39aca8280a1286608fc0f88007019e1f1a029c70300fe01f40298e6b283e3b2c20d8e8e80a704a4a8580530e06043c27780150631043e29b943080a7542c0298113021e473c03f807900fa16ac1a1834907de0fd438b906480a7044c8e7860f0a6e1c0ca858ab1043a05b40b28213116e067c10d826b0afe3a3c277805308562c820cfc19f00d201e4287419f80fe01e403e83cf20ca3d4c0cf81cf20b1086e03f807920d641bc7a5837f079e41b2109c07900fa0afc49088bf15e624e449982b5049a0b2410d416d8a6e05b429b950b239e1c0c2bf84ef002a01ec03e82590426454212cc07b00fe455a10ec5372a162ac408491cf0e0601ec03f95a90c4e54442778015043a09641f8915684b301ec03c8a5120763d1481a825905fe0f3210ec90d1d1d082e14683d283374c341d0417ba20e39aa094c9e30e0a0a540e68129139623f40e888b680a3044c028804a82bf057c3f1817a8307044c0c1853b02d5060e0898027000a009c29d94bb052e4ddc0b88ea719e50216750802711461c92013c183066e13a42248085004e02d405f89e925de049c478819b017e009c093829710e5021627481a90892279c042836509624c3ca9640858352060c19289cd071611242e08335010a125c35e829712de06a40c18325139a0e2c19a80850892170424b86bd052e13a4a7086fb0dfa5794105849f076e12bc751420b841608fc176419b8d7a0514a4d418389d20a3c85f88610dfa1bec161821d061a066c14b8183015b0d741d98719083202b2186d0bf0dfa0b0c10e88610df613a414081832bfe2caa161c4e901160ee20cdc2811be1021627487550dee42fc9ff800705960f4c5a2869108921a7434c8e3926c2066c1ba830d07560b0c30240818e12314a000c0010102021404189531cc622ea057c5830bb602ba1f6c057110d0d6e35f835a87cf29746c843dfa9de033cad2422da92e08b435242e98bb642720adc6532a4e056a094c82b046e0ba2015cbf1005612f442083df07d606c42a7402b87be004409486df005600945ab854687bf0364503412989a2362a03acd3f0a5a3412015c02b0252148c2688d04805701d41ef802b1cba1732094c129004a252c328883d100a3bfc2688d70825300ac1ef8b2309a235ba015cd330a4604a41f380750a3a12f43618d371b3a18ac19892e100550f9ea9a80252a32116c290894b18a90f7e2688a6d0a4a35ca03ac8d1287252fc27184bd09a235b4291859900e90f765408a6d0a8629da098d10902623f32134d50904d10f5e0b8806f1d450f562fa8b4c879b2bcc676824f2921071e15886e3038d0f2e0e695ec879313ac27b801487531b8c1578ec6871b0adc38a887886eb112425b4369855e26221b1c7c109d600521b0cb5500ae2d6a1aac4cb1d990c7e3b4831e86a714cc2ee82d081eb18442f080f4869b0abc21c434b960a14c44fd834582260d2a0aac18b048d04ce9e8813302a90c1e9708306867f14ec24a42e78a460b9a19dc52108c50a7636f829c865b00945ea43298d520fb2193c6e106a500f626e803c86131b7c1ef4307a62e1f52175c52116390b9e30a94a6858b17ac46442c1836a0f5214fc52d06510a3627c8004850f135c4b5831d29a90a16a868269828a0052133c701058e314c00a8a7c8493002c75c4247956e0a0400a8245a976090637d8c60845709ec43d41558c4a08ac9e88285065a055211dd551182905be3e787e502dd08ae5298284826b4d3c09a42298c2a3862113cff30259088e1938e7c82ef05dc70883db16f5086619d8539112a3d020e3c61d0799011e197875509e6171417d8f8f008d07067c98b4c83133a9cac7840082e7421c0e841358e02042e19892e1038d031619880c481c7070441a40c184920a3204ed48f28ed021e086811507a9019e2c2838c80bf17b42d2405d8c4a042a028c4f7052e1f82015d2eb00de0da2008c02b00221c1c028808700ba14cc27a857880bb1894033805f0056091cac6834500160172043c2470c4a096c27a815480bb00ac00281b100b9019e028814500561c1c113405f80a2051401586250e0e089c2d6405180a200ac117405d8c4a1c1c37f805d0cf10146015809d00a20044123805f0a66456202fc40d175200140d88219178215dc25e805f00ce350c11481050919019e5e0821900ce321465e8b9b1622093403488791bf61c52033cbc10432221202fc40d148e29d452a882514c501763ad822280a300ac31287070861)) (q (ReplayFast.packedGroup 6 0x304402b8c8d00ba369c0b08ccd00be4d3c0cd8d7280bb252c593805d1b3617c40b34165835e225202ec1651b2e1a9c0b08ccd134e06c45d2816d1b4a2ea46d180250c2e194441e960314ee01746a2841518b105b60d88ba502ca365c5938161199a17dc30e824f17be10b468692e11b421d346d14165964e252c0b28da502da32341298e31107a15440bd81b1174a368c1008c5882f71b0c0bd8d9a82db015c6084165964e00446cd85f102d905860ca8d9b02c22c9c6d385fb031205920cacb2702c2369c2fd81890c6e210c3b0837700d200140d88c8d03b62e920b0c377000a05840ca815f83622e940af805e832b06241bb8d9b0d5206546d2861907e632340068d45033e00541e482c7028a29dc4688d97056e3a7c948419f964e01a41bb898b1f3506561bb81a302c212cc12d86bb001a0d8c6a24161964e01a45938da102c2065460881bd1b36369430c82e8832b1c040cf8b271b42179c1bb8194833f36840b08d9b0b0606e40cf8ba483730624314862f1b4a0b14686419f8dfa1be46d081611b36160c59385e7031228844058437033e36943138d0d062e2f341d18d9706a235cc277857e833f2884406850b29b105861bb8005033e06c40b041a3800a32320cfcb2700d236842f383770e0218940cac98b1f6a30420c4c4e509c2133c6d38d97028a35ca006c17b164e003422a8595033e333418d85f3032a29dc666870100d206241a1898b1ff10626313853d25aa06240ee419f801a4d3c6b98c110337025462c4195801a2c9c18d819503361f4c20290e71b45066e25e831b2b8106562f9825b1b4230442c181bd0b42203428581d882cb059431b417b81b2369a0b6c94b02cf19440b2c83d100a3bfc6d1400d9b4a00346d38b2702ca1bbc4a58e31108e144c4c441659b4a2c9c129800d1b4e17a430c81671a1a059453b82b70b2e21e20b3cda5001a369c2f4831d129631546d141659b4a2c9c129800d1b4e17a430c84dd0c6e318c42383110a2623a47958ba4801b2ea46d28b2704a61864006816514ed00366d28b270bda368c2c28253001a186422a8167297e1c0c62c8433174a4b0c23380030ebd059e6d28b270bda368c99a82af18b1059615b91f30f2621e2006cd0d276e369430c800d199a17ac5938253047a209caa48e8282c3017c5d2400d9b4a2c9c2f682531a1a0c7430c8f65105210b46cb950d001903ee30e960301f5017e64681f304d636940b0861d164e09348bb805f11a23a2c746939480bf0ad4593824d02c20b7c3c988050c3a017c6a294bf0d562ea41e3405f964e044c1e4853b08fa0fac188805f1b350586593824d02c239bc90d85f9199905865938c11050a368407a8da282bf323459384b304b60a141e48ba91b4652fc6a286172925015e59380571b4e07340af81bd1b41015e0028b2700ae366c0d881b5174a05940b090871b4217940b38da500fe00445e98d0d1b2e4f9c75e80a70c46440c27187b720b6210c0fe81d682cf093ca21959882c3015c6cd81ad0d66001497087a102c1059602b8d9b0d66001459381b9037a3684970894f02c335cc62c81b1174a343431181ad036a269c59386e305623b146cb81c500224f0c71b8da482bf0a540e6818c825304a40e781d523f904a62a2922a8233572c2788296821f1c14177808b0e0a0bbc8c78e6712de043c5a1896f1cce389c35e918f0e0a0bbc2cd810f046e45ac0e98f770c823f7c08c86551fb104666c281211845043e11b916b0b6619048c840b38a4a1b8401389e5015a050c05985411b9e01dc354853309e6570c5b28de1020218640df8821193902ce0a182b30a4a1b8401389e5015a02cc2ac93a316ca1b2c08081e91426057c7618d811b1a142402940b38286450a056c1b103de02b417b88cb111626844ae8233016502b6087810d08c202b2087c335036a06b44b180090d0902b608683351c0a043c27480ad1169043e04381150fbe22d4087833506be0c1c187410f866a381414081a2821718a447488b3125619ba07dc7931e5d02be3558746810b0ac4273407f8e120464085407d856a02ba03cc2b9015d00b6016807905aa2a9a03dc61128d501e603c802d004a01ea03cc9bf00fa277447e801100f200b488189ae80fb193403c802d11fa22dcacc89dc80f701fc4ea4079925e021403c802d00ae26fa03cc83d03621e0c2a8891d119e01ec03c807d05620ab410381ff04ea188c12588f311b61c2473d4085925e00b402b89bf0362233c41e85510c3a22dc03c807d040501fe77f884d0f6900b6094892f005a01fc467402d916e00b415b807b00f201f41268085040a1bac0b084350f3250fa042c1950f2e50fa016c02d111d01fe016812900f601fc03c89a5111e24bc15b808512f611041be408593c603ec4d78703005a223c094892f056e26940bd807b00fe01e429980851326111c1be40fb805a223c2958129125e1ee40cf875080a71aa4890402d93c604a4029802d02ca01ec03e8789125e247415587830f260b6a016c10f005a01fc03c904a805b066c03c810f00fa00b48348e2d1c46389407d89af125e24744d28167055e147c0b681b1296e26fc26389dc83374b8c403819b021e01ec03c903902cb24bc48e82bd11f903ee4c989af0a862692016c10f00f601e40168185205d00b60878f3d25fe01fc03c8e2b14a20b3407d90ef005a) (q (ReplayFast.packedGroup 6 0xae401e41d9845e076427981db035a22e41a941d9960e00940ec41db81b22cea0ecc63710761f6441e87cf163e2c4c358843f1c6627ec58f8ac50242123c2a08a6e8103066404041d784a62c4a0e7c56d1ac905be28f84d502dd07363598b5c837f1da40df41c98d4e0f1c33e8687157e1464a8e41c5808e08ba0e0c61f055106fe279804a83730c540054199812e010604586f70de60bb40378646803f007c03787a300824c649778a6f106605ce05d9540803f05cc04b801f0e1614dc49e417386f605cc53794890b8505ce29b82170f6505c627c83d282a705cc6ec4143820a38cc26293908097044ca8089ad009504d60128c1f1a3e1acc271840b0d89039e006814f1c51030663581b11b9e2d3c060807d1bc217b430c8c9d06d21e4c6ef88050b0a119a03ec07d12e1030600680e7193a03041578c6a81cf0284089898e818336ec28f8c9d1ad60f840b7879305be092c0cc408d808e52fa03bc1ef045d01b6a868d86808f011c61084f707a601b4717875510ae044c0c58101001a2fb403b80c107ba053c48885430d5218640468c5081830b2c8cc874f099646ea03bc2cb18b609b48cc800d07ba050c89c406d808e13dc29c87552862156202dc6b91021011e023805b01b2039c006832f0a721d54ae9806d00ee174c1ca81bf268620f43f280c10c5e0fdc1dd93f51b050306ae985d3268620ec3ec883f107a373455383950d4e0034370834f026a0f1c6c19477054101de17b81ad036a294c10c406d81ce01b40d8816080db0ce40378755008e156402d8539154e06fc060405b808e039c006832f0a721d546ca80ad00ee36ec6c884cb1b22016c307862f016e06e43548dce80b7520448f4047808e1be42e240478a720cbc1f28e050d3613cc03680e702a6016c02340e787c607bc29c832f022611ec21e847d097a1d540068559037e07040738171014207146dd851f07ce36446f08dcf06022f24635848f0d52121c0e341c581b221bc41e87e51b56519c31d41c1859607020dfc1bf00ed070614b8263246d06fe06c814e83731b841e387f71b764d6454b41af9bc212e46ef4151aa1a05420cfc5df00150676270800a831310a4005417b8636002a0b0c62525c20cc4529883105f63bc2023c047033905760ae8d1f1dfe34aa085c3ab2a4d03ee18e8278814b1dc4165831280fb1bcc08540398016262c034877105963f4a005c07d001605440bd400b800a31ec03e817b0d760b5407d816119b600e412d84b3001612f41b18ce9001a52dc65f80a52a2500e601c816119b61aa45798bf519da094c30c95f9188900e607d82d50a3a52fc606803882c303ec0bd82bf0266091c0d88ced297e32fc5bf86ab181a03aa07dccd105aa01f40bd82bf1492058466d813303620f2c6768b7f079a3a2c07d416182c214ac57982bf00a6062467640539312144c029418982f61aec0c4870104b612cc25e836326da32fc0c8c1230019002e0f3800b28821ca201cc17b058e044c5588015146200e203ecce3000a31ec03e81b917ea06bc674819f0b5e06240bd82bf15e606f407a818d19da00544c581330e02060c0c88cdb25aa32fc2ed8329196106e60028c7b055e31120d7ca49035e058615b8160835f33a42c3819f057e06bc66d8613054e2bca0d7c1b100fb05ec03e813319da05845bf8251056a0b540cf85af057e19042458af30bc2139c1358eee80fb2bcc0cf8cdb02c20afc03e8b7e834706f485e419f8b5e2bcc5fa81bd000a14740c4817b031a00544c581910dfe20e436894bf19a24d2c7714191a80606440f2419b8da61b6c35e801483132bcc0c4817b0dea1bf4b068ced000a066c1298c7a8337062431680050322336c354862f0c1e05846588c452bee0656291800c831306540c4819b15e506260028c7b16fe33a4579819519b60624622817b0a2a338c0a2842a8313067c37e86f502f652b45798195000a336c354947d0c1e0afc0c882cb035e0efc0d18405037206240df824d16e23c045bc41bf98da3c0463b41b982f61bf437a94ad0e4a00548c241af82f626f413394be8347065466d86a9000a51f430782bf25ba0f445b58c770a1a30c20cfcaf3032a066e0028cdb19da09ac1e685ed03220b2c9104195800a51f437e86f502f6506c315826b079a06540028ced0c1e0afc0c882cb242e3b5c90f801503364b74636842d18e5066e0bd89bd058e52fa0cac6fd02f61bd4a0d8ced000a09ac1e6819105960544320901d244506265b9824d190d05de2c2817682f708bc677416d8b06176c07c4135942a0d8444689ba826705b4380862502f6052c099829511e20b04241802f09a604d20bdc00502db05b40d8947f0e0218940bd93d1268d05ee0b681b127122f3ca3f95eb02f61d6c9b9417b8e0204cc12d85891c6a08ac5b0416d8c4a1c0433c41338266096a09ac011031604d429f41518e06051400a8e34825304a40a8402d805a0db202cc02d00b1059e0e093cb16de094c5554161800a31ea0afced10391017e6b58a9705d631aa02ecc91172a321a02bd4c90cd900360b3805f174a30445938057191a01746d38161199a269ca8686bb02be365c6cd800d1a8a0b5c27b80270f821bcc37d85911ae636941168121099617b48974167964e30446d08057191a01746d38161199a316415e82af253616dc3ca942d1b4a4d3c04a8d7280bf) (ReplayFast.packedGroup 6 0x2404c41ad80120b8a0a3c009028d06ae004820e83230024180418f80120a6a05bc009016d060e004840e82ff002475f417d801213020b7c00913550586004877082bb0024aba414f801251b209fc00913c904d60048cfc824700245fc411780123452083c0091801040e0048b3081f700245a740e980123272073c0091bc103660048d30814f002463540a38012364204fc0091b7502460048d6a811b00245ec408780122d6a040c00915a501de0048a9680e30024581406580122aa2030c009162101560048dde807f14a426b80fa807b216c00240378bb2002a016c009185d00ae0048bc8804b09345f0401b83a63f6a004c02d036200b400d8077005a006c11780470056514c19a8aa7007e23c49e380251dba021c0d5800911e900965d480251712153c7b5402b803608bc016954f0df243e4ab08aa702b22c643fc401b805a06c401e802d003600fc01b86c327fa08bc4a1802b004a194441e87cf1416015473e86fd14620e0414083d680ab0c440e7800c807b00b400d803f006e08bc4a1802b25c252fc5d49421065900de36f802d003600dc308822f007a250c015403d805a006c012803f045e4b8401e8055297e18dc7848845056212240d68b8f175e1e848ea90d680ab009462d8b69189e093c26a80e91bee002c9708c48806f1b7c01b803f297e009402a952901010156016801b0b1200fc117884928420154a2d8b35129d0156a5f8025065500de00d803f297e00b4012822f035a1e840158637107a1f3c01b82b1178e2e744d98ba0806f31a462789b318a1006e01f94bf154e00b40128ba90036015401b8061177601c202ac01b007e2a9c016803d0362514c0308065178601545e340659752514ca5f802500ca319c1588081977e3daa032d453297e185c02a8367056231a2030c22f02c20e94424401b975200fca5f8aa7005a009401e908700c225bc5e9959300ca006c040861706ce0ac45ed81b5037a029c8e681f920b50206a5f8ba928a6319c01282b128423daa00dcba9004a2f0ca5f8b69171e18541b38587003620ec3bc883d102e0034114829917ee2d72032cbbd175252fc012806500e333041b340658c121d72030cba9297e0094353801b107a11941e381b100c2316c1588bae80c3009400d88430e3a514c660806100aa045c5e14061804a377432f8c6907fa07dc330405580c2162a01fc02d007e18ac29a8055045e0cc465b9357154e14d4aa58a6f08361c64a26816a80ab00dc01f802d00aa071403240558a9608bc0da805480cb00b40088037177e00fc012803d00ca01c40e4883c80e300940f4801a80cb0094032883d0ca21acc53d40658dce2efc03891f3173a35940328d6880e31b9c5df8a0f15222a54032c24f0e9a07a442c403f805a06c40328aa700e21c2c01f87a3050257fa038c065005a2a9c01281dd2a9616ac4ff822f09da29bc1da93a3083e02442dd4065801a299c2a7802d28422ea40088025007a01943538f6b0d6654a450c863917f501960e68a051ed5018631a83c280ab1c2c315853506624bac051857b01721e041994037836200b606c802d150a00dc06c8bb71b9201540308449005a2714353800d00ca4dfc68f8ec101260ef411782a520ee13a4140890508f101960e2805480c308bc015806100aa00dc0168ec101b22714012804726b629cc9bf800d054a37245db8dab1a3e13cc1e24061806e079202ac037005a03641a7802501b2015403089c501b21a5a030c02d01b2251202ac03701b201c201bc0d9006e356c0168a85004a307c35987eb0d8a20f43e78190806f00b401e803701b227040f6822e806f009401b80d91b562a1464080d9045e009c0a7403781b22a146d5852b1b9200943538d5b09aa18dc41e88450f9e205c24480551a3e380cb058061020a570410f803708be0f6c6e686892b6a181a02ac02501b236ac6ad822f06ee2a141ec84d50c6e21142448745107a1f3c29580d91902048c08295c11c66087c09f895708be1024032817d08860c842a987ed0f3d00b655380d9005a00f402a8dc91b9a036460f9599107a1f9400f8dab045e00340408d5b008e060c68f80e71b05020606c8c1f2b3220f40b780d90269015606c8c5f01b22edc1588bb1138a009402a822f01b2271401280811e1202349e2405581b208bc361870b08b21fac6ad8c1f047218dc35985c710761e043ec8600805b0034016853701b21b0c1178aa7183e164c22c8a6f1b06246c6ad402d80aa00b2040c0d9097a00ac9a5888680ab2a9c04083ed154e1c240068081297e06640ba80d910de20f44028055154e03643538d1f1b92317c6ad95b5053901560cc870902ea00940ae402d81b20094117837703de183c375935b02fe25641ec8047013e1acc13a8887256e00345a98327107a20ec3648107020611043e7877908ba015417a81b7031e00b20f7c22f01b2271401281db297e08e40f2c0d90bc6317a0edd37b0a76044c023846882ff317430b8b62807b076c0f2803d0aca08bc0d880771f86011c012844f02fe2aac582862309c63c220f2c0d916762b540d885d703623f0c01e8565297e2c4c55584d5117a07920f4d2e1045d07960128f0882c30584117403d954e036401e8b3300222cea01ecb33007a03640ecc1b1167500f60ec802501b22cec1178b4d167a2aac589861d09ba18dc41e859313f6)))) (q (q (ReplayFast.packedGroup 6 0xe02009c9130013001c4b7801303c2004c0f7800712de053ca5f800500763b0402f80b7112209cc013827f11f6073c004804900860f6400694db02f2054a02fc0070e1257fc0978bb9000a17440048027196a3502004c00712de004c0f7805f0e122ee48b5803b03ca002408380870162023202fc00712de019404082b100c1004e003896f000a1c24009807f025e056446c856f05820a0c084853e8083001c073896f0082001427680890aed01060738035002207bc003896f01220a4c0ff88910d3a09cc4b880d9063a01540f4814f0b0a028c2628370806b0244073804100be027c03e8055006a00440f78007007a00340e281ef298e0cea01ac007000a1c2431389710a6a40fc03882e101a615ecaf5806f006a0ed203ec00712de00440f781cf0b0600ac07d802d014607240de84c501f2428406c800312e1017e3558007000a00ec0a7802d014e027c13a801109da017c0f7800d039e160c0f9844100864e0a02fc4ed002253745f3835b1e9a2552020c0e709ae017c082804100f902c6158803f02450106003896f0162001403b805502ba564c06a8041008617440e78365023615f406281ee81ab001c4b780a70056077cac98041000e174406c896f014e00b401586ab000a03140f78943001a073c22081728083010411040c5838a544c006407d81ce135c29381e9005a028c053807d0fb60306a3b800c80fb10fc35587cf05e6229c2c083111dba07bc2c2805480bf001c26b852712de00ec015800d029e029c22080ee8047001401180c525c201bc0b781b2800f001c073809100be01dc074803b029e1f143c9888901f500e60bd803880bf029c074802d00be01f405fc19501aa04d203ec2cb02c2001c01d82971de605fcafb405f85960584003803b00be03040c1826b0545017e1658161000e52fc02f862f03621f7414b80f306063eac91c405f800e060c015872300a9001e05380bf0c52017c06e87070c8601f47479489059e001a06ec05f001a02fc0d881ef029e03a404880c107c20364157830480bf003401d809100ee041402f40bf81d2063c06e8011149e00ac07d824d0122053c01d80d5017d0376015814f01d252fc01d8091292603ea06ac521001902fe0ae92c680f3187c0d881ee807700ec0f7861300a900ee02a861702e100e610284c280673ba46c3402786ca046a005c02701aa002c0f7822f01aa009c0028aac801703540138347004e035401c8e4f105e002c0a391888017189401c802701aa112483d800b27a211ec0b186fb019e033413794ef05a6001414b80dc8017009c06a80390016563c1a38cf2801700cc03c80270946128409380f71df61bcc2268257001500ce03c83410c4a41ec01380d5089202fc066803b0946061c09294a90fbe57c4019403b817200ec08a4079804e035403c41638df64d1a03cc005052e463c8c5821d00f10456002823680f30a5c8c44039804e03541408005007203ea013c0ad00f2009c9bd89e880f3035401381ef09d2073c9a581150dd201e208ac0d5029e13a49a581ff03de073c2c18047004e05f426f80d509d24d2c0ff81ef039e160c3548047004e05f4416800d02021b841e881a50a12176c7ac81cd02c501e60ff80fb005601e403b40d581aa1af427583d30892091408a8375030a011c01381e70e5d06160e184eb0d7a09141ba844903d60bf40c287268387070c0f5c2412821070e27586bd048a0dd41b58449021a04541e982cb2bd6235405f8def096a4c9c2af40d5848a24240c586bd09d60f4c2248115021a0dd40f38d3501a9061606681c3262105ce1de8587061105c60d8802a81c3039c216809e81a3110414f408982b20e1444b403d807a00140b88091000a05c4044810500ed022638585370af61c2c08087a3011203840b982ec8113040429b816b01121eb40448b45020214dc0b581eb13fe1e8c044820b093a01bc67982e1070e007c31f8e510e7e06140688243046219643d38b4c811315340f5801f0e160bb4080853702d60614a148e152a96183c3d1816b05da092c0a0808900aa00b401580a709260ac43c28208846305748ba41eb820207ac00f853702d60614008937c83d714dc8ac403d807a040400281eb0a66040400280b1008e14441fd8b650d3618c43d9400b8462002c11a41e7879e079a11bc29710e611c46794233866e06da117c21901f508b66eb85db1699086e10d8abd184617b460c421b843617842ed8c1c84372d342ea8aba833f067c10d8b4c8457027c2a180a2822f147c291811680170e0c00542298722002a10fc39d001508761cc800a80d301a4005421b8bce002a10cc5f30015085e1c7800a84270e5c005421189b6002a107c42f001508361cd800a840f17e400542058bd6002a0fdc10103f5080e4a08458815b062c05641db83b600120bbc5d502ed0806292800c83ff0034292807683fb0c5c00541f987620974005415b82b6002a0fbd18122fe45a42da8d8683e7160c2d18be706220a3c0e241f1884e002a081c09f01d2126403b40718c7a19ba030c10300e2018430f803e82a7036429c8090801300240a941ef8012373a060c009018106be00481ae8073002401c40a58012029202fc00900bd02ce00480b2815b002405641e980120f9a0f2c0090475037600480dc839f00246ec41cd8012126a0e4c0090991071600483888133) (q (ReplayFast.packedGroup 6 0x48b202fc0550a6a0014000801509de00ba02cc0010016011c00a4055aa0e0012028c613169101360028051026636ac026821916650136015898b08da2ccc136804c80a300ac6dc898b08da2ccc1368207009b01a47f640358056300c6438035012a313a024cb1300560014601803508fe321c15b8001002a543409080e5008a0a2c2db8795285a0b746b4824b049a3e1c5ce404580561dca01ac201006a356c002802b162634fc0358133190e0adc4c5846d0ee601141298207285a1e5c38e804909de054413086410cce3fbc1069272809335441079194808b00140998d688087083c0634035806a00ac64382b7162654740294035800a00ac5898d3f1ad24d3c4c5846d00d21dcc7ce4033840e01a47b6403197b60484628402d80d2081c807402b800a0a540004025a19607547b04001800a00d4000802d00564d3c2598033168a1e2c012800c805700140218705021e1fe2012c02523190006000846d131600c47e9402580560092019c00509660632015c02b037a00ca021c2cb005b4614000c00500021c144be4025a7e2305a011cd25037a2fea000c005004604cca618001131606c41358877005a220484381d1004a45da016c0050d7638d437c82f080030014011813329860aec097802d00d206c40c5826b00021ff484386bb1c6a101c2c481b50df2065c14180f10446069a016c023036200140118133298609ac43b802d1f9101060f8820f1a5d008ea61887d004608644c580691fb9008e002887d298652cc3a7918f004617b444084b30082326c04a8c688083001443e94c3004617b444084b3185900f66c384cb1b6100d60028e6f007a00d44c594c300d2010443e82191fb90106002803d006a530c034898b026606c40a8826b10ee421c4408fc903a200961278024807b00d408f403b85122d0a01ac20b000900c6919821f247100bea188004805b093c7c8402b963e150c59940278e321e9a004c0072b96525c23b4007800a1bec36986bb0016001c00483b9148611cc066812d0ce9001e00286fb0da61a5436d802b000e0f4c00586bb04d600540c58e1300364bbc06d83d50bea46040138dcc8057001437d819b000a1bf437d86790da61a547099319000a1bec36986bb00161bf433783b70842290a011c87d0bb6530a00dc00507a6059a008c4cb0a8646ea003c1b1000a004400d86fb0016001c12a8023005604b40668a428057002c08e4023800a1bec12a853300161564239867525de042c98c80bb01b653bc1ea8023004e17d46e640278bda08b2011c0ed1b6636c2003c4730016563c0038674803f0954002401b800a11d437d86db050211e2008ce130022013423c4011994e011437d800b0013001436986bb02b5001e29c94350255001600d81b10036007c0088007015a001400582970b92002200fc005030609ac14b80230fcd006e00f80070016006c0138a7c8037029c003801f029e07bc002831f0622006c02381bf01d20abc00680550132045c033401b803e001c089876903520594a80800b0046140c00f80050596001c00580a51f56006a013c015000a001c0238050803f029c00f80d900ee00b4013802b000e00bc0068a13220e02ca017c00503de1aa4013814f00f20584081402d803e009c0158005029e07bc3548079000e008c16582491426040a015c01f005600140d681ab03de1aa40ff814f07a2144c002817f05bd00ae00280e8804f007c03b802b01b2001407481ef0d522ea44e9824d01f5008e0028160803f007c0f78007008e08ba00fc005000e011c00581610596006e00a92388013001c0058503231500160038005008e002402a801b015a076c0ff81ef0d52053c04c80b707824ce400580a3001a001c005822b1c52036200dc007000a011c056809900aa00240f786a9001625bc0d4801b0a761da419f87e102260c7c518816504f603fc1888141001a08aca7180d88037053c0ff80070016028c06c8077013e029c07084cb27dd0026003800b0e1600142798533029204fc0c881ed000e080c03b8005008e036401e80a90056024c80d82812049001e0038009000a007c04880fb004617842f681cf03de006c01e802d128607a405181911c3a13143e687d70ef2141c09d81d3052209d4053401b814e03ec00480230bc2073c00380050bda07bc97080d90c9a038404f858901221aac00d802b049e007c01d86e30562071c05783c7088a121c39088270cca18cca2d899d005a07a40518191011e0f840dd843f06aa1fbc248854900b1008e01380910d5603ec00d802b003e008c0044027800e0014013802f128603ec004801b0056093c3268191006a00c41408a2e806b02440038005004e00bc4a180a3098a064497081b5003600f408284ff00ee06048974031a18a089c84d402f801219340b74027803607bc07d80090056093c053843300a9008e0a78085014d007e00380090c9a52fc05f802303de015400d802b01f61214053401b81f602440d881ef001217b400d80d90382202c21d852d038a029c371864d000e00ec98382b300ee007c0708055003b0b9c006401b80361aac048401b803603ec03b81ff014e0acc0a780090c9a00ec1df8405036206bc0f7401b800e0664009c17501420be400980f3006200bc00e8a828027020c055400981f6039c01a8041000e1c245dc916b0026002427f95ff0036) (ReplayFast.packedGroup 6 0x314412995f90c22362a00dc007097a019406780d28017009400d800b012200a403080d901d201b48c0821b0072048402384c52186572c8844047800e024401b90952b8e0114860403980c2019c2ea85e1162d00a600d802901220074043806d007100a6048800b003601b40038029008e356a014c007297e011c6d58bb7183e135c30e82b5005204d406a8d82808f007401cc5ed008d002e00380010122006c005811702263f0c37283ff297e0194062804b01d602a403d82b10071012e00394bf0296023a00dc02500960132005c98b08da002c00d824f01e501364c58091003a01b4005404b800e0244012806b0096028c05284c500da04ac0468121009a040c014404d800e028c035851d297e14b40678055000a036404f814901421784897404b82060094035809100da012c5ae8ba101e60b645b4404b800e024c00e806b0c3a012c01b8e3d218a43042f0804501ee10fc26280e9297e1f42025c093020e00dc8604047806e4312014c121087e13143e88ee71caa046471e40258126004401b90a6803700dc01290c080235554044400b80d2081c7e84007800e0044005948a8023003402f80bb000e024c2b5800b00be02ec0038011020d005e07880a68013361c6128c65012a020a003c00700360422003c00b000e006c6bd40078036002c2ac8017001600ec06d80510012016462d86e3012603240068007088e030c0258c17021e09d400b800b009a305c05680db008e53346d58db11a2e04ec79a401b802e14cc03e857e802f01fc00b81f9001601fc067805f002e01cc37980c7066e00a400d8145021a11ac03886a480e73924a96407192a202d4a96401b816e02f4014810d00be0cdc37980c708d601fc192800b0012005c038801a8053017c19b80b7017a01fc0058009002e02b437d80cf08ee156403985bf0037024400d8028817b017c37d80b70df201fc08580bd066e00dc0d489c6817b1bec03f8154805307dc8bd401780be1bec03f8017000e387c05e92ef0772054c01b8476802f017c05680b70df2053c0148017021606da0a7c6fb0de6031c03f814f0b22054413b86a502a6055601b847c82a7002c03f800900be0eac235867482a3017c05686fb00fe08cc168414f80be0d7c37d807f0352059465c40e78dfa039a0a5ca990de101e617e8078802b011426b810880030054000414783ea000208cc1190001045e08b8000819b033400040c7818e00020a2c27d000101fe03f800081df03bc792413f827e051410b82291fd905167f3821324d504fe92d8fe1043e497a09dc51f0a46345a09acee51dce500207ec0010df61bcc37c80bf0b12088c45a828101fa05aa099c0a3132e2e62097c0d901763542024c04914c904ae30880848073186401c4125809e1dda07ec0fd267d047e05f86c6818b028c5598acb023e57e201ac03514c900ae0158bfa802b031400a400f808a05ec07d4007800e002c007872d089611d2015c02b0d0500160a88004824704cc002405d8056017208cc02b0231047e01589f0822f09a4002406b80d6001200cc0190009035e01580d6822b09c400241138056530a027c02b009d043e01586a2821700ac3ee4109805609b2083c02b0e9d040e015878881ff00ac75840fb805621f207bc02b110103ce015887681e300ac49840ef805651fa076d1cf000903a6a86800481cf4fec00240e5a69e0012070d4b70009037e748800481bb052c00240db85ae001206cc4f900090356278800481a71b4c00240cf8e060012066c6cf0009031e3668004818b1af400240bf8d76001205dc4f7000902de3808004816700ac63f40b1805628b2057c02b187102ae0158a36815300ac56e40a780562402052c02b1915028e0158c86814300ac56c409f805631f204cc02b1465024e01582ca812300ac135408f80562a72046c02b17c502260158c9a810f00ac64840858056325a041c02b192902060158c8e80ff1b44002407d89ea001203dc02b158d01e6002802b25fa033c05e80df08420d6203bc00502960e4a038c1a102bd01b6015816680cf00140a2806c80cb08440ce8d50808300740268041131601a47d0405f801600ea028c005001613dc01dc01500010076015800515c2007401d8b3b02662d340288aab056a3cbc3c9805f02aa2c4ca5f86ab00f62d2202fc00500562b8400e8b3300762cec0998b4d00a22aac79787930c3a0ad4135816713f614ac745832280a3076401dc02b15c2007456286a900be2c1402c94bf00a200ea02fc02b0d522b8400e8b33158a14a430f803b87522b5200ecfc3003900de1408000803b00ac01b8b3b003a017c5828001007607f400a846d0016530c58983430422497201dc00500562d2402f8b05006e2cec30f86a92a1a2d0c0338b1300ca0d1442d8f21169a00ec0bb4067800a2b14a868b430d6e017c01b8b3b003a2c14296831d00c22c7c21f84c502421fbc3e687d92a2a123a030c145000900de002802b003a1c0c0998255168600dc0c5806b16262c7c3208289036213140304065800a017c1a54037800a1c0c00e8255168604cc0cf8b4d00be2c140c48b490b0e114c006401d800a13bc58f84f5162610fc27c84bd00be2c145a4801d167628fc01b8205168610ac5a6401d800a017c5828b4909ea2c4c29684ef163e13e40dc87ef0fa610440998b4d03120072030c16704d6))) (q (ReplayFast.packedGroup 6 0xcf4604400f809e00b400e85db0b06001c0018023001e004400d8c2d0cc604dc5e38013001a03446974011802a12f4072804b00220172007c015011203940074023802a00b400e85db0b06001c00180230066022407280e1014a03e40594023800e000c0168023002a00742ed8583000e000c51e803b01c200f4097804b008d00f600a80e5007a190c6bd80f91a2d00ee3548c2d178e004c30180430075008e00e85db0b061aa42b28045147a008c6168bc70026180c01dc3a918d1008e00a801d01ca03840188021802a03942b2803d0c52003401d8559050e00840119200807b2e8407c8b8e805b001400a8007000630940168dc3010601340278dd701ca00f40708d871a4a23843e68779187a3192026c015005a30945468143006a361a01ec015097a0394025803c8023159402684d70049001e02f85650022024c0038f9c80bf017c01a801480bf004425e805d0097005400f804b0aed017602384c51af5016e0848c5b04ea0dcc5004011802a0014000801100ab021c00b8051983e025462f4011802a004406c80d500a20294040808d024204f43a187d9018101460288015002203540184051802a1aa400880d9008a03540288c0900aa341430f80598752314202ac0150022000406f824b0c4e036406a86a9008a37f404b8d8b006e184c1c68a6c80a3005400880d900a2014c47087d70f9e141c3fb8adb182e20d4006405397f602546244051802a004400080df0496189c06c80450d5201440298b75071a025c01b8a1880a70054008800101be092c06c80452bf200043138097028600dc51440518002184c6148143012e03845484011802a007c00080e5003a01441ef812900220ee2028c3b70029013e3268000802b0004091898b002a044c07d821900d23e9a00ac01d08da262c0348f9c8023004403c4007800e0052026c0070221012e00880768093001c02e401f8022007a023c0071aa1011600394be8087001c27d40418022528a01dc0112b9100e6008936c806f004496a403580220372019c007014500b60038d5e8057001c6014027800e356a012c0071a7d006e0038d68802f03946c14011816e0002002c1230003024c012800100360414080801d0066004407f8017000a0424013802b12e600d4107898b005900d606a803480571bec29e80dd0081009e00080110036041407f802b025a00dc06580b91132009a015c03b0002040401280110036041407f8005002e00d401580470bda178404880f301f603dc1278387082e0eb408f402b8002004400d810501fe04047518007020e0014084801500de08940b4802b028205340064035800e0054080803501a6010c01c81fa808717b42f080fb01fa03da01ac0bf01ee17848de400580c2001429b80f7146217841eb4033804a00cc0308117001e03348cb4033800e0094000801b020a040401a806509ae003c06e80b1006600e603788b0806b00740228033006a262a019c01d00660094000801b020a00e4021809880670074012800100360414185803301550116022812d023a032c02788990615011601280a503c6023201ac0d5232d009600e80250086006c3558001020201140498035000e094c024838726ee05ac29b800d0a7a042400a86e1005619748c082b5008e03ca024c06f13161e8c45881690212003406e814104ca041a022c02504a6010c000801b020a024c07f9178808700dc000809103520d5c092801b020a022c07f839e806f0004080809115f2022c10a80391e76011c7514025804a004401b803980020404048809315f2022c10a8f3b04bd00de0088093006b0b94019c0070002040420b936504be4ddc4b9812d024e556429e80dd263a04fa012c0010036041454a401b8036001c05181d71ad1006e003801b0362028c01294bf1ad2300c6ad86a90c320ea46274029800e00d2012c007003600040308117019a1a440148049020203b429b809b01ae1c640124029800e033c0a48537006900960808131026e3b7a00dc00702660244022809322f1003e00380a3098a0292005c0f51b91000600380250016024c01480011316006c08b94bf0362003c089919b040a2ca40548037159d003e003809300d2081c0198fed03ba051c0078ff8806f0abc0214029804a002c0148005022e06c43488115006e00740038061012600e402586ab098a029403381071a063c2c6048c5100ea0d32025c00701260114320826124ed00e600385ed0bc200e42628d52806f00a400581170d22045403081b101b200140498025006e432493895cb04361fec01c4037800e011407b80fb170600aa014c00701260094005802901461aac04084d7003a023405786e304ea01340238037017e012c052843f143e048435c87cd0ef21f641b7805b0326124201bd087001600a40468025003a024c026804701ee00dc0d1404d803a06c404385ed2335012e06a803721b5011e2f681b101f500a6012802918b604241578047003a305c6bd825305b1011e03580071aa21aaca5f801d182e243cafd4029800e52fc01280292a3a00c4035801d189e356c15780528063001c69f8c4f012a300a014c02509ae011c0148a1f003a1f5c289850706d200c409c404780d6035400384d70d5652fc012801d008e317c2f691bc808f094c04986e3055e5004029865b01f649c2014c0070d5652fc012801d1812) (q (ReplayFast.packedGroup 4 0x40c00bc6290081002600a80e50012004e0028015001616bc00e8013000203940088017181202942c185db09ae198c01040138002001400584bf003a004400980b30092021c30f886a802700140288011001612fc00e85830bb603e402940118006022c06f400b802a00cc01a8030800f018c001c0150016000401a80e9000e000c0088033011a02940428081003602cc3138037028602aa008c015001e1aa4005803501d2004c0088c171af636d4a66843f0dbe161402d4011802a004c005800f0d52000400f84bd006a001c001801118523024309801b17f60384006855b1431006e02b800e80230054005800f0d5203a402280350022362c30980588023002c00f84bd0021004e00a800b01d2007c25e8035004a00ac023801181c60032007c015000a0154000400b800a001c001802d001e307c0058a85000200440708013002a001400b8643001a038c6d54013800a009c68f852d0d56021c00e8bb726b627149ca400b802a001400e8c1f004e021c0a1801700163732007c015001e00a402780130112023405580e502860292009c015009e00b40078029002606a40e5801b185a28640728629056e302401c8e32803700742ed81bd22e1004e00a8029003a004c3318a0f178e03940a18ba080270054014801d185a28645ae80e51442) (ReplayFast.packedGroup 3 0xa800500060024003801f00de0004074812f075a0ebc01a80bf1b5635ec008811b0032305c68b801702420c7407783a71cb63aa2003c009000a0054005800f008e007400380e5002200346d58d7b02da345a003c005000e0024005801d001e36ac60b890f037a0ba2007c001002a039c0ab808b0005003600480150006039402e80e70116055a005c009002a36c406c804d0a6e00ba004c001002a000c00980e50012020c0528011003e0474046806f01660ebc0908e4b013a0032004c00f000600540058009003e0ebc1d680110036005ca10803f002a03940298d04802f005c00a401b802a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38526 : (runProg 6 (evenMask 217) (s38526,get4 s38526 0) p38526).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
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
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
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
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h16 h28 h63 h64 h76 h80 h82 h84 h90 h91 h93 h94 h104 h109 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s38526 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3764,Z6866,(R u1 Z3 1)⟩,⟨(R Z1098 u18 18),Z4924,(R Z7630 u116 116),(R Z1098 u18 18)⟩,⟨(R Z1976 u104 104),(R Z5471 u91 91),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2732,Z5980,Z2732,Z2732⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4100,Z7021,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R Z5041 u63 63) u127 127),(R (R Z7810 u104 104) u116 116),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2194,Z5608,Z2194,Z2194⟩,⟨(R u57 Z2940 57),Z6284,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z440,(R Z4372 u93 93),Z7223,Z440⟩,⟨(R u65 Z1694 65),(R Z5145 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2292 u76 76),Z5718,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨(R u126 Z3301 126),Z6576,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4592 u109 109),(R (R (R Z7442 u16 16) u80 80) u116 116),(R u71 Z742 71)⟩,⟨Z1823,Z5258,Z1823,Z1823⟩,⟨Z2507,Z5805,Z2507,Z2507⟩,⟨Z3589,Z6760,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3824,(R Z6896 u104 104),(R u65 Z25 65)⟩,⟨(R u7 Z1132 7),(R (R Z4971 u93 93) u109 109),(R Z7703 u116 116),(R u7 Z1132 7)⟩,⟨(R u71 Z2022 71),(R (R Z5499 u91 91) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z2790 62),Z6052,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z293,(R Z4148 u84 84),(R (R Z7070 u16 16) u80 80),Z293⟩,⟨Z1459,(R Z5063 u84 84),(R Z7845 u104 104),Z1459⟩,⟨Z2224,Z5654,Z2224,Z2224⟩,⟨(R u121 Z2962 121),(R (R Z6336 u16 16) u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u12 Z503 12),Z4423,(R Z7267 u104 104),(R u12 Z503 12)⟩,⟨Z1735,(R (R (R Z5168 u84 84) u109 109) u117 117),Z1735,Z1735⟩,⟨(R u62 Z2354 62),(R Z5743 u117 117),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3339,Z6644,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z851 65),(R Z4644 u109 109),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u65 Z851 65)⟩,⟨Z1839,(R (R Z5284 u63 63) u127 127),Z1839,Z1839⟩,⟨(R Z2584 u18 18),(R (R (R Z5831 u63 63) u109 109) u127 127),(R Z2584 u18 18),(R Z2584 u18 18)⟩,⟨Z3633,(R (R (R Z6788 u16 16) u80 80) u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R (R Z6934 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R u71 Z1171 71),Z4996,(R Z7747 u28 28),(R u71 Z1171 71)⟩,⟨(R u57 Z2089 57),(R Z5527 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6136,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z325 71),Z4208,Z7119,(R u71 Z325 71)⟩,⟨Z1574,(R (R Z5099 u84 84) u91 91),Z1574,Z1574⟩,⟨Z2244,Z5673,Z2244,Z2244⟩,⟨(R (R Z3069 u91 91) u127 127),Z6452,(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨Z599,Z4486,(R (R Z7303 u16 16) u80 80),Z599⟩,⟨Z1758,(R Z5185 u84 84),Z1758,Z1758⟩,⟨Z2401,(R Z5761 u109 109),Z2401,Z2401⟩,⟨Z3428,(R Z6712 u116 116),Z3428,Z3428⟩⟩,⟨⟨Z940,(R (R Z4692 u63 63) u127 127),(R (R (R Z7486 u16 16) u80 80) u116 116),Z940⟩,⟨Z1888,(R Z5308 u117 117),Z1888,Z1888⟩,⟨Z2651,Z5855,Z2651,Z2651⟩,⟨Z3675,Z6822,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4056,Z6974,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1222,Z5018,Z7775,Z1222⟩,⟨Z2160,(R (R Z5577 u93 93) u117 117),Z2160,Z2160⟩,⟨(R Z2899 u64 64),(R Z6216 u104 104),(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4332 u91 91),(R (R Z7173 u16 16) u80 80),(R u71 Z363 71)⟩,⟨Z1637,(R (R (R Z5126 u63 63) u84 84) u127 127),Z1637,Z1637⟩,⟨(R u12 Z2260 12),Z5700,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6513 u104 104),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z676 u16 16),(R (R Z4551 u63 63) u127 127),(R Z7383 u104 104),(R Z676 u16 16)⟩,⟨Z1796,(R (R Z5227 u93 93) u109 109),Z1796,Z1796⟩,⟨(R Z2452 u127 127),(R Z5783 u117 117),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3512,Z6739,Z3512,Z3512⟩⟩,⟨⟨Z1038,(R (R Z4730 u63 63) u127 127),(R (R Z7595 u28 28) u116 116),Z1038⟩,⟨Z1937,(R Z5440 u91 91),Z1937,Z1937⟩,⟨Z2673,(R (R Z5872 u63 63) u127 127),Z2673,Z2673⟩,⟨Z3724,Z6848,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3780,Z6871,(R u1 Z10 1)⟩,⟨(R Z1102 u18 18),Z4931,(R (R Z7647 u28 28) u104 104),(R Z1102 u18 18)⟩,⟨(R u7 Z1986 7),(R (R (R Z5480 u63 63) u91 91) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2741,Z5996,Z2741,Z2741⟩⟩,⟨⟨Z247,Z4114,(R Z7030 u104 104),Z247⟩,⟨Z1359,Z5048,(R Z7823 u104 104),Z1359⟩,⟨Z2206,Z5618,Z2206,Z2206⟩,⟨(R u57 Z2945 57),(R (R Z6304 u16 16) u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4384 u93 93),Z7244,(R u90 Z472 90)⟩,⟨(R u65 Z1701 65),(R Z5150 u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2299,(R (R Z5728 u109 109) u117 117),Z2299,Z2299⟩,⟨(R u126 Z3305 126),Z6592,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u71 Z749 71),Z4602,(R (R (R (R Z7448 u16 16) u28 28) u80 80) u104 104),(R u71 Z749 71)⟩,⟨Z1827,(R Z5264 u117 117),Z1827,Z1827⟩,⟨(R u121 Z2535 121),(R Z5811 u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3596,Z6767,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3828,Z6911,(R u65 Z29 65)⟩,⟨(R u7 Z1141 7),(R (R (R Z4978 u63 63) u93 93) u127 127),Z7727,(R u7 Z1141 7)⟩,⟨Z2042,(R (R (R (R Z5505 u63 63) u91 91) u117 117) u127 127),Z2042,Z2042⟩,⟨(R u126 Z2813 126),Z6076,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z297,(R Z4168 u84 84),(R (R Z7075 u16 16) u80 80),Z297⟩,⟨Z1470,(R Z5071 u84 84),(R Z7851 u116 116),Z1470⟩,⟨Z2232,Z5658,Z2232,Z2232⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6404,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z541 u76 76),Z4460,(R Z7284 u104 104),(R Z541 u76 76)⟩,⟨Z1743,(R Z5172 u84 84),Z1743,Z1743⟩,⟨(R u62 Z2362 62),(R Z5748 u117 117),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3353,Z6660,Z3353,Z3353⟩⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R Z4660 u117 117),(R (R (R Z7469 u16 16) u80 80) u104 104),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1846,(R Z5294 u117 117),Z1846,Z1846⟩,⟨(R u82 Z2596 82),Z5840,(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3647,Z6806,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3866,(R (R Z6939 u16 16) u80 80),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1177,(R (R Z5001 u63 63) u127 127),(R (R Z7754 u28 28) u104 104),Z1177⟩,⟨(R u121 Z2112 121),(R (R (R Z5541 u63 63) u93 93) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2876 u127 127),Z6160,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z329 71),Z4244,Z7141,(R u71 Z329 71)⟩,⟨(R (R Z1600 u91 91) u93 93),(R (R Z5103 u84 84) u93 93),(R (R Z1600 u91 91) u93 93),(R (R Z1600 u91 91) u93 93)⟩,⟨Z2248,(R Z5681 u109 109),Z2248,Z2248⟩,⟨(R (R Z3094 u28 28) u64 64),Z6468,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z621,Z4492,Z7323,Z621⟩,⟨Z1762,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z1762,Z1762⟩,⟨Z2408,Z5769,Z2408,Z2408⟩,⟨Z3441,Z6718,Z3441,Z3441⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z4706 u63 63) u127 127),Z7572,(R Z966 u84 84)⟩,⟨Z1897,(R (R Z5312 u63 63) u127 127),Z1897,Z1897⟩,⟨(R Z2660 u116 116),(R (R (R Z5859 u63 63) u117 117) u127 127),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3691,(R Z6829 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4072,Z6979,(R u12 Z161 12)⟩,⟨(R Z1229 u84 84),Z5026,Z7781,(R Z1229 u84 84)⟩,⟨Z2166,(R (R (R Z5585 u63 63) u93 93) u127 127),Z2166,Z2166⟩,⟨(R Z2904 u64 64),(R (R Z6236 u16 16) u80 80),(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4342 u91 91),Z7185,(R u1 Z392 1)⟩,⟨(R Z1654 u94 94),(R Z5131 u84 84),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2270,(R (R (R Z5704 u63 63) u117 117) u127 127),Z2270,Z2270⟩,⟨(R u62 Z3183 62),Z6520,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4562,(R (R Z7412 u16 16) u80 80),(R (R Z699 u80 80) u94 94)⟩,⟨Z1805,(R (R (R Z5234 u63 63) u93 93) u127 127),Z1805,Z1805⟩,⟨Z2459,(R (R Z5787 u63 63) u127 127),Z2459,Z2459⟩,⟨Z3522,Z6744,Z3522,Z3522⟩⟩,⟨⟨Z1049,(R (R Z4907 u84 84) u93 93),Z7601,Z1049⟩,⟨Z1949,(R Z5445 u91 91),Z1949,Z1949⟩,⟨Z2677,Z5906,Z2677,Z2677⟩,⟨Z3738,Z6852,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3787,Z6878,(R u1 Z17 1)⟩,⟨(R u82 Z1109 82),(R (R Z4952 u91 91) u93 93),(R Z7671 u116 116),(R u82 Z1109 82)⟩,⟨(R u7 Z1993 7),(R (R (R (R Z5487 u63 63) u91 91) u109 109) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2774 62),(R Z6012 u104 104),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z265,(R (R Z4120 u63 63) u127 127),(R (R Z7038 u16 16) u80 80),Z265⟩,⟨(R Z1365 u28 28),(R (R (R Z5053 u63 63) u117 117) u127 127),Z7827,(R Z1365 u28 28)⟩,⟨Z2213,(R (R Z5642 u63 63) u127 127),Z2213,Z2213⟩,⟨(R u121 Z2954 121),(R (R (R Z6312 u16 16) u28 28) u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z484,(R Z4400 u93 93),(R (R Z7252 u28 28) u104 104),Z484⟩,⟨Z1712,(R Z5155 u84 84),Z1712,Z1712⟩,⟨Z2310,(R Z5734 u117 117),Z2310,Z2310⟩,⟨Z3319,Z6604,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4618 u63 63) u127 127),(R (R (R Z7452 u16 16) u28 28) u80 80),(R u1 Z823 1)⟩,⟨Z1831,Z5268,Z1831,Z1831⟩,⟨(R u121 Z2548 121),(R (R Z5816 u63 63) u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3614,(R Z6774 u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3835,Z6919,(R u65 Z33 65)⟩,⟨(R u7 Z1148 7),(R Z4987 u117 117),(R Z7734 u28 28),(R u7 Z1148 7)⟩,⟨Z2051,(R Z5509 u93 93),Z2051,Z2051⟩,⟨(R Z2821 u117 117),(R Z6096 u116 116),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4180 u84 84),(R (R Z7079 u16 16) u80 80),(R u7 Z315 7)⟩,⟨(R u62 Z1509 62),(R (R Z5091 u84 84) u91 91),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2236,(R (R Z5662 u63 63) u127 127),Z2236,Z2236⟩,⟨(R u57 Z3021 57),Z6420,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z4468 u63 63) u127 127),(R Z7292 u116 116),(R u12 Z548 12)⟩,⟨Z1750,(R Z5176 u84 84),Z1750,Z1750⟩,⟨(R u62 Z2368 62),(R (R Z5752 u63 63) u127 127),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3382,(R Z6676 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R (R Z4672 u63 63) u127 127),(R (R (R Z7474 u16 16) u80 80) u104 104),(R u90 (R u82 Z908 82) 90)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5299 u117 117),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2619,(R (R Z5846 u63 63) u127 127),Z2619,Z2619⟩,⟨Z3654,Z6812,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3875,(R (R Z6945 u16 16) u80 80),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1197,(R Z5008 u117 117),(R (R Z7762 u28 28) u104 104),Z1197⟩,⟨(R u121 Z2125 121),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2881,Z6184,Z2881,Z2881⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4252 u63 63) u127 127),(R Z7153 u104 104),(R u71 Z333 71)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5112 u84 84) u93 93),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u12 Z2252 12),(R (R Z5692 u63 63) u127 127),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3116,Z6484,Z3116,Z3116⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4510 u63 63) u127 127),(R Z7333 u28 28),(R Z646 u93 93)⟩,⟨Z1773,(R (R Z5208 u91 91) u93 93),Z1773,Z1773⟩,⟨(R Z2425 u63 63),(R (R Z5773 u63 63) u127 127),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3451,Z6724,Z3451,Z3451⟩⟩,⟨⟨Z977,(R Z4716 u117 117),Z7579,Z977⟩,⟨(R Z1920 u117 117),(R (R Z5425 u91 91) u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2664 u116 116),(R Z5863 u117 117),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3710,(R Z6837 u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4082,(R Z6990 u116 116),(R Z190 u84 84)⟩,⟨(R Z1234 u84 84),(R Z5030 u109 109),(R Z7792 u116 116),(R Z1234 u84 84)⟩,⟨Z2177,Z5589,Z2177,Z2177⟩,⟨(R Z2926 u116 116),Z6252,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4356 u91 91) u117 117),(R (R Z7193 u16 16) u80 80),(R u65 Z421 65)⟩,⟨Z1659,(R Z5136 u84 84),Z1659,Z1659⟩,⟨Z2276,Z5708,Z2276,Z2276⟩,⟨(R (R u62 Z3194 62) u64 64),Z6532,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z4576 u117 117),(R (R (R Z7421 u16 16) u80 80) u116 116),(R (R Z704 u80 80) u94 94)⟩,⟨Z1815,Z5247,Z1815,Z1815⟩,⟨(R (R Z2480 u16 16) u64 64),(R (R Z5792 u109 109) u117 117),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3545,Z6751,Z3545,Z3545⟩⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R Z4914 u84 84),Z7612,(R (R Z1075 u93 93) u117 117)⟩,⟨Z1960,(R Z5451 u91 91),Z1960,Z1960⟩,⟨Z2681,Z5930,Z2681,Z2681⟩,⟨Z3754,Z6856,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3805,(R Z6883 u116 116),(R u65 Z21 65)⟩,⟨Z1118,(R (R (R Z4965 u63 63) u91 91) u127 127),(R Z7693 u28 28),Z1118⟩,⟨(R u71 Z2016 71),(R Z5494 u91 91),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z2783 62),Z6028,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z271,(R (R Z4136 u84 84) u93 93),Z7049,Z271⟩,⟨Z1449,(R (R Z5058 u84 84) u91 91),(R Z7838 u116 116),Z1449⟩,⟨Z2220,Z5650,Z2220,Z2220⟩,⟨(R u121 Z2958 121),(R (R Z6328 u16 16) u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z493,(R Z4416 u93 93),Z7258,Z493⟩,⟨Z1725,(R (R Z5161 u84 84) u117 117),Z1725,Z1725⟩,⟨Z2319,(R Z5739 u117 117),Z2319,Z2319⟩,⟨Z3328,Z6628,Z3328,Z3328⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z4628 u109 109),(R (R Z7458 u16 16) u80 80),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1835,Z5274,Z1835,Z1835⟩,⟨Z2566,(R Z5825 u109 109),Z2566,Z2566⟩,⟨Z3618,(R (R Z6782 u16 16) u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,Z6923,(R u1 Z37 1)⟩,⟨(R u71 Z1163 71),Z4991,(R (R Z7739 u28 28) u116 116),(R u71 Z1163 71)⟩,⟨Z2055,(R (R (R Z5520 u63 63) u93 93) u127 127),Z2055,Z2055⟩,⟨(R Z2850 u63 63),Z6120,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4188 u63 63) u84 84) u127 127),Z7098,(R u71 Z320 71)⟩,⟨(R u62 Z1520 62),(R (R Z5095 u84 84) u91 91),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2240,Z5666,Z2240,Z2240⟩,⟨(R u57 Z3034 57),Z6436,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R (R u12 Z569 12) u16 16) u28 28),Z4475,(R (R Z7298 u16 16) u80 80),(R (R (R u12 Z569 12) u16 16) u28 28)⟩,⟨Z1754,(R Z5181 u84 84),Z1754,Z1754⟩,⟨(R u126 Z2391 126),(R Z5757 u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3388,Z6692,Z3388,Z3388⟩⟩,⟨⟨Z917,Z4686,(R (R (R Z7482 u16 16) u80 80) u104 104),Z917⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5303 u117 117),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2630,(R (R Z5851 u63 63) u127 127),Z2630,Z2630⟩,⟨Z3670,Z6817,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3879,Z6965,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1206,(R Z5013 u109 109),Z7769,Z1206⟩,⟨Z2145,(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),Z2145,Z2145⟩,⟨Z2888,Z6200,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z340 7),(R Z4324 u91 91),Z7167,(R u7 Z340 7)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5116 u84 84),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2256,Z5696,Z2256,Z2256⟩,⟨(R (R Z3121 u116 116) u122 122),Z6500,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z652,Z4532,(R Z7359 u28 28),Z652⟩,⟨Z1790,(R Z5219 u91 91),Z1790,Z1790⟩,⟨(R (R Z2448 u109 109) u127 127),Z5777,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3498,(R Z6729 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R (R Z994 u18 18) u28 28),Z4724,(R Z7588 u28 28),(R (R Z994 u18 18) u28 28)⟩,⟨Z1924,(R (R Z5429 u91 91) u93 93),Z1924,Z1924⟩,⟨Z2669,(R (R Z5868 u63 63) u127 127),Z2669,Z2669⟩,⟨Z3716,(R (R Z6843 u28 28) u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4090 u109 109),(R (R Z6996 u28 28) u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5036,(R Z7798 u104 104),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2186 u122 122),Z5595,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R Z2930 u104 104) u116 116),Z6268,(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4364 u91 91),(R (R Z7199 u16 16) u80 80),(R u65 Z428 65)⟩,⟨(R u1 Z1674 1),(R (R Z5140 u84 84) u109 109),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2285,(R Z5713 u117 117),Z2285,Z2285⟩,⟨(R u126 Z3201 126),(R Z6548 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4586 u63 63) u127 127),(R (R Z7435 u16 16) u80 80),(R u7 Z720 7)⟩,⟨Z1819,(R Z5254 u117 117),Z1819,Z1819⟩,⟨(R Z2503 u80 80),Z5800,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3572,Z6755,Z3572,Z3572⟩⟩,⟨⟨Z1084,(R Z4919 u84 84),(R Z7626 u104 104),Z1084⟩,⟨(R Z1972 u104 104),(R Z5462 u91 91),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2685,Z5968,Z2685,Z2685⟩,⟨Z3760,(R Z6861 u116 116),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3775,(R Z6867 u116 116),(R u1 Z5 1)⟩,⟨(R Z1099 u18 18),Z4925,(R Z7632 u116 116),(R Z1099 u18 18)⟩,⟨Z1977,(R (R (R Z5472 u63 63) u91 91) u127 127),Z1977,Z1977⟩,⟨Z2735,Z5984,Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4108 u117 117),Z7023,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5044,(R Z7813 u116 116),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2196,Z5610,Z2196,Z2196⟩,⟨(R u57 Z2941 57),(R Z6288 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u12 Z444 12),(R Z4376 u93 93),Z7224,(R u12 Z444 12)⟩,⟨(R u65 Z1695 65),(R Z5146 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2293 u76 76),Z5719,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u126 Z3302 126),Z6580,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4594,(R (R Z7443 u16 16) u80 80),(R u71 Z745 71)⟩,⟨Z1824,(R Z5260 u109 109),Z1824,Z1824⟩,⟨(R u57 Z2509 57),(R (R Z5806 u63 63) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3591,Z6761,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3825,(R (R Z6902 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R u7 Z1135 7),(R Z4973 u93 93),Z7704,(R u7 Z1135 7)⟩,⟨(R u71 Z2023 71),(R Z5500 u91 91),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2792 62),Z6055,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z294,(R Z4154 u84 84),(R (R Z7071 u16 16) u80 80),Z294⟩,⟨Z1461,(R Z5064 u84 84),(R (R Z7848 u104 104) u116 116),Z1461⟩,⟨Z2225,(R Z5655 u109 109),Z2225,Z2225⟩,⟨(R u121 Z2963 121),(R (R Z6340 u16 16) u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z519,(R Z4440 u109 109),(R Z7270 u116 116),Z519⟩,⟨Z1739,(R (R Z5169 u84 84) u109 109),Z1739,Z1739⟩,⟨(R u62 Z2356 62),Z5744,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3341,(R Z6648 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4646 u63 63) u109 109) u127 127),(R (R Z7465 u16 16) u80 80),(R u65 Z853 65)⟩,⟨Z1842,(R (R Z5288 u109 109) u117 117),Z1842,Z1842⟩,⟨(R Z2585 u18 18),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R Z2585 u18 18),(R Z2585 u18 18)⟩,⟨Z3642,(R (R Z6789 u16 16) u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3862,(R (R (R Z6936 u16 16) u28 28) u80 80),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u71 Z1172 71),Z4997,(R (R Z7749 u28 28) u104 104),(R u71 Z1172 71)⟩,⟨(R u57 Z2091 57),(R (R Z5528 u93 93) u117 117),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6144,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4224 u109 109),Z7124,(R u71 Z326 71)⟩,⟨(R Z1577 u63 63),(R (R Z5100 u84 84) u91 91),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2245,(R Z5676 u117 117),Z2245,Z2245⟩,⟨Z3071,(R Z6456 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z609,Z4488,(R (R Z7304 u16 16) u80 80),Z609⟩,⟨Z1759,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1759,Z1759⟩,⟨Z2402,(R Z5766 u109 109),Z2402,Z2402⟩,⟨Z3432,Z6714,Z3432,Z3432⟩⟩,⟨⟨Z942,(R Z4696 u117 117),(R (R (R Z7488 u16 16) u80 80) u116 116),Z942⟩,⟨Z1893,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1893,Z1893⟩,⟨Z2656,(R (R Z5856 u63 63) u127 127),Z2656,Z2656⟩,⟨Z3677,Z6823,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z141,(R Z4062 u91 91),Z6975,Z141⟩,⟨Z1223,Z5019,Z7778,Z1223⟩,⟨Z2161,(R Z5578 u93 93),Z2161,Z2161⟩,⟨(R Z2900 u64 64),Z6224,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4334 u91 91),Z7175,(R u71 Z366 71)⟩,⟨Z1639,(R Z5127 u84 84),Z1639,Z1639⟩,⟨(R u12 Z2261 12),(R (R Z5701 u63 63) u127 127),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6516 u104 104),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z678 u16 16),Z4554,(R (R Z7390 u104 104) u116 116),(R Z678 u16 16)⟩,⟨Z1797,(R Z5229 u93 93),Z1797,Z1797⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z5784 u117 117),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3515,Z6741,Z3515,Z3515⟩⟩,⟨⟨Z1041,(R (R Z4731 u63 63) u127 127),(R Z7596 u28 28),Z1041⟩,⟨Z1945,(R (R (R Z5442 u63 63) u91 91) u127 127),Z1945,Z1945⟩,⟨Z2674,Z5886,Z2674,Z2674⟩,⟨Z3733,Z6849,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3782,(R Z6874 u104 104),(R u1 Z13 1)⟩,⟨(R u82 Z1103 82),(R Z4933 u117 117),(R Z7648 u28 28),(R u82 Z1103 82)⟩,⟨(R u7 Z1987 7),(R (R Z5482 u91 91) u109 109),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2743,Z6000,Z2743,Z2743⟩⟩,⟨⟨Z259,Z4116,Z7031,Z259⟩,⟨(R Z1362 u28 28),Z5049,(R Z7824 u104 104),(R Z1362 u28 28)⟩,⟨Z2207,(R (R Z5624 u63 63) u127 127),Z2207,Z2207⟩,⟨(R u57 Z2946 57),(R (R Z6305 u16 16) u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z473,(R Z4388 u93 93),(R Z7248 u28 28),Z473⟩,⟨(R u65 Z1703 65),(R Z5151 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2304,(R Z5730 u109 109),Z2304,Z2304⟩,⟨(R u126 Z3306 126),(R Z6595 u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z751 71),Z4604,(R (R (R Z7449 u16 16) u28 28) u80 80),(R u71 Z751 71)⟩,⟨Z1828,Z5265,Z1828,Z1828⟩,⟨(R u121 Z2541 121),(R (R (R Z5813 u63 63) u117 117) u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3609,Z6770,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3829,(R Z6912 u104 104),(R u65 Z30 65)⟩,⟨(R u7 Z1143 7),Z4979,(R Z7728 u116 116),(R u7 Z1143 7)⟩,⟨Z2043,(R Z5506 u91 91),Z2043,Z2043⟩,⟨(R u126 Z2815 126),Z6080,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z298,(R Z4171 u84 84),(R (R Z7076 u16 16) u80 80),Z298⟩,⟨Z1471,(R (R (R Z5072 u63 63) u84 84) u127 127),Z1471,Z1471⟩,⟨Z2233,(R Z5659 u117 117),Z2233,Z2233⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6408,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),Z4464,(R (R Z7285 u104 104) u116 116),(R (R Z543 u76 76) u91 91)⟩,⟨Z1744,(R Z5173 u84 84),Z1744,Z1744⟩,⟨(R u62 Z2364 62),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3372,Z6664,Z3372,Z3372⟩⟩,⟨⟨(R u82 Z897 82),(R (R Z4669 u63 63) u127 127),(R (R Z7470 u16 16) u80 80),(R u82 Z897 82)⟩,⟨Z1848,Z5295,Z1848,Z1848⟩,⟨(R u82 Z2605 82),(R (R Z5842 u63 63) u127 127),(R u82 Z2605 82),(R u82 Z2605 82)⟩,⟨Z3649,(R Z6808 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R (R Z6940 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z1182,Z5002,(R (R Z7757 u28 28) u116 116),Z1182⟩,⟨(R u121 Z2117 121),(R Z5544 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6168,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z330 71),Z4248,(R Z7143 u116 116),(R u71 Z330 71)⟩,⟨(R (R (R Z1601 u91 91) u93 93) u127 127),(R (R Z5105 u84 84) u93 93),(R (R (R Z1601 u91 91) u93 93) u127 127),(R (R (R Z1601 u91 91) u93 93) u127 127)⟩,⟨(R u12 Z2249 12),(R Z5685 u109 109),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6472,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z623,Z4496,Z7325,Z623⟩,⟨Z1763,(R Z5190 u84 84),Z1763,Z1763⟩,⟨Z2412,(R Z5770 u117 117),Z2412,Z2412⟩,⟨Z3443,Z6720,Z3443,Z3443⟩⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R (R Z4707 u63 63) u127 127),Z7575,(R (R Z967 u84 84) u91 91)⟩,⟨Z1898,(R (R Z5419 u91 91) u93 93),Z1898,Z1898⟩,⟨(R Z2661 u116 116),Z5860,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3696,Z6830,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z164,Z4074,Z6984,Z164⟩,⟨(R Z1230 u84 84),Z5027,(R (R Z7789 u104 104) u116 116),(R Z1230 u84 84)⟩,⟨Z2171,(R (R (R Z5586 u63 63) u93 93) u127 127),Z2171,Z2171⟩,⟨Z2908,Z6244,Z2908,Z2908⟩⟩,⟨⟨(R u1 Z398 1),(R Z4344 u91 91),(R (R Z7189 u16 16) u80 80),(R u1 Z398 1)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5132 u84 84),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2271,Z5705,Z2271,Z2271⟩,⟨(R u62 Z3191 62),Z6524,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4564,(R (R (R Z7413 u16 16) u28 28) u80 80),(R (R Z701 u80 80) u94 94)⟩,⟨Z1808,Z5235,Z1808,Z1808⟩,⟨(R Z2475 u64 64),(R (R Z5788 u63 63) u127 127),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3528,Z6745,Z3528,Z3528⟩⟩,⟨⟨(R Z1072 u117 117),(R Z4909 u84 84),Z7602,(R Z1072 u117 117)⟩,⟨Z1950,(R (R Z5446 u91 91) u109 109),Z1950,Z1950⟩,⟨Z2678,Z5910,Z2678,Z2678⟩,⟨Z3739,Z6853,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3789,(R Z6879 u116 116),(R u1 Z18 1)⟩,⟨Z1112,(R Z4954 u91 91),(R Z7683 u116 116),Z1112⟩,⟨(R u7 Z1995 7),(R Z5489 u91 91),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2777 62),Z6016,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z267,(R Z4124 u84 84),Z7040,Z267⟩,⟨(R Z1366 u28 28),Z5054,(R Z7828 u116 116),(R Z1366 u28 28)⟩,⟨Z2216,(R Z5643 u117 117),Z2216,Z2216⟩,⟨(R u121 Z2955 121),(R (R Z6313 u16 16) u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4408 u93 93) u117 117),(R Z7253 u28 28),(R u90 Z485 90)⟩,⟨Z1713,(R (R (R Z5156 u63 63) u84 84) u127 127),Z1713,Z1713⟩,⟨Z2313,Z5735,Z2313,Z2313⟩,⟨Z3322,(R Z6612 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4619 u63 63) u127 127),(R (R Z7453 u16 16) u80 80),(R u1 Z825 1)⟩,⟨Z1832,Z5270,Z1832,Z1832⟩,⟨(R Z2556 u117 117),(R Z5817 u109 109),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3615,Z6776,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3837,Z6920,(R u65 Z34 65)⟩,⟨(R u7 Z1149 7),Z4988,(R (R Z7736 u28 28) u104 104),(R u7 Z1149 7)⟩,⟨Z2052,(R Z5515 u93 93),Z2052,Z2052⟩,⟨Z2825,Z6100,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z317 7),(R Z4184 u84 84),(R (R (R Z7080 u16 16) u80 80) u116 116),(R u7 Z317 7)⟩,⟨(R u62 Z1510 62),(R (R Z5092 u84 84) u91 91),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2237,Z5663,Z2237,Z2237⟩,⟨(R u57 Z3022 57),Z6424,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u12 Z550 12),Z4471,(R (R Z7294 u16 16) u80 80),(R u12 Z550 12)⟩,⟨Z1751,(R (R (R Z5177 u63 63) u84 84) u127 127),Z1751,Z1751⟩,⟨(R u126 Z2386 126),(R Z5753 u109 109),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3384,(R Z6680 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u82 Z909 82),Z4676,(R (R (R Z7477 u16 16) u80 80) u116 116),(R u82 Z909 82)⟩,⟨(R Z1866 u104 104),Z5300,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2620,(R Z5847 u117 117),Z2620,Z2620⟩,⟨Z3658,Z6814,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3876,Z6960,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1200,Z5009,(R (R Z7764 u28 28) u116 116),Z1200⟩,⟨(R Z2131 u109 109),(R (R Z5561 u93 93) u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z2882,Z6188,Z2882,Z2882⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4313 u91 91) u93 93),(R Z7156 u116 116),(R u7 Z335 7)⟩,⟨(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R Z5113 u84 84) u93 93),(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R (R Z1605 u91 91) u93 93) u127 127)⟩,⟨Z2253,Z5693,Z2253,Z2253⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z6488 u116 116),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z4516,(R Z7338 u104 104),(R (R Z649 u93 93) u109 109)⟩,⟨Z1787,(R Z5210 u91 91),Z1787,Z1787⟩,⟨(R Z2427 u63 63),Z5774,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3454,Z6725,Z3454,Z3454⟩⟩,⟨⟨Z980,(R (R (R Z4718 u63 63) u117 117) u127 127),Z7584,Z980⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R Z5426 u91 91) u93 93),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2665,(R (R (R Z5865 u63 63) u117 117) u127 127),Z2665,Z2665⟩,⟨Z3712,(R Z6839 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4084,Z6991,(R (R Z191 u76 76) u84 84)⟩,⟨Z1235,(R (R Z5032 u109 109) u117 117),Z7793,Z1235⟩,⟨Z2180,Z5591,Z2180,Z2180⟩,⟨(R (R Z2927 u104 104) u116 116),(R Z6256 u28 28),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4359 u91 91),(R (R Z7196 u16 16) u80 80),(R u65 Z422 65)⟩,⟨(R u1 Z1663 1),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2279,(R Z5709 u109 109),Z2279,Z2279⟩,⟨(R u126 Z3195 126),(R Z6533 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z705,Z4578,(R (R Z7428 u16 16) u80 80),Z705⟩,⟨Z1816,Z5248,Z1816,Z1816⟩,⟨Z2481,(R (R (R Z5795 u63 63) u109 109) u127 127),Z2481,Z2481⟩,⟨Z3547,Z6752,Z3547,Z3547⟩⟩,⟨⟨Z1076,(R Z4915 u84 84),(R Z7621 u116 116),Z1076⟩,⟨Z1968,(R Z5452 u91 91),Z1968,Z1968⟩,⟨Z2682,Z5956,Z2682,Z2682⟩,⟨Z3756,Z6857,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3806,(R (R Z6886 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R u82 Z1121 82),(R Z4966 u93 93),(R (R Z7695 u28 28) u116 116),(R u82 Z1121 82)⟩,⟨(R u71 Z2018 71),(R (R Z5495 u91 91) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2786 62),Z6036,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z287,(R Z4140 u84 84),(R Z7051 u116 116),Z287⟩,⟨Z1450,(R (R Z5059 u84 84) u93 93),(R Z7842 u116 116),Z1450⟩,⟨Z2221,(R (R Z5651 u63 63) u127 127),Z2221,Z2221⟩,⟨(R u121 Z2959 121),(R (R (R Z6329 u16 16) u80 80) u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u12 Z496 12),(R (R (R Z4418 u63 63) u93 93) u127 127),Z7261,(R u12 Z496 12)⟩,⟨Z1726,(R Z5162 u84 84),Z1726,Z1726⟩,⟨Z2320,Z5740,Z2320,Z2320⟩,⟨Z3333,Z6632,Z3333,Z3333⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R Z4631 u109 109),(R (R (R Z7459 u16 16) u80 80) u116 116),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1836,Z5275,Z1836,Z1836⟩,⟨Z2572,(R (R (R Z5827 u63 63) u109 109) u127 127),Z2572,Z2572⟩,⟨Z3619,(R (R (R Z6783 u16 16) u28 28) u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3858,Z6924,(R u1 Z39 1)⟩,⟨(R u71 Z1165 71),Z4992,(R Z7742 u28 28),(R u71 Z1165 71)⟩,⟨Z2056,(R Z5521 u93 93),Z2056,Z2056⟩,⟨(R Z2851 u63 63),Z6124,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4200 u93 93),Z7103,(R u71 Z321 71)⟩,⟨Z1553,(R (R Z5096 u84 84) u91 91),Z1553,Z1553⟩,⟨Z2241,(R Z5668 u117 117),Z2241,Z2241⟩,⟨(R u121 Z3046 121),Z6440,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z4478,(R (R Z7299 u16 16) u80 80),(R (R u12 Z570 12) u28 28)⟩,⟨Z1755,(R (R (R Z5182 u63 63) u84 84) u127 127),Z1755,Z1755⟩,⟨(R u126 Z2393 126),Z5758,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3390,Z6700,Z3390,Z3390⟩⟩,⟨⟨Z922,Z4688,(R (R Z7483 u16 16) u80 80),Z922⟩,⟨Z1871,Z5304,Z1871,Z1871⟩,⟨Z2632,(R (R Z5852 u63 63) u127 127),Z2632,Z2632⟩,⟨Z3671,Z6818,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3881,(R Z6969 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1207,Z5014,(R Z7771 u104 104),Z1207⟩,⟨Z2147,(R (R (R Z5571 u63 63) u93 93) u127 127),Z2147,Z2147⟩,⟨Z2890,Z6204,Z2890,Z2890⟩⟩,⟨⟨(R u7 Z341 7),(R Z4327 u91 91),(R Z7168 u116 116),(R u7 Z341 7)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5117 u84 84),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u12 Z2257 12),(R (R Z5697 u63 63) u127 127),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R (R Z3123 u116 116) u122 122),Z6504,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨Z657,(R Z4540 u117 117),(R (R Z7360 u28 28) u116 116),Z657⟩,⟨Z1791,(R Z5220 u91 91),Z1791,Z1791⟩,⟨(R Z2449 u109 109),(R (R Z5778 u63 63) u127 127),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3501,(R (R Z6733 u16 16) u80 80),Z3501,Z3501⟩⟩,⟨⟨(R (R Z996 u18 18) u28 28),(R (R Z4726 u63 63) u127 127),(R Z7590 u28 28),(R (R Z996 u18 18) u28 28)⟩,⟨Z1925,(R (R (R (R Z5430 u63 63) u91 91) u93 93) u127 127),Z1925,Z1925⟩,⟨Z2670,(R Z5869 u117 117),Z2670,Z2670⟩,⟨Z3718,(R Z6844 u28 28),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4092 u109 109),(R Z6997 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z5038 u117 117),Z7799,(R u90 (R u82 Z1316 82) 90)⟩,⟨(R Z2187 u122 122),(R (R Z5597 u63 63) u127 127),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z2937 57),Z6272,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4366 u63 63) u91 91) u127 127),(R (R (R Z7200 u16 16) u80 80) u116 116),(R u65 Z430 65)⟩,⟨(R u1 Z1675 1),(R Z5141 u84 84),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2289,Z5714,Z2289,Z2289⟩,⟨(R u126 Z3202 126),(R (R Z6552 u28 28) u104 104),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4587 u63 63) u127 127),(R (R Z7437 u16 16) u80 80),(R u7 Z722 7)⟩,⟨Z1820,Z5255,Z1820,Z1820⟩,⟨(R (R Z2504 u80 80) u104 104),(R (R Z5801 u63 63) u127 127),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3574,Z6757,Z3574,Z3574⟩⟩,⟨⟨Z1086,(R (R (R Z4920 u63 63) u84 84) u127 127),Z7627,Z1086⟩,⟨(R Z1973 u104 104),(R (R (R Z5463 u63 63) u91 91) u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2686,(R (R Z5969 u16 16) u80 80),Z2686,Z2686⟩,⟨Z3761,Z6863,Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3776,Z6868,(R u1 Z6 1)⟩,⟨Z1100,Z4926,(R Z7633 u28 28),Z1100⟩,⟨(R u7 Z1981 7),(R (R Z5473 u91 91) u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2738,Z5988,Z2738,Z2738⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4110,(R Z7025 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1352,(R (R Z5046 u63 63) u127 127),(R Z7821 u116 116),Z1352⟩,⟨Z2198,Z5615,Z2198,Z2198⟩,⟨(R u57 Z2942 57),Z6292,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4380 u93 93),Z7232,(R u12 Z453 12)⟩,⟨(R u65 Z1698 65),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2294 u76 76),(R (R Z5724 u63 63) u127 127),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u126 Z3303 126),(R Z6584 u104 104),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z746 71),Z4598,(R (R (R Z7444 u16 16) u28 28) u80 80),(R u71 Z746 71)⟩,⟨Z1825,Z5261,Z1825,Z1825⟩,⟨(R u57 Z2512 57),Z5808,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3594,(R Z6762 u116 116),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3826,(R Z6907 u28 28),(R u65 Z27 65)⟩,⟨(R u7 Z1137 7),(R (R Z4975 u93 93) u117 117),Z7717,(R u7 Z1137 7)⟩,⟨(R Z2024 u104 104),(R (R (R Z5502 u63 63) u91 91) u127 127),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 Z2809 126),Z6056,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z295,(R (R Z4160 u84 84) u109 109),(R (R (R Z7072 u16 16) u28 28) u80 80),Z295⟩,⟨Z1464,(R Z5067 u84 84),(R Z7849 u116 116),Z1464⟩,⟨Z2226,Z5656,Z2226,Z2226⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R (R Z6344 u16 16) u80 80) u116 116),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z532,Z4448,(R Z7278 u104 104),Z532⟩,⟨Z1740,(R (R Z5170 u84 84) u109 109),Z1740,Z1740⟩,⟨(R u62 Z2358 62),(R (R Z5746 u63 63) u127 127),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3351,Z6652,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4647 u63 63) u109 109) u127 127),(R (R (R Z7466 u16 16) u80 80) u116 116),(R u65 Z854 65)⟩,⟨Z1843,(R (R (R Z5291 u63 63) u109 109) u127 127),Z1843,Z1843⟩,⟨(R Z2586 u18 18),(R (R (R Z5836 u63 63) u109 109) u127 127),(R Z2586 u18 18),(R Z2586 u18 18)⟩,⟨Z3644,(R (R Z6790 u16 16) u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3863,(R (R Z6937 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R u71 Z1174 71),Z4999,(R (R Z7752 u28 28) u116 116),(R u71 Z1174 71)⟩,⟨(R u57 Z2093 57),(R (R (R Z5531 u63 63) u93 93) u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z2874 u117 117),Z6148,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 Z327 71),Z4232,(R Z7126 u116 116),(R u71 Z327 71)⟩,⟨(R Z1578 u63 63),(R (R (R (R Z5101 u63 63) u84 84) u91 91) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u12 Z2246 12),Z5678,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z3092 u64 64),Z6460,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z615,Z4490,Z7320,Z615⟩,⟨Z1760,(R (R Z5187 u84 84) u117 117),Z1760,Z1760⟩,⟨Z2403,(R (R (R Z5767 u63 63) u109 109) u127 127),Z2403,Z2403⟩,⟨Z3437,Z6715,Z3437,Z3437⟩⟩,⟨⟨Z943,Z4700,(R Z7568 u28 28),Z943⟩,⟨Z1894,Z5310,Z1894,Z1894⟩,⟨Z2657,(R Z5857 u117 117),Z2657,Z2657⟩,⟨Z3689,Z6825,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z4064 u91 91),Z6976,(R u12 Z155 12)⟩,⟨Z1224,(R (R Z5020 u63 63) u127 127),Z7779,Z1224⟩,⟨Z2162,(R (R (R Z5580 u63 63) u93 93) u127 127),Z2162,Z2162⟩,⟨(R Z2902 u64 64),(R Z6228 u116 116),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z4338 u91 91) u109 109),(R Z7178 u28 28),(R (R Z386 u80 80) u104 104)⟩,⟨Z1650,(R Z5128 u84 84),Z1650,Z1650⟩,⟨(R u12 Z2262 12),(R Z5702 u117 117),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u62 Z3181 62),Z6517,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z683,Z4556,(R Z7391 u104 104),Z683⟩,⟨Z1799,(R (R Z5231 u93 93) u117 117),Z1799,Z1799⟩,⟨Z2454,(R (R (R Z5785 u63 63) u117 117) u127 127),Z2454,Z2454⟩,⟨Z3517,Z6742,Z3517,Z3517⟩⟩,⟨⟨Z1044,(R (R Z4732 u63 63) u127 127),Z7598,Z1044⟩,⟨Z1946,(R Z5443 u91 91),Z1946,Z1946⟩,⟨Z2675,Z5890,Z2675,Z2675⟩,⟨Z3735,Z6850,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3783,(R Z6875 u104 104),(R u1 Z15 1)⟩,⟨Z1105,Z4935,(R (R Z7650 u28 28) u116 116),Z1105⟩,⟨(R u7 Z1990 7),(R (R Z5483 u91 91) u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2744,Z6004,Z2744,Z2744⟩⟩,⟨⟨Z262,(R (R Z4118 u63 63) u127 127),Z7033,Z262⟩,⟨(R Z1363 u28 28),(R (R Z5050 u63 63) u127 127),(R (R Z7825 u104 104) u116 116),(R Z1363 u28 28)⟩,⟨Z2210,(R (R (R Z5631 u63 63) u109 109) u127 127),Z2210,Z2210⟩,⟨(R u57 Z2947 57),(R (R Z6307 u16 16) u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4390 u93 93) u109 109),(R Z7249 u28 28),(R u90 Z476 90)⟩,⟨(R u65 Z1704 65),(R Z5152 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2306,(R (R (R Z5731 u63 63) u109 109) u127 127),Z2306,Z2306⟩,⟨Z3317,(R Z6596 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R Z754 u80 80),Z4612,(R (R (R Z7450 u16 16) u28 28) u80 80),(R Z754 u80 80)⟩,⟨Z1829,Z5266,Z1829,Z1829⟩,⟨(R u121 Z2542 121),Z5814,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3610,Z6772,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R Z6915 u116 116),(R u65 Z31 65)⟩,⟨(R u7 Z1145 7),Z4984,Z7729,(R u7 Z1145 7)⟩,⟨Z2044,(R (R (R Z5507 u63 63) u91 91) u127 127),Z2044,Z2044⟩,⟨(R u126 Z2816 126),(R Z6084 u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4172 u84 84),(R (R (R Z7077 u16 16) u80 80) u104 104),(R u7 Z304 7)⟩,⟨Z1472,(R (R (R Z5088 u84 84) u91 91) u93 93),Z1472,Z1472⟩,⟨Z2234,Z5660,Z2234,Z2234⟩,⟨Z3018,(R Z6412 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R (R Z4466 u63 63) u127 127),Z7287,(R (R Z544 u76 76) u91 91)⟩,⟨Z1746,(R (R Z5174 u84 84) u117 117),Z1746,Z1746⟩,⟨(R u62 Z2365 62),Z5750,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3373,(R Z6668 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R (R Z4670 u63 63) u127 127),(R (R Z7471 u16 16) u80 80),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1853,Z5296,Z1853,Z1853⟩,⟨(R (R Z2607 u116 116) u122 122),Z5844,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3651,Z6809,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3873,(R (R Z6942 u16 16) u80 80),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1193,Z5005,(R (R Z7759 u28 28) u104 104),Z1193⟩,⟨(R u121 Z2119 121),(R Z5549 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2878,Z6172,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4250 u63 63) u127 127),Z7146,(R u71 Z331 71)⟩,⟨(R (R (R Z1602 u91 91) u93 93) u127 127),(R (R (R Z5107 u84 84) u93 93) u109 109),(R (R (R Z1602 u91 91) u93 93) u127 127),(R (R (R Z1602 u91 91) u93 93) u127 127)⟩,⟨Z2250,(R (R (R Z5686 u63 63) u109 109) u127 127),Z2250,Z2250⟩,⟨Z3104,(R Z6476 u104 104),Z3104,Z3104⟩⟩,⟨⟨Z625,(R Z4500 u117 117),Z7326,Z625⟩,⟨Z1764,(R (R (R Z5191 u63 63) u84 84) u127 127),Z1764,Z1764⟩,⟨Z2414,Z5771,Z2414,Z2414⟩,⟨Z3445,Z6722,Z3445,Z3445⟩⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R (R Z4708 u63 63) u127 127),(R Z7576 u116 116),(R (R Z968 u84 84) u91 91)⟩,⟨(R (R Z1918 u109 109) u117 117),(R (R Z5420 u91 91) u93 93),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R Z2662 u116 116),(R (R Z5861 u63 63) u127 127),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3707,Z6835,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4076,Z6985,(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1231 u84 84),(R (R Z5028 u63 63) u127 127),(R Z7790 u104 104),(R Z1231 u84 84)⟩,⟨Z2173,Z5587,Z2173,Z2173⟩,⟨Z2913,Z6245,Z2913,Z2913⟩⟩,⟨⟨(R u65 Z415 65),(R Z4348 u91 91),(R (R Z7191 u16 16) u80 80),(R u65 Z415 65)⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z5133 u84 84),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2273,(R (R Z5706 u63 63) u127 127),Z2273,Z2273⟩,⟨(R u62 Z3192 62),(R Z6528 u116 116),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4566,(R (R Z7414 u16 16) u80 80),(R (R Z702 u80 80) u94 94)⟩,⟨Z1813,Z5245,Z1813,Z1813⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z5789 u109 109),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3531,(R Z6746 u116 116),Z3531,Z3531⟩⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R Z4910 u84 84),(R Z7603 u116 116),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1955,(R Z5448 u91 91),Z1955,Z1955⟩,⟨Z2679,Z5918,Z2679,Z2679⟩,⟨Z3750,(R Z6854 u116 116),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3801,(R Z6881 u116 116),(R u65 Z19 65)⟩,⟨(R u82 Z1114 82),(R Z4960 u91 91),(R Z7687 u116 116),(R u82 Z1114 82)⟩,⟨(R u7 Z1996 7),(R Z5492 u91 91),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2780 62),Z6020,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z269,(R (R Z4130 u84 84) u91 91),Z7042,Z269⟩,⟨(R u90 Z1433 90),(R (R Z5055 u63 63) u127 127),(R Z7830 u116 116),(R u90 Z1433 90)⟩,⟨Z2217,(R (R Z5646 u63 63) u127 127),Z2217,Z2217⟩,⟨(R u121 Z2956 121),(R (R Z6316 u16 16) u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4411 u93 93),(R (R Z7255 u28 28) u116 116),(R u90 Z486 90)⟩,⟨Z1723,(R Z5158 u84 84),Z1723,Z1723⟩,⟨Z2316,Z5736,Z2316,Z2316⟩,⟨Z3323,Z6616,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4620 u63 63) u127 127),(R (R (R Z7456 u16 16) u80 80) u104 104),(R u1 Z827 1)⟩,⟨Z1833,Z5271,Z1833,Z1833⟩,⟨Z2560,(R Z5821 u109 109),Z2560,Z2560⟩,⟨Z3616,(R (R Z6780 u16 16) u80 80),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z35,Z3840,Z6921,Z35⟩,⟨(R u71 Z1158 71),Z4989,(R Z7737 u28 28),(R u71 Z1158 71)⟩,⟨Z2053,(R (R Z5517 u93 93) u117 117),Z2053,Z2053⟩,⟨Z2826,Z6104,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4186 u63 63) u84 84) u127 127),(R (R Z7081 u16 16) u80 80),(R u71 Z318 71)⟩,⟨(R u62 Z1515 62),(R (R Z5093 u84 84) u91 91),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2238,(R Z5664 u109 109),Z2238,Z2238⟩,⟨(R u57 Z3032 57),Z6428,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u12 Z555 12),Z4472,(R (R Z7295 u16 16) u80 80),(R u12 Z555 12)⟩,⟨Z1752,(R Z5178 u84 84),Z1752,Z1752⟩,⟨(R u126 Z2388 126),Z5754,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3385,(R (R Z6684 u104 104) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R Z4680 u117 117),(R (R (R Z7479 u16 16) u80 80) u104 104),(R u90 (R u82 Z910 82) 90)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5301,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2623,(R (R (R Z5849 u63 63) u117 117) u127 127),Z2623,Z2623⟩,⟨Z3663,Z6815,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3877,(R Z6961 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1203,Z5010,(R Z7767 u28 28),Z1203⟩,⟨Z2136,(R (R (R Z5562 u93 93) u109 109) u117 117),Z2136,Z2136⟩,⟨Z2884,Z6191,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4316 u91 91) u93 93),(R Z7158 u104 104),(R u7 Z337 7)⟩,⟨Z1606,(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),Z1606,Z1606⟩,⟨Z2254,(R Z5694 u117 117),Z2254,Z2254⟩,⟨(R (R Z3119 u116 116) u122 122),Z6492,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4524 u109 109),(R Z7348 u104 104),(R (R Z650 u93 93) u109 109)⟩,⟨Z1788,(R Z5216 u91 91),Z1788,Z1788⟩,⟨Z2432,(R Z5775 u117 117),Z2432,Z2432⟩,⟨Z3456,(R Z6726 u104 104),Z3456,Z3456⟩⟩,⟨⟨Z989,(R (R (R Z4719 u63 63) u117 117) u127 127),Z7585,Z989⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R (R Z5427 u91 91) u93 93) u117 117),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2667,Z5866,Z2667,Z2667⟩,⟨Z3713,(R Z6840 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4086,(R Z6993 u28 28),(R (R Z193 u76 76) u84 84)⟩,⟨(R u57 Z1248 57),(R Z5034 u109 109),(R Z7794 u116 116),(R u57 Z1248 57)⟩,⟨(R Z2183 u122 122),Z5592,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R Z2928 u104 104),Z6260,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4360 u91 91),(R (R (R Z7197 u16 16) u80 80) u104 104),(R u65 Z424 65)⟩,⟨(R u1 Z1669 1),(R Z5138 u84 84),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2280,Z5710,Z2280,Z2280⟩,⟨(R u126 Z3197 126),(R Z6536 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4580,(R (R Z7433 u16 16) u80 80),(R u7 Z716 7)⟩,⟨Z1817,Z5252,Z1817,Z1817⟩,⟨(R Z2501 u104 104),Z5796,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3550,Z6753,Z3550,Z3550⟩⟩,⟨⟨Z1078,(R Z4916 u84 84),Z7622,Z1078⟩,⟨Z1969,(R (R (R Z5453 u63 63) u91 91) u127 127),Z1969,Z1969⟩,⟨Z2683,Z5960,Z2683,Z2683⟩,⟨Z3758,(R Z6858 u104 104),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3820,Z6893,(R u65 Z23 65)⟩,⟨(R Z1126 u94 94),(R Z4967 u93 93),(R Z7696 u28 28),(R Z1126 u94 94)⟩,⟨(R u71 Z2019 71),(R Z5496 u91 91),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z2787 62),Z6040,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z288,(R Z4142 u84 84),(R (R Z7053 u16 16) u80 80),Z288⟩,⟨Z1455,(R Z5060 u84 84),(R Z7843 u104 104),Z1455⟩,⟨Z2222,(R (R Z5652 u63 63) u127 127),Z2222,Z2222⟩,⟨(R u121 Z2960 121),(R (R (R Z6332 u16 16) u80 80) u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u12 Z497 12),(R (R (R Z4419 u63 63) u93 93) u127 127),Z7262,(R u12 Z497 12)⟩,⟨Z1729,(R Z5163 u84 84),Z1729,Z1729⟩,⟨Z2348,Z5741,Z2348,Z2348⟩,⟨Z3335,(R Z6636 u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R Z4636 u109 109) u117 117),(R (R Z7460 u16 16) u80 80),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1837,(R (R Z5276 u63 63) u127 127),Z1837,Z1837⟩,⟨Z2581,(R (R Z5828 u109 109) u117 117),Z2581,Z2581⟩,⟨Z3620,(R (R Z6784 u16 16) u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3859,Z6926,(R u1 Z44 1)⟩,⟨(R u71 Z1167 71),(R Z4994 u109 109),(R (R Z7743 u28 28) u104 104),(R u71 Z1167 71)⟩,⟨Z2083,(R Z5522 u93 93),Z2083,Z2083⟩,⟨Z2857,Z6127,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z322 71),Z4206,(R Z7105 u116 116),(R u71 Z322 71)⟩,⟨Z1554,(R (R Z5097 u84 84) u91 91),Z1554,Z1554⟩,⟨Z2242,Z5670,Z2242,Z2242⟩,⟨(R u121 Z3047 121),(R Z6443 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R (R u12 Z571 12) u16 16) u28 28),(R Z4482 u109 109),(R (R Z7300 u16 16) u80 80),(R (R (R u12 Z571 12) u16 16) u28 28)⟩,⟨Z1756,(R (R Z5183 u84 84) u117 117),Z1756,Z1756⟩,⟨(R u126 Z2394 126),Z5759,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3425,(R Z6704 u116 116),Z3425,Z3425⟩⟩,⟨⟨Z926,(R (R Z4690 u63 63) u127 127),(R (R (R Z7484 u16 16) u80 80) u116 116),Z926⟩,⟨Z1879,(R (R Z5306 u63 63) u127 127),Z1879,Z1879⟩,⟨Z2635,(R Z5853 u117 117),Z2635,Z2635⟩,⟨Z3672,(R Z6819 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3966,Z6970,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1210,Z5015,Z7772,Z1210⟩,⟨Z2157,(R (R Z5573 u93 93) u117 117),Z2157,Z2157⟩,⟨Z2891,Z6208,Z2891,Z2891⟩⟩,⟨⟨(R u7 Z344 7),(R Z4328 u91 91),Z7171,(R u7 Z344 7)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5121 u84 84),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u12 Z2258 12),(R Z5698 u117 117),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3124,Z6508,Z3124,Z3124⟩⟩,⟨⟨Z660,Z4548,Z7367,Z660⟩,⟨Z1793,(R (R (R Z5221 u63 63) u91 91) u127 127),Z1793,Z1793⟩,⟨(R (R Z2450 u109 109) u127 127),Z5780,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3505,Z6735,Z3505,Z3505⟩⟩,⟨⟨Z1023,(R (R Z4727 u63 63) u127 127),(R Z7591 u28 28),Z1023⟩,⟨Z1928,(R Z5431 u91 91),Z1928,Z1928⟩,⟨Z2671,(R (R (R Z5870 u63 63) u117 117) u127 127),Z2671,Z2671⟩,⟨Z3719,(R (R Z6846 u28 28) u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4096,(R (R Z6999 u28 28) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u90 Z1317 90),Z5039,(R Z7801 u116 116),(R u90 Z1317 90)⟩,⟨(R Z2188 u122 122),Z5603,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z2938 57),(R Z6276 u104 104),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4367 u63 63) u91 91) u127 127),(R Z7217 u28 28),(R u65 Z431 65)⟩,⟨(R u65 Z1689 65),(R Z5142 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2290 u76 76),Z5715,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u126 Z3207 126),(R Z6560 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4588 u63 63) u127 127),(R (R (R Z7439 u16 16) u80 80) u104 104),(R u7 Z723 7)⟩,⟨Z1821,Z5256,Z1821,Z1821⟩,⟨(R (R Z2505 u80 80) u104 104),(R Z5803 u117 117),(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨Z3575,Z6758,Z3575,Z3575⟩⟩,⟨⟨Z1090,(R Z4922 u91 91),(R Z7628 u116 116),Z1090⟩,⟨(R Z1974 u104 104),(R Z5468 u91 91),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2723,(R (R Z5971 u16 16) u80 80),Z2723,Z2723⟩,⟨Z3762,(R Z6864 u104 104),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3778,(R Z6869 u104 104),(R u1 Z7 1)⟩,⟨(R Z1101 u18 18),(R Z4929 u109 109),(R Z7646 u28 28),(R Z1101 u18 18)⟩,⟨(R u7 Z1984 7),(R (R Z5477 u91 91) u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2740,(R Z5992 u28 28),Z2740,Z2740⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4112,Z7026,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1358,(R Z5047 u117 117),Z7822,Z1358⟩,⟨Z2200,(R (R Z5616 u63 63) u127 127),Z2200,Z2200⟩,⟨(R u57 Z2943 57),(R (R Z6300 u16 16) u80 80),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u12 Z455 12),(R Z4382 u93 93),Z7235,(R u12 Z455 12)⟩,⟨(R u65 Z1700 65),(R Z5148 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2297,(R Z5725 u109 109),Z2297,Z2297⟩,⟨(R u126 Z3304 126),Z6588,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u71 Z748 71),Z4600,(R (R (R Z7446 u16 16) u28 28) u80 80),(R u71 Z748 71)⟩,⟨Z1826,Z5262,Z1826,Z1826⟩,⟨(R u57 Z2518 57),(R (R Z5810 u63 63) u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3595,(R (R Z6764 u16 16) u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3827,Z6909,(R u65 Z28 65)⟩,⟨(R u7 Z1139 7),(R Z4977 u93 93),(R Z7723 u104 104),(R u7 Z1139 7)⟩,⟨Z2041,(R (R Z5503 u91 91) u117 117),Z2041,Z2041⟩,⟨(R u126 Z2812 126),Z6068,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z296,(R Z4162 u84 84),(R (R Z7073 u16 16) u80 80),Z296⟩,⟨Z1469,(R Z5070 u84 84),Z7850,Z1469⟩,⟨Z2230,Z5657,Z2230,Z2230⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6348 u16 16) u80 80),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4459,(R Z7283 u104 104),(R (R Z540 u76 76) u91 91)⟩,⟨Z1741,(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),Z1741,Z1741⟩,⟨(R u62 Z2360 62),(R Z5747 u117 117),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3352,(R Z6656 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4648 u63 63) u109 109) u127 127),(R (R Z7467 u16 16) u80 80),(R u65 Z856 65)⟩,⟨Z1844,Z5292,Z1844,Z1844⟩,⟨(R u82 Z2593 82),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u82 Z2593 82),(R u82 Z2593 82)⟩,⟨Z3645,(R (R (R Z6791 u16 16) u80 80) u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3864,(R (R Z6938 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R u71 Z1175 71),Z5000,(R Z7753 u28 28),(R u71 Z1175 71)⟩,⟨(R u57 Z2095 57),(R (R Z5534 u93 93) u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6152 u104 104),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4240 u117 117),(R Z7128 u28 28),(R u71 Z328 71)⟩,⟨(R Z1579 u63 63),(R (R Z5102 u84 84) u93 93),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2247,(R (R Z5679 u63 63) u127 127),Z2247,Z2247⟩,⟨(R (R Z3093 u28 28) u64 64),Z6464,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z620,Z4491,(R Z7322 u28 28),Z620⟩,⟨Z1761,(R (R Z5188 u84 84) u117 117),Z1761,Z1761⟩,⟨Z2405,Z5768,Z2405,Z2405⟩,⟨Z3439,(R (R Z6716 u16 16) u80 80),Z3439,Z3439⟩⟩,⟨⟨(R (R Z964 u84 84) u91 91),Z4704,Z7569,(R (R Z964 u84 84) u91 91)⟩,⟨Z1895,(R (R Z5311 u63 63) u127 127),Z1895,Z1895⟩,⟨Z2658,(R Z5858 u117 117),Z2658,Z2658⟩,⟨Z3690,Z6826,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4068 u93 93),(R Z6977 u104 104),(R u12 Z158 12)⟩,⟨Z1228,Z5022,(R Z7780 u116 116),Z1228⟩,⟨Z2164,(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),Z2164,Z2164⟩,⟨(R Z2903 u64 64),Z6232,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨Z387,(R (R Z4340 u91 91) u109 109),Z7179,Z387⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5129 u84 84),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2269,(R Z5703 u117 117),Z2269,Z2269⟩,⟨(R u62 Z3182 62),Z6519,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z687,(R Z4560 u109 109),(R (R Z7411 u16 16) u80 80),Z687⟩,⟨Z1802,(R Z5233 u93 93),Z1802,Z1802⟩,⟨Z2456,Z5786,Z2456,Z2456⟩,⟨Z3519,(R Z6743 u104 104),Z3519,Z3519⟩⟩,⟨⟨Z1047,(R Z4904 u84 84),Z7599,Z1047⟩,⟨Z1948,(R Z5444 u91 91),Z1948,Z1948⟩,⟨Z2676,(R (R Z5894 u16 16) u80 80),Z2676,Z2676⟩,⟨Z3737,(R Z6851 u104 104),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3784,(R (R Z6876 u104 104) u116 116),(R u1 Z16 1)⟩,⟨(R u82 Z1108 82),(R (R Z4936 u63 63) u127 127),Z7654,(R u82 Z1108 82)⟩,⟨(R u7 Z1992 7),(R (R (R Z5484 u91 91) u109 109) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2772,Z6008,Z2772,Z2772⟩⟩,⟨⟨Z263,(R (R Z4119 u63 63) u127 127),(R Z7036 u116 116),Z263⟩,⟨(R Z1364 u28 28),(R Z5051 u117 117),(R Z7826 u104 104),(R Z1364 u28 28)⟩,⟨Z2212,(R (R Z5637 u63 63) u127 127),Z2212,Z2212⟩,⟨(R u57 Z2948 57),(R (R Z6308 u16 16) u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4392 u93 93) u109 109),(R Z7250 u28 28),(R u90 Z483 90)⟩,⟨Z1706,(R Z5154 u84 84),Z1706,Z1706⟩,⟨Z2308,Z5732,Z2308,Z2308⟩,⟨Z3318,Z6600,Z3318,Z3318⟩⟩,⟨⟨Z811,Z4614,(R (R (R (R Z7451 u16 16) u28 28) u80 80) u116 116),Z811⟩,⟨Z1830,(R (R Z5267 u63 63) u127 127),Z1830,Z1830⟩,⟨(R u121 Z2547 121),(R (R Z5815 u63 63) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3613,Z6773,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3833,(R (R Z6917 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R u7 Z1146 7),Z4985,(R Z7732 u116 116),(R u7 Z1146 7)⟩,⟨Z2047,(R (R (R Z5508 u63 63) u91 91) u127 127),Z2047,Z2047⟩,⟨(R u126 Z2818 126),Z6092,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4176 u84 84) u117 117),(R (R Z7078 u16 16) u80 80),(R u7 Z314 7)⟩,⟨(R u62 Z1504 62),(R (R Z5090 u84 84) u91 91),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2235,Z5661,Z2235,Z2235⟩,⟨(R u57 Z3020 57),Z6416,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4467 u63 63) u127 127),(R Z7288 u116 116),(R Z545 u91 91)⟩,⟨Z1749,(R Z5175 u84 84),Z1749,Z1749⟩,⟨(R u62 Z2367 62),(R (R Z5751 u63 63) u127 127),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3375,Z6672,Z3375,Z3375⟩⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R (R Z4671 u63 63) u127 127),(R (R (R Z7472 u16 16) u80 80) u116 116),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1859,(R (R Z5297 u63 63) u127 127),Z1859,Z1859⟩,⟨Z2613,Z5845,Z2613,Z2613⟩,⟨Z3653,Z6811,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,(R (R (R Z6944 u16 16) u80 80) u116 116),(R u65 Z70 65)⟩,⟨Z1195,Z5006,(R (R (R Z7761 u28 28) u104 104) u116 116),Z1195⟩,⟨(R u121 Z2123 121),(R (R (R Z5550 u63 63) u93 93) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2879,(R (R Z6176 u16 16) u80 80),Z2879,Z2879⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4251 u63 63) u127 127),(R Z7147 u104 104),(R u71 Z332 71)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5109 u84 84) u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u12 Z2251 12),Z5691,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3107,Z6480,Z3107,Z3107⟩⟩,⟨⟨Z626,Z4504,Z7329,Z626⟩,⟨Z1765,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1765,Z1765⟩,⟨Z2423,Z5772,Z2423,Z2423⟩,⟨Z3446,Z6723,Z3446,Z3446⟩⟩,⟨⟨Z976,(R Z4712 u117 117),(R Z7578 u28 28),Z976⟩,⟨(R Z1919 u109 109),(R (R (R Z5423 u91 91) u93 93) u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R Z2663 u116 116),(R (R Z5862 u63 63) u127 127),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3708,Z6836,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4080,Z6986,(R Z189 u76 76)⟩,⟨(R Z1233 u84 84),(R Z5029 u109 109),Z7791,(R Z1233 u84 84)⟩,⟨Z2175,Z5588,Z2175,Z2175⟩,⟨(R (R Z2925 u104 104) u116 116),Z6248,(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4352 u91 91),(R (R (R Z7192 u16 16) u28 28) u80 80),(R u65 Z418 65)⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z5135 u84 84),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2274,(R (R Z5707 u63 63) u127 127),Z2274,Z2274⟩,⟨(R u62 Z3193 62),Z6529,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R Z703 u94 94),Z4568,(R (R Z7420 u16 16) u80 80),(R Z703 u94 94)⟩,⟨Z1814,(R (R Z5246 u63 63) u127 127),Z1814,Z1814⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z5790 u109 109),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3534,(R (R Z6749 u16 16) u80 80),Z3534,Z3534⟩⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z4911 u84 84),Z7604,(R (R Z1074 u93 93) u117 117)⟩,⟨Z1956,(R (R Z5450 u91 91) u117 117),Z1956,Z1956⟩,⟨Z2680,Z5926,Z2680,Z2680⟩,⟨Z3753,Z6855,Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3803,Z6882,(R u65 Z20 65)⟩,⟨(R u82 Z1115 82),(R Z4964 u91 91),(R Z7688 u28 28),(R u82 Z1115 82)⟩,⟨(R u7 Z1997 7),(R (R (R Z5493 u63 63) u91 91) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2781 62),(R Z6024 u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z270,(R (R Z4132 u84 84) u91 91),Z7044,Z270⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R Z5056 u63 63) u127 127),(R Z7832 u116 116),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2219,(R (R (R Z5649 u63 63) u117 117) u127 127),Z2219,Z2219⟩,⟨(R u121 Z2957 121),(R (R Z6324 u16 16) u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4412 u93 93),(R Z7256 u28 28),(R Z488 u76 76)⟩,⟨Z1724,(R Z5159 u84 84),Z1724,Z1724⟩,⟨Z2318,(R (R Z5737 u63 63) u127 127),Z2318,Z2318⟩,⟨Z3326,Z6620,Z3326,Z3326⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z4624 u109 109),(R (R Z7457 u16 16) u80 80),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1834,(R Z5273 u117 117),Z1834,Z1834⟩,⟨Z2563,(R (R (R Z5822 u63 63) u109 109) u127 127),Z2563,Z2563⟩,⟨Z3617,(R (R Z6781 u16 16) u80 80),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3841,(R Z6922 u28 28),(R u1 Z36 1)⟩,⟨(R u71 Z1161 71),(R (R Z4990 u63 63) u127 127),(R Z7738 u28 28),(R u71 Z1161 71)⟩,⟨Z2054,(R Z5519 u93 93),Z2054,Z2054⟩,⟨(R Z2849 u63 63),(R (R Z6112 u16 16) u80 80),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4187 u63 63) u84 84) u127 127),Z7096,(R u71 Z319 71)⟩,⟨(R u62 Z1516 62),(R (R (R Z5094 u84 84) u91 91) u109 109),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2239,Z5665,Z2239,Z2239⟩,⟨(R u57 Z3033 57),(R Z6432 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u12 Z561 12),Z4474,(R (R (R Z7297 u16 16) u28 28) u80 80),(R u12 Z561 12)⟩,⟨Z1753,(R Z5180 u84 84),Z1753,Z1753⟩,⟨(R u126 Z2390 126),Z5755,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3386,(R Z6688 u104 104),Z3386,Z3386⟩⟩,⟨⟨(R (R u82 Z913 82) u84 84),Z4684,(R (R (R (R Z7481 u16 16) u80 80) u104 104) u116 116),(R (R u82 Z913 82) u84 84)⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z5302 u63 63) u127 127),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2625,Z5850,Z2625,Z2625⟩,⟨Z3665,(R Z6816 u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3878,Z6962,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1205,(R (R Z5011 u63 63) u127 127),(R (R Z7768 u28 28) u116 116),Z1205⟩,⟨Z2141,(R (R Z5563 u93 93) u109 109),Z2141,Z2141⟩,⟨Z2885,Z6192,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z338 7),(R Z4322 u91 91),(R (R Z7165 u104 104) u116 116),(R u7 Z338 7)⟩,⟨Z1608,(R Z5115 u84 84),Z1608,Z1608⟩,⟨(R u12 Z2255 12),Z5695,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z3120 u122 122),Z6497,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z4528,(R Z7356 u28 28),(R (R Z651 u93 93) u109 109)⟩,⟨Z1789,(R (R Z5218 u91 91) u117 117),Z1789,Z1789⟩,⟨Z2434,Z5776,Z2434,Z2434⟩,⟨Z3458,Z6728,Z3458,Z3458⟩⟩,⟨⟨(R (R Z992 u18 18) u28 28),(R (R (R Z4720 u63 63) u117 117) u127 127),Z7587,(R (R Z992 u18 18) u28 28)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5428 u91 91) u93 93),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2668,(R (R Z5867 u63 63) u127 127),Z2668,Z2668⟩,⟨Z3715,(R Z6841 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z194,Z4088,(R Z6995 u28 28),Z194⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R (R Z5035 u63 63) u109 109) u127 127),(R Z7796 u116 116),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2185 u122 122),(R Z5594 u117 117),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R (R Z2929 u104 104) u116 116),Z6264,(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4362 u91 91),(R (R Z7198 u16 16) u80 80),(R u65 Z427 65)⟩,⟨(R u1 Z1672 1),(R Z5139 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2282,Z5711,Z2282,Z2282⟩,⟨(R u126 Z3198 126),(R Z6544 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4582,(R (R (R Z7434 u16 16) u28 28) u80 80),(R u7 Z719 7)⟩,⟨Z1818,Z5253,Z1818,Z1818⟩,⟨(R (R Z2502 u80 80) u104 104),Z5799,(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨Z3551,(R Z6754 u28 28),Z3551,Z3551⟩⟩,⟨⟨Z1079,(R Z4918 u84 84),(R (R Z7625 u104 104) u116 116),Z1079⟩,⟨(R Z1971 u104 104),(R Z5459 u91 91),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2684,Z5964,Z2684,Z2684⟩,⟨Z3759,Z6859,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,Z6895,(R u65 Z24 65)⟩,⟨Z1129,(R Z4968 u93 93),(R Z7700 u104 104),Z1129⟩,⟨(R u71 Z2021 71),(R (R (R Z5498 u63 63) u91 91) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z2789 62),(R (R Z6044 u16 16) u80 80),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z291,(R Z4144 u84 84),(R (R Z7069 u16 16) u80 80),Z291⟩,⟨Z1458,(R Z5061 u84 84),(R (R Z7844 u104 104) u116 116),Z1458⟩,⟨Z2223,Z5653,Z2223,Z2223⟩,⟨(R u121 Z2961 121),(R (R Z6335 u16 16) u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 Z499 12),(R (R (R Z4420 u63 63) u93 93) u127 127),Z7266,(R u12 Z499 12)⟩,⟨Z1734,(R (R (R Z5164 u63 63) u84 84) u127 127),Z1734,Z1734⟩,⟨(R u62 Z2351 62),(R (R Z5742 u63 63) u127 127),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3337,Z6640,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z849 65),(R Z4642 u109 109),(R (R Z7462 u16 16) u80 80),(R u65 Z849 65)⟩,⟨Z1838,Z5278,Z1838,Z1838⟩,⟨(R Z2582 u18 18),(R Z5829 u109 109),(R Z2582 u18 18),(R Z2582 u18 18)⟩,⟨Z3632,(R (R Z6786 u16 16) u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3860,(R (R Z6933 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R u71 Z1169 71),Z4995,(R (R Z7746 u28 28) u116 116),(R u71 Z1169 71)⟩,⟨(R u57 Z2086 57),(R (R Z5524 u93 93) u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2858,Z6128,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z324 71),Z4207,(R Z7108 u28 28),(R u71 Z324 71)⟩,⟨Z1564,(R (R (R Z5098 u84 84) u91 91) u117 117),Z1564,Z1564⟩,⟨Z2243,(R (R Z5671 u63 63) u127 127),Z2243,Z2243⟩,⟨(R u121 Z3058 121),Z6448,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R (R u12 Z572 12) u16 16) u28 28),(R Z4484 u109 109),(R (R Z7301 u16 16) u80 80),(R (R (R u12 Z572 12) u16 16) u28 28)⟩,⟨Z1757,(R Z5184 u84 84),Z1757,Z1757⟩,⟨(R Z2396 u109 109),(R (R Z5760 u63 63) u127 127),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3427,Z6708,Z3427,Z3427⟩⟩,⟨⟨Z938,(R (R Z4691 u63 63) u127 127),(R (R Z7485 u16 16) u80 80),Z938⟩,⟨Z1885,(R Z5307 u117 117),Z1885,Z1885⟩,⟨Z2637,Z5854,Z2637,Z2637⟩,⟨Z3674,Z6820,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4052 u84 84),(R Z6972 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1217,(R Z5017 u117 117),(R Z7774 u116 116),Z1217⟩,⟨Z2159,(R (R (R Z5576 u63 63) u93 93) u127 127),Z2159,Z2159⟩,⟨Z2897,Z6212,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z361 71),(R Z4330 u91 91),(R Z7172 u116 116),(R u71 Z361 71)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5125 u84 84),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨Z2259,Z5699,Z2259,Z2259⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6512,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z675 u16 16),(R (R Z4550 u63 63) u127 127),(R Z7378 u104 104),(R Z675 u16 16)⟩,⟨Z1794,(R Z5222 u93 93),Z1794,Z1794⟩,⟨(R (R Z2451 u109 109) u127 127),(R (R Z5782 u63 63) u127 127),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3509,Z6737,Z3509,Z3509⟩⟩,⟨⟨Z1032,(R (R Z4728 u63 63) u127 127),(R Z7594 u28 28),Z1032⟩,⟨Z1931,(R (R Z5439 u91 91) u117 117),Z1931,Z1931⟩,⟨Z2672,(R (R (R Z5871 u63 63) u117 117) u127 127),Z2672,Z2672⟩,⟨Z3722,(R Z6847 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4098,Z7016,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5040,(R Z7808 u104 104),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2189,(R (R Z5607 u63 63) u127 127),Z2189,Z2189⟩,⟨(R u57 Z2939 57),Z6280,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z436,(R (R (R Z4368 u63 63) u91 91) u127 127),Z7218,Z436⟩,⟨(R u65 Z1692 65),(R (R Z5144 u84 84) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2291 u76 76),(R (R Z5716 u63 63) u127 127),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6572,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4590 u109 109),(R (R Z7441 u16 16) u80 80),(R u7 Z725 7)⟩,⟨Z1822,(R (R Z5257 u63 63) u127 127),Z1822,Z1822⟩,⟨(R (R Z2506 u80 80) u104 104),Z5804,(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,⟨Z3579,(R Z6759 u104 104),Z3579,Z3579⟩⟩,⟨⟨(R Z1097 u18 18),(R Z4923 u93 93),Z7629,(R Z1097 u18 18)⟩,⟨Z1975,(R (R Z5469 u91 91) u117 117),Z1975,Z1975⟩,⟨Z2729,(R (R Z5972 u16 16) u80 80),Z2729,Z2729⟩,⟨Z3763,Z6865,Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38526 ok38526)
