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
private def s33253 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3441021) (lf 96762392346656) (lf 155653)) (node (lf 58827831894059) (lf 94565113888808) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449862223) (lf 8855337980866691924032) (lf 7449862223) (lf 7449862223)) (node (lf 62129856929839) (lf 7305676339897124077576) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1155211) (lf 136348502523958) (lf 1071950177185366058) (lf 1155211)) (node (lf 864788446912544912) (lf 117654858416168) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 135804250415303) (lf 131954818023496) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872496543863466164312) (lf 828744804203675660) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14161240211) (lf 1035953267949748324) (lf 7969885260326791331908) (lf 14161240211)) (node (lf 5570617411) (lf 112161729380396) (lf 5570617411) (lf 5570617411)) (node (lf 6241755165) (lf 8855473100950141190230) (lf 6241755165) (lf 6241755165)) (node (lf 3522841) (lf 6125012668180596998164) (lf 3522841) (lf 3522841))) (node (node (lf 990878240020267148) (lf 1116978477548388380) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 57729259987013) (lf 1026938369496236086) (lf 57729259987013) (lf 57729259987013)) (node (lf 61029808136231) (lf 7010393326728413020168) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244369) (lf 7010510428015306260502) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1204359) (lf 1026906486007955484) (lf 107759119400992) (lf 1204359)) (node (lf 11879686315) (lf 442408) (lf 11879686315) (lf 11879686315)) (node (lf 101553901350691461298487312) (lf 8486466149786613104704) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 62129722695729) (lf 972878683709308936) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 6346382602072256233604) (lf 1138746) (lf 1071953475720249392) (lf 6346382602072256233604)) (node (lf 11437512784544503578662) (lf 1080990361923141672) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48934106603593) (lf 8855446073854818779212) (lf 48934106603593) (lf 48934106603593)) (node (lf 1007677) (lf 101164465258508) (lf 1007677) (lf 1007677))) (node (node (lf 5838921751) (lf 868363) (lf 130849266532432) (lf 5838921751)) (node (lf 97926090784102505085681668) (lf 8855464070661142249516) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1576312102153994270) (lf 9150666047623862812768) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3457321) (lf 972858889278324756) (lf 3457321) (lf 3457321))) (node (node (lf 12819095703) (lf 8412616103305648078876) (lf 12819095703) (lf 12819095703)) (node (lf 57729796874249) (lf 131948912394294) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870067985174806694) (lf 666607517010395144) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3318163) (lf 101165136936982) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9463472261) (lf 125353654517800) (lf 7305703377987562766374) (lf 9463472261)) (node (lf 4228243499) (lf 1026926274868150312) (lf 4228243499) (lf 4228243499)) (node (lf 51132995625029) (lf 7896125307828606435400) (lf 51132995625029) (lf 51132995625029)) (node (lf 958515) (lf 882780300735184904) (lf 958515) (lf 958515))) (node (node (lf 1695879) (lf 1008916274136809479) (lf 999907981276201030) (lf 1695879)) (node (lf 4362575901) (lf 1116987273641377836) (lf 4362575901) (lf 4362575901)) (node (lf 123709622509781) (lf 136353133035596) (lf 123709622509781) (lf 123709622509781)) (node (lf 1157561459784024256) (lf 8191120057635816423436) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 5972959241) (lf 954848888546983964) (lf 5972959241) (lf 5972959241)) (node (lf 117111747289221) (lf 7114014774) (lf 117111747289221) (lf 117111747289221)) (node (lf 123710025212121) (lf 131956831289446) (lf 123710025212121) (lf 123710025212121)) (node (lf 3391803) (lf 101165002522644) (lf 3391803) (lf 3391803))) (node (node (lf 11476983971) (lf 8855392004271011168284) (lf 11476983971) (lf 11476983971)) (node (lf 13758980291) (lf 1008918473160097850) (lf 13758980291) (lf 13758980291)) (node (lf 57731139051561) (lf 675614717875765256) (lf 57731139051561) (lf 57731139051561)) (node (lf 3228009) (lf 747682203089240090) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1368199) (lf 11543830572) (lf 855775194034716710) (lf 1368199)) (node (lf 62125695672361) (lf 1008918473160097832) (lf 62125695672361) (lf 62125695672361)) (node (lf 972894631594852500) (lf 8412724213885960978504) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 135255098540210) (lf 6124985642184786214924) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 9731940489) (lf 1080980468130512980) (lf 7969876249829001691198) (lf 9731940489)) (node (lf 1441187619047702576) (lf 8855301941074556616748) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14967087259) (lf 9150611997831264501844) (lf 14967087259) (lf 14967087259)) (node (lf 3195149) (lf 891789699013197836) (lf 3195149) (lf 3195149))) (node (node (lf 18143888236557) (lf 94568469331996) (lf 18143888236557) (lf 18143888236557)) (node (lf 118210990497987) (lf 954875276826345526) (lf 118210990497987) (lf 118210990497987)) (node (lf 1035953273856082082) (lf 96765278027808) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3227973) (lf 972858890352525332) (lf 3227973) (lf 3227973))) (node (node (lf 88859811084653856798556166) (lf 8855473069064303984668) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1062970472097464516) (lf 123152416636986) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584194661) (lf 74772159660040) (lf 7584194661) (lf 7584194661)) (node (lf 3391859) (lf 7969849208440028119066) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 286731) (lf 3383707) (lf 104465953177632) (lf 286731)) (node (lf 95669055742090) (lf 3892756520) (lf 95669055742090) (lf 95669055742090)) (node (lf 14966972615) (lf 8412634137495366893632) (lf 14966972615) (lf 14966972615)) (node (lf 132507192058031) (lf 8191120055436793167880) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1155085) (lf 1138742) (lf 999900284157935664) (lf 1155085)) (node (lf 1080969475564863632) (lf 1026943867054456872) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 135804653068487) (lf 8412670172889455689804) (lf 135804653068487) (lf 135804653068487)) (node (lf 141303956299961) (lf 675616915288408076) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10182981046450943836164) (lf 1117018061242564708) (lf 972885278631592004) (lf 10182981046450943836164)) (node (lf 15235326147) (lf 8855392013067104190508) (lf 15235326147) (lf 15235326147)) (node (lf 1810589) (lf 9150666042126304673878) (lf 1810589) (lf 1810589)) (node (lf 3375389) (lf 7305604288900155785236) (lf 3375389) (lf 3375389))) (node (node (lf 2214846487) (lf 7822284264148849655836) (lf 2214846487) (lf 2214846487)) (node (lf 44535120453641) (lf 1026943867054456886) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407143526599) (lf 630578719991365640) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391829) (lf 747680008495218710) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1335435) (lf 1080949681804935196) (lf 111057654333472) (lf 1335435)) (node (lf 130303739125901) (lf 123151745237032) (lf 130303739125901) (lf 130303739125901)) (node (lf 5839167571) (lf 8486511185782886891584) (lf 5839167571) (lf 5839167571)) (node (lf 13577312605488510795824) (lf 7231979435594699227144) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7527046286980775231620) (lf 105562445267008) (lf 104465953325118) (lf 7527046286980775231620)) (node (lf 16711688377) (lf 136347495776296) (lf 16711688377) (lf 16711688377)) (node (lf 6510288983) (lf 1026932872340865100) (lf 6510288983) (lf 6510288983)) (node (lf 761917) (lf 972854491231813644) (lf 761917) (lf 761917))) (node (node (lf 963857191810515078) (lf 16107233392) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 117111478853827) (lf 8855473077860397006892) (lf 117111478853827) (lf 117111478853827)) (node (lf 123710025162911) (lf 8855473108646722584676) (lf 123710025162911) (lf 123710025162911)) (node (lf 3375405) (lf 6494001592850987663380) (lf 3375405) (lf 3375405))) (node (node (lf 6509830175) (lf 109961632350236) (lf 6509830175) (lf 6509830175)) (node (lf 110514274869385) (lf 16643981366) (lf 110514274869385) (lf 110514274869385)) (node (lf 57731273498665) (lf 5682272789415183171592) (lf 57731273498665) (lf 57731273498665)) (node (lf 3440993) (lf 8191210135125922136086) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10000375941) (lf 131948911853579) (lf 855785095410728998) (lf 10000375941)) (node (lf 11879702695) (lf 12885426216) (lf 11879702695) (lf 11879702695)) (node (lf 102762974726248130400632852) (lf 9150503904843137646664) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974899) (lf 8781541966586139164680) (lf 974899) (lf 974899))) (node (node (lf 7600842271574581133446) (lf 1080973870792310856) (lf 111063023288394) (lf 7600842271574581133446)) (node (lf 34638576148527) (lf 1035922479140782124) (lf 34638576148527) (lf 34638576148527)) (node (lf 136904298930391) (lf 8855401042256591503444) (lf 136904298930391) (lf 136904298930391)) (node (lf 3252619) (lf 792710507210866700) (lf 3252619) (lf 3252619))) (node (node (lf 1261056276323008520) (lf 1116978477548240924) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 7822338331541218279556) (lf 900825483422728246) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 140752589668572) (lf 16643981418) (lf 140752589668572) (lf 140752589668572)) (node (lf 3244351) (lf 7305766418486741418004) (lf 3244351) (lf 3244351))) (node (node (lf 15235113123) (lf 8412679153700431380508) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921869) (lf 1008922871206674490) (lf 44535388921869) (lf 44535388921869)) (node (lf 66527500509225) (lf 7231817306008113594376) (lf 66527500509225) (lf 66527500509225)) (node (lf 3441003) (lf 891797393312579610) (lf 3441003) (lf 3441003)))) (node (node (node (lf 4899282953) (lf 109960491499574) (lf 7453376409769309945894) (lf 4899282953)) (node (lf 62125695639569) (lf 1117004865827602472) (lf 62125695639569) (lf 62125695639569)) (node (lf 52232775721031) (lf 1026930673317609544) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023543) (lf 7010429357724455305228) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 14228217940) (lf 891817186803892286) (lf 1204243)) (node (lf 106115691389105) (lf 7822320301741961707564) (lf 106115691389105) (lf 106115691389105)) (node (lf 14161633435) (lf 126458065109076) (lf 14161633435) (lf 14161633435)) (node (lf 3326221) (lf 1071933684510949388) (lf 3326221) (lf 3326221))) (node (node (lf 33537319477269) (lf 963856087936057372) (lf 33537319477269) (lf 33537319477269)) (node (lf 127008023060679) (lf 1035940071326974006) (lf 127008023060679) (lf 127008023060679)) (node (lf 107598678076773038304280644) (lf 1071953476190060592) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260743) (lf 7010456384819777716246) (lf 3260743) (lf 3260743))) (node (node (lf 1035923583015338118) (lf 10469851164) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854107422429315212) (lf 125351439925306) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315693613) (lf 6272640657369000624136) (lf 7315693613) (lf 7315693613)) (node (lf 3375481) (lf 84669375315994) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548899) (lf 85771235541020) (lf 12348882976) (lf 548899)) (node (lf 26941055131661) (lf 116553870131240) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192783) (lf 112163071557696) (lf 62128917192783) (lf 62128917192783)) (node (lf 131957436039342) (lf 792708306576998408) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 42334217805837) (lf 117657073008698) (lf 7969849220534656024624) (lf 42334217805837)) (node (lf 1466515) (lf 1117015860944044072) (lf 1466515) (lf 1466515)) (node (lf 9076798002144061571270) (lf 116561923440716) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140754200477880) (lf 828747003226963980) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10537312389) (lf 126453166194790) (lf 108858631127110) (lf 10537312389)) (node (lf 14161633475) (lf 8412679162496524402732) (lf 14161633475) (lf 14161633475)) (node (lf 14832804045) (lf 8855464099248444571744) (lf 14832804045) (lf 14832804045)) (node (lf 3244321) (lf 747678904554356756) (lf 3244321) (lf 3244321))) (node (node (lf 4228112411) (lf 8486367050803601473564) (lf 4228112411) (lf 4228112411)) (node (lf 48933703852101) (lf 1117015860944044086) (lf 48933703852101) (lf 48933703852101)) (node (lf 135805726941351) (lf 5682263782215928414216) (lf 135805726941351) (lf 135805726941351)) (node (lf 3539285) (lf 7010555464011580047382) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1597603) (lf 10470121500) (lf 118754235842592) (lf 1597603)) (node (lf 15906218125) (lf 131948912001064) (lf 15906218125) (lf 15906218125)) (node (lf 14295916739) (lf 125357211287616) (lf 14295916739) (lf 14295916739)) (node (lf 141303419363505) (lf 7969849198544423469064) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1302673) (lf 12886007872) (lf 1071961177267748926) (lf 1302673)) (node (lf 94905178124558541550665770) (lf 16643981352) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526963769429) (lf 1035940071595622476) (lf 66526963769429) (lf 66526963769429)) (node (lf 1941725) (lf 828753600296828940) (lf 1941725) (lf 1941725))) (node (node (lf 1543675913) (lf 16643981323) (lf 1543675913) (lf 1543675913)) (node (lf 125908377182403) (lf 11543593004) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332690051105) (lf 1117018059967381604) (lf 53332690051105) (lf 53332690051105)) (node (lf 3178801) (lf 7969741118750436147220) (lf 3178801) (lf 3178801))) (node (node (lf 6510092321) (lf 918820093004709916) (lf 6510092321) (lf 6510092321)) (node (lf 110514207752328) (lf 1080969471201902650) (lf 110514207752328) (lf 110514207752328)) (node (lf 66527500755017) (lf 6493929528659879837704) (lf 66527500755017) (lf 66527500755017)) (node (lf 3375461) (lf 7969876227838769135638) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221666949) (lf 327691) (lf 101166210482214) (lf 13221666949)) (node (lf 12819226795) (lf 1008916274136809512) (lf 12819226795) (lf 12819226795)) (node (lf 119311307530389) (lf 8412670170690432434248) (lf 119311307530389) (lf 119311307530389)) (node (lf 811059) (lf 999873890375827464) (lf 811059) (lf 811059))) (node (node (lf 3288473613) (lf 1008918476045942860) (lf 130854232637520) (lf 3288473613)) (node (lf 105565935485086) (lf 11543199788) (lf 105565935485086) (lf 105565935485086)) (node (lf 136903762026697) (lf 8486511196778003169364) (lf 136903762026697) (lf 136903762026697)) (node (lf 3482023) (lf 909828289194442764) (lf 3482023) (lf 3482023))) (node (node (lf 10404224882845061103626) (lf 7084324429206577840156) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 8412670172896167501956) (lf 12885426230) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 6913040483) (lf 76974068596748) (lf 6913040483) (lf 6913040483)) (node (lf 3408193) (lf 7453367392674450538516) (lf 3408193) (lf 3408193))) (node (node (lf 1417349) (lf 8412724189696705167388) (lf 1417349) (lf 1417349)) (node (lf 100344827939109294114947084) (lf 1080980466318344250) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 109412288176133265261609034) (lf 8191047997842755108872) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3285391) (lf 828755800259641370) (lf 3285391) (lf 3285391)))) (node (node (node (lf 900799099506311300) (lf 116557561364534) (lf 1071947978161913894) (lf 900799099506311300)) (node (lf 91882494649641645491159056) (lf 1026937269984591912) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 103367511432038939215151126) (lf 1035937872572366920) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986798679) (lf 666609716033650700) (lf 7986798679) (lf 7986798679))) (node (node (lf 10134659219) (lf 1035945571368353878) (lf 104460584615998) (lf 10134659219)) (node (lf 1153027620231119024) (lf 109962706092076) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 120960373571738) (lf 131955623329876) (lf 120960373571738) (lf 120960373571738)) (node (lf 3260687) (lf 6493929535256949604372) (lf 3260687) (lf 3260687))) (node (node (lf 85837127663781805736280084) (lf 1116978477548355612) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7896134315035445444742) (lf 1008922871206674486) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906676963) (lf 104461859881022) (lf 15906676963) (lf 15906676963)) (node (lf 3162443) (lf 101165136347158) (lf 3162443) (lf 3162443))) (node (node (lf 26940786663433) (lf 94561624227880) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436465223) (lf 16107044922) (lf 5436465223) (lf 5436465223)) (node (lf 16175177901) (lf 7453232278088559411208) (lf 16175177901) (lf 16175177901)) (node (lf 3473785) (lf 855775192826560544) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1204357) (lf 900805696709787676) (lf 104458973855776) (lf 1204357)) (node (lf 11068532859376786292748) (lf 126450682740776) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 62128917192777) (lf 8855392024062220468288) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913489) (lf 855785093397463048) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 95118293082253) (lf 131950724382778) (lf 8781541988576371720240) (lf 95118293082253)) (node (lf 1515669) (lf 1080989262411497512) (lf 1515669) (lf 1515669)) (node (lf 9076798002144061472918) (lf 117661435084876) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1007723) (lf 7453178237092054122508) (lf 1007723) (lf 1007723))) (node (node (lf 954848892909928580) (lf 15435874315) (lf 972888577166475338) (lf 954848892909928580)) (node (lf 46734412161093) (lf 8855446056262632734764) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332690001951) (lf 9150621011627589025888) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227943) (lf 855765297221861396) (lf 3227943) (lf 3227943))) (node (node (lf 6375858207) (lf 7527172387765978988572) (lf 6375858207) (lf 6375858207)) (node (lf 48933166948361) (lf 1080989262411497526) (lf 48933166948361) (lf 48933166948361)) (node (lf 1108016365720846502) (lf 828743704423596040) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3539287) (lf 882806692101259286) (lf 3539287) (lf 3539287)))) (node (node (node (lf 4630585349) (lf 9328574504) (lf 7010528451209908797478) (lf 4630585349)) (node (lf 3288719399) (lf 918839882200645672) (lf 3288719399) (lf 3288719399)) (node (lf 14430134419) (lf 9150666030031676768320) (lf 14430134419) (lf 14430134419)) (node (lf 1153054011731837104) (lf 7305793433487435923464) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1433739) (lf 918844284475113544) (lf 107764488405060) (lf 1433739)) (node (lf 4362575931) (lf 918828887084285996) (lf 4362575931) (lf 4362575931)) (node (lf 66526963769417) (lf 1117004865827848268) (lf 66526963769417) (lf 66526963769417)) (node (lf 17249018049) (lf 8781397853597086302220) (lf 17249018049) (lf 17249018049))) (node (node (lf 5972877321) (lf 85765799608348) (lf 5972877321) (lf 5972877321)) (node (lf 125908377215173) (lf 105557411708982) (lf 125908377215173) (lf 125908377215173)) (node (lf 53332287299617) (lf 136354743648356) (lf 53332287299617) (lf 53332287299617)) (node (lf 3408183) (lf 7010555462912068419604) (lf 3408183) (lf 3408183))) (node (node (lf 1368227) (lf 8265096193911231774748) (lf 1368227) (lf 1368227)) (node (lf 12175202411205714526218) (lf 1008916274136809530) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 62129454227529) (lf 7453160220494521352200) (lf 62129454227529) (lf 62129454227529)) (node (lf 3506533) (lf 82470352060438) (lf 3506533) (lf 3506533)))) (node (node (node (lf 319495) (lf 900814492534374444) (lf 1071957877524906022) (lf 319495)) (node (lf 16040583343) (lf 1117002666804314152) (lf 16040583343) (lf 16040583343)) (node (lf 119311307415701) (lf 8265105225299742343240) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023603) (lf 1071931485487693832) (lf 2023603) (lf 2023603))) (node (node (lf 5435957257) (lf 13690830859) (lf 1071978769453793374) (lf 5435957257)) (node (lf 105565935485086) (lf 7896071249239915102252) (lf 105565935485086) (lf 105565935485086)) (node (lf 1117015867454570708) (lf 123159530176596) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3178761) (lf 101164465848332) (lf 3178761) (lf 3178761))) (node (node (lf 10671579283) (lf 8412490002516081475612) (lf 10671579283) (lf 10671579283)) (node (lf 98531217785703672605851654) (lf 1026930672914726966) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369789635) (lf 792714906532446228) (lf 15369789635) (lf 15369789635)) (node (lf 3522881) (lf 891794097059708948) (lf 3522881) (lf 3522881))) (node (node (lf 1368103) (lf 9150593952646429409308) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 1026938369496236090) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194667) (lf 101164196823048) (lf 7584194667) (lf 7584194667)) (node (lf 3441009) (lf 909828290133966874) (lf 3441009) (lf 3441009)))) (node (node (node (lf 106507) (lf 126453166161974) (lf 972878685991010346) (lf 106507)) (node (lf 106114751766673) (lf 1117009263874179112) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311441748119) (lf 1080973869248757832) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130775) (lf 8781316788803793485836) (lf 16712130775) (lf 16712130775))) (node (node (lf 10403111059) (lf 14362435670) (lf 8781623061066245931070) (lf 10403111059)) (node (lf 1597507) (lf 8486421102795223040044) (lf 1597507) (lf 1597507)) (node (lf 6510321741) (lf 123159664394326) (lf 6510321741) (lf 6510321741)) (node (lf 3227927) (lf 675621313334919188) (lf 3227927) (lf 3227927))) (node (node (lf 121506572230797) (lf 1008892084880883740) (lf 121506572230797) (lf 121506572230797)) (node (lf 8486466157489704943750) (lf 1080980466318344246) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892455) (lf 630578716770140168) (lf 1892455) (lf 1892455)) (node (lf 3457357) (lf 999881586956828694) (lf 3457357) (lf 3457357))) (node (node (lf 1333122667527872550) (lf 954857684640038952) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 6375989323) (lf 7896107289032050409536) (lf 6375989323) (lf 6375989323)) (node (lf 1080994217999302828) (lf 747672311913824264) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3219847) (lf 999892582073188384) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 286725) (lf 3473789) (lf 972874282441244704) (lf 286725)) (node (lf 58827831861283) (lf 1080958476085461032) (lf 58827831861283) (lf 58827831861283)) (node (lf 13893198023) (lf 109964048269376) (lf 13893198023) (lf 13893198023)) (node (lf 62129856897071) (lf 7453250292487068925960) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1269899) (lf 136348770959414) (lf 855785096081817648) (lf 1269899)) (node (lf 1080969475564880044) (lf 1080981565829988392) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 119311441649815) (lf 136352864600136) (lf 119311441649815) (lf 119311441649815)) (node (lf 1693419988264583272) (lf 7010438364923710062604) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 7748434236364146507923) (lf 1080989263955099748) (lf 891820485338775620) (lf 7748434236364146507923)) (node (lf 13356277955) (lf 7896161321232462676012) (lf 13356277955) (lf 13356277955)) (node (lf 1843421) (lf 126458199326806) (lf 1843421) (lf 1843421)) (node (lf 3195163) (lf 6272586620770541846548) (lf 3195163) (lf 3195163))) (node (node (lf 120956816359564) (lf 10469457948) (lf 120956816359564) (lf 120956816359564)) (node (lf 40136939708425) (lf 117654858416182) (lf 40136939708425) (lf 40136939708425)) (node (lf 108203214782563847118798918) (lf 7231754255613330292744) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293521) (lf 747680006884605974) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1335431) (lf 1026906486276390940) (lf 1071964470836232224) (lf 1335431)) (node (lf 97318390292621) (lf 105557411708968) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553901350691461298454544) (lf 8855401031261475225664) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129454063665) (lf 999900281473581064) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7526974222789667537028) (lf 900825483422728203) (lf 882809992917844030) (lf 7526974222789667537028)) (node (lf 11437512784544503578646) (lf 1117019159478976552) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426882133) (lf 9150593979034708475980) (lf 66526426882133) (lf 66526426882133)) (node (lf 958557) (lf 855760899175350284) (lf 958557) (lf 958557))) (node (node (lf 84023517546408279781031942) (lf 1138794) (lf 999917871512141912) (lf 84023517546408279781031942)) (node (lf 97926681079912863791333380) (lf 9150611975841031946284) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101321431) (lf 131956428636256) (lf 15101321431) (lf 15101321431)) (node (lf 3522857) (lf 999880487445200916) (lf 3522857) (lf 3522857))) (node (node (lf 14966579351) (lf 8486403079600620503068) (lf 14966579351) (lf 14966579351)) (node (lf 57730333745161) (lf 868406) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129454243941) (lf 7969660047360073564168) (lf 62129454243941) (lf 62129454243941)) (node (lf 3342687) (lf 1071957876451164182) (lf 3342687) (lf 3342687)))) (node (node (node (lf 10000343173) (lf 126453166161960) (lf 7969786164642314584102) (lf 10000343173)) (node (lf 4228243495) (lf 1035933474257109032) (lf 4228243495) (lf 4228243495)) (node (lf 46734814781461) (lf 8265060189303468556360) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007735) (lf 891787498379329544) (lf 1007735) (lf 1007735))) (node (node (lf 1433759) (lf 1026930675263766600) (lf 108864000032838) (lf 1433759)) (node (lf 4094009373) (lf 11543167020) (lf 4094009373) (lf 4094009373)) (node (lf 119311441764553) (lf 8265105231896812109908) (lf 119311441764553) (lf 119311441764553)) (node (lf 3187075) (lf 7231916387398939181068) (lf 3187075) (lf 3187075))) (node (node (lf 1261056276323024916) (lf 1008892084880736284) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 125907840311429) (lf 131948912001078) (lf 125907840311429) (lf 125907840311429)) (node (lf 1153045214564942040) (lf 136354877866086) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3440955) (lf 972878684514615316) (lf 3440955) (lf 3440955))) (node (node (lf 12013854883) (lf 9150539909450900865052) (lf 12013854883) (lf 12013854883)) (node (lf 927853687049044106) (lf 1035940071326974010) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 66528037642313) (lf 8781325793804024987656) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309929) (lf 765696601867157530) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1630343) (lf 11543085067) (lf 7969849215037097885734) (lf 1630343)) (node (lf 62126769446957) (lf 1026932871938015272) (lf 62126769446957) (lf 62126769446957)) (node (lf 990909030104334484) (lf 9150593976835685220424) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 991349) (lf 6272559594774731063308) (lf 991349) (lf 991349))) (node (node (lf 11879456909) (lf 1117009264881107028) (lf 882809987549134910) (lf 11879456909)) (node (lf 1441187619047702560) (lf 9150449846254446313516) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 14967005387) (lf 125358553464916) (lf 14967005387) (lf 14967005387)) (node (lf 3244301) (lf 8781541968785162420236) (lf 3244301) (lf 3244301))) (node (node (lf 51129505521691) (lf 85765799723036) (lf 51129505521691) (lf 51129505521691)) (node (lf 127007083520195) (lf 963882476215304246) (lf 127007083520195) (lf 127007083520195)) (node (lf 1876069) (lf 855780694075883568) (lf 1876069) (lf 1876069)) (node (lf 3162439) (lf 8781623037976501747732) (lf 3162439) (lf 3162439))) (node (node (lf 88859811120685952419553286) (lf 9150620974244193681436) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 990904631520952460) (lf 1080987063388209210) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584194637) (lf 972852292208558088) (lf 7584194637) (lf 7584194637)) (node (lf 3506547) (lf 8191210137324945391642) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 548875) (lf 136348770959367) (lf 108863999754272) (lf 548875)) (node (lf 94569476931722) (lf 105557411676200) (lf 94569476931722) (lf 94569476931722)) (node (lf 16040714439) (lf 8486421113790339317824) (lf 16040714439) (lf 16040714439)) (node (lf 131957436235982) (lf 8781415865796572561416) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 42333143965709) (lf 105562444922938) (lf 101166881767472) (lf 42333143965709)) (node (lf 1466419) (lf 1035951066443415592) (lf 1466419) (lf 1466419)) (node (lf 122609976533143) (lf 8486457149184428113996) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905775325369) (lf 6125012663782550487052) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10537312403) (lf 15301640199) (lf 909835983359918150) (lf 10537312403)) (node (lf 13624729795) (lf 9150539918246993887276) (lf 13624729795) (lf 13624729795)) (node (lf 15101305045) (lf 131955757547606) (lf 15101305045) (lf 15101305045)) (node (lf 3391773) (lf 693635711844433940) (lf 3391773) (lf 3391773))) (node (node (lf 4228128799) (lf 7896071240443822080028) (lf 4228128799) (lf 4228128799)) (node (lf 57730333745223) (lf 1035951066443415606) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407143526567) (lf 8190984947447971807240) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424597) (lf 828755799991205910) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597579) (lf 1116978478555529244) (lf 118753162035232) (lf 1597579)) (node (lf 11879686285) (lf 125351036928040) (lf 11879686285) (lf 11879686285)) (node (lf 5704933443) (lf 8855446067257749012544) (lf 5704933443) (lf 5704933443)) (node (lf 13577312605488242360368) (lf 7305766411889671651336) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 81605370723245044590002182) (lf 1080969471201902603) (lf 972881985465417790) (lf 81605370723245044590002182)) (node (lf 16644571321) (lf 868392) (lf 16644571321) (lf 16644571321)) (node (lf 5973401673) (lf 8855464088253328293964) (lf 5973401673) (lf 5973401673)) (node (lf 14020074998952721350716) (lf 76972793528332) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 117657878806662) (lf 16107044875) (lf 117657878806662) (lf 117657878806662)) (node (lf 125907571876035) (lf 126455380754476) (lf 125907571876035) (lf 125907571876035)) (node (lf 14967038111) (lf 9150621013826612281444) (lf 14967038111) (lf 14967038111)) (node (lf 3391789) (lf 828753600833699860) (lf 3391789) (lf 3391789))) (node (node (lf 4362346525) (lf 7822338307344378200092) (lf 4362346525) (lf 4362346525)) (node (lf 119310502125705) (lf 900825483422728250) (lf 119310502125705) (lf 119310502125705)) (node (lf 66528037642343) (lf 675614713043927048) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490145) (lf 855766399552307222) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1155205) (lf 131950724382760) (lf 882806693175001126) (lf 1155205)) (node (lf 12819243183) (lf 918844280247222312) (lf 12819243183) (lf 12819243183)) (node (lf 102762974708232082422267924) (lf 112163608428616) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1007715) (lf 909801896888844296) (lf 1007715) (lf 1007715))) (node (node (lf 1187857) (lf 1080973871060746312) (lf 118759604551760) (lf 1187857)) (node (lf 96111964126363120197550110) (lf 94565114003500) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 136903762043081) (lf 9150548947436481200212) (lf 136903762043081) (lf 136903762043081)) (node (lf 3318163) (lf 8781442889593360089100) (lf 3318163) (lf 3318163))) (node (node (lf 1269787) (lf 10469310492) (lf 1269787) (lf 1269787)) (node (lf 8412634141899923931268) (lf 963875879145439286) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 140752589668568) (lf 136355548954736) (lf 140752589668568) (lf 140752589668568)) (node (lf 3309887) (lf 855765298430066708) (lf 3309887) (lf 3309887))) (node (node (lf 1417379) (lf 8855401011470265925660) (lf 1417379) (lf 1417379)) (node (lf 42336231399437) (lf 1026937269984591930) (lf 42336231399437) (lf 42336231399437)) (node (lf 108807456308923179341512744) (lf 7305604282303086018568) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3457387) (lf 972862187813208090) (lf 3457387) (lf 3457387)))) (node (node (node (lf 79791760605864921497911300) (lf 112155286749195) (lf 909818391173873702) (lf 79791760605864921497911300)) (node (lf 91880723694654925561987088) (lf 13690830888) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232775720983) (lf 8855464086054305038408) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147495) (lf 7231790286609372577804) (lf 8121147495) (lf 8121147495))) (node (node (lf 1543675923) (lf 1026938371845161046) (lf 8781541996272953114686) (lf 1543675923)) (node (lf 141300197744825) (lf 8412616112101741101100) (lf 141300197744825) (lf 141300197744825)) (node (lf 122060556353738) (lf 1080980466318524500) (lf 122060556353738) (lf 122060556353738)) (node (lf 3162383) (lf 5682272796012252938260) (lf 3162383) (lf 3162383))) (node (node (lf 51129505521685) (lf 1008892084880850972) (lf 51129505521685) (lf 51129505521685)) (node (lf 118211393151171) (lf 1117004865827602486) (lf 118211393151171) (lf 118211393151171)) (node (lf 13134604257418583777378) (lf 104465953628222) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3293511) (lf 8191048005539336503318) (lf 3293511) (lf 3293511))) (node (node (lf 126455045701766) (lf 9150666010240467468316) (lf 126455045701766) (lf 126455045701766)) (node (lf 1062970472097415308) (lf 15301640250) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7315497005) (lf 828753600028393480) (lf 7315497005) (lf 7315497005)) (node (lf 3408249) (lf 1071941381092147226) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 77978150488493595035746308) (lf 85771235573788) (lf 130854232637472) (lf 77978150488493595035746308)) (node (lf 33538124898317) (lf 117653515976744) (lf 33538124898317) (lf 33538124898317)) (node (lf 53331750395977) (lf 7896161332227578953792) (lf 53331750395977) (lf 53331750395977)) (node (lf 1080995317645164718) (lf 7969786148149640167432) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 80999653353768227677749252) (lf 125353654517818) (lf 8191210149419573297200) (lf 80999653353768227677749252)) (node (lf 1515699) (lf 15033172008) (lf 1515699) (lf 1515699)) (node (lf 8191327264458147414166) (lf 8265105227498765598796) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153058410315055288) (lf 7010456379322219577356) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 117108525670533) (lf 1080990363735162982) (lf 1071965570347958342) (lf 117108525670533)) (node (lf 15235375299) (lf 9150548925446248644652) (lf 15235375299) (lf 15235375299)) (node (lf 14832803997) (lf 125359358771296) (lf 14832803997) (lf 14832803997)) (node (lf 3277089) (lf 765693303332274196) (lf 3277089) (lf 3277089))) (node (node (lf 6375596059) (lf 8855301932278463594524) (lf 6375596059) (lf 6375596059)) (node (lf 57729796874309) (lf 15033172022) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407143297191) (lf 666607513789169672) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359063) (lf 7969786155846221561878) (lf 3359063) (lf 3359063)))) (node (node (node (lf 7158066364012550996100) (lf 94560953106439) (lf 1071975465952673824) (lf 7158066364012550996100)) (node (lf 1062946280693907596) (lf 136347495383080) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14295916691) (lf 1035933474525855808) (lf 14295916691) (lf 14295916691)) (node (lf 140753663541484) (lf 8191210127429340741640) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1433745) (lf 12885426187) (lf 909834889216999492) (lf 1433745)) (node (lf 94905178124558541550665754) (lf 94561892745260) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510288981) (lf 8855473095452583051340) (lf 6510288981) (lf 6510288981)) (node (lf 17181802716) (lf 7010510422517748121612) (lf 17181802716) (lf 17181802716))) (node (node (lf 5972877333) (lf 16644137080) (lf 5972877333) (lf 5972877333)) (node (lf 117111747322053) (lf 9150666019036560490540) (lf 117111747322053) (lf 117111747322053)) (node (lf 53332690018385) (lf 15301689444) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244337) (lf 8191102047635353419796) (lf 3244337) (lf 3244337))) (node (node (lf 87046201075363972919820304) (lf 8855355975473992138780) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 118760746303624) (lf 1116998268757737530) (lf 118760746303624) (lf 118760746303624)) (node (lf 66527500754985) (lf 828744803935240200) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391845) (lf 882787997316579350) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1613957) (lf 1138728) (lf 972878685722574886) (lf 1613957)) (node (lf 16040452267) (lf 1026930672914726952) (lf 16040452267) (lf 16040452267)) (node (lf 117112149942421) (lf 954873079279550536) (lf 117112149942421) (lf 117112149942421)) (node (lf 111830139851395718072385586) (lf 74773770665992) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5435957261) (lf 1026932874555457612) (lf 999917876880851032) (lf 5435957261)) (node (lf 12886466734) (lf 7379562415175108132908) (lf 12886466734) (lf 12886466734)) (node (lf 136904298930377) (lf 1008922871877861460) (lf 136904298930377) (lf 136904298930377)) (node (lf 3514795) (lf 101164465651724) (lf 3514795) (lf 3514795))) (node (node (lf 87421711769747) (lf 7379472334386467536924) (lf 87421711769747) (lf 87421711769747)) (node (lf 1630279) (lf 918844280247222326) (lf 1630279) (lf 1630279)) (node (lf 7181475939) (lf 792710508485935116) (lf 7181475939) (lf 7181475939)) (node (lf 3440961) (lf 882786896194338836) (lf 3440961) (lf 3440961))) (node (node (lf 1876141) (lf 8486511165991677591580) (lf 1876141) (lf 1876141)) (node (lf 100344827939109294114897932) (lf 1117009263874179130) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 109412288176133265261609002) (lf 747672307484590088) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3309935) (lf 7010528444612839030810) (lf 3309935) (lf 3309935)))) (node (node (node (lf 109960357789828) (lf 117656804573238) (lf 972868785957175334) (lf 109960357789828)) (node (lf 106114751783085) (lf 1035944469373550632) (lf 106114751783085) (lf 106114751783085)) (node (lf 103367511405016791359471638) (lf 8855473093253559795784) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986798647) (lf 7969660049559096819724) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403094675) (lf 1080981567642140758) (lf 1071961172301447230) (lf 10403094675)) (node (lf 140750441922744) (lf 7822338316140471222316) (lf 140750441922744) (lf 140750441922744)) (node (lf 122059885199514) (lf 136353669906516) (lf 122059885199514) (lf 122059885199514)) (node (lf 3293455) (lf 828744804740546580) (lf 3293455) (lf 3293455))) (node (node (lf 85837127663781805736280076) (lf 10469425180) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8486430125394151096454) (lf 1026937269984591926) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369789637) (lf 5460866824533992112136) (lf 15369789637) (lf 15369789637)) (node (lf 3195211) (lf 855766396733489174) (lf 3195211) (lf 3195211))) (node (node (lf 57727649128487) (lf 94561892663336) (lf 57727649128487) (lf 57727649128487)) (node (lf 6376005711) (lf 16643981370) (lf 6376005711) (lf 6376005711)) (node (lf 15906676941) (lf 747672310303211528) (lf 15906676941) (lf 15906676941)) (node (lf 3506553) (lf 972868784883023904) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1335429) (lf 954848892238331932) (lf 972881979022753824) (lf 1335429)) (node (lf 90673421238059478307651596) (lf 7113981992) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 53331750363153) (lf 116561118134336) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856913457) (lf 882806691161735176) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 112711552868493) (lf 136348770959418) (lf 972874282441506864) (lf 112711552868493)) (node (lf 12349489300) (lf 1117018059967332392) (lf 12349489300) (lf 12349489300)) (node (lf 9076798001593970114710) (lf 8412724216084984234060) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007675) (lf 7969687071156861091852) (lf 1007675) (lf 1007675))) (node (node (lf 1237015) (lf 15436177510) (lf 1071967769371410506) (lf 1237015)) (node (lf 55530505183301) (lf 9150593961442522431532) (lf 55530505183301) (lf 55530505183301)) (node (lf 12913153249393488019486) (lf 126458870415456) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3260711) (lf 891794094777696276) (lf 3260711) (lf 3260711))) (node (node (lf 10671579287) (lf 7822320292945868685340) (lf 10671579287) (lf 10671579287)) (node (lf 57729259970569) (lf 15301640246) (lf 57729259970569) (lf 57729259970569)) (node (lf 1071983720075411622) (lf 7010429355525432049672) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3162463) (lf 891813891356016662) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1409392645) (lf 9328607272) (lf 765703203097755686) (lf 1409392645)) (node (lf 4228259887) (lf 954868679756480552) (lf 4228259887) (lf 4228259887)) (node (lf 1728707) (lf 131954281152576) (lf 1728707) (lf 1728707)) (node (lf 140753663541424) (lf 7453367386077380771848) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 1695883) (lf 954873081225707592) (lf 1071964475802632260) (lf 1695883)) (node (lf 4094124077) (lf 1026915279751790636) (lf 4094124077) (lf 4094124077)) (node (lf 6510288969) (lf 13691076684) (lf 6510288969) (lf 6510288969)) (node (lf 17248952545) (lf 828755799320117260) (lf 17248952545) (lf 17248952545))) (node (node (lf 2214764553) (lf 864776894657396764) (lf 2214764553) (lf 2214764553)) (node (lf 117111478853765) (lf 116553870164022) (lf 117111478853765) (lf 117111478853765)) (node (lf 12986944728738600517712) (lf 1080990361923174502) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3424567) (lf 7969786154746709934100) (lf 3424567) (lf 3424567))) (node (node (lf 1400995) (lf 8412670146501176623132) (lf 1400995) (lf 1400995)) (node (lf 99740291179273090748661770) (lf 1026930672914726970) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129454227497) (lf 675614716265152520) (lf 62129454227497) (lf 62129454227497)) (node (lf 3539301) (lf 972859989864153110) (lf 3539301) (lf 3539301)))) (node (node (node (lf 581639) (lf 900814488306286603) (lf 7231979452087373643814) (lf 581639)) (node (lf 8781505959783715651750) (lf 13422362664) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510330671253) (lf 963880278534307912) (lf 121510330671253) (lf 121510330671253)) (node (lf 1859795) (lf 5534689831825006821388) (lf 1859795) (lf 1859795))) (node (node (lf 3288604689) (lf 1008922874092453972) (lf 130854232637544) (lf 3288604689)) (node (lf 12819218590) (lf 8265006130714777223212) (lf 12819218590) (lf 12819218590)) (node (lf 1117012018962530504) (lf 8486529211176512684116) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3227913) (lf 1071957875780075532) (lf 3227913) (lf 3227913))) (node (node (lf 711654513434574986) (lf 774704904928591900) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 98531217821735768226848774) (lf 109958276907062) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15369789603) (lf 792716006044074006) (lf 15369789603) (lf 15369789603)) (node (lf 3547567) (lf 909808493958610964) (lf 3547567) (lf 3547567))) (node (node (lf 30239724216359) (lf 123155772080156) (lf 30239724216359) (lf 30239724216359)) (node (lf 130305886871693) (lf 14362001466) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315742821) (lf 855758700152094728) (lf 7315742821) (lf 7315742821)) (node (lf 3457393) (lf 101165405175834) (lf 3457393) (lf 3457393)))) (node (node (node (lf 221195) (lf 9329000502) (lf 101166479114282) (lf 221195)) (node (lf 132504104607917) (lf 14227767336) (lf 132504104607917) (lf 132504104607917)) (node (lf 122610110881991) (lf 1117002666804592712) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577781975) (lf 5682272791614206427148) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013723795) (lf 1080987065200279648) (lf 999903577860980798) (lf 12013723795)) (node (lf 4765294659) (lf 918828889097732140) (lf 4765294659) (lf 4765294659)) (node (lf 6510321693) (lf 1026938369899003990) (lf 6510321693) (lf 6510321693)) (node (lf 3277079) (lf 7969669061156398088212) (lf 3277079) (lf 3277079))) (node (node (lf 86321998758028) (lf 1026906483658801180) (lf 86321998758028) (lf 86321998758028)) (node (lf 1646665) (lf 1117009263874179126) (lf 1646665) (lf 1646665)) (node (lf 61029942616135) (lf 6124949611188743929864) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490125) (lf 82470351667222) (lf 3490125) (lf 3490125))) (node (node (lf 1333122667058085896) (lf 963864884028997672) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 7449731147) (lf 8265042170506912530496) (lf 7449731147) (lf 7449731147)) (node (lf 1957999) (lf 8781397851398063046664) (lf 1957999) (lf 1957999)) (node (lf 3375485) (lf 1071950177184858144) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 548869) (lf 3506557) (lf 96764002959392) (lf 548869)) (node (lf 90067113590792198824411146) (lf 1116987273641295912) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972619) (lf 7896125303430559924288) (lf 14966972619) (lf 14966972619)) (node (lf 13503521126143398363182) (lf 765686708812726280) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1400971) (lf 1105974) (lf 101166881570864) (lf 1400971)) (node (lf 1080961229026328720) (lf 1117010363385823272) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 135804250415255) (lf 7896161338824648720460) (lf 135804250415255) (lf 135804250415255)) (node (lf 1693419988264583256) (lf 7231799293808627335180) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1220629) (lf 1080989264223535204) (lf 972885277557784644) (lf 1220629)) (node (lf 13624713411) (lf 8265096202707324796972) (lf 13624713411) (lf 13624713411)) (node (lf 1810645) (lf 1080981565830152278) (lf 1810645) (lf 1810645)) (node (lf 3277083) (lf 828747003763834900) (lf 3277083) (lf 3277083))) (node (node (lf 1302559) (lf 7379562406379015110684) (lf 1302559) (lf 1302559)) (node (lf 48933703852103) (lf 1117010363385823286) (lf 48933703852103) (lf 48933703852103)) (node (lf 108203214782563847118798886) (lf 7305541231908302716936) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342673) (lf 7969741119849947774998) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597575) (lf 1035913685531148316) (lf 108857020432416) (lf 1597575)) (node (lf 11611234445) (lf 109955995090984) (lf 11611234445) (lf 11611234445)) (node (lf 101553901350691461164236816) (lf 117660629778496) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13577312605488510992464) (lf 101164197412872) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7527046280383705464964) (lf 1026926277485690944) (lf 891817192172601406) (lf 7527046280383705464964)) (node (lf 11437512780695877238806) (lf 15435874344) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 5973401685) (lf 123158993305676) (lf 5973401685) (lf 5973401685)) (node (lf 893021) (lf 891789696731185164) (lf 893021) (lf 893021))) (node (node (lf 118208171532435) (lf 1117024658043895920) (lf 1071975465952804952) (lf 118208171532435)) (node (lf 97926681115941660810297348) (lf 125355869110316) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321423) (lf 136354475212896) (lf 15101321423) (lf 15101321423)) (node (lf 3260715) (lf 81370840039444) (lf 3260715) (lf 3260715))) (node (node (lf 14966841503) (lf 8855337961075482624028) (lf 14966841503) (lf 14966841503)) (node (lf 99135754527527676485877828) (lf 1117024657037197366) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66527500755045) (lf 8191020976244990836744) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375457) (lf 855766397941694486) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1122437) (lf 9329000488) (lf 8191147093527231856678) (lf 1122437)) (node (lf 7449468967) (lf 1080969471201902632) (lf 7449468967) (lf 7449468967)) (node (lf 48933972254741) (lf 8486421118188385828936) (lf 48933972254741) (lf 48933972254741)) (node (lf 974947) (lf 7969885227341442498568) (lf 974947) (lf 974947))) (node (node (lf 1695903) (lf 1026930675532202056) (lf 1071965575314260038) (lf 1695903)) (node (lf 1564735) (lf 864785690750566444) (lf 1564735) (lf 1564735)) (node (lf 136903762043093) (lf 8412679184486756958292) (lf 136903762043093) (lf 136903762043093)) (node (lf 3195139) (lf 7305703363693911605260) (lf 3195139) (lf 3195139))) (node (node (lf 1261056275651919880) (lf 1035913683047612444) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 125908377182341) (lf 136347495383094) (lf 125908377182341) (lf 125908377182341)) (node (lf 123709958095064) (lf 1117024657037197418) (lf 123709958095064) (lf 123709958095064)) (node (lf 3473723) (lf 101165002719252) (lf 3473723) (lf 3473723))) (node (node (lf 15235080355) (lf 116558702215196) (lf 15235080355) (lf 15235080355)) (node (lf 1679437) (lf 112157300195386) (lf 1679437) (lf 1679437)) (node (lf 66528037642281) (lf 693629111553441800) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359083) (lf 101165404782618) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1122313) (lf 11543863340) (lf 855775195645329446) (lf 1122313)) (node (lf 35737416572945) (lf 112157300195368) (lf 35737416572945) (lf 35737416572945)) (node (lf 990910679573102740) (lf 123158724870216) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 958565) (lf 6493920523659648335884) (lf 958565) (lf 958565))) (node (node (lf 11879456905) (lf 14228185172) (lf 8781532989073698357310) (lf 11879456905)) (node (lf 1441187619047604256) (lf 105564659515436) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14967005339) (lf 1035944469642133588) (lf 14967005339) (lf 14967005339)) (node (lf 3260685) (lf 1071933684510752780) (lf 3260685) (lf 3260685))) (node (node (lf 15944730714125) (lf 900805692213346332) (lf 15944730714125) (lf 15944730714125)) (node (lf 118211393167559) (lf 1008918473160097846) (lf 118211393167559) (lf 118211393167559)) (node (lf 57731139264581) (lf 972874284387729456) (lf 57731139264581) (lf 57731139264581)) (node (lf 3211591) (lf 1071938082557460500) (lf 3211591) (lf 3211591))) (node (node (lf 88859811120685952352403462) (lf 126454307012636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1062962225558880396) (lf 1117015860944044090) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584194605) (lf 999873890375434248) (lf 7584194605) (lf 7584194605)) (node (lf 3539315) (lf 891797393983979546) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 286739) (lf 85771235426332) (lf 12348686368) (lf 286739)) (node (lf 95668988559498) (lf 109955995058216) (lf 95668988559498) (lf 95668988559498)) (node (lf 16040845519) (lf 918839884214009920) (lf 16040845519) (lf 16040845519)) (node (lf 131957436235950) (lf 828759097586614280) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 42334217707533) (lf 109960491499578) (lf 1071957878195994672) (lf 42334217707533)) (node (lf 3959873587) (lf 123152416636968) (lf 3959873587) (lf 3959873587)) (node (lf 135804653068439) (lf 954875278302806092) (lf 135804653068439) (lf 135804653068439)) (node (lf 141303956054201) (lf 6272586616372495335436) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 117108525670547) (lf 15301640203) (lf 8781560015069509140550) (lf 117108525670547)) (node (lf 14161600707) (lf 116559775957036) (lf 14161600707) (lf 14161600707)) (node (lf 15101305037) (lf 136353804124246) (lf 15101305037) (lf 15101305037)) (node (lf 3490077) (lf 7969687075554907602964) (lf 3490077) (lf 3490077))) (node (node (lf 6375612447) (lf 8265006121918684200988) (lf 6375612447) (lf 6375612447)) (node (lf 48933166964745) (lf 123152416636982) (lf 48933166964745) (lf 48933166964745)) (node (lf 127008828350631) (lf 630578721601978376) (lf 127008828350631) (lf 127008828350631)) (node (lf 3473749) (lf 8781415873493153955862) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1335443) (lf 10470088732) (lf 6979977248) (lf 1335443)) (node (lf 15906250925) (lf 126450682773544) (lf 15906250925) (lf 15906250925)) (node (lf 14430150867) (lf 123158187999296) (lf 14430150867) (lf 14430150867)) (node (lf 13577312604388730732592) (lf 7453340364479616499720) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1187979) (lf 1080969473014235200) (lf 999903583229689918) (lf 1187979)) (node (lf 34638576115755) (lf 1117024657037197352) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120901719) (lf 9150611993433217990732) (lf 8120901719) (lf 8120901719)) (node (lf 2105581) (lf 1071933684510359564) (lf 2105581) (lf 2105581))) (node (node (lf 117658348609670) (lf 16107266160) (lf 117658348609670) (lf 117658348609670)) (node (lf 117111747289283) (lf 1080958476085968940) (lf 117111747289283) (lf 117111747289283)) (node (lf 1008928926440472734) (lf 126459138850916) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3457325) (lf 7010510426915794632724) (lf 3457325) (lf 3457325))) (node (node (lf 6509830173) (lf 8265060165114212745244) (lf 6509830173) (lf 6509830173)) (node (lf 119310502109321) (lf 1026926274868150330) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129454243913) (lf 6124994647185017716744) (lf 62129454243913) (lf 62129454243913)) (node (lf 3514795) (lf 7453367393773962166294) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221601413) (lf 136348770959400) (lf 891813892429758502) (lf 13221601413)) (node (lf 16040468655) (lf 954873077803057192) (lf 16040468655) (lf 16040468655)) (node (lf 102762974726248130400518164) (lf 7896161336625625464904) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1007699) (lf 8191264170624869285896) (lf 1007699) (lf 1007699))) (node (node (lf 1140957193) (lf 13422878792) (lf 122058139484240) (lf 1140957193)) (node (lf 11732417495893667069982) (lf 1080958476085575724) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123709622493385) (lf 117661971955796) (lf 123709622493385) (lf 123709622493385)) (node (lf 3350935) (lf 855785093665898508) (lf 3350935) (lf 3350935))) (node (node (lf 85231410240267290920763402) (lf 774704901438930972) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8412670170696942895236) (lf 1008911876090232886) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 140752589652184) (lf 666607519896076296) (lf 140752589652184) (lf 140752589652184)) (node (lf 3350935) (lf 7969849205141493235732) (lf 3350935) (lf 3350935))) (node (node (lf 15369347235) (lf 9150548916650155622428) (lf 15369347235) (lf 15369347235)) (node (lf 44535388872717) (lf 1035944469373550650) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751488355205487591464) (lf 7453178234893030866952) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3162479) (lf 828753601236353050) (lf 3162479) (lf 3162479)))) (node (node (node (lf 79174032212100) (lf 112159514787894) (lf 8781559997477323096102) (lf 79174032212100)) (node (lf 91882494582086001678942224) (lf 963886874261880872) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48934106488855) (lf 9150611991234194735176) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147479) (lf 7305577262904345001996) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812111379) (lf 1026938372113596502) (lf 972881979022901310) (lf 1812111379)) (node (lf 141300197695665) (lf 900814490588217388) (lf 141300197695665) (lf 141300197695665)) (node (lf 122060556353690) (lf 14227947604) (lf 122060556353690) (lf 122060556353690)) (node (lf 3211535) (lf 675621310113693716) (lf 3211535) (lf 3211535))) (node (node (lf 33537319477261) (lf 1026906483658768412) (lf 33537319477261) (lf 33537319477261)) (node (lf 127008023044291) (lf 13690830902) (lf 127008023044291) (lf 127008023044291)) (node (lf 13134604257418382426180) (lf 122058139672670) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3342663) (lf 747680004065984534) (lf 3342663) (lf 3342663))) (node (node (lf 126455515504774) (lf 131951865233436) (lf 126455515504774) (lf 126455515504774)) (node (lf 1695823) (lf 15435874362) (lf 1695823) (lf 1695823)) (node (lf 16175177957) (lf 7010510420318724866056) (lf 16175177957) (lf 16175177957)) (node (lf 3424633) (lf 792724797103849504) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1106053) (lf 864776899690758172) (lf 882809985133166624) (lf 1106053)) (node (lf 11068316686594672508940) (lf 123151745204264) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 62127843418185) (lf 8265096213702441074752) (lf 62127843418185) (lf 62127843418185)) (node (lf 131407076245678) (lf 8191147077034557440008) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 81000833945388945089052676) (lf 9329000506) (lf 855780693203468336) (lf 81000833945388945089052676)) (node (lf 12416606357) (lf 1035953265466703912) (lf 12416606357) (lf 12416606357)) (node (lf 9076798002144061571222) (lf 8412679180088710447180) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905708208312) (lf 7231817308207136849932) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 14295474325) (lf 1117019160754192486) (lf 972886378143219782) (lf 14295474325)) (node (lf 8338874188302428700867) (lf 117659287601196) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14832738461) (lf 1035951066711900256) (lf 14832738461) (lf 14832738461)) (node (lf 3162407) (lf 792714901499150356) (lf 3162407) (lf 3162407))) (node (node (lf 4228112407) (lf 9150449837458353291292) (lf 4228112407) (lf 4228112407)) (node (lf 44535120437257) (lf 1035953265466703926) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805189808295) (lf 6124985639985762959368) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408215) (lf 792716004769005590) (lf 3408215) (lf 3408215)))) (node (node (node (lf 872488965) (lf 94560953106443) (lf 130849266532384) (lf 872488965)) (node (lf 1433647) (lf 475176) (lf 1433647) (lf 1433647)) (node (lf 1761491) (lf 126456722931776) (lf 1761491) (lf 1761491)) (node (lf 1153054011731837104) (lf 855758702970912776) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1695889) (lf 12886040640) (lf 107764488208452) (lf 1695889)) (node (lf 94905178124558541550600218) (lf 864785690750533676) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973385289) (lf 126457528238156) (lf 5973385289) (lf 5973385289)) (node (lf 17249018097) (lf 7453232280287582666764) (lf 17249018097) (lf 17249018097))) (node (node (lf 2214780937) (lf 774704900767809564) (lf 2214780937) (lf 2214780937)) (node (lf 125907840344261) (lf 131952938975276) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332690018337) (lf 9150666049822886068324) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309873) (lf 747678908983590932) (lf 3309873) (lf 3309873))) (node (node (lf 1335331) (lf 112160655638556) (lf 1335331) (lf 1335331)) (node (lf 118760746287240) (lf 12885426234) (lf 118760746287240) (lf 118760746287240)) (node (lf 57731273269289) (lf 7010438362724686807048) (lf 57731273269289) (lf 57731273269289)) (node (lf 3424613) (lf 909809593470238742) (lf 3424613) (lf 3424613)))) (node (node (node (lf 73735) (lf 94567328596012) (lf 999900283486847014) (lf 73735)) (node (lf 12819226791) (lf 1035937872303685672) (lf 12819226791) (lf 12819226791)) (node (lf 121510599237829) (lf 9150539933640156676168) (lf 121510599237829) (lf 121510599237829)) (node (lf 2023651) (lf 972852293282758664) (lf 2023651) (lf 2023651))) (node (node (lf 2214731785) (lf 112159515033676) (lf 118759604682840) (lf 2214731785)) (node (lf 12886466718) (lf 7527136367765052981292) (lf 12886466718) (lf 12886466718)) (node (lf 9150593986187843240136) (lf 8855446078252865290324) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3547567) (lf 972878683977744396) (lf 3547567) (lf 3547567))) (node (node (lf 10671595675) (lf 7895981168451274506268) (lf 10671595675) (lf 10671595675)) (node (lf 56630687899719) (lf 963880277192015926) (lf 56630687899719) (lf 56630687899719)) (node (lf 7181492323) (lf 675621316220600340) (lf 7181492323) (lf 7181492323)) (node (lf 3473729) (lf 891794095449096212) (lf 3473729) (lf 3473729))) (node (node (lf 1876101) (lf 1008892085552283676) (lf 1876101) (lf 1876101)) (node (lf 121509793849541) (lf 14227767354) (lf 121509793849541) (lf 121509793849541)) (node (lf 109412288167125515646877738) (lf 765686706262507528) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3375473) (lf 765696604417376282) (lf 3375473) (lf 3375473)))) (node (node (node (lf 109960827576452) (lf 123154631229494) (lf 1071947978162110502) (lf 109960827576452)) (node (lf 132503030849709) (lf 116555346772008) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610110882003) (lf 9150620998433449492552) (lf 122610110882003) (lf 122610110882003)) (node (lf 7986667575) (lf 8191020978444014092300) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013707411) (lf 14362402902) (lf 8191327250706466537534) (lf 12013707411)) (node (lf 140750441922736) (lf 8265060173910305767468) (lf 140750441922736) (lf 140750441922736)) (node (lf 1810525) (lf 8412724221582542372950) (lf 1810525) (lf 1810525)) (node (lf 3326223) (lf 7010438369321756573716) (lf 3326223) (lf 3326223))) (node (node (lf 85837127663781805736230924) (lf 864776894657544220) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8486466154191170060422) (lf 1035944469373550646) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676933) (lf 5534653800828964536328) (lf 15906676933) (lf 15906676933)) (node (lf 3342667) (lf 82468741054486) (lf 3342667) (lf 3342667))) (node (node (lf 57727112241161) (lf 864785690750451752) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449747535) (lf 7527172407557188288576) (lf 7449747535) (lf 7449747535)) (node (lf 15906676909) (lf 7969741112153366380552) (lf 15906676909) (lf 15906676909)) (node (lf 3539321) (lf 999890383049900064) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1597573) (lf 963856091493089308) (lf 999903577189629984) (lf 1597573)) (node (lf 11068532865973856059404) (lf 131948911968296) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 101553310987325458780586000) (lf 8265105220901695832128) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 62129856716849) (lf 891813890416492552) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 95118293049477) (lf 1105978) (lf 972874283515314224) (lf 95118293049477)) (node (lf 34638307581975) (lf 15301640232) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 8486511192379956658252) (lf 1777753) (lf 1777753)) (node (lf 1007725) (lf 747674506507845644) (lf 1007725) (lf 1007725))) (node (node (lf 3691175955) (lf 131950724382826) (lf 118754235842640) (lf 3691175955)) (node (lf 55531042054213) (lf 123156845821996) (lf 55531042054213) (lf 55531042054213)) (node (lf 1576312652513787934) (lf 1080987063388291168) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3309863) (lf 909808493555613716) (lf 3309863) (lf 3309863))) (node (node (lf 12819095707) (lf 7896107269240841109532) (lf 12819095707) (lf 12819095707)) (node (lf 57730333810761) (lf 1080990361923141686) (lf 57730333810761) (lf 57730333810761)) (node (lf 1108012517094375590) (lf 7305577260705321746440) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3244383) (lf 101165136740374) (lf 3244383) (lf 3244383)))) (node (node (node (lf 4630618117) (lf 105562444922920) (lf 828759099599880230) (lf 4630618117)) (node (lf 7449485359) (lf 963875879145439272) (lf 7449485359) (lf 7449485359)) (node (lf 1728659) (lf 136352327729216) (lf 1728659) (lf 1728659)) (node (lf 140753663525040) (lf 882780299124572168) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 1302663) (lf 954873077803057163) (lf 108863999836230) (lf 1302663)) (node (lf 4094124061) (lf 94565113970732) (lf 4094124061) (lf 4094124061)) (node (lf 8120967257) (lf 9150666036628746534988) (lf 8120967257) (lf 8120967257)) (node (lf 17248952513) (lf 7305676342096147333132) (lf 17248952513) (lf 17248952513))) (node (node (lf 5972959253) (lf 900805692213231644) (lf 5972959253) (lf 5972959253)) (node (lf 125907571875973) (lf 123151745237046) (lf 125907571875973) (lf 125907571875973)) (node (lf 12986944728738600517664) (lf 15435907174) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3522871) (lf 792714905257377812) (lf 3522871) (lf 3522871))) (node (node (lf 1466531) (lf 8486457122796149047324) (lf 1466531) (lf 1466531)) (node (lf 12175328513094792527882) (lf 13422362682) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 66527500738633) (lf 7969669054559328321544) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359079) (lf 8781623039076013375510) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1122439) (lf 1026915282369413164) (lf 7305766428382346068006) (lf 1122439)) (node (lf 1450033) (lf 954875276826345512) (lf 1450033) (lf 1450033)) (node (lf 990910679573217476) (lf 9150548940839411433544) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1859763) (lf 5682263784414951669772) (lf 1859763) (lf 1859763))) (node (node (lf 5436088337) (lf 1026937272333533268) (lf 7305793463174249873470) (lf 5436088337)) (node (lf 1581121) (lf 8412580083304722071596) (lf 1581121) (lf 1581121)) (node (lf 1117015867454570696) (lf 1026937270387376212) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3293449) (lf 7453340366678639755276) (lf 3293449) (lf 3293449))) (node (node (lf 1286173) (lf 8855211860285916020764) (lf 1286173) (lf 1286173)) (node (lf 98531217821735768159698950) (lf 1117002666804314166) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15504007363) (lf 765696606900404250) (lf 15504007363) (lf 15504007363)) (node (lf 3178821) (lf 972858889278717972) (lf 3178821) (lf 3178821))) (node (node (lf 56628540153895) (lf 8855464061865049227292) (lf 56628540153895) (lf 56628540153895)) (node (lf 121509793800333) (lf 1026943867054456890) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315742797) (lf 882780298318970888) (lf 7315742797) (lf 7315742797)) (node (lf 3482023) (lf 101165405372442) (lf 3482023) (lf 3482023)))) (node (node (node (lf 352267) (lf 131948911968267) (lf 891806191687614506) (lf 352267)) (node (lf 132503030833297) (lf 1008923970718318632) (lf 132503030833297) (lf 132503030833297)) (node (lf 135804653084887) (lf 13422641224) (lf 135804653084887) (lf 135804653084887)) (node (lf 136356019618006) (lf 675616912067182604) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 14161207443) (lf 15033491552) (lf 1071961172301643838) (lf 14161207443)) (node (lf 5033730115) (lf 8855355984270085161004) (lf 5033730115) (lf 5033730115)) (node (lf 6241820749) (lf 8855464093750886432854) (lf 6241820749) (lf 6241820749)) (node (lf 3408153) (lf 8191029990041315360788) (lf 3408153) (lf 3408153))) (node (node (lf 120956816408724) (lf 85769020981276) (lf 120956816408724) (lf 120956816408724)) (node (lf 44535120453701) (lf 14227767350) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029942616103) (lf 6272523563778688778248) (lf 61029942616103) (lf 61029942616103)) (node (lf 3178833) (lf 6494001593950499291158) (lf 3178833) (lf 3178833))) (node (node (lf 1333122667527872520) (lf 1008900880973791272) (lf 1333122667527872520) (lf 1333122667527872520)) (node (lf 6375989319) (lf 8412616123096857378880) (lf 6375989319) (lf 6375989319)) (node (lf 62129856929895) (lf 7010528434717234380808) (lf 62129856929895) (lf 62129856929895)) (node (lf 3391869) (lf 101166881308704) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 155659) (lf 3539325) (lf 1071953475719790624) (lf 155659)) (node (lf 783720904639398026) (lf 11543085096) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040714443) (lf 8265060184905422045248) (lf 16040714443) (lf 16040714443)) (node (lf 132507192058063) (lf 7969759126551875895304) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1663115) (lf 442379) (lf 972878686393663536) (lf 1663115)) (node (lf 1080969475564880016) (lf 14362001448) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 122609976631495) (lf 8265096220299510841420) (lf 122609976631495) (lf 122609976631495)) (node (lf 1693419988130267224) (lf 7453160222693544607756) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 5704491029) (lf 1117018060974129252) (lf 107759119499332) (lf 5704491029)) (node (lf 14161584323) (lf 954857686116761644) (lf 14161584323) (lf 14161584323)) (node (lf 1810637) (lf 14362165334) (lf 1810637) (lf 1810637)) (node (lf 3293467) (lf 7010456383720266088468) (lf 3293467) (lf 3293467))) (node (node (lf 2214846491) (lf 7527136358968959959068) (lf 2214846491) (lf 2214846491)) (node (lf 57729796874311) (lf 14362001462) (lf 57729796874311) (lf 57729796874311)) (node (lf 108203214755541699262988326) (lf 7453115184498247565320) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3375445) (lf 8191102048734865047574) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1204363) (lf 85771235967004) (lf 108858631045152) (lf 1204363)) (node (lf 15906218155) (lf 116553870164008) (lf 15906218155) (lf 15906218155)) (node (lf 1728595) (lf 8412724209487914467392) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510992432) (lf 1071957875511640072) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7527046286980976582794) (lf 1035933476740448320) (lf 909831590682116158) (lf 7527046286980976582794)) (node (lf 11437512784544503480342) (lf 131948912394280) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 66526963769431) (lf 8486529206778466173004) (lf 66526963769431) (lf 66526963769431)) (node (lf 892989) (lf 909804095509102604) (lf 892989) (lf 892989))) (node (node (lf 86871553228934) (lf 1117024658312331376) (lf 86871553228934) (lf 86871553228934)) (node (lf 112713432342723) (lf 1035922479409578028) (lf 112713432342723) (lf 112713432342723)) (node (lf 123710025162959) (lf 1035953265735155812) (lf 123710025162959) (lf 123710025162959)) (node (lf 3309867) (lf 1071938082556870676) (lf 3309867) (lf 3309867))) (node (node (lf 999903581552459926) (lf 9150485866255372320796) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 119310502125765) (lf 16107044918) (lf 119310502125765) (lf 119310502125765)) (node (lf 57731273498697) (lf 666607518621007880) (lf 57731273498697) (lf 57731273498697)) (node (lf 3408225) (lf 7969849206241004863510) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221568645) (lf 131948911853575) (lf 8781442903887011250214) (lf 13221568645)) (node (lf 11879702699) (lf 1116998268757737512) (lf 11879702699) (lf 11879702699)) (node (lf 102762974726248130400632900) (lf 918844282260521032) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 974931) (lf 891787499989942280) (lf 974931) (lf 974931))) (node (node (lf 1695919) (lf 1035937874786959432) (lf 111063023091786) (lf 1695919)) (node (lf 35738356244535) (lf 1026915279751823404) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709622509769) (lf 963886875604074580) (lf 123709622509769) (lf 123709622509769)) (node (lf 3227907) (lf 7453277316283856453644) (lf 3227907) (lf 3227907))) (node (node (lf 1261056276323024904) (lf 1080949679992406044) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 8412670172896167502018) (lf 475190) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1153045214564942040) (lf 16107044970) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522875) (lf 7231979442191768993812) (lf 3522875) (lf 3522875))) (node (node (lf 12013887651) (lf 8265105201110486532124) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921925) (lf 13690830906) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129453998121) (lf 7010456377123196321800) (lf 62129453998121) (lf 62129453998121)) (node (lf 3391851) (lf 855768595756744730) (lf 3391851) (lf 3391851)))) (node (node (node (lf 2751537157) (lf 9328607286) (lf 8781505954281794551846) (lf 2751537157)) (node (lf 62126769446953) (lf 1080976068271767592) (lf 62126769446953) (lf 62126769446953)) (node (lf 1761367) (lf 8486529204579442917448) (lf 1761367) (lf 1761367)) (node (lf 958549) (lf 828743704692031500) (lf 958549) (lf 958549))) (node (node (lf 96766755176584) (lf 14227767307) (lf 7969885257028256448574) (lf 96766755176584)) (node (lf 1441187618913386528) (lf 7527172396562072010796) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 14966939803) (lf 8855473099850629562452) (lf 14966939803) (lf 14966939803)) (node (lf 3293453) (lf 972854492306014220) (lf 3293453) (lf 3293453))) (node (node (lf 18143888187405) (lf 918820090991263772) (lf 18143888187405) (lf 18143888187405)) (node (lf 127007486189767) (lf 1026932871938015286) (lf 127007486189767) (lf 127007486189767)) (node (lf 59930430971973) (lf 972874284790382640) (lf 59930430971973) (lf 59930430971973)) (node (lf 3227975) (lf 693636808134836246) (lf 3227975) (lf 3227975))) (node (node (lf 95668720124038) (lf 1080949679992946716) (lf 95668720124038) (lf 95668720124038)) (node (lf 1062970472097464460) (lf 15033172026) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7315693645) (lf 74773770272776) (lf 7315693645) (lf 7315693645)) (node (lf 3252619) (lf 909811792493494298) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548883) (lf 85770967105564) (lf 118759604551712) (lf 548883)) (node (lf 1417261) (lf 112155286749224) (lf 1417261) (lf 1417261)) (node (lf 53331750412361) (lf 9150503900445091135552) (lf 53331750412361) (lf 53331750412361)) (node (lf 1080995317645164718) (lf 7010555456314998652936) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 42333143932933) (lf 112159514787898) (lf 855780691592855600) (lf 42333143932933)) (node (lf 1466531) (lf 1080987063388209192) (lf 1466531) (lf 1466531)) (node (lf 135804116066455) (lf 8855392030659290234956) (lf 135804116066455) (lf 135804116066455)) (node (lf 140754200477912) (lf 6493947545257412608012) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 14295408787) (lf 15301959780) (lf 972886377069412422) (lf 14295408787)) (node (lf 15235342531) (lf 8265105209906579554348) (lf 15235342531) (lf 15235342531)) (node (lf 15101304989) (lf 1026943867457142880) (lf 15101304989) (lf 15101304989)) (node (lf 3211553) (lf 8781343814799604269076) (lf 3211553) (lf 3211553))) (node (node (lf 2080595991) (lf 8412580074508629049372) (lf 2080595991) (lf 2080595991)) (node (lf 57729259986953) (lf 1080987063388209206) (lf 57729259986953) (lf 57729259986953)) (node (lf 135805726941383) (lf 5534689829625983565832) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490133) (lf 828759098526138390) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597587) (lf 10469212171) (lf 130849266335776) (lf 1597587)) (node (lf 130304007577741) (lf 7114014760) (lf 130304007577741) (lf 130304007577741)) (node (lf 1745107) (lf 8855464081656258527296) (lf 1745107) (lf 1745107)) (node (lf 132507192107185) (lf 855758701360300040) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1187975) (lf 1116998270033264704) (lf 104465953521726) (lf 1187975)) (node (lf 34638576050203) (lf 16107044904) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287332425) (lf 125358016593996) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105565) (lf 6494001588452941152268) (lf 2105565) (lf 2105565))) (node (node (lf 2214780949) (lf 16644104312) (lf 2214780949) (lf 2214780949)) (node (lf 125907840311491) (lf 1116987273641803820) (lf 125907840311491) (lf 125907840311491)) (node (lf 1843297) (lf 1080989262411546724) (lf 1843297) (lf 1843297)) (node (lf 3522861) (lf 747678907372978196) (lf 3522861) (lf 3522861))) (node (node (lf 53330676293661) (lf 8412634117704157593628) (lf 53330676293661) (lf 53330676293661)) (node (lf 118760746303684) (lf 1035933474257109050) (lf 118760746303684) (lf 118760746303684)) (node (lf 62129454243881) (lf 6272568599774962565128) (lf 62129454243881) (lf 62129454243881)) (node (lf 3539297) (lf 882787995705966614) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1220741) (lf 1105960) (lf 909828290939273254) (lf 1220741)) (node (lf 11745452199) (lf 963880277192015912) (lf 11745452199) (lf 11745452199)) (node (lf 119311307530437) (lf 8265096218100487585864) (lf 119311307530437) (lf 119311307530437)) (node (lf 811091) (lf 972852292208951304) (lf 811091) (lf 811091))) (node (node (lf 2214731789) (lf 954875280517398604) (lf 12348883024) (lf 2214731789)) (node (lf 11732412989545260630046) (lf 1116987273641410604) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 136904298930389) (lf 8412724220483030745172) (lf 136904298930389) (lf 136904298930389)) (node (lf 3449251) (lf 882806691430170636) (lf 3449251) (lf 3449251))) (node (node (lf 10404098780955983101962) (lf 774704901707366428) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 8412670172895966150788) (lf 1080969471201902646) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1859683) (lf 74775045341192) (lf 1859683) (lf 1859683)) (node (lf 3375425) (lf 855765300040679444) (lf 3375425) (lf 3375425))) (node (node (lf 1876131) (lf 117658213859356) (lf 1876131) (lf 1876131)) (node (lf 100344827939109294114947140) (lf 116555346772026) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 61030076604459) (lf 693629114774667272) (lf 61030076604459) (lf 61030076604459)) (node (lf 3244399) (lf 7010510430214329516058) (lf 3244399) (lf 3244399)))) (node (node (node (lf 900799099506311300) (lf 116557292929078) (lf 91266445082662) (lf 900799099506311300)) (node (lf 91882494649641645491191824) (lf 1008922871206674472) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 52232641372183) (lf 125357748158536) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147447) (lf 7453151215494289850380) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812127763) (lf 1035945571099918422) (lf 999903577189777470) (lf 1812127763)) (node (lf 106115624272048) (lf 8855337969871575646252) (lf 106115624272048) (lf 106115624272048)) (node (lf 122060556288154) (lf 9150666041026793046100) (lf 122060556288154) (lf 122060556288154)) (node (lf 3244303) (lf 6124994653782087483412) (lf 3244303) (lf 3244303))) (node (node (lf 51129505521677) (lf 1080949679992520732) (lf 51129505521677) (lf 51129505521677)) (node (lf 127008023109831) (lf 963886874261880886) (lf 127008023109831) (lf 127008023109831)) (node (lf 13134604257418583777348) (lf 122058139721822) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 3408201) (lf 792716001010778134) (lf 3408201) (lf 3408201))) (node (node (lf 1035923583015338118) (lf 136349911810076) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436465227) (lf 868410) (lf 5436465227) (lf 5436465227)) (node (lf 16175177933) (lf 7305658325498614562824) (lf 16175177933) (lf 16175177933)) (node (lf 3449251) (lf 101166210138144) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138821) (lf 900805696441352220) (lf 909831583300042784) (lf 1138821)) (node (lf 11068532865974057410602) (lf 125351036895272) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 62128917192781) (lf 954868681233039424) (lf 62128917192781) (lf 62128917192781)) (node (lf 1974385) (lf 792708308187611144) (lf 1974385) (lf 1974385))) (node (node (lf 81000834017446539126980612) (lf 131948912001035) (lf 8781505959779352690736) (lf 81000834017446539126980612)) (node (lf 1466517) (lf 125351439925288) (lf 1466517) (lf 1466517)) (node (lf 9076770979996205891734) (lf 9150548943038434689100) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140754200232120) (lf 7305604284502109274124) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 14295408773) (lf 15436144742) (lf 1071965570348154950) (lf 14295408773)) (node (lf 1613893) (lf 1008900881645305900) (lf 1613893) (lf 1613893)) (node (lf 1826911) (lf 8855473106447699329120) (lf 1826911) (lf 1826911)) (node (lf 3211559) (lf 101165002129428) (lf 3211559) (lf 3211559))) (node (node (lf 6375596055) (lf 105563585773596) (lf 6375596055) (lf 6375596055)) (node (lf 57730333745221) (lf 125351439925302) (lf 57730333745221) (lf 57730333745221)) (node (lf 1108016365720846534) (lf 6493920521460625080328) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3490135) (lf 855785094336987158) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1409359877) (lf 94567328481320) (lf 828755801064947750) (lf 1409359877)) (node (lf 3288719403) (lf 900825483422728232) (lf 3288719403) (lf 3288719403)) (node (lf 14430134467) (lf 12885770304) (lf 14430134467) (lf 14430134467)) (node (lf 132507124990128) (lf 8781505937789120135176) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1302667) (lf 918844280247222283) (lf 999906881764573252) (lf 1302667)) (node (lf 94905178115550791936065562) (lf 900814488306368556) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8120901717) (lf 1080976068272013388) (lf 8120901717) (lf 8120901717)) (node (lf 17249018081) (lf 747674510937079820) (lf 17249018081) (lf 17249018081))) (node (node (lf 5972959255) (lf 85765531172892) (lf 5972959255) (lf 5972959255)) (node (lf 112713432342661) (lf 136350985551916) (lf 112713432342661) (lf 112713432342661)) (node (lf 53332689952801) (lf 131956697071716) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359031) (lf 828755799856988180) (lf 3359031) (lf 3359031))) (node (node (lf 2886000675) (lf 7896161312436369653788) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 963880277192015930) (lf 1663051) (lf 1663051)) (node (lf 66528037642341) (lf 7305586267904576503816) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457381) (lf 972859988790345750) (lf 3457381) (lf 3457381)))) (node (node (node (lf 188423) (lf 864785695783780396) (lf 101166210678822) (lf 188423)) (node (lf 16040452263) (lf 1080973869248479272) (lf 16040452263) (lf 16040452263)) (node (lf 121510599237781) (lf 116561655005256) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023635) (lf 999873891047030792) (lf 2023635) (lf 2023635))) (node (node (lf 3288473609) (lf 13691314252) (lf 1071975470918910040) (lf 3288473609)) (node (lf 105565935485086) (lf 7822284272944942678060) (lf 105565935485086) (lf 105565935485086)) (node (lf 1008925627905638600) (lf 9150593983432754987092) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3383707) (lf 999900281742016524) (lf 3383707) (lf 3383707))) (node (node (lf 10537361555) (lf 8264916049926136627228) (lf 10537361555) (lf 10537361555)) (node (lf 98530627489893313900199942) (lf 1008916274136809526) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15504023779) (lf 693635714730115092) (lf 15504023779) (lf 15504023779)) (node (lf 3506497) (lf 7969885233938512265236) (lf 3506497) (lf 3506497))) (node (node (lf 125355869618308) (lf 8855446047466539712540) (lf 125355869618308) (lf 125355869618308)) (node (lf 130305886871749) (lf 1008923970718318650) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941613) (lf 792708304429383688) (lf 1941613) (lf 1941613)) (node (lf 3408241) (lf 792718202181648410) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1138699) (lf 125353654517814) (lf 101166478917674) (lf 1138699)) (node (lf 132504104607919) (lf 1080980466318344232) (lf 132504104607919) (lf 132504104607919)) (node (lf 119311441748167) (lf 126457259802696) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130791) (lf 666609717644263436) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161191059) (lf 14362001419) (lf 972881980096708670) (lf 14161191059)) (node (lf 140750441873584) (lf 8412634126500250615852) (lf 140750441873584) (lf 140750441873584)) (node (lf 6510321749) (lf 9150593984532266614870) (lf 6510321749) (lf 6510321749)) (node (lf 3227925) (lf 7305586274501646270484) (lf 3227925) (lf 3227925))) (node (node (lf 86322065875085) (lf 900805692213379100) (lf 86322065875085) (lf 86322065875085)) (node (lf 8486466157489772093574) (lf 116555346772022) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 129757741859012) (lf 5682227753418909384712) (lf 129757741859012) (lf 129757741859012)) (node (lf 3375437) (lf 972859988789952534) (lf 3375437) (lf 3375437))) (node (node (lf 57727649128457) (lf 900814488306286632) (lf 57727649128457) (lf 57727649128457)) (node (lf 5302214727) (lf 7822320312737077985344) (lf 5302214727) (lf 5302214727)) (node (lf 15906480301) (lf 8191102041038283653128) (lf 15906480301) (lf 15906480301)) (node (lf 3187075) (lf 91266444738592) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138823) (lf 1008892087766876188) (lf 104460584468512) (lf 1138823)) (node (lf 11068532865974057410572) (lf 136347495350312) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 101553901283135817486237712) (lf 8412679173491640680512) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129722695761) (lf 101164197216264) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 112711552966797) (lf 475147) (lf 8781623053369664536624) (lf 112711552966797)) (node (lf 11437260579116744491030) (lf 126450951569448) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 53332287348821) (lf 1008918473831350348) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007709) (lf 765688905285763084) (lf 1007709) (lf 1007709))) (node (node (lf 3691241495) (lf 136348770959466) (lf 1071975465952673872) (lf 3691241495)) (node (lf 55531042086981) (lf 1026915280154820652) (lf 55531042086981) (lf 55531042086981)) (node (lf 12913153249393488019486) (lf 15033253984) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3408169) (lf 81369229426708) (lf 3408169) (lf 3408169))) (node (node (lf 14966579355) (lf 8265042150715703230492) (lf 14966579355) (lf 14966579355)) (node (lf 48933703852041) (lf 15435874358) (lf 48933703852041) (lf 48933703852041)) (node (lf 1108016365720617126) (lf 7453151213295266594824) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3277151) (lf 972878684648833046) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4630683653) (lf 117656804573224) (lf 7010555472807673069606) (lf 4630683653)) (node (lf 3154468903) (lf 1008911876090232872) (lf 3154468903) (lf 3154468903)) (node (lf 1744981) (lf 7822338331533634011208) (lf 1744981) (lf 1744981)) (node (lf 958563) (lf 7969876220142187741192) (lf 958563) (lf 958563))) (node (node (lf 1433735) (lf 963880277192015879) (lf 972886383511928902) (lf 1433735)) (node (lf 4362575917) (lf 1080958476085542956) (lf 4362575917) (lf 4362575917)) (node (lf 8120901705) (lf 131955086458956) (lf 8120901705) (lf 8120901705)) (node (lf 17248821441) (lf 7453250294686092181516) (lf 17248821441) (lf 17248821441))) (node (node (lf 5972860937) (lf 918820090991149084) (lf 5972860937) (lf 5972860937)) (node (lf 125908377247941) (lf 125351036928054) (lf 125908377247941) (lf 125908377247941)) (node (lf 12986944727638820388896) (lf 9150666050922397696102) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3359035) (lf 855785094202769428) (lf 3359035) (lf 3359035))) (node (node (lf 1859747) (lf 954848890023739420) (lf 1859747) (lf 1859747)) (node (lf 13893214411) (lf 954875276826345530) (lf 13893214411) (lf 13893214411)) (node (lf 66527500738601) (lf 8191029983444245594120) (lf 66527500738601) (lf 66527500738601)) (node (lf 3457383) (lf 1071939182069088278) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1237127) (lf 1080958477897957420) (lf 7453340380972290916390) (lf 1237127)) (node (lf 35737416605737) (lf 963882476215304232) (lf 35737416605737) (lf 35737416605737)) (node (lf 990910679573217428) (lf 117661166649416) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1728691) (lf 666609712812425228) (lf 1728691) (lf 1728691))) (node (node (lf 5436219409) (lf 1026937272601968724) (lf 882809985938522174) (lf 5436219409)) (node (lf 35738356162593) (lf 8486367059599694495788) (lf 35738356162593) (lf 35738356162593)) (node (lf 1117015867454554312) (lf 8855464092651374805076) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3178765) (lf 7969849200743446724620) (lf 3178765) (lf 3178765))) (node (node (lf 18143888236565) (lf 9150359765465805717532) (lf 18143888236565) (lf 18143888236565)) (node (lf 113812943986883) (lf 13422362678) (lf 113812943986883) (lf 113812943986883)) (node (lf 15504007331) (lf 96764875374624) (lf 15504007331) (lf 15504007331)) (node (lf 3195205) (lf 81370840432660) (lf 3195205) (lf 3195205))) (node (node (lf 88858040197222780681601030) (lf 125354795368476) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 130305886822541) (lf 1035951066443415610) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315742765) (lf 891787497707929608) (lf 7315742765) (lf 7315742765)) (node (lf 3359091) (lf 7453340374375221149722) (lf 3359091) (lf 3359091)))) (node (node (node (lf 614411) (lf 131950724382774) (lf 972870984980430890) (lf 614411)) (node (lf 132504104607889) (lf 1026938369496236072) (lf 132504104607889) (lf 132504104607889)) (node (lf 122610110881943) (lf 9150666034429723279432) (lf 122610110881943) (lf 122610110881943)) (node (lf 2039929) (lf 6272568601973985820684) (lf 2039929) (lf 2039929))) (node (node (lf 12013756563) (lf 15033171979) (lf 891820483728162884) (lf 12013756563)) (node (lf 5033746499) (lf 9150503889449974857772) (lf 5033746499) (lf 5033746499)) (node (lf 6241820701) (lf 125358687682646) (lf 6241820701) (lf 6241820701)) (node (lf 3490073) (lf 675621314945531924) (lf 3490073) (lf 3490073))) (node (node (lf 120956816408716) (lf 1080949679992553500) (lf 120956816408716) (lf 120956816408716)) (node (lf 48933166964805) (lf 1008923970718318646) (lf 48933166964805) (lf 48933166964805)) (node (lf 57731273252903) (lf 6493884492663606050824) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211601) (lf 828753600967917590) (lf 3211601) (lf 3211601))) (node (node (lf 58827831877675) (lf 1026915279751708712) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731143) (lf 900825485704495168) (lf 7449731143) (lf 7449731143)) (node (lf 62129856929871) (lf 7231889363602151653384) (lf 62129856929871) (lf 62129856929871)) (node (lf 3416479) (lf 855780690384781344) (lf 3416479) (lf 3416479)))))))
set_option maxRecDepth 524288 in
private def p33253 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x144c8d741c58cf207128cac0852329461604291848153020405440a5810202920f3c06103cd0f0e04383c283d701840f541e980c207a2106c0850419081e042820684130214104420b810a082a1b9c06306e5049e02f8126825b017c09640a38102028a050c0810141029e04080a68257017c095412980be04a2038c05d00e1056e041815a86eb018c1ba437780c60dda1b8c06306e1496633b91b0a2d70c2c8b55155808a45520f7c06103dd495e6cf81651b0d1c6e02f871a8e5b1f7439652558d7618f2929c6bf227148762658f1d8cf21a3a3a5c74b02c2057c737474b9d4e059478e437980c60de23a4c52d0e3b10d427847198f421d2a167d21d0e39077e1218191055e077c16787190fce1d223bac74d0ee949460dc81d6a49f0da424b51c1870e47a2378c05d008a01c2037c05d00dd02ae37880aa80db010402e806c80df131c0375181816202f48e04767808a460204bc767012d01d60238074a49b187420f524b8bfa2aba924c7630db148d602a807f0d9a48d20f1c1e30155491e11f81dea48b1d943b9c7f90ee5490e042824701911bae02a80ab0dd61fdc36c806b00064892920c24b05b548fe263854ca47b018412480c8a4770e5420e5239853a219a91bc0b5050d07b603081eca46b0fbc02a82ff07120d62919c77d083d48c63b38092a3b3021412991d88deb1bd4055522f88b2137a916c5cf077948ae29b914e8d930154364522984c2098c52452278dd602aa912d1cb03c10b3638c87e70e920b32911c11508c51f863ff87e10ca5477616f8270a377030c05e91baa3a714dc21141e3a3ba078a362c0130156474c36247278f421c9a910c24d0c2948460dd9210a43f017c0d1847f02511d863f387608edb1d343b6521d8f421c1a3b3c76701551bb637680aaa3ab0abc05591d50299453e0558423229e1baa90dc24d0c65481e0429206a4334824173521781c60a02908c085242108161578204a3f701848fd521580fa0812909c2bf04be0b9a908c24704191d063ff8740a41f1e143a686e8a41b1c9c3d086e6a417038c1158280a3cb0204071822b23c948263c487528d971b2c3c252078382093c10652058492079a901c68324031aac3f587ff0ff91c863ee8720a3ff02c405e91e0a3fb0da424d46d38da61e3a8fdc249237547e68c7853c8fdb099c17047898fde1fb2379c6f301551cfe3ff87888daf0b8436b873ea3ef067416d471581c21c528e1c0b1016e470a8fac05f0342049a8f9c0c705b547c63f387188db71f9c36d406d81c201b237cc05701561be409151ef90121cfa8f6c0c505b51b863fc86e0a3d7471413651e5809602828eed1dd0e31476e02c91e48ecf1bac3fb86de8e2b020402080a08d9b1db4365c0ab0d9a1bd2361c7150e3a1b0c36586d90ed6476a377c6ef01551b2605586eb0dde1b0c36486d90ece476e8ed806aa3d302ac1ac86ef23cf1f9c3b351e5836e07828f1c2ff08de0d728f0c04300d9477e03091ba8df31be48eec7e70ddd1cd63658734a3b700141ac47058fa21c12381c7f90e0547660dd820c8ec71fdc3b151d78156475638191d38ff21bb28e8c2db04960bda8e7c0b105011c6e07881268df71bec3e8871aa39b1b2c38e47c78ffe1f1a8e5c71d01561b2c37951c9803200b40eb51c7875a01ca0efc1b703bd09ae13591c581561cc43fb86eaa387012405051c1808a01b28dfc0b101660b6a8dec06104aa46ee0dc81e680e7017403947db80c209540dc81e88da3189c16ac6d10fb50b4e16a80c305a546e606282d6a36f0ccc39ec51108b91b5636a873c838b131434941c38386071433046d38da61fca8dac4fb035a14f28cfd19f0e7d46ce3d586d30eae0b8a8d8c6b50d1d1d3e8b680328daf1b5c3a751af885a13148d551ad885a144c8d5c11508bd46a63a7873790121cda342c6630d09469e28386b2a34b0484151478b8fde1e2a8d1c0ff0cc11bfe36986fea34301a42558dbca33f20243f4519d8a1e05fa3c9c8090f25466e13f82770191466633a84a9232f048423846cf8d56200436787b50ad546561278206a32714442f9833f07c1464626786b70d1d463e3f687ef0f5146362bb86b108b9462e33384a10852111a8c4c019005e0d228c3c085037646161288206a307122c2438102a3030174072806c87170e2c72783871c8945fe35b8696871745e4729838b1c8545f6136917b8e2a1fdc3985179873a0e14723517780c60dcc33d8370a2eb1da43e886faa2e702ec0608032a2e319942b7916f8d561ed43f78800a2db06f40df8660a2d7018c2018370a2d3018c34786770cf20de28b3c6330c7a09348b2c40d0191458e32a865b0929458635c8696a2bf0174036479b8fee1e6a8aec0f10231456e28683eaa2b3134c34b51578bee1aca8aac05d01ca01c28a9c41d22a31d8c8a7c7f70ef9126612686128927126432b8492a29b10dc21c9148a2971aac17087fd0ffe1d428a4c1d5039e00ca8a3c66f097a1a128a2c5150d65450e33186830ad645063f587b38ffe1eca89fc217227b1aac39687dd100544ee2fb91398a1a1aca89bc6630cda12b434251358cb6195c2ce859704ae079a899c6630cde1a12898c2c105862b82897c993057e2572896c431086600ca895c5df154d44a634d828d058e0ae415841ef8382093c0f7512783ba07e2340c6630d01328e20a84191945) (ReplayFast.packedGroup 6 0x3a8a7e3c2c711693a4e7498fc6a6df0a8c342936d8daa1fd29b5c08701061c729b4c6d308914d9e33c8692a6cb009c05b8126a6c702e40568284a6c30b543f252e3a5c61f8a9afd303088d3c1e33186810fd61ecc3e5864b0ad53a4e78381671d254d760af81611cd14d6e0b28ea8a6b309240f65245809a02923fdca7114ba0c6c52641c98bbe07fc3fd91ef0561071e0e381c90cc10ef61fb82ff06ba49141de53578b020d6a9aac3c326a7141c98a535180fe0fe43d6534f83ee415a9a6c5330a3d4d2e2de85b718e54d262d585b10b4a31aa9a3c5b70ade4d168a08682861f10dc244830f0cc10a9e02f82a6a357143c260842d23554d0e2a9856ca683014c939533f87920f1c735533d857e098c8a5533b8c4e4ce616a87f0854f018c249429f853e1924153520d8422483290ac23923ad4836049920d24294cde0c780ef02994cd63d58800a667014c01942cd848206dc14e82cd03c94cc61ff857b06b14cbe06380b503d2006c03842718c3a09c2996c19b01f204a2995c47b265310241bb530b88064c2a16bc19d05ad08be117828981c60292141c28901660a0a993c515013e060a992c40d09314c8e2a8856aa64310a424f8448a63f1ae4359531d8a161aca98dc50b25794c66285845ca62f1ad43485315886a13b2989c0f302b54c4622e930f8cb615da8dbc42f236d4c36217845ca6170c2c1b947c98f6a1f22984c6b50d650d462f6863c868f0d1c00e8350a60f1f9416a862c87b301341ec9305860a0d22981c78f10014c0635b86b2a5ff195434752fd8a0a10bc22f52bf8bb64afa97dc73f0f6615a43278446a5f310bc23152f7867e118a97ac42d08c14bce19c8464a5e31afc2a152ef8d761532976c7e50f8a1752975c42d08bd4ba635d86b2a5cf1afc17952e586724632971c78b08910b5e12882d6a5c30c8c96fc75f0efd1ea635e86b28f4f1e9c3d4873f25bb1e2422486470d094b6e0d8853e87a3105c2f183d0a5b3044c23152d78ab6156401952d58f7a1fea969c4b1088e0c5c1f552d1885e13aa904d20905c54b3e3c49132a59b098c10d52cb8e5a1d12964d2010d014b1e26891b0a58b01fc03c92c4a57f01fc03e92bea58b105c1e852c3835e05ca960c7890d094afe2a985d4a57b1afc35952bb84a247da95cc0590ed6479c8e686ef0012078295bc07f07f61eb27f1c50709e13ea618183a706e13dae02680a29ed33da40c78fa89ed33dac7b481971fc53dae0ca819103323daa7d4c19303223ea295ac6e10ec949261ac924900d545d602b846f0fba45d4091471982ce024a06bc03901ae07dc1cd806a859708ec16f86f30e320b2a959c50f03054ac60cd80f902b54abe2fb83e88a9702d405986108a8b152c3578544a55b03fc0ad52ab8336049a954c4350a06148c27552a783ae0a3c14d52a5834a14b2951c02f01ea03dc1bc92a18b12163c330529f8ac2198294ec5130d654a6e036817aa5330c3c1868660a3ab01f412091d4a52f0c241a452958a2605fa949c2ed0d654a46142928f8d7a0bca946c3f30f594a2e0d18126a51346a417052878032457a942c01722bd4a0e17482d0a5030934140527f8bde1aca93ec5110d6549ee2f79144a2cb06948b25279898610b48db52778a72107293ac2fb06ad49ce184834ca4e313f4355526f83c200441ac516584b24592936c3cd012949ae1498660a4d308c43595267a3de1fea932c3030691498e018834aa4c345b40eb517d847215f430d917d03c1497e2378122a4671eb4919525d86060de292dc6db00d5495e205923b86060dca91ac04522bd48b62bf922785f60d62912c7590d55478e3be841ca3c345bc2b651dd8be645128e9c3030695194e36a8652a2f30c0c1a651318d561d64171430986120c1c330512f83261eb2404c6b50d2d201e021915e900b20043d5853a90070a6492b409780f2025a3ffc0592449078e02c81e28ffb0fdc91a46c380b61b0a0efc05903bd081603e82048ff3036491d47f787e6474a3f7c23b23b91f9e03f922c8fbb0fe48f147d3873e45e2035c05500d5175634c85d48ba71a642e945d18d3217422b6c6650ad9053603d814c829f01ec0a7415180f605421acc05b06b1024e03c8092877701fc1dd435780b60d5a1aec05b06b90d6e02d835a83cb01640f241e180b20782091c05702450ee603f83b8812b01e404a444b8cce112a226c667089911263338448877b01fc1de46838cc61a0a158c69b05610ade34d82b6856b1a6c15a42b38d360aca343c6630d0d111e33384468fa344c4897456f8cca15ba2b4c6650ad115ae332856a8f9b017c8f0473b8fde1cea3dac7ef0f691f2e3ff87fc8e571ffc395470b8ffe1c2a009c7e700251f063f387c08def1f9c37b47ad8fee489a3b8c7f70f991d6e3fb87708eb31d6c3ac47478eb61d1a397c75b0e5d1c8e3ad87228e031d6c38047ab8f5a1eaa3cbc7ad0f2d1e3e3d6878e8ef71eb43bd470d8f5a1c323e2c7dd0f951efe3ee87be8ef31f743bc47b78fba1eda363c8090d8d1ef640487c48f4720243de474d8e9a1e8a3c2c74d0f091e863d087d28f871e843e1479f8fa21e7a389c7d10e251d7e3fc875e8d57201c3554801900a1aaa3fec7fd0d551fee3fd86aa8fcb200c35547e390021aaa329c7e50ca51f7e3f186528d8f1f7c32940138d8e004a923c059248d48160309204a35f)) (q (ReplayFast.packedGroup 6 0x19e49f8c2a926e94fbe2148446a7db099c17348ef9b6204cc6cb48738c22167a41fc8ef10e6077441f53eb886a125a9f4ce21026e36ca78bcef31e2e366402f805d27cf04bc6d94f1780be3bcc02e8dd89de73c5c09a813b1de53c5e78b81311ee1048e0f286fb02454f966dd812f1b41379602f805d1b7e37940978da4a33343042c090d88f4b1e948cc4ef9826a04ec77c53e3871e3ee29f0cfed27bf374c0f98dd69fdb07d40fb8feca7bb142435953db80c201747928f1103ea364a9eccf3d1b2e07d479453d78aae16723d2c7930f494f5611c87fe8d871b0c0f051a9a3520b8a9e9c19b090604a29e8c50903054f3e17d837f06ad4f3620e925ba4b61e029e1c0412785471e02391c6a79745cc1b953c988160dca906d00503e23fda393c0b501661852383c0ed02ca053a0a6c1c303cd000615782110e0e0534000800d24191c1e38387050e4e1b9410280030125483611b920ca78f0c4c33053c5847e079231dc05106960d3c22c83b28c6f18dc356863aa787038403853c183624efe9048686a77b101c18983c2a7771f943e285d091bb23740838820a7731fac3d98568a76f010c03953b5863a4ece2a98568a763143c2a453af8d5a0bd2221c64f088615b21e9c2c307a54eb635893ab82fe05f402480a4a753155c2bb53058aee014c98243d38bd602443f2877907a54e9e195833d00654e9602680a8a17742ec713838321894e8e33c9374925b37ac8258383209907e63dd872303f121ee48480b90052079c432937f104e21ec43f884b124e244a43dc90910ca4dfc413887b108602ec05c88450c1e17f486d487b921221949bf8827017602e4043808510f641ec864860f1222173c86d487b921202e4432937f104e02ec30780b90052079c49390db0bfa21ea493c1dd20ad2426432937f125a242442985af12352426432937f121219dc49689330b8a214a484c86526fe209c9ba8909124e212c2df81d31209242643289090b6e17140e988409213209c9ba8865109a16ec0e98908a74319dc9ba539f8cc612e427d9388a73b41ec76c82112115219643288a0a7371e1c9ccc79308e14e5e0908e84a6cf13fc08393869f5f132c9b34e89810e020c28484ee9d0b3ebc74483c71d093ebe1e483cb1f5d4e5633b8690a70b0bfc362537b8052079a402c41710094dd635c8690a49f0a1417b4f37817602dc04380830cae14b42794ebb8cbe0a6a6aed3350a7923a6264936690cb22249c1886491bf0b14179486590ca209c46f8831124623a40ff85df051a0aec0408027002e021427f8d5d1d76059408c8f368fbf1f7c7b3c78f088d3c168ce936a9dd717b43594e7d8a2a0f9a46fc08101062256284817e90e30f34226486d9e2e3c140b08e66904f4d94154893310e22254432888910da39f405c802903ce0ba40e993930cde4dfc14c88df0fd61ecc47088230bc24dec4134e7d817200a40f3937f10fe4dfc17482990102020c0bd882911c3236c9ae82af1cf5234e2df914290db4dfc34d8081010a08cc2eb86b10bee17d4436887f123a19bc14688d291ab133422e48d3920a154c331884b05324dec2df87b10f6e1b1c3f884270d02127425b845f11c121b634d86631ece39f446986450cde21b443b881126ea0af4280916e91a71a6c46f87eb0f6623549bd88d31dd6208a46ac69b104e2354775c2bd270939f642288411072154c2db88ed8cde450a46fc6850d0612742db85ab0b8624044629137096e23b492788de912b21c4154893310ce2154337937f113222543f5887510752256438885526fe226414c9365055224cc4339393102619bc05c8081010a00a404187b303ce20ec2e288750fe21c8444a823304ba0ba40fc935d1cf60a74775815f02ca39f29bfc081010a09ec9bf48958bae17d42f8889526f6224a9c9c29927230204041817aa71f1ac4119487190e2228294ac08101064a528cec08101064672927c42d0cf6493a9c6c50b09824baa9c5c6050f421bca942c0ad250939ee04080831cf64d729c4d2c10fc54e1628088d0a6d702ec05b808701064dac96ec52d09dd4806043808107cd234633188d0919f154c2b54871855224cc43888cf1062236c0ff89229e0707fc46d4e9f85b60bd246dc0851e06236c0b081651e25236e7818081010a398c0af8e9e91a3480443a48cfa7064e1243ac5c50d0521c60408083233a21c446785151ecd21c628488d10bd60aec34d86630102020c0c08105022a21c446d8875259f12dc96787e291b7198c25888010fc61e3c96e48718cc621c446d9201228d2346040808309ea13f427c8181022a236a467c2bb0d36198c040808310da23448a3878927121f8c27a84f70302045446753898bbe23529c1c087010614149c14eeb9dd6396c0b08eeca34b19d48d25387885212942245385804e005c08c5383885e13c27b3c08101060a640c04e7ba7020a747758f6702ce39ea9c0c08101063f0478081671d15499e3f282d50c49357634d808501060adc6ae9266a6ff17c4119537d8f8a1d12368c6d10fc93f0e3f287b70ad13c0e040808501063a347e181671e053f1e7e38888a6f308cc05c9378a6f7154c9ba5379815a0a1a96ac1ff25aa174a9bbc2a326da1a0a0e4c69b057607229bac56b26e716fc2db884aa6bb02040418e93a6ba3a4a9b7c66f26dd4dc67a681651dbd4d769ae8f1902ca) (ReplayFast.packedGroup 6 0x33d24d6c5db1359534e3da9342a9a3097431e4c87990e17a42f38afa990f2c7c2f58ca8935b177c2ee8af6935726b464389ab09f226e2643c4fb0a02321a4d6c4fd09ee13fc4d654cf8096028aa66c1af2261532e2ee85db193553262ee85db19593c9e3c7844c9e1f3c3c79381611cf1531e2f3920ca6074c0c22654c58cf6165aa61c30b08060f0aa60c3af008e0ecaa5fc4070c29271e25189c6a7771a642a985db0d9d3b9634c85530bb64eea765cee51d96188c77454bd8b9216c454a45a18cf61682a5dc1ad131d4b66288834125b152e61639494a96f167c46654858cda5212a5ac4370065486690c8684a96716fc55552d38a2a1fac39f92d2a9631324a57c679092152b63c787b8a9570c4c1828576a9530cd49d454a789464e22a52c4070c21528e3e587eb0d0d527e2ab949ea943079c2cd549f8cee165a844d0851ffa14dc84447d3887219821c5c38b0fa552768af83b0a9371aec2a4518fa31e1a1aa4cc5fd19d1525e2698542a92b4824899463984f618e2976c69925d9524e2f086aaa9231fac340548f84a618daa46c59f102d22ee2cf88baa913199434c85db2911522e14e9058a913154c976548784a61842a42c4a727114f3606c93cc800308ec00043d38a020f4a9e0c4bd278147560c891d4a773101c9aa520d8b4a4ee27f6cfed2419509e2d9892684e3037c13842cd832a0b329a6c3f3269945d60cb9174a547102c951517d83e645f23fec0d90ff94d0e2ed9342a6b719b49ad539b871e4e6aa12d425284d520e0c98150a76b176c9da535787fe4d5a9a5c5a5269549b6069926c8e3300ec38c52c58bc64b12a40c5ef0c79081612082048fef03743fb47ef81b61fba3eec05b0fb9235628588d4a32b0fbc8ca5437807650daa07c515281d4fe635e93f89e6f19e479b53d381f24f4a990c4f726414aae07c92aaa2b31adc8ac51478cc6451a474c6b711d108a61ed82292902029400d801d040e031c1e15481816602d41038031078551fe204847b1f5151f620b853aa8f71b4c89b547989861172a3ac4cd28e951de0328317076151d62179318a8e716a42f493228e3f07ec99187b30e3d51c60dc81eaa67317842b446c38c5a4ce4343400380061b0a9e2c1b7278951be39f8448a193432486d85cf20f54d0e18f9342a6e34dc4a3785e30bc232a2a37d3711a5e179c65b53718bb217742ed8caaa6b7128c21484729f974dc47f04e9b9d364d6c7e5546d8a16117aa31c5b928c551ae2dc85ad0b8634aaa34c3892871508e63b85fd18f9506ea0d85ab0b8a2952a0dca590b5e31d21c5d41b07151f4ea0d8e530fa63952a0dd4232835519e6f38dc1025e369aa32d46318da171452954638b8e170c54d5461863e0c74525545f98ee0c6c65a545d8b4616e42db8c74a69331b49a48c66a8b7010c8ae54598376075aa2bc0691561515621784eca8a7198418494518abe00ca31cc6bd0c71465617e83c7077107060e09194a89f03e48fa544d850217c4143544b8a1e512635d941e8c1b068416c460b8c16031c306514f8476037c311914ea5bf0134050475f87220f3401e80d307e20bec96f93cf0eca479c3af8781064212cc20e52df87220f3401e80d3094a12a419092df0839511e03d80ef031e1b12a22c4a5095212b466b5441803a0dc2a00c5e70ad14ee6335855127721a0a9f1c5e72285377e28a81828b3f017c02e859f1bbe50046dd4ddf9bbe167c02f838927c54ffe28884628b3f4ffc2cf94410262510e02e8de0a88304bc2cf53ff8b3e04bc6ef838927fd4cd699a853e9d37059c0af8e9a8ee31dc4302543f85ce14fca1ec7ab0ead50ee13182bf05cd50e6a1c839507364442a1cd0ff0742440a6efcddf2872018c81383a1204950e66ef813b0b3d50de0b380cf0129377e02e80630b3e017c6db812f1bbd4f562bf81f30472036c95c835d001600449ea543589be1374a19c511085a118aa18c3931c8550be0318061283319ec2ce539b870e50627aac7f10d0d167e9cd82991eaa50bc2cf805d1b4150be7aa805d07123d661c38da68d971b2c2104f5580c60174a178f551b3a0e847ac542f85324e6aa16c1ff22515076031805f0cb6195424d539b80ba50749cd942d1c3d4e6ea0e83892735507603190bd00ba018ca0e8e1ca85b0e3c867542b8cbe196424d54298cda1a12a13d42722020e8c881542787320e6c88a542587060e3c1c69108a8470e341c4838f223950860db87fea3b708fc8ed541f8be21aca725ce4b07963622a0ec06307120e84861541ba8360e7c1d09114a837443c1d19110a8330e0471e54178aa6176c2b554158cb6195424b54138aa215a27afc383220d167e1c78f5e8b37167c32a859a9f9314449754ea58312396a74bce971f9205947524e9782ce057c74b54118ae649aa97bc42d0a224bdaa07c5f7013e0faa6eec1b11bb9488e2899222a81b03040129404a8170bfc1dc54098a0a1acaa03cd791b2635cc0b08d909af3501c6bc81651b89501e0b3815f1aed50162f783c2a80707747bf539b80c6017470e83871c49492633a84292736112a001c01100064922a00c06300be01746e083871b6d4ffe031805d1bce0e1c6ef53fd8bda15da9fdc5e90add4fe613d82f69e2f017c02e8f168ec704846d9411d823e047436246d98db21d8c1ab52b5a56a02529fbc13b1ef54fd62fa86b2a7e7))) (q (q (ReplayFast.packedGroup 6 0x592614782910065591e5688b1d166e2b94a9c869b057258e49c4c6632a864e22b22c48508f21982b20c42f2c81590e30a8636a08b425471a81f120c9385670a904503ee37da70ac1f303ea3852b20c50909e20554296840d0c6d58fe3238446ac7b16cc555563ba15214e4804563989ee13e46485637858e0ae4a4a56359c4a58ce84581f120ad58c60a9817aac5f404471281351f415536289912d0066043422f52e98a1e4ba2257c4af096e5532257cc8319e612bc692562d9f4e04c47184c4d89663132b15c67d0cc139f604f8e7cac530ae415b56278a1e4c0207ac0f501ee1982b12d611207a07d47065623a836295c63985b318fd5886357817cac3f1424275561d925e213c2d98916ac372e9c1638bf0ac3303ec24b56179522077468c5615887a13b2b09c5e3259158460f981f71bd5583e0ee81faac1b143c95e560bac1a12d4b05560d982612ac5fb560b894a2fe2b04c04b0149581e287849d0d7e1532b02c4090765580e2a99142ac0312fcaffc4b718ad57f633d8598a51757f49454c5babfe12d42528c5aabff331c2558c52abf757ecafec4b5094a317aafdcc5709563332945cccb09563152248c49725161242afcc3b32982457aafbc66d1a1557d63378ba690b3167c42c55f386060dd2af8c5a71a7d57be2de85bf0b6e295aaf6c1211f3d534e2ed84fd29a557ae34c8cecabd3145c8cbc429232d579e2df8a44a41b0c5c90655d1863e5742af2c4c725dd3c7635b84c91e39578e28b8544abc3143c2a655df89a64bbaaeec5172935576e15482f2abb319dcaea55d78a1e574aa80c31d0b725402aeac6b709a61a3aae9c6b709a61532ae8c31d1891573e289845eab9b129c66254858cc65212ae5c6bd23360bdaae4c49d2265571e32d84312a61571633d866128a31574a2855c38bde0ccc1f055c18b7e2a4aadfc32d08c556f621692eb08c6130caddc0530696514e01881d69eab19eca2948d38aa6176c469456b9eaa15aa581c4a709622c0a9ccd3990fd156e60908f70ab5b176cad655b78b7e2a1aadac4c325d556ce2df8a06ab630da41d755af863e3c9c9a1520fa41e10727aac7b71ea923b62a988ec919f233c34354d38cca1a64a6955ad8d02233e3f587b3119d56ae155829aab5319d467c55a7a95a4d0aad2c31f063a310aad1c7bb0e46449a0fec06903f95686055879f0a35559eab38d22ab3f1314975559d8a2a564aacdc31d192146c633c84cb2361566620b9334ab2f132c34a559582623e4aa91d5230bb2177c2ed8b20ab2717bc98455918aa6174aac7c69922de4ecaac6c21d0e5e1eeaac5c12100d2051c29f87af8e021ebaac4c1dd20dd2cb61338b2cab0f155433985fd0b0b07742c24c8786120d2a4d6c9ad190d561631e87670761560e94c8378a77719949dd5581863e5402abfc2570299313625d84a91899316625a84a518b155f605a852ca9eb1a642ef94f48d871064361557b81fa04aa3d2c7a50a7555e633394e8aaef099c5695575897a55c2a74c2bf036253a4355557384c2189aab8c4170b8a098436146d184c61b42ab7cc03057e2bc2ab6c6b905521a5e34886970cf2135aab5d3a70aed1f563d187d4aad313f465055678bfa346aab2c1b90b39558e35682f6aac31a646a4555f880a0f0aaaec6990f95556e2ab9552aab3052c0be55518cf65542aabc25703cd55561b483b2aaa70da4a6254a78cda529aaa8c3690b39553e0d882e695e72bcc2f585dd160d2bce64685df15e52bd6aa785dd0bbe2bd2aa7cc9f0bd62c5aaa6ccd90972315aaa5c4bd19b1552612f82e0aa8f10142965123a23a40c429b9122aa8b0dc42cd55438cde19ac5cf55418cc64e22877c4ad097e316280ed54121de14e480e55418a6a14cc80c50f5a03643b429b90f4aa7f031c05a8284900b13e4402553d867e0c141e15539aa721774a9dc5df160154e659885eb1975549ea9385df0bb22cd265bccb70bba177c2ec8afc965f2cbc2ee85df15fd2cbe59785eb197154de2f69308aa6b156c2ab93caaa6710b4262845caa6316742cc952f88160dc2a54c5f3295154b63e5875105cd54ae38a83b0aa4f351c2f28b30996f549c65b85eb165954a627d84f91361549e2f185e515f552be21694aeaa47548c2f285e1163d54963378ba2aa4734bc2f48b2caa43049c24d54af898a52baa8fc0492a3b038c05052c98cc64b228fcd1f90d09546e18b8462aa330c5c9a255178b7e252a8a0d1410d0154562df8a6aaa2719bc9f1551181224b0aa87c5ed2751542e33d8660a9e3176ca7849afaa1613e427d89ae930f261c60385011319261e27c84fb130d54362808942aa17326c28089d0aa135424652850113b5542627c84fb1369541e68984f9195d5416282842f00a6013c23154d98bda536231cc5f10c714d162ed93452765540e2f487caaa034ecc7b3cf670f7153fe18f831d188d53f63da8752a9f7014c1a654f9863e4beaa7bc1d90b3953d615f8800a9e72b0c0908b14a9e3177c56e54bfa43652faa77c4070c653c9e79387b8a9db13f43f254eb8f461fa290dd21b0c794886910863ca9d31d64909535f8cce4d7aa73c0e30c6d53963c887010291538e09087910e02050aa70c67b06d21242a6fc4d32361537602580a8a9a7534c3f153c787860c4618893c6a9b7077475c54d98d6a18caa6bc59b23f618daa6ac4a30962) (ReplayFast.packedGroup 6 0x3c48ff8126ae03477c02280b322bd5bfe0e181ed01fa5bf60618126adf704b409580b1003201c2b7cc40306160de2b7bd2b906b25bd600580110ffd5bceb788c2d035a265ab78c1b10356276a93bc38524ed5bbe182955e8a7710041fa853aaddb03c409556eb84ae07b2b74c1a102595b9e2928542adcb12dc27f95408da71b4ca1456e387de107ab70c4fb1ab9565e33c9596adbf13fc083844c9e0f16dc2f086651e0e191432186ce8627196c27684f10626557ab6ec509261153463c8875929a20b9ab6dd4e508995b6632f865909295b5e08a92fc96172c2c2598b1aadab12f425b8b04ada714441f546398bf618e2b68c439092d5b3e15e87caad9b09ec961c6bd05e91c2614684fb057a4b0c163870923de0acab65c0532c815b2615e9334ac670194b129632ad8f16042be90c29a63178c5324cb99a62179c65c477585fe0fdc02d807f031e1bd43ba83b8ad8b17bc2fb8282a49b037c92641c3838607aab61c379006207aa9e7c3f108da4f3ab60c3f705fe0d5a92fc19724bd111617d837f088a0c82a2ac13b026a3bc27bcc50528a91dbe39f876e8b071f542c14efd867217d49d44de580be37947bc8f23026a3bf27bcc13102763de2b5fcf9708de4292b5ed0b10b024292a3ec4f928f95aee14682a0ad730ce49fe516fa2de50028fcc4f7096247e2b5bc131025e379ab5ac4ff25915ac602f805d2d623bfab59c06100be01746d68f6d02760a6477756b183ea363a9b4d3690d015abe14682c705415ab63f5873f27dd5aae2f696a986724ea2b53c1a505b5525e286949684e308f413856898a125a22ae9c50d2ba556462ed9590ab871444ae156a58d7e4ec2b0ac6b529014ece2ed93b28e33033c38c52c589f24b12779c5031de54c36284961487cb1414986411d80ae0472165c18b05950f8e1f286b107c5540e3329502ad4701448c48118ad430a4414d5209a4121a0ab09c5ab2c2514f60d784fb0a7948869108632ad3f020404383e8a84b020c04384f0a42f509471f92171ca95a7624b966909295a6e1fc940aad330b1c17056978cae1964081569581c20292b49c559066215da000c0d100015a4609d812f1b6116462c88660837b074c0de548589f25212b46c57f14a9593eb278c3caa7b120494c53e783aa54f283cc5ed25d13b560c1817f021641e20dec1bd0bda4ba42578ed4842f07fc10b4ef38a464c526cccef31bb24f9c6cc4ed58bda4ba476a568b8d361a645f74ed59daa06f62848115037a060ab3dc4332291591e198843108c53b56b3d8ed5187a33cc6928ab10cce13dc59b8d252ac235242ef94e88fa719ec3e95079810600ca76ac1bd2c8e59dcb46829909be435483c90871daa0844b45568d837a4f42b1cd63919b213f46525641810e5902b45ca070b922bc2b43c4f714f559ae27b853eac8f1424b3d81bd0bda59f4b4596870d660f9cb4796470c62543ca6b918906064522b23c3e72d1a15642bb91550606591cb3584df07155a36b47968b2d195a3e05680b905015a1e2f696872d1e15641978576ad1f021cb46d68922915a2e05780bf05015a26085815703015a1e1e18559260957f62cd95fd22d55a162e485b1154958560ab9614aa8b57f4aa2567d818e59f2b41c04700e55a0614c90d4a39f030c8e7567f85722b42940c727250143ee878853721f559f605a8280a4db00f4936567b8d7a59e62f693dcacef06ec10556758bda59ce35e863cace34aac42c5641860a00ca42cc8591e42368c09a8efa837b06f40e9804b0d7a17b435986bd0a2a3dde05280b30162038c74f485990b236f409d8f7690b304bc0988de2837b17b40de88590a2604542318465085a4ba426e5549857e552242cc5ed25d22162aa3d54709e12166257964103a606f4a878509010221648a4966f8216594ab36c2590c2959a62048372acb740c472a81351f75054e0a9817c90b321642cf966aacaf595c59b564f97e60b1c5d4564d8346040aa51c663294559060de85ed0ab215dab16c3c107c1587e2ef8aaaa42f0e047224f558a1210f40ab8f552abe13c27aac5092c3e13b41e1815722e50c1e0aa84ec837b17b40de86bb03a6485a0dec04d01023d5410781bd2c8252dc040804d060e593a1ecd62d1e990c1e1ec81bd1eaa083cb26802f06060cbc18394d7248a181c058965b0a5a587ab2dc67b0921594615d82bf1769590619f8331248a02bc0e7954caa7b4524b2496689eab06f40e9885901024f0c7aa914902160134b2495aa9eab0c0c1c58af0837b5934026808109be144c19f833108b2113c0e99245015e02d4071953d02fa06f40ab8032837b00b40de8f552c82596ab26c5ed2ca2083cb2686bb242f18f490d9216acd3042c14d564daca2083c040804d039e59a40718281014a02fc19796492c9a00cab34d651041e0134b3484df278618dc39380a5065e4f241c584af2cd7083c62b956f18fa31dc52d8c65190613dc34c85df0cd616cc9645669867e491407196678e4e18dab32c2c717dd598e63b85b314b559863de85d2acbf0c0cb24565d944228d41638a48a1df12f4877565b885e587ab2cc0fd0cc1595e6a481ff17e55946026808103a6594407180a505020cbc05f964e9c3b0e1c1d08e1cacab11d423e916caca7055c0be565183a618dc026808110b21c9c052832f2c9f4524b24964d821656aab25c10b0065)) (q (ReplayFast.packedGroup 6 0xa40f4880310f122e605c88b8918f02140418e0111e2372a401c57f100522e62ab867723be1672412c80d104a16d440c48938102021443285f5046521de823857f2131208e040808302f621dc41188e1112522b604380830cae3cdc439c50309e1212e425891a81174a140454843a89a18ca045c08b108621cc401c0b90176185405c802903d2021c6f88085100637ec2bd891090e715fc48d48039bd2173c6fd47dd817602e4439408b81160ee605c80b705b5047622c834c811715e44218087010201dc042808312664d94045811d1ed20ee46ba8daf1b7e36e412083fd05fe36ec02d80d323810ef68f38358823b4d9404580bb005602dc0438081002e021404193830fba200c6be8e03077a1d2429686af0a0e48741a7811d1c090ef604280871c0602046be802b002e57641a683bd1bfd200e9c18579010e02040158017010609041578d771b9a200caec834d1b920ef61f1939b0779200e04180871b9a0bfc1fb805b017602dc03b852d08ce0d746e78dc50eda41aa3eed383017600ac05b8087002e020c40187490a5a1abc283921d069e1f72401d3830056005caec834d0fbb4e6c44643b9915a4d9404585790102021404183b91b16374470482af0fba1d94381933702ca0a646d247dd810e393417f83f706b20e1c72843b98af2021c0158017010a020c1fe846f0772373470182af0fba0d741ad82fb06f638ec1a694af11f11f7604180871b9a02043b2870310064cda1dcc5790fba1da43cf846f07fa0654290408b8af2021c0408077010a020c6c08e2d1b8e37f41dc8db5011638ca1dcc0871c5a02046c086770056005c1dc95d923220d349cd8e2907c60ef61e588b88773021c71680811b0202ec01580b7002e020c3a4852d0d5e141c9c1921d069e38bc08ed39b079222e2045c18f01de0bfc1fb846f22ea1f741de87650e061dcca41814f07720804101808b011e0472456c677017602e401486910d6a1844a50487f816e009c09385bb0b8222b443f889911960b1c90e8db5024223ca42fc85f123a07fc44c48439086231c49948f1855e38aa463c083010e02ec05b867711e2209c05c802903ce37bc0418dcb010a380405b8027024e0b446db8e2b055e48e2421c8c71085212e48985a90b46212a489c9050b5e2102480c43509e523c634886af0d6e1d2427748c7817602e4014861503d221e6724857d1bdd210e48a8843120202dc01385c10b76231c48991b1025223c46db812110f15cce2f98576ae6317c4984572f8d32177428087ca9fc700bc21d8fe32e135c242755141a2824ecab96c9c309ee2762957c32d07824aba1dfc3bf0a4a13aab95c0e301455ca634c85d92a815c9e16184fb0f955c963588632ae471d9c17b56c18a46150a9a3c5e1268d454e1f891532d814ad606996c107924ad2b90c5e10bc63252ac7c5db2b1d482633792088c6b12f466844458c1218d201fc03f0889471606f91c4ae3f07fc15b45858ce61612b8ed0571f420a74857571b84ce5c6616397178d360ae48a55619ac321242b8ac47b22d5085e15d8216ae274beca4852638036498ab88c28f0cc15c3e02480a8ae1b074c141570b8a220cfc22e56bb83ba5aea619cadf186607fc5d7569593f2099c58456918a6e06ca020c0412d293f169c6850b0982014422e48758cde21d26e1c40d1b853a46b488fc51d215c1e07980f709d95abe2898462a8f310b4a3c569182ce3a42745c16702be3a2a9f4d0a50afe412288dc3c10629443611c857f2ded41b6066806aa0d7062c06e86f4a0d3094c1064f218ce60774b5746d7a2520b1c36b4f1b8cce13fc3e54f0d9e1a41ac885858122353c3678690690af641b2786c57f0afa4432780cf011cd93a867508e609e1339cc78681611e413c0678d81611e113a8678081611e213a46750815f1d213f160b28fc49a7f4fa469f8a9b155a168c55153e9a7d25a4454c85ab15295a462d285b715414fa62d985bf0b8a34a269fcd3f1a6a16bc6954d3f8b5216ec69f537b8b8234d27acd37b01913c2e0f88eb69def0a6417b4dc384b218426d4d3e9028204d47cf4d4d8a161532387c02b069510862df894682db05b435f850b08b215320b7c1c7040d05b635f850b0a9a05bcb83816d025e35349c68ef728fe5154067808905ba14bc6dd8db71b320fc4387818b030e36d46d482e90106039cb4884e71b720f24a1b86e90f0a1074210859f0c3a45946e1470f8076033c0d9870f0e061b8404a83c91b72139c3838da89def1afc28585489a9b04ec0b7d38d02da1afc285854d099a3bdc6a686bf0a921534a3f945502dd3536285970702da1afc2a684cd1dee1524a3f8d4c9def022495989a89b3b07d42bf80029aaf19bc3368b5482db1afc285854d099a133c0b68c832e0e1afc285854d0a9251fc22c84c102c2059c785932d02de35366ce8f591b4105be09a8ef907123bda0b6c6bf0a161acc35f850b0a9a1164260816702da05bc0b097071a9a1afc285854d0982355cb82c66f0cda2e1a6abc5d70d7e142c2a6849d2a81355600c97049a9b35346ab8135265a3552785cf091e160e246c842b3851a0acab84c19f02b551560d1812c9b2f5154b488d96ae0f1afc28580470a9a13340394e8d80fa01ec74651c5847a47141385705805e0d2ab81c12f1ccd43d635b854ca03b407487a49d392d6250c0ee89d2a3ff) (q (ReplayFast.packedGroup 6 0x22a6b6a8b0a860f142418348a5a67e3d4a450c8a11eb60f2c73848a1879a0f1c737489b81b2496c446489985f64cc2449c3f10a720e142114891803a0dca447c3c7111a173c3bf8773077522361e396e29107220c4468d7f03e635ea446c1f503ee3aba441cec91e16363243fd6252c69217e426887910fe2176a33885d03e2217a43fc87f03ea07dc0978f7c90ff365c0f9812f1b5921e67f693df1bcd21a643481b1035a24ea434ca3f0356250a433d36b019121369ec884d1b4e07c479a485f825e3e5242ec12f1f11213643481f31b29211642289b7096a2672422c4ab094a266a41dc13f1af120de5be8bd5058e306a414cbdb170e0b1c612481f981602444c8481d98060b0415c897690370afc160895290270e241be8e4090234c141a3480d885a542a38ec6632295053e396821a817313e4acc408b882e14fa037c4290946112200fc01f029e074c38e806f0172022a38ec06f011622642e2883a817302e42e28081010605ec40688371e0621120a7c06f029d0b46083844881730204041817b1052217c46d406f8102020c037801f02f501be03789091142007c05c80b705a23f1c9ae406f8116007c38e8909270602e405b80ad002e204c40d82b9096e2044168828d058e4dbca4a812f024204d40d88f4d103a366c037881e902b44cc8cf91288e3b242440a88db11161c740e988a903fe215a38ec88b0e3a21340ff88a88053005c01481d68e3b022c9bf871c909b022c42e85bf106d212e35d931c90833a6c7844831899a4bba412c339261e2352411c33928f1206628584cd25e51d2e266946c8e3b22942df883c829f022c0a788410b8a24120a7d3730115007e9c1801f010200ac0138017005204642848ed48117022c49940ef810e020419a83e2817717bc319408b811602ec0158027002e00a407793cb06f246c4265921d0d5e053c216845d0672212a0a7c017004e206404580bb005603bc1bc8029279648743a580b9016e132c35c8085015a021c8d880830d5e1d2442681e922be1c7448d88530b5e053c70a885f11f6381c29a8dd481df19dc077874b0d224e4c077474b8d5e3c12077d383017220e401481e701de005c3a580ad00e202040418853029e35e4418471d815a02e41438017004e046405b8081010a00a40e982330d5a049c0f382d11046214c0a7887e81df005c01381190e9602b40388839103202ec015808b06e202e40438081010a020c433882501de0a1c9c7871c81df02e405b82d10052079c0138127002e046492c847b10a6053c0774825802e02ec01583710cee009c01481d72a6a209434886b510f1209633b80b900520a4c0f386610b3211dc41248798cee02ec05c80b7003e02b4308887881df021c04080831b3e36446c98d731b1e36946cd83f9019e058402b80ef23a921a60fa81f71e51219e04288db1e2620540d8881e8e971d2c41cc2a927411d2e04583690cee206405d80b9005220e42688fa910d21abc34881e7272602e405b82d10102009c00b80830232220c749874b1f8e219a3a5c08701020f8c05b8027025239ec470874b11224e5c4474883817202dc16880270252205440e8813103e20440d882c702423dca434c08b10320da443448799eb21662434c0b70176021c04192dc829f07d40a7484d817202b4143944d261120e633b80bb016e021c041868f0a5a1abc2774825817602e492c86109033022c05d802b12663c741b895d906f1202e28186b29007199477247dd8bee45123bac6590cba165a394c21703fe598439446c58bca4cf22a0d009026a3e5a101c1311e7d08061c794388117022c10085411076150410186c52726203441c883d017202dc16382d105324d720a7c027002e04640408083029e02e405b82d126ca20544098811058e3e040988f2c8a83080c05c80b705b2007c05d80ad1eb2021c01380170052020c9b28775270622b4401891b226a22e43ee925909e21ad42a085090a5a487408c88230b8221a444688e11031200e9c19365017202dc16c801f017602b47ac8087004e005c04185790b5216d42d7880309e21abc28185090a5a4874434888d104a04644704803915a02ec05c80b7086a14b430a95d5118a5364465477583ee07d4362801f016e02ec05680b91eb2080c0438029010613cc89a8615123616a43ba90470af641023bac0b7015a4d9405c82d9003e02ec7ac82810532074c41146c5803e02dc05d80ad01723d6410186c5115a1a42362c0b9015a1ad4143963310a5080e41393a110f5080644d808b109a07d448f86c500aa02ec05c80b7003e02b40438081010a020c7ac9365104e413c7588fcd209a40dc7bf80cd006a0fdc17f82030402511a362c84d123e022c0fa8055017602e405b801f015a021c0408077010a020c4578f591106226c9b282d1058e40e47e78eb320be3e0482e82030402033401a818f01de0fdc9c243b989f60af434d81af2a59053e9c08ea102be023e0b28e9c8117022c047814f017602e405b801f015a0ee4432937f1eb218442cd43b983a65a3a0a7c08f029e074c045414f817202b443d828081a33a5c780408f8772022c043808100ee02140418893250a200c4058883123e22bc9b2889b118e0b1c6e38dfd1b0238b47078db50402080c06883f705fe063c077877501561b14382808f029d200e04592851172246c05c80bb0c2a) (ReplayFast.packedGroup 6 0x18141288e769c0703e47018e5c8f3f1e7c29041238006048c16d8e689c07061c72f47059bfe39da091c1230e0a03e472e802d040a38060c880e9055e05426ffc00303e607d47328d751ae52c2e1e1850709d924469dc8dc692131dac73647258916371a091c1230d9203e472e81911bfa398402c807b01fa03ec11f80ab0e4a39d473883f107de39b4737848b25425be2392c3f31ce1048e09186c9922a39c2102c20d1cc5048e73c80f91cba06446fe8e6100b201ec11f82050b2a02ac377879f23ce1b2423381231cda24249ab8e6b06f65a0c5858d728247119c07c8e5d0322122c2418e75024639ca364c0030259165607d80f908020ffc1fd8e751cda39bc8c196f8840b000c102867b0259081607c8e5d032237f473080fd01f6006401686610aae083473181b7055e1654102820f03ad165607487250e0a05422c6c58d0b2a19822c5c58b1cf20ffc2bc807b1cee0e3c48886c8847f08fc11a8dfd805a079a2c8c38901b235ca0f4c1e90b17162c2c8423f9cc208fc7318235005a08320c9c1970326066472d8e5d289e39a26c7c18d1b1d37ee0c48e5e9be339b46f8857b1ced37c673682fb07e20dec1ac91e70f021fdc30c8e769bd339ac73682fb07e2016c043837b122a000c2028de91cf2397c1d8805d01ca35d491e9243049639847318e690b02062c1de899c9bd31014001824d1aea0ec26e8c7ff1ced36062058003049a35d400f8e768dd70964122c003250506160018235047a35d4732400983e635ea001cde9000639c41d08e76800739c400483f31cea000c6fe8d72800739c400483ef1cde0fcc73a80031cda061473983ab2e290616738800907e639d40d18e051cb5002672f81851ae6002473481a11cb6000c73680b1026e39cc1d586f0801309140c28d731cbe000c73680c50162002472d8dd10756120c6f84009a376398473889150486000c736800908ce37ec6c041859cbe061403d8e5d033637fa0c2ce71122a09148dd8e61030a39dc0fa86eb04863804734491581ba397a122c5792376398406280c31cee15f430a8e78800746ec73082451cb6068473482431ce2397c06e89151ae60e241f880030b02380c73c4003800638560fa8e769c0739c41228e5b1cbe03740cd8e5d00f606148dd8e6100b206847348243034639d448a8d730712363c30b80c5018615e43094915922a380a704c37d24e9245673883f1048a396c0cd8e5d00f606148dd8e6100b2397c06e81a11cd2090c37791e7034639d406280c306f6363c30b84231ce611a41ad93570af22452122ce7107e246ec7308059030a38147398e5f01ba09142378e75034a067c7348e5d048601ec37791e7026a35cc701842386f60eb473b922d1cd509167388e5f01ba0fc48dd8e6100b2061405881351ae63824734819d1cba01ec70a82450dde479c1ad837b0de1091670a8e711cbe382473481a51cea14dc1f880dd237639840628245047e08e473c8e631cca38cc1bd835b23ce1e042118617290d38ce72f81351c5b45546b94e15a37635e47304e099ce2397c1f880dd237639841218d790011381609b8e5e9c0702c43784e018342373a6ffc1351cb51b5e15c86d69bfb068c6e7cdcf1cb537ee06280b1075637c6a2080709bdf373c6b94dd19ba237a68c08d729bab185c24c4dd19ce6050472f4dcf826a397a6e6c46f06b5372e30e8e709b93457c6b94dc788160de26e2c1a1025136e60fa968c9b6f101473a43bb83ce00b4095424f87de0bf41dd4123a69a39c2006c5791ce2093c731807d0492399412b8e7900ae08d406f83f50c3a4e2a004c19500ae0a7400386ef0df247c400681e4800f001c00481229b5f188c7384d9f81f659626cac135024e396a6c8c48b1ce9363e1f9922a9b1b0fd47384d8b9cbe0eac6c0c1371ce535f635d863d0d624bba6bdd1551cc935e62bf8e769aeb017407280c896170e2473849b7831608ec3d6499d80fa0904377499186124cca48fd21f1ce5247620686109237068c09449158c2639e2489c0b3016a184a06cc37d1cd6011c1bd807280d7036403547ff81be188c21147cf85fe0bf47368e6b075201d23e0c07d28411e861388e708ee3036c0c682508ed70fc4738460581be39c22e5ce5f0312396c245932c84a3186c2be81f30b9601f40048e6322fa094410782088b9708e402c87ff23d606d40db820f230a398a138ce7704db08f430e80df07e2016c1c3877104da09c40f98e61237a397c734818b0b964cc417c800b05fe453c9198e6f0a6e0f14aaf8e748b971dc413682711cbe07cc73091bd1cd2062c30e80df047a09bc10783f100b6479c377807d0382398a136c26d03e639848de8e5f05be39a2136c57b070e08f430e83f104da0d643b587a10c0909b630e823d0af60fc413687cf0c0909b617d8e6b0022001430e823d01be1dc4136820f0af60e1c36d91f10f8201ac0f085cb1ae639842b1804724a11dc62bd823d0c3a0fc43b887309223397c0c392ab1cb924262c082fb07fe0d7204cc099030524162f793ac91f723ec71f8389220923ee1be83831c9d23e6027811891e712dc25e8cce90db3a4443648f1986a2fb41638b9e91c32e6c61882c717d5236e24084770cc1232e57288c795860b1c56848c5a01e376409c8f709173306c61684b1187922be09c813f02823bb2456ca070b662caa1eac3d52525))))) (q (q (q (ReplayFast.packedGroup 6 0x36dc73741b5801239b42fd859b002239dc00f800304da3994072923d070e186448a8e5f01fe37c48f38e750f0210140c3c88d1cdd004673b826d1af5002600881871cca06d42fd80111cee39c430c81871cca081472f84091cea14dc0f48d170a8a0eac004932f1cc107a62fd80111ce2397c2048e750a6e07a468d42059cbe102473a8e710a6e06d45508a8b03d3526c0efc6bb2e4906d61b39154830f00442018e6f00fe397c2048e75031a39c429b8e770c3224541f680b50bf6097411e8637030e2a8442383670d9601d499f4187816a031c73b81f31cc207b41b386f0802339dc00f805d000e00443b38e6503e639847338045037200cc18682930b19004673b801f0006004473081871cca039491e4187802239840dc8e5f0df639a40c582df1ce20fd473b861b04ba17ec73886371092211c8e240119cee007c0c28e5f002239d40c681871cd2077c73286050c3606d43f741df802239d472f818d080239dc00f818500ba000c07292431cc61b243e04187880239dc00f8e5f00061dc4732824b1ae9004672f8011030e172c72e40119cee007c0c28e5f00223994302861b036a1fbc7348d8d04a106d602c8e77003e017400387330e6247c495b81e11cde06d418580450065004673b801f00ba000c07292431aea398c1258e6903be0a740088e5a83bf476c38b877301ca077c72e84e71cde0fec3e787e683cb397c00387ef23ea39a20f1c23907e20e1c2bf87ff0f02479c8f8926e8327101c1268d74831f397c0c681871cea139c72e41239cbe001c29b8539123e39d207fc3f106fa489a06cce5f07e2103473a80d90a6e374207ece6d1cc208e448a83ed04e239e42068e750b22064c6bc96f68023001c0018126801b06349a84007859e39b43b586c901fa396c6fd82cf1cda001c734800d0496096473287a11cf100360c7800d1cc2399c0038e69059e39b40018d79002238142ca4011801a39840918e5d01fa396c02b823f005a1f04731918505ae484410782dd04d63992003c2cf1cda03f472d800d1cc2001c73a829d01fe004473c8205081a35e411f800d1cc2009c38281e28023003473082cf1cda03f472d8057047e16040c786ef23ce47c43d081e51cca00441ac8e7107121d9c6b9418f800e39d4091818f1cb903fe0038e750246397407f818f80fe139c73740ff81fe3994059800d1cc203f472d8057047e006437791f1048a39e41298e630b16491a07fc00d1cc20b3c73680fd1cb6015c11f824d048e39e4731858100fa472c9e2400d81fe244407e8e5b04aa39a40ca800c81ff39c407e8e5b01fe39e40c78dee81ff048c72e810101fe00b40f4418f859e39b473b876704da3992003c0071cc203f472d8197005a07ac00681e6800f03f472d8007053a063c7344007859e39b41658e790b0203f472d819708de08fc07486c9000e1be20c7c18f1cca0b3c73682cb1cf2160412480032506399a124c2cf1cda03f472d80e9048e092c7318e69053a092492f42cb831e399412682050596397a102c02d00fa0812165c18f1cca1b2407e8e5b032e0b3c736846f047e03a437c9703053a1bac734418f81fa396c0cb82cf1cda015c11f80190c0a063c6b98e5f048a39e416586f5026e1db4739842300e50b2e016807d20d2398a122c2cf0f4239b20c7c60501fa396c0cb82cf1cda11bc11f81f11af24ae4b7a835c8247063c73481231cca1bcc00182da831f048c73285971cc203f472d829d0595048e1228e7901fa396c0138003049a1b2409182451cf203f472d818f00f60b3c7368057047e0fb4203840d0dea39bc73a8e710eda0bfc237859106ad0b2e3798605005a2424165820492130b3c48446f38c0a091473c85971cc203f472d82cf1cda09641298e691cc60a743b582ca848b0b3c7368dc9048a165c73080fd1cb6092c734829d0d921bca122c6c9059e39b41228dc98f423992122c0fd1cb6165c73086f31cce0a741228e688de70b3c73683ff01fa396c0c7823f00f6015c37a876d0de647342cb8e610b02078c0f287a1002239941ac837b00d238b22cbc597122300b40f546fb84aa079a165c0fd1cb601ec02b82af0596397a2cbc0fd059e052c2cb82571bf9165eb4b87750b2e196c0814595a5063992167c0fd1cb600641678d7307f3362c03942cf81fa373a124c6fb2789048e6ba8dee81fb08fc074802f01f2397403d81231c0603f473c824d04b2094c12b8e651cd2398c7308605055e016412482cf1cda1c9473a89111cde520c1fc91d6859f048c07e8e7904ae398416782531cc606dc11f801901660934732858b1af207822c5c1f11b910b3e09180fd1cf203e472e82591cd2094c73182af1c0603a42c587168493048c07e8e7904ae39841298e63036e093473282591cd203e472e823f0af239dc0f98e01059e078207ec12301fa399412382491cc639846e587170b2a15e48ed87671c2a35ca2cac12301fa39941248e6100b2380c07c8e5d00f608fc6e585950d921bb26e5c0f91cba048c07e8e65049639a41238e63055e380c074858b8e06054207ec0fd01f600b46e58e610b1639b42c6c58d03d5162e6e58e610c0a38cc6b98e4901f2397407d80fd047e00b42c581ea9c9307dc73b4e33824602cc9434dcb9b9638160f98e769b97363402c86051c0603e472e807b047e1bcc39a8e051cd2397c6e587ee9c0b) (ReplayFast.packedGroup 6 0x39be26891b69cdb51cca7e92128e0b178c3824e6b851a4692734c66725c5399e35f95e09ccb4e643404e63a6761a0a730c4fd29f10fee33383fa9cbf041c9b445478a1e151a72ec4ad2bd9396e27f810728f601ba726c68126da4692724c6bb0a1a1522722c3172a1d0b3e167910e9c7710bca829260934724f42d789a29c67350c6a585fd1a9115062a08e188a57404c7d181351c4d0c1e29583069c5b0b0c04885011c2b44f410f4c518cca199c6284e05866a4ff262cc4b7199931366268c59189e12ac661411d80a20472701c4c11c03148c2a24dffac7642aa6fec5572a15125e24b80f1092137ee09082a49bef16bcac34df182423e9a6f7c24b050a02c49204de99fde3dfc09a8dea9ba30b4c8414dcf899e45fa6e5c26721153726218967a9b8f10b4975845d00a20d2c0178303092136de34d828d0fc136be1f8841e9b53015c02a81468d9b016c3664d95894e50a26c8c49f048936366418c65094e317a6c5d19b2585360623f932c9af70964b534d79881a59b2317c6310c5e1aca6b9c47f28a925d635c95da929f25d44a882b9129d25d615f82bb12e934a616182c115b5304e16182bd159d247e031965e922b199c98149119c7a0f2471d48999d0a3eb23fdc8990ff6298a484d29906e1241600d802d02311fee3fd88990632294a462c1110216514244dc05124e52266a3087fa91271a6cb6746d9858e300a004c00907e21b622e9c0f729690ac62e9937d056122462f385dd1a65223e2f8940890933aac1e59020908f0a6c32c86908fdf0a4409547e7a5320dd23e7c66f16bd1f0652d85bf18dd1e86131825f155d1e0e93586908ee310f421d91488edb5924330476b8ed6168c2d68a528ed729542dc8a9481fb03f4a35876b0b7a16c4694476ba8d634d42b1946b2be11cce018820a8e6312c496446cd91320ffc36647298be22412392c04500e51c5e34d82bd2a811c1620b86248df71444ac946f38bde1aec89c46eb9bee14dc6f946cb858e06ac90446c98d7a17c413d863c8c6b0c7ca00460586824ffa2e5c64b2285165e35783ea8b2b06ac9df45938c8e190c27f92e28b231a1c0a186ff0fe5163626395548b1742bc83d82af1fb9147e1b493d688470da4a60915f2aa9100e0348e2487f713fc1fd4401898e124a1fdc10725c50fe65998b1b082e2bfa1aed44506ba12dc25e8cc287db12dc31a43bd8d5a0bc21aed44519ee51142598cca85af344c2f08d22859f23ec1ca8e44859711ec20492a484e336a4462426d885a5c2a135c33908c2196c9fe42518b7e29f2124c3170add0916214831f09fa111a11fc33309b908d615f9502840b570468941efae5a13fc27d8cd683d300cc896832d2d5d079635786ad07c107862fb8e7c836b17942fe85550e51063e3578182830f037494641858bee048e28383ea81fb4d249a5945d18fd036629b851e80e3129c2588c1280d70c0c1b8404780720e5444d40118bee4af2004c38900d5001e9258aaa800700246b980070006365472f400980e215e40918009008e3992004ce71024601c42bc80111cda002473c8e77003e017400183f1070e188c07e82570192101c06c8e6f0f020bfc1de41238166048c8ef8e60824700447368e771ce20e1c1f880e51cca032c05a80b300e215e400f8e5f1bfe08e409181e280e300447368e77003e397c0388e610afe061405980b5019603946ff8e651ce2078c11c83f1070e048e0918ea52ded06160088e6d1cee01c4730857f001239e400f8e5f00ba000c0c280fd1cca09340c98e71019239bc1f88387081a0bfc73a835922a21fda07ece61002239dc00f805d000607cc0c380c901fa39c20c3ce7703e60044736857f001239e472f825304b2398c73491db22f61fba0c2c0111cda39dc0388e610afe011c6d78e64808f004473680091cf239dc00f8e5f00ba000c12681931ce20324737891507e20e1c20682ff1cea0d6429b91e70f02107499f804722bd01c600496eb1cf100460388e77001239e46c08e65002239c431180b3008a07b473081f3030a1e0c39a81e507f2396a0c2c0711cee002473c8d811cca39c431186050816397c0c283731b8e0dec6c587f71b22396a0c2c303061639ac7378393111901c60388e63001239e473b858f003e001c733805d008a06ec0198293253101c60048e791b02399473b85931cc207cc2bc8e710c46476c8f8873303ca396c02283f88023002473c8d811cca102c73b801f1cbe017400180c9046a095c12982591cc2398c73481f3036e00442bc81e123e21ccc6d787ee8023397c0048e7904b239a40c582531cc601f46c08e651cee095c73081f300b208d43028e710c461fbc399873123e21eb492383ef07e60a747378e751cb60c2c39240099cee007c02e8007001215e42be857b1cc239b40f78e631ce224541fa8619008a06e40f6803301660be4181830b002239ac737837b111d0046038932f1121002673880091cda39dc1368e6522aa004473980091cda39dc1368e65070e186448a8e5f075a39ac07f8df123ce39d43c08de9030d00460088919001239b473b83870c3224541ff805b003e397c44987810f0a479c1ac835b05fe11a47378e75031e10140c286f4802300247368e7704da399407283870c3224541ff85fb003e397c001859b247a00440da8e6b075a39cc449878123ce0d641ad82ff08d2)) (q (ReplayFast.packedGroup 6 0x52747c0834e9177232449285f12dba22ea492c299247d22ee45d9275017e240c46485f100c6017c02e8025002a497499381d310b2482c0c7929d069e0ec426f48bb919217c497488c90de617c44259275109e018c02e80250042005408c93db124a205e2cf8817020e22ea93ac8b1036223f40d588c90be2018c02e8025002a212c97486f3291a24961d881d3069d240e46485f124aa4a0a464c84f247e02fc057806100ba0a1c93a81d30532240c42688c9124a16fc946c8792517017c02e812f02763702464c0bf015e0a1c941859f1192018c02e84d307654a1643c816711054a0e42788b100c2017447e81b110f149d6458884f04ce018402e80bf015e0a1c91f805f0532365c43c526f87e20d5a925c5ab249505ee052817aa4d706aca4a525f80de203a92ec05f00ba22bc92dcdab0266364a926c115244d492e33585d90bfa398a755d43d05c934ae2f38eaa8da7128c36984ff1a5545be2f3855122dd491e15c905ea487018c02e83b2a47f017402f88b1017e02f491f82d90a8148fe44282c7113948f608a8ebb2d5d48e633b86929ebf142c2a146258bb217f43124d2b89464fba551c5510b4615a2418c50b10612a6e15d82bd12bd1dd63ba8a9b1a56170463a4a9b8b6a16a4636477594b22a6c2d38aa2870f0e1c7298f5f2221167632e86590cbe1674abf8774a45b014c953522b85760af44a94e478d9231aa1c3d469070e391a4b1cab30586258a893c33909a21a3c35686af26211f562d491268c4f37dc3ea8626a44f144c2324b058caa195c26892e480df13fc083806e96072c0c58784a31609480e09a8e24a0471864311909e8e5f1cbc10b4c6ba04657bca328c6b0b922a62811d02318fe4dec5565023a8c651942dd8a589d3301e403f8e989d5b408c1e68eac801b14dc0064dcb8b8a372a814cb3507ff097c61d435b87fe0d6a424c84920512cce12f826716653386332866719c147c603e807900fe3afa754c0d301ba3aa28f4c26704c624d28edc5f124a9475e266850b08c947368968462a38b0bec8e251cb8a0a118a8e2c05b07fe47a28e0c4691f353ed6330843d887a10ec0194e85896229da44cce8511323a1c1e68fb4a33f17dc8ad518b8076059c95a5185894612c453e5183955a28141318a46985f30bcaf38c38a04f40d481385811fed3dae1ee8f6aa2c713e4a86506d874e4c2a101c2031c31328683689b309f6328289ec6632405101e20383c2a25f10f4081511f80f644ba006c3ef01ba00348f1509b833a4ab2653cc4519160c74653502fa05e260a842d13d22c53f6e3fd90b89e83140427e899a970b10d424a40fd81fa43525b7d0db2d8e415a38cc719094a12dc5c2471996de12b45bd41b7a23e186c84d401399e612cc69240019e8246148cf92b11fb603b403d829b26ca0a44000908523ca48448fd8ed320ee41440db80590026049c0b2c0c30162068494891ce802700ec02f820f03a2592417c80130dc61c64806400185360a448cf800123ea42a2000c29b05223d048c2919f25623f6c8c1918b1da6059400090772dfa08228c1c29b0522467c7a081d1024e02c48af9182a3174614025918b0141467e7a08f9d025e40328c2d185231f01b49e85185a01a46147a0518b9e8203848c151858276387a8c1ce1f0276403250fca15143e12c45084ebd80fa01e475e51818d76143431e83e701c61dba591c4fd063e3c9c31a4aff8cb219742cc476f87ce4b7c1f044a1894232b42f58b22894317a42f38afe874b12848c5876f074945fe33285e1112545f6332958e8c5b105c316470f802e1c3a8bdc66b0b661a0a8bad51713bd45462aa8584a29f366c09c8ef4a27b59a4a0a41cd839a55aa817d02f132d443e1e4910ea25310b498c510f87de025a880c4c12d8143fe27d94cca1330b1c898506d89f214044eb506b9a962ac41338c3ca0bf0b1c159505d938a13ec66c502f858e25ca803cf251ef75adc7bd5001a00e400430d902ea00f188c30c9006a08f33c427b8d22a083176c65d50399e7e40240978f968483090c12090369fdb26140d8899e9b8b03ec6e24fe38cba196432f81c7240e41a42cc4fddae1213c27e7c51124fd398633a8ba89b9b179c73041e383e6078a409c3fd1b990e1e1c388129f8b14149574fb787823f8a10bc5df042d3eb628196e69e070fd49264191805a3c0a000c19100013e260f8934e87ef0fdca05424f878e093a2a3c6bf0a8d223e35e888e802314340084e0987e238227c0c5f7234d064e04381929efb1444adf43bf8a060efa7b8c03520d93da620394869eb71adca4b4f598a0a4b42746c0791d193d562168fc49ea719acb094f378cce529a3efc6670fbd3ca62ed95009e27176cac04f0b8bd655c2784c2bf2a213c0e00c8f549e0313f4ad74eed8bca55d2772c5072c593b56b00928a9d93143491f43d189f20f42757c5592a6923ee2de94bc8e9f0c0c18684628a6714cc8544385809e1d3a129c25304110d9e303836729ad0b3e16788fb071a0e141bf8e3c859f0b3c75783990722390a757d0ff073e38e2167c2cf22013aae27c831f09625c4a752c4bd231e46d2045c4f90115371e2628dc69d3b19e4262868e9d3717c494e4e97858e39aa748c1210b2139f60908fb69cf719ccb5d4e798d7a09fc1a84e778a2651e273ac677293e4f5c739c25723bd39c61da925d0765) (q (ReplayFast.packedGroup 6 0xf346c343cb9da6431c1e590b49ef7093417a4f6d8a26117c2328431069601340c14f33858e06c48d48e6a9e5f052c82f4f2983fe1b5a78bcc6b21a93c46149922c9e0f4aac0be47d5822a197cad547bb81c6029a391d47304be1eec39187d4802b00548e64e91802a3ed221ec01508790e1600a8384839b00540e64dc9802a37222e9c0150ba5388e00a94509bcb0054ae248c5802a23123b6c0150ed9362e00a8d8a932300544c84dd9802a5b2a0f4c01503d1374e00a92d690cf00544334dab802a59026d2c01527cd368600a954c9b3f0054b244d93802a572a695c015274d24be00a9164925300548cd4917802a459a488c0152291241e00a914c819300540644033802a00ca481c015225923f600a913491eb0914a5688c291d721bc9d948e584ce220616081ab05cd184663f8c490c22220463148e38cda128c960481b903626141618ad291af0c7c4cc48cd89fe13f44cc48c98aa645042208db6916316dc354831f10e219143238f67267122769af86472a81221627e831f1a5619143238f672801220620b910490e33734a48486f862e503a427c66f2a8120fe2f485db15d920b625b83fa8ee31dc4a0b482b8cde44f2407d47304be1dc639787ba8ed706c489847698b7e169452a473d8b761daa375c69918f9012605493a50092118a31dc4bd18c918d600a87708c233154ae88c6c8b4318d4a5682448b3f1dac52b4587a36614fa2c2c5f322b50c86196873c85930054088964a85031aec319406181e204a202fcd9f025101764888d82802b0a0400a82a90b3e23341648281002a1ae47d793a100c2017c02e883f1bd10b264428121002a0a049d08917109e018402f9402854f13ec78340c185f60c8205fc4ad1d2102f6321864d26d102be326946e80c717cc9294015802a213a012d0bf20a6160486b40238d5e0bda010c6bf05ed0056a5b8021002a241c47e8d950fd61cfc25384670046141426c802510de142492f402580be04847948f9e804300540118907110223f425484670a0a142447184d9116220aa00ac92f004613d448388fd015e008400a88f5110a12f48a387eb0fe61cfc3d580630a2e0a9c26188e50a0e142405188d7023200944164063897a46d4284882c804b06b4083853f10e2000a011c2c9004602fc031805d004a02f4199863b1e2d02f601182c9120e030405e802128f248f4296815b1ef102fe14083010046074c7bd4023817e0b24030805d00460a64946884c86031af477540bf80ba0b24030806307620ce41808d3f0b36030405f861080470a04031805d002a008c94988eb07610c0614086bd002a008ca0f81d68593241c18084d9120e0c041ae82c900be017401080150232216229dcdd91c4614dc70f43018592241c47e8021002a0c0408c853b053616142c385a12886017c02e812f1b751686010801502321684375880f020e21ba375c06100ba374c02f8dab05020a746ed82e910f1168629b8de48b0f161409d85850b42161c2c245a180c2017c0988f6c8b0f07d4464458585920c0401080150232241c47e806100ba161c2c28f331e2214dc79745879b26369429b8da08b0b008400a811903ea3c9409a96b08a77018c02f942a860302f421a82c9017e008416d8fdd060214ec01082c9002a046414092931e2d14ee28b82c9120e23f4030805d105a24bc0d693e11d490c0614080bf015e1ab4a068301050a0bd2180c0c1004a17dc1e1411f823e06649b742c9910a0b2405f80bd05b6017c030805d1bd21504b8e829d12050b26483923f09b2119c24e88fd06f6018c030805f05925074497888511ca44cc33784f70fd61fc43f487f30e7e1efc39b87ab113a16142fd853b0b42245c0ee89290b0e1bac7b68ff50a7e047c180879f0ed11bae030805d1f0604d43754f8380c2017c7c385371f052276a17961c8b0b44cc3f487370fe21efc39087eb09ee19bca0e806300c216140ee9419122d161639f806300be24a42c289170cf6126c213889d089124a6030805d0c9e194422482a5025e04c46e9489d80c2017c0fd813102763db2164c90711fa48fc24e8517125e0b24442486185d61aca164c66f11ca13dc8fc91330fe61eac14080bf017a017c02e82db113a0b243d49293125251f414c88d71b2e4c9c130886085931a6c14085d70d5a550417a82bb10c209ec3ee892928fa235a150c5ef0f51076e14681db05920a82180ce0924de0c04223523f80be0174138890711fa3ca425e84b311c53dee05f80af050a3dea905c29924d24aca483c9071109465e25b810716453dee030805d10fd241e48385172486127426384cd125e19bc89987e90f2623d48cb88e49e53017c02e8eef85322162492c1071ddd241e14086bf0a061522481c1f51b6523ae19c822d03ad23762148f288fbf10a43ef48c38b52504a45dc4a527dd22c602f8021002a048408381191df5208628292f8902f565479d428180ba02bc05f884f102e0a04030923f0532213402f88791b2e04bc94581f32d65205e4279275124a4f6c46488bb03a6205c41088dd0b7e20ac08388e29043205c481927503a622ec02f805d124a497442c825d0b3e22c47bd88c31042241c26182c1243219b44754f7b909e49d449293db119216fc49748c980be01747bd4817919217c435a9409109e232493a89250d6a074c45d93db015e018c0128015102e) (ReplayFast.packedGroup 6 0x2a3c27b8a76940744ac5014c73954a16ac5574b299a76177c59445b18b6219fca0d8a570b6631ca2d8c5c90b8616c45505185a30a4ae298ec3cb14954c464a585b313c94c3e00c834524eb5a4c00f85770cb6195493a53058d321f2cb97953a821b0434b574247840e091ca47530392960b0452452f9803e34ac6e98576937312dc25e8cd10b6629ba251c6630962128c4dc8e2d19254bce1d4970127ad2bce66c84a7199901c60388c1d094630524e3caf509622bca4dcc9c713714b8e05091e52ccd254e4a985eb13314b7e2278660a303533c1195155821e24427a1ce211e8604ec8075085867e4c3cb85455b8ab64972784d1552ce933162ac908499175a14b314baf895a12dc662470b857e0b044ac4703a74a01041da46ed89fa550205dc6bb017617bca5f918082eb13dc27c8c8a82a32b7c15d8bae81db12f434287f50eb21fcc3d587eb0e1606c427d82c1236a14fc90c82e307e6037c0cc823b23d648cc37685eb01223c24381871702ea03b40a8430f861e59a2562c1ad05865b824a7c4b114e51f064a787c1057a0b0c5624ccf806200740eb4a5396560aec5f645a58b4a294a202cf79080a4b72633c4fd199d294e54e85b31a5916962d285bf15490556284815527550c1e21a830691f712f4102476991f61da447d8c6714a54b76217850509e33f7407984f0a5af1af400f8929088a0322968c4f709fa2982967c0b12af94b0e160972e9123224465752c194f616fc671425184a24ae42df95cd199d4ae653684a714dd0946a6a84a30962094295bd651256b56cc59252b1949216fc61852af8cda4a76adb8cfea523231414d4bb7895a12fc5db525d822e4972296c52d033e13c23e0c2c1129d16f63e085c90b7a2a72946ca6b0b7e32ba945c2c9030502ee35d80baa5073d541a59128a4eb0e14231526f897e317a62cc4ad18b149ae25684bd19f147e68fc85b70b7e2aba726c69b1c99497e2f58e2ca4bb043c01943fb88520fea921c5030a99166632d85989913055c897462189f213dc644461f8c3e1884a1f523f8d3234ca8fccd370b8a2a728e6c2c11e3546ce2e9950a886f10dc6f24f4181e60462466c8cd1e8230fa72fc4b71cbd46a618f856ea2cf18ec6415101862e36de26091288c772d7c33785471b6e18ec3758bbd18de26a48b391cd2202319427d91b323f144068d4850b0d7a12b48808c5ea35331bc33791a90f66296c63e85bf282d47364d48c6f0cde1af462b84ff239a12bc38b85d70bce469c62551cd98ae31bc25b89a918ae19bc8d484ff0e7e041c226831f239946a63f591a90d0147363798c4a9b6f18ec2a386d916be207433186eb18de26a46018db718ca46cc87f4db7935219bc3758db7093a473462585e70a0247e68d4913ca39b1aec8cd51b38bb631f28cdc50d0a99450636c8db7935249ac60147cf80424b9c92081a52d4918ee3e7919b0c76198c5de8c6f16be31f433785530d0a1fac6db84270a2604542318317228246a62df8a5a9c9b0aeca8147cf8f9e151c8cd8b5f177a31bc63e91a9058a581c72651a991925b3412e8af114b616fc3b84e4d851a19bc8d58a5b18be16fc726519b8f9e151c5af866f18de315c25b86bd14b616fc4388c4b11d717bc8d347cf8db22d7c47587ce9edb04543ea946c91d72ef460188eb18ca12f45acc2b9036252e2475cbbd16b212b44754b59851a4dbc09088eba356317a3e7cb5f0db2151c33786eb177a31bc62b8c0305721f3c2578c65226613dc3f595410e82540c2f382b315e2312c0a588b1813e14540bf47cf8d760ae433186eb18fa176c96784fd24f6312a2a3cc8302c731ac5af866f11d622c42a386eb02c631bc64089a90bc244f427a84fb18ca1afc8808c5f18fa12b4ad6416396be23ac5de88b10db22d640b187eb0f9d058e3a082b3190226a4601917f02c64822475cc6b16be151c08a8513116223ac8cd849d244e3db49758ecf07be4af46c6519b990219bc63786eb0bc21a0496487eb0f6631bc08a919b18ca13e4625842f04924ffa8cdc1150a2646ac9598c5f02fa4f0c090932d1dfe4fdc6e048eb96be151c4588bbd022a144c36c88eb093a3cbe3ea845e8d831b048a248eb8cde144c34087eb0e82556415948b19162459a464c6bf05e922c62a39295022a144c5af866f177a31bc64082bb15e23ed418b93468a8f320c6358547116257fc3758c6f16be320462b89a90cde1784b5a454798d623242a388c9177a22c45af8c57180612bc25187cf18be1fac77987411e5d23265de88b118a231bc64085e10dd62d7c62b866f0d024b243f588c918f922c68b388b11905151e257849d0a8e148c76a48b198d62ef4aff82bb18de2d7c6408c5715e222c43378c4b0d021fac3d988eb18f9459e5de82bd13511f3e3e786828db345945a491650db22eaa8b2cbbd058e2d7a8a6cfa71c6204d480d514988ae0a6a7e1c6651f8544d62f494e8a25b568ca3950d789f644f285fc053120542ce12f8e2c98cf16cc633505f8f621ef4ac84ff5885a3792636d2891d2d267e4d384bd133d2eee1418ffc96b320745dd8c6d17fa26843658b5898873fd428084fb18853fd64cf84f913313ed62318433086207447c3c1cb00653e0e2ce829a9da735544c84ed1830601341174ecf8a26060a1e5c3cb1c97392c1e483c71d9d392e85983cd1da1017602e8e4b078e)))) (q (q (ReplayFast.packedGroup 6 0x2eba2ccc4eb0cae1662211c01f11725a2c32489ad07a62c9c211884e917302cc05880b505b6362a439cb6904091c5638a82bf05722aca38acb3905762ad2324c71507a652a495b871507a652a447d81c9256221cc10241c98cc6286c5e18a0903920aec3248a1e90e74b0425892d48e2b17bc05084a38d7a45121dcc96709f614045b240f781ee271427e89b481ef13fc2808c90814303dc27a83d309465aac1dc801f0bde0ccc1f5871507620d8c2178821022e367c05092a129cd128e07b84f507a6128ca5489ab0d763baa251c0f722ea13fc9604445a25245d21dcc831135e16fc19ed16314c213ec49f41598d7a23aa07bc0f70f820f4c1dc94a92a7203dc74897052d565a2c19e86bb02b2550219ed7050cfe22e4aa088a915e6461412f84a282b3127492140f787720f4cb5594a9003e543c19e832b06ce0f0c2f68e7925ae073c35e84450a3e18cc6cf92f901ee0a6431a81592c9a13ca07bc1cf0bda0f4c00f8d9f25f219fc14d80f301ee21cc73c84d9254657e2982c2c7106e12c45f352d58cde5a2caa091330fd64da411a85db1661450689987f50eb21facb4582e126d208d44654b97906e12c45c948b98cfe2d4433788b92a812af65cb8abb0bb62af25cbc5df0bd22e5a47dc8e10b7e4ac45d782c71441164e0278032877345d41e98593106223ec3e08af90cc64ac410292b5175e45040d7913107720b1c12f8a20a4eb07fc4fa51418bd23cde2ef8d328b27164c47d87c107a62be489492550bae1ac49608f372bca4a722c9c8fb0f82097433192b1256a4b0425b810703564864a9285df0b2523e647c829aa2534ac410292c1035e12c45d794b9164d2ebe51a85bf17d5287e57c867f14362f0c2ef8b9b2a8216fc50f48fba2ea44a45d783d310622ebc85989ad15f22c9c33788fb2a812ebe5d7912985864ad247cd1c911f12ebe35e8baf217b175c8d389ac975f2be459383d30cc61f2c3f590bd175e495435895c925dd2ebe337827f2a821274afc8369175e16fc2568a86a17b2be4593866f07a64724aa0849d04a219ec1b484910cb62cfeab288fc884712742118250941328242df8b3ea1671af47e7496792ce13e44b54f55aa522752716c31f1821355e34c8ba299171a644f4451f8cf6147a5e1cabb0b7e27c21a7d4c10b3a56c4184834e96d312c49604b27944216fc5cd4af98d3252cc91f4a1b972e16fc50d43d387a6322a55bc10f24e925962f585dd164d1db6658876d16d1206e2fd92d48edb2be46058815178516f63318685260a1faa1e9d34d07a5111e2ab867b085a13047aa912906621db220dc513022a591c99c845e87a70f4c99b83d3088e19fc331801f0b7a17b40de950f08365a4c1a29373039e49744818e2d10363a444b28ab728da12748a04ab79aae19fc0de86eb18863634aa049658dd62adc5a4896516a642cc5064e2d888e16f4a878345003e073c48185ed2d26367c1e9841b26e619fc0de85570cc61724716866f217a542c6c6537ba5ba4bf2716c67f037a198c7165373a6e62b9c2ee8aeca6e7177c2f58c469c5b1bac5ad8ab712ca2d4c2ef8e2d04ba59d29a4c9a90a02312a303c6070c6d47ae27d89a8a17b1a1471cc7eb15d71bac63289a92e4e2bc241fc83f15d6177c63445c38bee49f21e9c3d30b85106e2ab9348881f14fc20d840f23d50f4e9a683d2840308049cd94311c71387670e8e1f071e42f21e9c44707a616f42e4c6bb0a163baa1e9c3d30cde16f42238557269219fc0de85c92d1654e44a58a93146a281c15d939e87a716f4223950f062e155c9a4867f037a198c5b68b9312e62b0c5d1841307a52b761618adc87a71a641e94aef85563692223c44715de4cde99b8c8096332c6415c82bf15992c6657082bb17612bbe22385c293f717cc8d345c38b861724557489d9a3a30ac5c78b19102a2f8a369c6d318f2177c57746d38bb2179457644d589fe13f44d944478b7a074c2238a7b0b92315a223c4b70b7a135433f81bd088e206c2e49302888f16f4748950f062e19fc0de84470b921b4a223d7050d0a1fac39f844709fe252a223c89d0c9a111a44ec89d27de27ec2ef8a80a6bb0b0c16089f49fbb13fc27b89da89ab13547ee8c56a69b074c2de4e91839e543c029801f0aae19ec7484fdd8b7a1354a8783170cfe06f49ae86d398be1b4c4d44f098a063f7226ad35d0d7a16f4a8780530cfe17b478481cf088a4d3426a925306920c0c26d838a89ab1af426a838b0b1e18ca9b6c34926d70c0c1c54445a3f611140f3535d803e16f433d950f00a6155c0e78e91a6ba3a4249ac2bd057624d29b4cc311a662c945f5881583fe20529aec01f0b3a0db46cf491b81e2246a96fc57325bd0cbe1979732a6af03d408c535194e616cc6734a03965216cc2d58a02a69f012c0278182a69b155c9eb8c9d860654c2594cc9d16514d2e2f6833502454d2619f973299a317d495e4c9d8bb21794593417582ea327427e8cd0a67f1a6469e4cd5a67e335427c8c8ea67f13dcab4533d8d32351a99dc4b7097a335299cc43312214cde2e28a5a94e729cc2d58a769d0b131c9548fad078529b625b84ad14d9253e99b8e850b56253c5454e859d0a2a3a99bc5c50b66345c2588ce6839b17d40e65333818602c414253318d322aaa997d32f0b8a16cc67384f71a2d4cbe89585ab25732a2c27b8a72a257) (ReplayFast.packedGroup 6 0xec22d9d2b3014a08bc05980b105b64eba210c031061a23f213aca670b6632ca057c421015e09441e98339039e075400f890311aa27044b384c32bee127441282752a821a6434249c189ea32842f98ab692cf0ce423092e50ab24972342c251154e16cc69d427587a60ce40ea801f039e240c46a882504a2155ca5492e5194212744b340af8842209412883d32bea02bc4e089e70ace12dc34c94a904ea5502057c2512bea10844128a9926a213fc25b81072dca02bc3424a998842209412883d329522a6450186309533094413a95f512cd280e28f8e732ab5209612883d3104a074c5014825a9521e9e0e98cb6815f02bc3f5442184a210843d3882504a2251433f8d3f07a6198c28589c714ee44dc3f5972f0faa16fe53385bf195529de54185bf19f920961288445128a1a64337828109f612f4aa088251a6d27e609596ed086651b24bfd6e905e51e9e4fc825112fe10844b784b704a2111433789450d325b9441281070cfe34fc1e98a7722661e9c35f87eb0fe60a0439f86ff035a4c848da8449028633f428b8427023619ec8fe4a77820e094489987eb0e7e112432695410bae469c9b8497f84a225fa4fcc2512bea19fc617842112de12dc27f89450d320944aa08685104a1fcc08381ab15321bfc0a481f7243125fe21084ff12df337c2df8a7692bb25bc4f3895d132650b44bf49dd93f2098c51d49b9803e23ea4d8c6630fc61e24a1495410cde284a4b3d33d2a810a061408d10928b094469785bf154d23ee2ce83631b3d209612885bf0bb62a9a2b3c5670b5617144a247d5899a46da3b6c4350a465382318c4ad096e3322210c42113b918262f9908489ab13544df84fd1361135627f8501191909d626a82748b4b17646984567928e16cc4f04337866e2872222cb990b7e28721a7c4ad17010cde2d98b9c850316fc547427d9f2e04e470c4275991e14044e0425180e21694128807107a619fc00f86c912ce0f4c038825104ea182436481cb03ce17c4b54827d0c6223ec1698281283e142c3b38e19201241240fa8868850301c4364828084fb094403883d30d92072c13a860903ce17c4b54867f23b60aac47d82d32106412480481f310d109d6364867f003e18dc13a814d0396535c1b1925d2b55053632f8659029a2bfa128c25107a609f4038940f066e0c9c364867f003e072c1a7425180e21694038827d289609421a7c2ab0391094603886c907a6074c47d968b04a22c9c960963925622ebc337913305720a34a5c87eb2a824dbc39f8567025e1132140c67f055509f6140807104fa476c36481d30889094624e82510cf60da41a745a583a616922b3c56711210a0603881d3050245d49608e5b253911168ba92b105821112140c07103a6169403883d30cfe0da42ce86c905560a6c0e8915f023203c433f82ab11f60b4c2a0415182a20afc15c8ac8821b4cfc3b69540811f3a84745808f1f8102ee2f6833529024794091407180e202ec3ea85ed05020f4c05d87d5021a2094a9c96392d1601c44dc938914a616cc57cca07057628d2086c5ed003e144cb5c8339261e196c0868dd285031aec140925524421034b52928095e7177c6584add8cba0a3c1488a1f9a564ff2412c7d501760f4c33f801f0a2a38142ac830115dd188608a95b48b7b35e431b426b8c42319c64d40bb87a609ac3ea85ed104a01c405d80f70d760a04910840d2622151424e85bc8e2f12dc671426b943e0f4c3ea826b093a0f4c50f80710ab6542438b470b8e162b744c7455b8bde49e428883332b860facb7c952a84d7007c2f696b92d26156c1354ab7956e118a55ac9e51e3633a2456cb8b09622dd22dec5bd058622b22ded5392a864e242de963d267d1db64b2876c943f01c44dc807107a61f5450f934b1567012c9714a1f93561c5eaa186850fd65a2c33193112a721c5c3e58a1b85862b423eac0710b490816a6184928143426c0ce9313053501c61e9807110620f4c05080710a2619fc00f8205093a46dc08a8a1b08be22e43ea4a1ba44e49147674967855623ae08a923d05360cec1948d9e840b01c4050851307a60454ada97052d56259c4d6968b11d60814aa084f92a2a541a4e3c67b06d2130c21684972b69259e050807107a621ce19987e1822a2082038c07107a6543c19580a12952007c0c889108e3b30441638bc68acb32bc27e8ce280e3159403880a10e3a4b0427e928c8f2b1e545b284fd16e11e665c684f716ed1e5627c84f716c1166661684f718350c1e1838435261a54822b2c071040a13dc960449b8b36530c2cc421782ca0bcc0d2849a80e30284038850f0d763bac05080710a1e085c24e92ee842f0f4c050807115f2085c38e89ad0cfe0aac16988fb2156131c9578966842f01c405083d32d4a145c28795e5255e2be433192b525824a745d78429164e048414684710f2a1e64395873f0fc21b549f782a50aca2a7469981f3042d1c7635d927a8c93197cb0c4367972612c45be41c98592367c14d407186ce1924b4581c9138e21cc7488071230a2c0c15f825f0e3a4c145cb4a09aca259fc57241c986ce192405083d30cfe007c0e4950f06562bba0e4d68b135a23ec0e4866f12cf23acaa04423834a068424943678c9202841e9801f1172108c2f683672a1e4b5c1959245039e24441649630884723ac211493fa3f6166a475d2b50576)) (q (ReplayFast.packedGroup 6 0x3386095812d005a030c1064cc992fa3e82663cfbb2dda5bec4ac4cc599665bec72e417b825a4cb4b7680b102f532ce72e96ed1e852f6616082bf12992c46588942d17b1301616393c0971b177cb9347d5a9e21a6456c898b171a5c9cb978c1d0faa3012613c9930362275a4e8c9d1035652ec61346058cbe1812658c5571989058e33f8162910b0ae4799463b8cfe18ea3bac4b111091da63b48774994319b473045cb8c86172a06cc3f301b1319e06e8c66985f03746174685a52a1a12475d29511d5106e94a841a954717845514c9b8a0e3eda0c8c02f03210cbe2ac832e992b01ec74c4c8f8cc63382643c6791b8d1b2e15c86ca8e6313dc3984c73871e3672004c3890011172e34e85ca936f036c4db4187831a061a06cc18d01b1319e1f89276985f0634b484c1789fa3c4a606d6ed1e0d27464c781b113a12f0eb768fa0975f42e4861837d219d25f6b7696a10255256e4ad82c3057625f25d6c2bd1299256e56582bd12b52e5e33795ac92ab25542568b8c971f34a44c64b8d95b20b0c4c54b8185721aa435380af17c22dc444292fb10de2f1205fc1ad017d2de615f82b91595255615f82c1095a25525bacc0d05722f125b8cbcf0572305a5b4c2c1057225f25b0c5f110952d0e8748e350706438a59cc0af13d22e8c61b86cb17dd26c632f82951361101696e83c3018a4c4c2024b2786ba4352584c1d1190d2c0e33d8369085a130c2484aff91c6235257ccb6d0a0225ca537c2e714de0b82124c24924792bbe3318553268a11043634ac9971e13dc5bc4ac798325b944c94ab798322de46758b09102a2f4254fc29900292a660988fba937f334c27d89be94ef338c27f89de94e70a64a8d856e94df06ac8174a139a3e13dc6764a0f99c613dc68949c1923e37924dcc65f13633df4302497b96e613dc5c4496f90562e22302c28f24ba18146cf49599ec240c409d8e54929f12742a6835c928b599417049398242331a49ad68b015e20aa2d9c0af062e0ccc2d983b9135e19bc9a295291eaa140464f48e386760ca492e89030e952016b82913c8b67198c3f1913d0f6a1914336866f0ad22e02128c45d04a21192183c3690cf610b424b92f484a310c492e40af860e074c2d98251015e2fc4318c2bb166916ce05785c515f116ae15d8a068b4b24d449c82c313e5153eb9183b0836f408c0db43d38a1e4acc079817e86a70d4c4bd82c3158d0d4e15d82bd12b102e605c897b05822eb2183c25123f10a062a7835329ed09d64e882c1184d02e615c82bd131d02be13a8d57015e17142d58a1907a602bc2e28275050209442d585a5017218c418394a91422283c27e85b313610c1e25b8a10817309d405785ab0b8a28644a2894f04ea0a041e994a90f2a0d9c05785ab0b8a169433187e31422285450780b9100a06b428b893711c6284c1b4867b060d253e14083d3067202bc2d585c50b4a09d400f86630d0a285449b8a19097a06b4a5493310172283a3b6c50b138d188628986208b6f27242808c94887715741b183270876446a13ac27505030a040574567898e1db2140c5c50b6e2a7213ac0af0b8a4cc42b383d304ea5aa43588823067252a405785ab0b8a1694140801f03aa1a140e7890312ce127419e85c51361159e2b38945815e17149984155816205522b3c3d304ea52a405785c50502159c427d2d114de13e452e456787a602bc2d585c50b4a0a042b348258a3e555caad45678cc61f2c3f5884f096e451c5374275815e17142d58a9f0d320f4c12885a505022a2c337801f097a09d4aa0833909f61a142b345a58bb22a7ca5485a4903733b45ea8c1b285a2c32376c28d2e3d08169558204850320941e982810c63007c19c881911aa043c2dfc43112210a0605785c50b7e4cc414045bf8b8a09441e98a6d0b6612dc5394281815e17141e9884f050252a453d84fd14d50a062e2825118e509d6997894f2a8102be37680af04ea144c12883d3003e045414093712a460ccc7da428187a6094405782750c621bb428981152b6a29dc4a282810d3252142df833310411bb600f80af04ea0f4c19c8685822a3724b57463184ea02bc1e9867f0895163672e8c22889713347338f6c888b00bc09544278a460c1a164c1a5248109d6057825107a6007c33f827512de34fc22289450cde1a6425b82c9050213dc8a3844b2a82175ca91809f25a6109c2148a7706d25a242ce81d11bc90b2605782510cfe34fc1e9801f059229dc26383690b1a57e4070854b25662314a62444b928a1a6412884450cde4dc437685be8593094425b844507a602bc89987f30dfe1fa43c987eb0e7e19bc33f8d3f0852048423884730a2e0d4c2ce96a505560a6c082844b28ee051213ac25107a609d4a5482c926763354128882503a64cf4aa08251267a0f4c33186450cde57dc5d08abf1686206caad45b3898e556c1b4854b2bf10a269a7822b84560a22164c2512bea0f4c13a94a90aae007c33f882503aa26e499e82c905560a6c0e791b30c62550419bccbf09fa33c2164c0af0d7e094400f83d3059209d61289351066e1a1425b866f0d32209413a932f2a8109d6342869904a20cdc33784b7015e0f4c00f867f104a550427e8275066a5ccc2f9855924a62bba164c50f257a073c0ea81d3295215d416485b291fb0404210891085930a6477b82c925ce092c14280e506c6) (q (ReplayFast.packedGroup 6 0x19bc34087eb0f6619fc15586a7057205a41248be900de2dc404f85f705721aa435387eb015e4bec18b915b1701092633f82ab00de02bc33786810fd61ecc20186a702d203bc15c8be900de02bc33786810fd609246e68b74849301bc5b84169815e05a41248a96880701bc077944b1a3e06c4b1b8bee82d729d46e68a6482a3231c65940ef986e01be03780af02a203bc22386870fea1d640b58a210806097c4408972880725344728abe82d702bc22386870fea1d64037815101de103c0b5840304be5524440902e880702bc037815101de111c5ec894d119616520b5c5ed015e1a1c3f58bd90d3227c42ef816b1096100a207c0af0d0e1fd43ac8abd081e163412f8445110225b22c6c8cf157503be0a8806f0cfe0aac0578447144203bc141858d04be422a2c6cdcb157d03be33f858d0bbe2af42ee8ab901de06f22c6c699015e19fc2c688c70bda1c54a5181bd01de4ba43ca458d8d3202bc6598ac3057e1114a51897b16e613f43798b66888f01bc5a844458bbe233a207c8cf142d100e50891cd126d05ae50a853d126d05460e980af00de05420b4c8eb03a2058c039840282a31a1c3f587b3282e2e6a037c151015e19bc34087f50eb21114037840f02d602bc0b4416b84ce22044b082bf14dd05a633786810fea1d644a581ab2876281a037c4450bb205445cb806f015e19bc34087eb0e82103c0b487c1132e02f440d4169850619bc34087f30dfe1fc43df87eb0cfe0aac331858d0d961f446fb88a7132e2274337885715a6111c0348ad9024205140a3816902d65ca23e8c83d12764d7441a85f3067e073c4108ee524b91b2e26690d48b1b0a0c33786810fd6207c2c6908b202209840d68ada8b1b22744a8444582a201bc057866f0d021fd43ac87eb0e82103c22280af12ba06ac365858c8e630aac80846ed8aae20322c6c83324262b32222c15100de103c3e88b97015e19bc34087f30dfe1fac3a0869913263014570853d18562b1c522867f055611146008069102a308c0908145028e057c3768bb0888b142c266882313f21632213c1ab184d0546037867f05560544213840f0506372c037840f0506054421380af0cfe0aac8458263140d109e0a8806f081e2ada0a8c151130e2e5c03780af0cde1a043f887bf0cfe0aac2078283187629246fb84450e62229c2138261116a300c6d28069003a01cc70644278cf619fc15588571b4a0db421348a785062b7c44ec26121151cc62638a03210e098456f44458cfe111439884db210e331451d473183aa52a40bd908b1f4209840908ad8888b30844538adf0242369413084451f1d103e0e98b9682a3261c5cb806f0cfe0aac0a881d30506103c6e5898702a22e5c0e9840f0cde19fc1558d792e5213d44278f05065e3692207c06f163222720a8c987172e01bc057866f0d021fc43df86990cfe0aac0e98283180a27cc3988df7081e0544b9484f51e0a3694483802f186a19ec5018a3f86da137c24841518556054450184df2ade01a43928e20881f19fc15584d9081e421c51dc26115b11cc651f8a3b13ea288c15d873093e7306458c8d2e8c93137c3244987972e19fc15588c7a47a4a541988da4906b24ecb978a389067251c3658a308ab7072c0e4410d8e4a3892076d3c3276e060a037c0af172e04340e9806f01da156c41982c10cde1a043fa87590356165490988c690670b0435d86990d9627cc2ef882b09ea3baa2adc0af0cde1a043f587410ab650b44c1455b83a62582076c06f172e04340e980af0ab603b4160866f0d021fd43ac81ab0b2a484c46540ed8582185c33786810fea1d643f987ab0fd621a49df82e7130e27f4419883501d9261e34c86630bbe5c9c549455b821a01bc33f82ab015e276c226c1b1202101be057866f0d021fac39f8b97021a074c2ad8987132e2e3403785df0d321f04057866f2d6a306a037cad315ae13fc083806f089a2b6418c85231c922b525c6c0af172e04342ad81d30b92261e33f82ab1a7619fc15589970cde1a043f5881f0fe21c8434c8b8d0bbe0b0c29e8bfb00d230544c394a2982b0cfca8781fb03ba30a25c6cadb131306b4808481f8d32198c49d8a3f171a27d22adc67f05562e5c08681d30bda02bc86a855b103e19fc15596f12021156e33f82ab015e2e5c86a81d30bda156c40fc6bb24aa131c90d91cf2d1e59f46648d75240640422adcb970cfe0aac08681d30cde02bc80888690ab6207c33f82ab202219bc34087eb035a2e3c56d8c150bbe02f240fc699015e26344a889890bbe1f04398455bad56156c0ea94710152509c76c881f15bd30ce1988d9e902b4e3426093b71c4104365cb867f037a2e5c2f692e90cfe0aac5cb80ef11d6074c3379677039e02bc86a907b09b22094a38905718662054a13810c81df0cbc0778da4821b05440ba810c902b28d440a8a069af30ae415f89f2986730cc0ee927514452e5e5cb80af0cfe0aac16988e1215d34ee26f90d483c3503c6d581e099670454916923c972f02bc5cb453d89f6528a207c67f05563974659932d2dda4a6a076c23b035614f427d80ed0332103a698c10713cd334e64684f919a502f608384ff017a3c6a49aca1312692e065c08be8980b177c2ec8ae0956f2fc440a8b34913b1a6433780af113a2adc39885df180a2b32697c699015e2b8444e85df0e6134a6693835518d1) (ReplayFast.packedGroup 6 0x22d667b89cd0f5e2a1244ecc4d155a31fc69089eb1a1233bc03481ad020e53949b3486d90da320c44e886d09ae313486584191a49229e69281ad13dd22766a5886d89ae458242bc1211721212e2098cbc907f031c8f647d1834a47cc95240a18d7225d405082f6881f30dc20787d0907b0a6c027915c8b1b0ce40ea96a90d620a642c6440f9a920aa4207849d22c1103e15486b91f5e103c4be8f9f17460484683440f9a8e27a415493a10d723ebc26984d10f7e103a2cad0c520b215fc86d440f881e25d46768595058a34f4083883f1a6620f45f7483f97062d042148834907b20d48bf84290e7239ec540483589fe1a6c15e8e68814302848f2886c90673874b17481f87063f923e8cc370fa2352424e87148fab0f2c62347d1986e07146a443a598f635142e38aa8838b351c154916118fa0aa435c87d5074a4e8434886590536115c22c81c50d6608b4392947110fe205420c8a8c838b0aa41d286b90d2219643ea829b08b2115c35987d1022e4e840e2872503ae00c41ba881b9c3a2eba3e8c5f30e4a1f4440ad0cf1c3e0e6c85a47f582423dfa3eac3a52ad91ebe20c81ad00d2041cb3587af02911f4620c8415193d1cf67938aa2874b0aa41d291608e2b0aa48b043a5855223a426783a5174233ac4f38d0518f234c427f8429024211243c88701028a01a455343a5855223a4267897d0e2a0e946468b7718a624e420a8f9c874b0aa447488390e2a133c26a873d074a1ae43dfc1d30edb0bdc6f782f2874b349c6548cfb18d234a42d6841506320e9239ec56329fe0d1c39e90b88e2b133c28687150be64af238ac6b905521a4432c801111f11c2e2d18551164518ee2568cfe847f4bf411f88208b672df427f89728b2b26fc27b84ff13a916360e78014888f334c27e84f7193d0ee6042808126f10c1e282882285c339149f7427589f22efa136c33f104109261978910846b475c0e588e281df181414d406f81de01bc25b8ced046a01bc25e84bf01de347c63e8db7062e142c93c876d104632ec69e94c71a6508d603784ad1a0e03be077806f096e2df411a806f097a12fc25680ef093a02bc12482e104ea09b4285882316bd09b6136869912d62d5c1dc8b6505820ce42ee8307227a19ac5c54275897e12b424e827516a90d3e2ec880485c32d2c5a48b4d0547142c4114249846a01bc25e84bf095a03bc24e80af16a20a8c1248b5f1b6e0c5c33192790eda550c34193450fd625b49618b6684931a645c4896b16ae09242ed82c109ea45f489e83170cd60c1c5c542a3897e12b424e896916aa0a8c28091b716c50a8e160834f0bb61a64402423580de12dc11a80ef16f909265c48b7f16ae176c4e39479241a2e2a077c0af049201bc07784b705462f52124c06f096e03bc60d423580de127433f82e081df03bc03780af095a12fc25e823504920a8c2238e0300de092405782a3176e01bc11a849d04e9111e0578699093a2f5c1368af517720ce44118e7709ea20ac16082bf12ad092611a806f097a12fc25680ef0cde1274124850b088e208c601444797f209d619c83e484931a640578adb0492177c27a8513171e44f211ac06f093a08d4700806f0cde02bc13a86830fd612b4077858d0e822c4211ac67f00de1274170866f015e09d434187eb097a12fc25680ef0cc6111c11a883f15d508d634c80af24f226b411a870b135e25ba11ac66f0d061fac34c9345062e51e427a823510560b044ab44478d3201bc24e8b0f21de25542ef85b307c909d603784bd097e12b4077866f093a02bc33f86630d061fac3d9827505c2111c6db8317276630c2223c7d517f109d65fd8c1d24f246b46038b8f2e5e2632077c1d3015e01bc07784b7088e338a077c1d300de12fc31d866f015e03bc34187eb0f6609d4331859505825cbc38a8db724f20c5c9d98cae8e2b01bc256858d19fd1656337806f04ea12b42ca849d1c0202bc20189c881df074c03784bf0c7602bc337859500de12b413a80ef0d061fac3d986630f7e5cbc38a8db724f20c5c9d98c088e2b01bc256866f183e176c38a47bf815e1a0c3f587b30d4e1c546db8317276602e238ac0af2c06307a077c98b01de263a13ac06f04ea1b2e25b954a84eb01bc25e84bf095a165405781d318ca19bc34c82750d9649e4a65882b09ea26bca8c94788d97100c67a42758d4e580c13a459583a601bc25b867f093a0b84671858d815e111e33784038bb6580a170c513022a3cba151c66f0d061fa439b82b9051a0b1c15181372411092660e882317f503be880934480df01bc0778ba282d3140ca2440ef82d203bc0378b69167105ae4dc829a82d302bc33786810fea1d6403780ef02d205ac5bc8249080641e41704403815e19bc34087f50eb2100c909954903620b1c5f0440395962d6458b424996f202bc33786810fea1d645178249058e41e49e08a8c82d705a407780af0cde1a043fa875900de2de40b5824905c35994aa48b2d05c109265008aa7145e098cb4c416b815e19fc155806f0cde1a043f587f50eb203bc0b4816b02a22de42f78aab25d224d4352914104be2cc20b5c151049205ac54b8b1f2a920b1c5f4416b82d6373457d8bc5058e5522124ca75160e55241638bce82d3074c03780ef080605a4124440f8bc234ca124caab015e19bc34087f50eb2351c133894482d3100c03780ef015e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8b41de87db014226fcaf98dcf04e71ebc8b341e7a7f2008c0e980a103ce0f2c38a83e50ed257cc1c58d8d0c161f4489241e78142074c011822d03ce1c541f295f30716363407e41e789ba4dd498f86592291008e05081e722d6008c9fc81d10396021c08e830512061afc0f7931b045a0ef436995fd04b224ea011c1e7004609ec13940238142072c0e88087023a0c1448183cb004504766cf811c84e709cc8b594a5127d079e36481e703a2074c050845d0f1a1ab42fb83bd06960c0c36989cb13aa166c12c891d1ebd275622c8f829397079c22e878d0d5a07440e985f70da60d2c18189cb10fe0e2c52d49cb907213723c6c02103a202841e5878d05363f8c2ce82330102247a3c6c3e703a2072c0e989cb06960c0c1c581631b1a1e324e5c45b065a480492e445d83ce558c22e49c99d76118a4e3c81522cd11760f3802103ce07440e580a10796271c04089030047008c22e49c78466481c4dfc87f102a296a1f3c6b924710f2e4b884dc83cf072c0e980a104f608b413991e527424c6c26e83cb07ce0a6c0f386590cba32742ce43e7845a07440e9845b07ce0d2c181898a879702849d084dd18d647944df83cb18962544255d0ef095526fe28883e89373414c09c8f7e8af715ec2be857f218915ee826857b20b1264e826838920a1173e2e78e54927b1bac49e8a4d13ee292c333925e931f013c9ab498b8716459a4c3c20122cd25c615486b905ed25b6a978632919f442488283a11c7d0146028834c81431c9405042478376091a40bc8cf03e2205a467cf3102623e12050c0a10d7a25b44b882a909b63b5446782f52dd22162467c97105523b5426d896d119e1514a2a8858919f028413d897105523b5426d896d10b2046c095812d198e00bc062807106e20e2c467497b80e2269a4b8c96d12fa36624b6c0a10d7a0a6414b897d27f20bcc47c85ed04e21af426d93a1107e48821d2c04f22da19841c2855903ad07160ee8c4481431c940508c5b038a1c541d28e5521aa0a642e743a5815e0e922e7c5cf1ec125a6a9292c8838b028424e81c509b5255ea29834c8da747ec8de82f081431c9405045cf8262331a050c957014219fc76a80af09b639540e989690b9e1efc0318fbb2d4625b22e7d7050cfe3b5426d80af12e241fc2e786d292e33384b2d45cf871645ac88c85cf060654bc892496f8b9e44924b4c0a10cfe3b5405784db1caa25a43df8fbb21aa0a644b6c1311ec125a605089572e0a074c33f8ed5015e136c4a886d292bb00bc00e811892af028433f8ed509b602bc4ab805312a2058a4abc0a10cfe3b5426d80af02c625444aad36b0699254672a9109072a44724a6c0af21a91b4e05786d2859b381c6fa8dbd059a38c2369c6d30cc638e43404945818e0934aa2493b8aba166ca5283149273075c1428031037e02d42a59544926b4a648b98908913b376418281cf06990e1e6c18d8906fa3612100c201070d01ae978838b081201aa304c65b0cae2cfa0b6c87902da220a0a6c0a106ee1824285814d0e4a227449a874f070d24de2fc951d07c51d3e14c84630e9e195c32d837506e254c406391de926b007c63581cf03aa2a7a44ec50b0d7e22741818371116b10242a4489d8d7e142c35985750a161c9435f86b3113a22d489d8231045a1c3c2a480e705ea24bc8de859a916b014c28586bf24a2166c2a48dc31ef6247244ec2930e4a1afc44e913b0cfa2c2244ec0530716113c0eb867d22d921b688b910b0b9e41f20a6c7250c121afc3d7814d102b205443683a10726386a436ce25072a42e20a6d5f306060dc4a9780c708123d7c22c814d053503be22c832d01dd182630484ab897612ac67b4835a1a2431c2e790768c131374392883510da1824a3194571ca921b665194571c9d20d669089eb155a06b40348de2836f06dc892909d0c3a44722afc0c710690dde2af83768fa3508c640437790660aa49d0860b1902508c62f82a912fa3e8c4ba87d1107e43641bb885788de431241ac0b5249d20ce26787148abf0aa49d0855f12e91ebe70e8e25219e0e24861455f855225f435c883f06ee0bdc3b682790de220ca0f7c65d0aba157c08ed25d05350286afd81ef0142136c08e8c5d134e315408387af0f7e2d7409082991df51ebe26d878d98ba25f4af68b5c823b07bc05084db023a33cc3df8d0d0bb210a43c681210f5d1efea2a85448f5f2ac48d093b71df6041c4f7478d92e2041c41a8b4483fb0484542411d83de02844f58d0919de041c9b387910e022e94556812100d20512050c2a9014204749d093750c16508c32c90db0536013c08c802f06ea431439294711c4e36e482c411d81420aa44be93a122c24dd4305865905361c940278119005e0dd40fe834900c604720fed0bb03fa17f43b1cd0302422e7a0fecfa11f320e047cd40a199021afc67880a1139613fc0838a830ec633f42e081fc8ec70aa435f87be83fb0c7479393b4814327b467882a912fa4d9c3c687870e421cdc4ba82f70142092c48293b703ce37a40fe93a10c1614ac557857d00d21d8c5ce41fd85520bdc12e8975058a07f45188e6b143907be626886d0552227446781ef116a215c4f787af1561233e6268c5d134e31546318b5d035a4d9c08394e290af2764548885726ce041c03487910e0205120f7c1ef1386335c0d68cd719962dec53c84192b15) (ReplayFast.packedGroup 6 0xe2c23e84550f5221842de8069059a0dd42d8838f152225240d690248b7b042416685bd1c860ff47284109909a220c43c81670076042437b8711025e36fc6178dba8b7b0b341ba8de11c5e38447218df303164f522c2c8a1114a3d422a3c58508c112fe3b4820102c603f45ae80a12b1231d222ec1fd072311741cc83911ca51176720839f220d11461ca881e879700bc1a643bd840220fc1b9437585120b3616684130832299a166ca8f082a2982144ce531df240b2126c47b0401054e8108e41026a3eca07ec16314b1008e25f84bb1521006e392801b0046054c12680fd0d720aa414484d712fa145497385491af64e8499587af0fa214aa144d29501de48f207ec01b049a0aa407e82cd0042143c14492b2859b006c088824d01fa0aa497380210496143c11591f702fd03f600d824d0552054c26b80fd2479093600d815309b6093426e81150a2605f495986bf2c1a0f7c9ff84e50a91093600d815309b6137435f824d0d0a15d4a04424d8036054c26d81150a26137495986bf0fc249a4add41538e2a054c4be827082a7006c7338299104e006c1268515004612ac166824902a604b442c42cd895631ac2e7424d86ea006c12683770836008c0298ed50aea58349b6918902560b321bac01b049a0ddc20d802300a63b542ba960d26da462414c812b06e90dde0fd83470e1e498c08a90bf08bd0936126801b249a3b5401183771cce074c4be88651b4a0cbc0fe82cd929a0b321bbc24d0036209c14c83770a2a594c12443778036093414c81d503a6493476a81fd0046399c0bd83758b9e02bc166cc5d16ba028473e424d8036493476a802318d625448b3422f83fa058c30841fd919e07f41c983951ca907f6727839b2239028663f8c49082e318a011c01b0d7a008c05081fd055208bc2f688c72c4e1a5a117c023003602840fe822f2b3a0d1a117c1fb05524a5407797312b7507f600d84db09ba42cc0de944b2b75028638a80a083f7144c28a83468143008c35e801b014206f40fe811503f6117a0fec01b037a008c35e927f068d0286011801b0a2614540de834680470284011801b03fa0aa491e84d7233a4b9ca4d81a5107e364a0fec6bd0036136c26e81bd252a0454b5792b31f6a195c32d8431269e3f3c3599251293608bca9885bd05e9028600d8715014206f44e340a18036008c38a81bd0d7a0b7414c92271daa507c8e48ccf0256459c90b895106ea233c126857907360ba48fd92110599008e00d85130a1e135c00d80230e2a06f2011c6c90e2a006c289850f189a1ac435e8ccf12da485c8b3401b8e4a028400d86bd03fa008c22a8eeb014207f400d86bd0d923f3cadd402380460a6497e80a083fb006c35e80230552028414c83770a16118c2188eeb03fa459a1bbc02305520ddc05041fd84020dc4204949a83f710c40298fcf069505b605a876e829b07f4510401b80460aa40fd801b039e459a00dc0a1004607ec01881cf053206fc0dc83cb24c6144400d845f0cae54c41de401b814207ec0e783cb24c6144401182a918d6072c24e844f08ba45b42eb83df029a19a434087eb0f6629cc54e867d09ba06e40df801b0f1a05b21e5c023055207ec0e78c6b053202841e5846512a2142c25543cb8142008c15483ca83f7008c15481fb22ce02840118451053215d422e92fc83f702840118451104e151c0298299120607ec22f85110b0b474c1c541fb8142008c413845100a6240c22a82a90a8e31ac22e85d70526075c2fb8b090cd212740a686810fd61ecc53987f10e42137435f9269045a2a740b681d900d207ea2a3c547015e05322a3c4510142008c1988345104e49742ba890305521174a3684ab0b9d117601182a90142137422a92bc88a73ee41ca8fb2853b370414e8df888a3008c050840f853220821e5c4dd0a161d3c100414d85ba053420740238e4a008a07ed37522c2196422c829a80d7264c6f54023804601ac05080fd0a161afc2288d4d1dd60f2a228c0fd0d7e1b4c03580a10a16114498c86570cb610c43498eeb2a620dd44c3445180d603f405084cf102a17248b3424d840254bc31b406b80460284126805310ca247401180a101fa093402984510a161afc36992a703ae114c0df8dcf22da01ac0b1867d14b21e3443f44518a16116414d88651b3e03bc95e83310bf1093605080fd0a161afc01189c9021e079c12693190862219448893190cae1afc349850b08b9093605080fd0a16272422884cf00461afc0f382970da611740e7824d257a15c4b154259a1921f52126c02301fa1afc10580a10a1611742c289c9022e155c33088150a8e163c31794a5049a0964178462f862a4c7408e936310fd151eafe87d5219220d472580af1891117695e85f907c645ac100854687cf182c10087d12c46436a0f3d1e505ed03f607e80a10d7a3f3c01181e700a656ec0e7833110ca04720f3c0a103ce0dde26e83e483cf458407e93a1004602849ba86590caa25f4a38829b08b2115c9fe8ccf12e24e841ba82010c5e58bc2bd8c7681fb0ddc05081e707ce0f94029893b095603f21f3c0a106ee0f9c255845d00a624e449dc1cf06624e0c08e493987ce3c5a255c4ab1b1924760e7833102391e360eb92510062251449c445d81420ddc1f243cb80a6116495343bdabe60e2a1bbc4dd03cf0ddc05040238142079c01181d32636)) (q (ReplayFast.packedGroup 6 0x34601a80a903f61af4a0f95ba815300d418782a9003601c426f86bf0a1e0342038c42d244500d605482ed104e0aa400d807101d6071401a9193049217cc0318343039e12bc148929309be17241ee829903a613841c581951082256422e89a3134900d603880a905da0aa401a8243227617dc93e84de848700d407588270552006c149829900a647240eb89571fea06fc3b49645074500d6054807101d6071417482ed0552466c14e820f0bee09e48ab8e4724fa3dac25791fb223a40c487b8e551dce41cc88c8ea90316015401a8243221d0a76075807100360a640298fc912ad07161eb83d481d701c405482ed13f603aa0d3c4df072d03ae03880a905da0aa400d830f053250d428680d18a461522047d11912de41fa038c08f00e2034405482a90aea4a4c22a850309bd033622c96a280e303440e980d1011e02a4176882700360a4c0ea81cf0b9201c424088db253215c41b993c9092501c605480d1039e006c413829303aa17248fd82990f76023c17682a900e254fc100962301d659142ac83c3019903ae154801b104e0a4c0e781d50b92588c14c860b0fa20a2472c40718f7617b49fe82010c664ef406680711905033652d8c4b019a161409d884881a3023c05482ed01a20d1c22a86b3045a56ea068c08f0552006c14c80d11c8e459c10084830745034605482990526006c04788270552472466780d10402120423b848308f6236c8b680eb18d6114a075c56105d20bb41b792a1298624a431981a70d625c22068c2a922cd03366fc805d0389023e05482e905da209c154801b077a0a74149829923ca47ec0ea81cf03a615d42b985c9252613d4270838b019a588c0ca808f12b24e342a29325072103361c584f5015247ec8f2829905260ba417688270552006c13f8195011e15142948916811f03ac257899f085a1984a03808f1d26034441d88af0282090c001848d1e4a3c8c06683fd18e51386181925706e6124e319953e87230e44578445d92b221044bd429d877a02a441382a900360a4c14c81d5039e17240a9829d0a8a14a429389290932588c3e889591eca04fc72c429d82a6006c41383bd0526073c0ea85c905324bd40e980a923ca0bb415484af0dee17b477593fd0c660a742ac93c8877b0aa400d8299061e0d1c029842d0a8e459a187c2a9072d0bae294852712510a7697a84af09ea0b3c0758195a556138424940eb8dd621044bb8953134e48ac9c440df9c6a385c6d38e531b820a7472b823b01be065407583f3110e1be2084c05312ad02a605482990526209c154801b021207540e785f325ee018c2e484df095e51c4b39895925ee16c4175962307420c3a175cda31c2637d40f98a79020e2522084c0a900360bac08492ab08fe4d4a084c10905320aa417a86bd18d60e8ea3382898512401a175c2a902120bd435e8c6b0d7e02a414c801b1f9212bc4ac410981520a4c41382a900360bac084850d2276459c8e4919b0a9211ec23e965513220802144c13b026a3bfa084c2eb01520a6414988270552006c084943509be1154029927d1f9e455ca2c81d707ae31ac8e481bf1fea47d446d860b22ce519c0348aab10da0e24144410981520a64154801b1f92042400c802f069a0e5e0a9916682130aa4054801b05323f242578108861f3d7409d902a83fb0e2c932815388ba07f41d18397073a38f2074c89902661612054c299003603a49c686bf0526209c15482f5237a054c0ea81cf0b9259d405491f5005e4624187437594b229545258a570b4a3d4a187c3bd0d2d02a60a981d300360aa4149829901d21afc17a91bd03aa02a441381cf0b9259d49c68697061e1844240929708a602bc1ba8ab088a71c442298dc08c23006c14980e902a6075441381cf0b920aa414c86bf05ea46f4b3a8697271a08042ba857310224aa2187c545061e0e2a1bac3750c2107160e28b5287230e4441d80d1011e000c7878581012231121c8c99b096e269a0a9c0e90d7e0bd48de829900364e3415483470cd21b24635862f072208040fe848302a519a614c801b01d24e3435f82f5237a209c15491c929ba47d43348c6b02a519a635f82f50c7a1ac431b80e7125e15220a9c34702a619a43fd47118512054cb5b83951b4d18be07e8163109a315408389a686eb4a1442640e9855203a426f84af05320dd431781d52cea1bdc9b681fc8def588c4ac462f8ed225621bac293104e006c1ba81d50b9f073c2e4c557086d0dd615480e909be12bc14c822f0d92472425784df0d7a0bd4084d1f510b103a600d842d05320a4c41382a90b9e07540e980a90dda51c431785c90aea15cc1988661122203a434b810905ea1abc97588db090a0dd2084c2a90b9e074c00d829303aa02a437694710c5e10b42e485730d2e209c198891101d219842ba843f05320b7443084550716123c24488590046213409f81088d2f182c3e88a5b2c46428472c81f120e918beb3a85ce8c2316d44f145cf85320a4c154801b0b9e51c430881cb03a218bc6aa8b091b564bf423e8f588cd3213442e88788c5f10b497a84630d621abc31e84bf0902236c94c85608c2351c421695bb199e56f497a86b10d5e18f425f848111b645b42b045cf80360a4c413867b0b92355493189908b930a642dec01b085a472a117c347045d10de3e9843700650dd6a38843f05320aa400d846705ba) (ReplayFast.packedGroup 6 0x13e004804f2616058c181917906e617cc0e980b50ede1abc2af416380120f8c0f281e68213008c0778037019a00d4004801b06da042414d82910152058a01bc085010221949c780368213006c01a8009009e0a5c2e7810881df033401a8023001205ac077829b23ca0a4405483e30616058e48881a681df008c01a80cd02d603bc98591e5009e058c1f1416b802e0204043886507c6074c8bc4163860645e41b981d32a7d03be01a80230012006c33d91e5009e0a5c07781d324e60612077c2970cf603ba066c009019a1af417b8009006a033400d86bd09be0bcc211924082330a5c077c8f9052e241c1d2866101e2137c65840cd806a03bc066800909be12bc1c5811c821331ac26f84af21a903be00b802b10ca074c1a68986819b006c01a800901de0a6c0278905019903be00d867b0c91033633d85d309be125a01ac0230012006c2888035006e033414d80a92865033600d80cd261614441508117021e09240778373279602d40e5876f0d5a157a077c511065a0f8435685f7126e0bda066c36d019900de01b8864819b07bc302880c806b008c004803510f605ac0048023006a21ec08782490012008c28882a1006a51c407780cd071503be63580fd02c631d44938b5c819b03bc10040358a22006c216867b22da00d42ce829b101a045c0f781d7006f17dc9004035a5ee0a5c37640238012006c9d1802304ba00d4004803702124d6408c829b10f648441488195261602a406681d32a7e126440a81a4832b48449ac825d038a07540e9953f032a227424c87af034b588c49e90c918e231eca138b5a832b54fc10096230932065208cc023021200d401b8009009e069408c80cd03a600bca9f8372838b0d1c25f41a589be12bcb5182cf023b588c86a4109806e00d4004801b0cf6042414d865f05220a3c08e4109804600d400d81090aae013c14b81cf03a64d8c21b4109806e00d4066c4df095e08ba01bc009006e033414d887b052207148b3810901522052084c009019a00dc43d829b0522071413940cd806a00dc01180090036045c08780cd03a64d8c6e9829703a64d8c21689110662463446d8108832b1f4486d40cd852e00d46358023022e5cac08780370012006c066930b032a08840e593cb25320c0c1b584810932054c12c4195aa7e333c1b940cd806a00dc01191fb097e03344c540378012008c01a803705360a442ce819503a64d8c0e241958536459c40a80530e1e247a01bc0090036045c08782971fea1bb438789c68047008c01a8009006e0694a38887f032a074c0f489ab0dd6293452c8a5109620dd20d2c009006e0a6c14782910cb2197c0118035023b006c26f84af092208bc1b681d303aa21940194037804600d400480370239065663583470ff603f41669106823b26ac26f84af2d4624140a9822f03d61bac0e9887f06e900de00d867b004600d426f84af045e155c4c740238012008c41f82ee804700d4004801b00460a6c147803703a607440d29167023a0654a38887f03d30b34000419586da167201bc00905360a444328195038a333c1b98036838b2444b4986b12c8d0656004829b0522006c2ce836d015224444e34023852e043c08b80350012006c0ca81d31c8e072c0d28ff524ba51c443f80fd059a008c88e84592a7a12fa0d2c085015a558c8c041958012043c08b801b085a00d44328ff5074a1954084837311b60c0c8c68cce821300dc488833107cd00dea3895bb097d00d601a80092746006a01ac6bd00120bcc01b80c5248200d2075c1a509be5b6201bc0090d7a0bcc01b803504ee09fc13d88650192006c0d2819d2986240201bc035006e0024947801b04f609dc432827f0192137c2114037806a1af40048037018a49041794037806a002400d842d04fe09ec43282770d7a032401b829b0cb2085c2de80a980a6247a01bc035001209ec13b827f10ca03240b286bd04e2033422b8eeb138d00d635e82f7001300d4154801b001200dc8d5925300c6459c05496a508f611f410083df1bbe037e14a889a81531afc28a854c806f002401a85150552006c01b80a9067e137c25782992ce205f2054c5f30a2a1a1426f829902fa4aac0754037801200d428a82a9003600dc949916700e20f7c6ef8115022248bc4aa407180e2137c0a94037806a002428a88270552006c01b80a909be48bc21692d913624c9c8e4925103d206fcb2a964501be0f7c0c140df806a00241548515054231ac00d846710c2037a054c037001200d400d91ad05324c9c0844009806a0024054829903aa08ac9e840eb996215da054c009006a02a40fd83472526045476840a98552006c01a8009006e0bb4287854d22ce0934b52409d85d65a9201bc01b006a01c415481a6801300d404e80a9001215d4b0640098152027401a88270552006c149829903aa073c2ba8573086e51c40de800909be5914b498c890065002623391ad26da12bc1a4962305f20c0c7b0911d213a395488a9073006e07c400440d19ec22a6472a40a9813a00d400d80a92c1a0a4c2b88e672d4a11d423e866081530a6401a809d01521a1441382a90036137c257829303aa073c2e481530ded02a615481bc813b03ac06882a918d600d405481fb068e355400d8377022a498c4138467030605f404e92ab052626441188ff508fa2184a3880df8512037a075d5bb0151))) (q (q (ReplayFast.packedGroup 6 0x1a9416744d582b2033222ac009019a1afc22a86990bb6135420186470cde25cc22e882d16f91356286864888ab002406686bf0a1a2cc44f495250bd20b0c2e596e50c9233b21bfc75b23c5033622a951508aa033435384d4819b03341bf904108ab02bc33f8455019a5bcc398437faa120dfa22ac0cd0ac21be43b786450aa61a0c6a3845513d11be65c986f91a3d1dbe2f384bd0ad5115625e84548ac31b242f380cd2a12157c1bf44d596da19bc8a18553197503360668b6d14d619bc4698cba819b01bc05785610cde00242f393e30d06154c3f587b30ade0c5c18f84d506fe256c0e581d119da248c06644d5a8ea13522b0c0090bce2be41bf845d0396074444480cd0ac110c638b94a284071424101424989ca0922190c43106411da6582912687f712941fd474f89fe397a366c3810d991ce60f9910c8e2303746c7470f898e4bc237cc5532a251bde68f877519d91bb62f385e1197d0dfe2e5837e8da313f418f963f10e11b3e9d2970f1041149e09085268d7733fcaf496a48d2f0c7c18d8c568d2710a429340a78f76599c053466b85762c92334c4ad24dd1926266854c860b4dec97e83e5060a10120d1c1a31ef118be27c93068c23052c248460583ba33a22e9d0a521520e2470c45cf816608322c2ca7b0b0a33a22e4c4c71ccd16f621b8ac28b631aec40545878d7e3a122c2cb7d19e210dc676457190ca01ba2b0c97316fa465c25b864510e1157e2af8a1b13050dfe1bf913c8abf0aec15e89608ab712b4685455983ea410a23ec47d1c75115e22b91828a8f2a442598a788a530c2425745278cda3992278c5bb282d08ce0368767046513864a48a690122281226fc2c121fd115e5998c391666115a10cc26104310f562f283d4897f417ca0b44afa2da4a7a24cc5092cdd124e94a81151f6a0cec1948f8689230a3415d971e891b34642d78d208457012c115444b88960022240c7cb0e723c8223ec8c708361a1414992de86db0db4a514477a99232e21b6c36d227911d6337828d26ed11764b182bb1759115e1308ae288ab06b43f987ab01150a269c183e505124bf2229c1d511f5110e2f285e113fd10f62a98555152910de43a94eb1bed0f7646183dd0f61108e18f916e88032c4c0488c9687cf073c6e98a1e87bb1cdc73d43d584c2398a1e9c1dd024224921c8c391132a0af45d942a18bca0a821ded6051ce10e9633291e0873304bc81843979df24f921c8c2c1057226021c7cd971e2a375c0988f6e871b1364593437f8c8a02721bacfdd20b90db6335866f11590dae27b8bdc86932f8c27b8bd0868713f45e44171835605c2196c1b10b0d06566ed81311ee504260848ae302120652187c5ef06665b4a176c36108010b3e34187eb227a540c2f08b34859b35843e542a1857e1b4214ec09f064e467a09cc139028204dc6da41399bb604e47b9405d8b0a01740988898851f325c27e8cca85130ca492e4285826a3eaa13ecf4f04f73eac097901e84ef3d1c714813b202909ce6868121175107f622f92eb0cae571a0f4c1fd03d109361268b4284b3266c46b89a0849b0934714838f21b909361cd83811c5501464ae805084875c1caaf84f08443045c066407184860884038424989ce5c22121d0dd1c520e34870422f868a30ca110c39906fe38aa10bd29922e6560a101ce89087a13b20fec2bb057e2eca0f7c0c7237107a656782b915c5079e0d284f72ace284a0c2c6d90fa243e207ec0fd030a34d20e2c7e5122a4d7c3db8442834f2f9c61682c717250696678949919d90656160895e830b17842f38cbc82d720ac5cd40a1994602820b1c6af0d25047613e90aa823313b427986b129de2c2a084c2c3057e265207ec5e30bc232b2066c90315fd027633286ce80e338c41c190e680570aec5f74023aa8e13b200ec01d0bca178c2f08af6803b007459085eb195500762f385e915f9006eaa1868280131c94011801b003a0024010960d045a4674010809d25ce092c733828501c65a9495983d308ea11f414b83a4803b00740e9800900364e8c011801b019a005c015929522ce0d3403840cda2ce033400e40ef839607440e440cd8046002400d807100a6156c18187ae803b008c004801b019a00749d181bc803b002400d93a3003903ae14b8660803b21940118009019a3694017801b120e092400e80230012231c00d84af09be03ac0fe811c81d700bc33d8a3e819b008c00480cd0536044408a801b2746137c8b3895502a5033632c82971e22008c004801b26ea01c48b3403784063e5a01ad5a5189d008e01186bf00120bdc01186bf006a00dc2818eea81530a440934037806a09ec01186f32b76006c00480a8806b008c35f8009003623a401b913b03a61b4c63580cd10fe03f401a83471fb500d6260803507150336004801b004623a401b81d30d7e44ec116931b068e271a054c8e9138d00de00480230d7e1db201ac4c11b6e0c0c94140238012006c9d18023006e17bc01a9672809f2a6c6098980806b00dc0668023001209ec4328035261602a414d91e5009d02a601a803704f6008c2f786bd019a547c98584e107c5013e05483e2806b00dc13d88650d7a033401a800900360dbc4948165009e0a6c07582f2809f00dc004827b10ca006c33d8035023100de066803500460024077803702124c2c027829b01520f8c0258c9b1b3d) (ReplayFast.packedGroup 6 0x20a44708355063a169c881407180e24ca42a2413387b2453c09f81331b69080e63786971895028e5268a0d149e1fec09084a51f6100d61178009055600d405196832be6014c0fd895703ae080c0df844f071507ee1498053039607ec346868b0fba3b4a0fdc1fb06ee0c843ee868924e5080e0048a5b0532014ca38968305560a0c8e4895703ae04ac34e81bf089d028e00482ab0e4a0a4c20780350146072c0e882a72556515410142a7806a0a6405186f70012296ca3882ab054e1a3426b87dd0d4d1bde2898fb48d4f51c40048a5b0e4a589c118822d0fa2182c44186d905a6312c87283cd21e50a9e39283510d4e313415346a78e4a589c116869c814708bc14c87250012028a34ec84d01a21a74099813f1b6207cc6d6469d902e37d4349c1f31c2514a602e8c4a81a30344099813f1b81103e0a9868b0d2500d61178009055600d4b4195f30a52014c149840f24e61a2c1c5440f852600d4029822f0a5257ccb41800905561a740e58903081e0e2a34ec0090556014c0eb81bf0d3a113e346868b089e1e0a34ed6830715167e35b913a879700641e54529806a5a0c1178009055614a402894fb052600bc184812b0d16192a294c0352d0608bc00482ab0532014c14980a30396240c97e840f8d1614a2051d47105064724095859e806b08bc00482ab006a1a2c207872505261f9c100829909ae0024155868d0d3a4aac095812d2dd21b6400c91c9016244ec0518e9313511a76392947109ae002434e859f045a202a34ec72528e20a0c2cfc85f0b3e0e8a349c7e704011196332866714e1061650a812114f900d6117800905560a64392835102a600d435b8c4d030900d600482ab0e4a054c1a884650d263e0400482ab06a2192ca2a96e90db2407413b803518c11a4e39280090f7e192a232c72500124724230c12b0c950d4623084650cae1abc347422f80120aac11786b503a600241a8422f8d3a1a9c00482ab0d1a1a2c11784d703aa0a4c3499296845f08bc96f46d181624ab2353c2990d3a57ccb41800925fa57ec1c5818585a6182c0c2469d8532074c00482ab0d3a1a34345872505261a9c1a8d4d925020d42353c7e70402073c0ea801509ae14bc3e8860b0012074c14187e728e20b4c36c90fd21e6419c84b81e321d5005628280148d3b0024155869d0d6a4bfc9fe469d8e4a054c34e407185a601c234ec60b00120a640ea81cf0d4e1f44169869c8d4f240c230407180e240bc478883710520d5408384b51ead1a7636c95fb21f11a4e2f991388c972164b0588af108a06ac92d46499416048451e43d380ba2d4c5258999187e31141e98c408c8f3c7c6f081311ee919165288a0d146e28944428a4e8bd33fb40d681ab17f50ff682683fd20a9172e800902d206a1874802456f9c66182c7b140bb8d7a477405d456d8bca4d84ab9456b862e0e922b0ca9109ee29e2293d35f0c9e3f0a0e2c66503891356a5693668973335c0d689c286772c6c0d6895e8227044c19d96ae8683349427b8cf283474cb40d1802286430c846d08341022611920e2c1c50c9619347b3856c894f330418f8cf2888b1a5cacd44419c663ba484082112141008e282802281430284690884b18fd008e217802286cf5a1c54942d1963a13dc58642cfa7860faa11fc06f003b02bc004867f0022007435e823f0a1e112c2e49705129e1a043f587b30e7e0564a0b82d0847f004411f849d2dae0d9a11fc01d0012004416788eb0a260454ada97050d021fac3d98403282e32ec2f3842f14e50076008801d2c0e004433f823f003a158c9b8844b0d0e15ac3f585530e7e0b4667686d11975007611f801d03a2072c004801106ce23ac94a8513022a240c00a95b5062e5c149a386830fd61ecc1688a7286cf1b2c167c23f0d0e1fac3d99417059d0b462f38cbe803b08fc008801d0a1e4d3c35f876d05323ddc95942a79dde09c200ec23f00220a9c24e96d70ac6007416788ed06cd0a9e008823f0ac600742b586870aa61fac3d9856f062e1f84167423f802208fc085c09f0a2a4c9c0bf810b0222020c14c80ef0062078211fc0110a2a002433f823f0d7e112c76496a5129e5c1428b86810fd60a9c25387b327f6505c26a8d071746110429342a7847e004400496a50a2e1afc76485150cfe112c4a78b0d162a53cc349423f854e1fa43f58011001208fc24e82d106664932168c67f11520d9c168866f051a3934b4584a715de284a11fc0110cfe0024222811524f208fa222c2a70fd6129c22284d509722b0a26ac7b3282e39345f744b98cde56b4598444589ee284c2228b1c894f1ecca0b8cec894747441794455836e023c8918d1c854f1a1c341866f054d100e2f784a285a312f425b8bc8859f1bdc65d42a797260d9c25c84a716be49e45c340cd8bd20272008c01100dd02fe75b85811dc1004605780cd00120044323866f2e0a25cc93c85b316fa02fc1b386870fd61cfc16840bfae0a1afc76440118d061fac3d994170022033415385f700120b3c288833324f25a7c7da81051a3e27a45d180bf1a0d0b3e34187eb00220a9c4f48a130d92351c8bf8bee8023033400882a788aa0b3c20182a6859f1914321866f15862e4c4b9845d0bd213ec04e42a788aa002406682cf24f249ac26a895b13d2347c1538d46859f256c22a84d5059e172c89e8fdd138a435c66c42cf8d3a)) (q (ReplayFast.packedGroup 6 0x15a213ac27506862f0213ac4f704e9113e66f84f71a21109e33b867b09b510866b19716883f14140048115092618840d182911911103e86c88571f450fee85690a508d242aa1ecc6770d1d0f5632d865d02050f4e78e84d3077a3d6a1e5c1ad09f614fa1c5c619083d0dde6e9973286b33cdc592435180120b4a1a5c00900dd0c862f2957284af155c33b953123be031c12b8371293d0bf633b82fc861317141ea42fd8d6a005c34842a7a00640c40f98ff284fb386482481f5215d004e36580128473407c6ed81f51fe106a600482aa82cf41140b381f703ea40fa0b3ce0f03e637b208dd4c3076103fe1e3888d05fa4b82067c5ed0d6a4882039c06d05ea1ab42cb405981fe0a6407f807305561d9c17a86bd0d5e1ab4036818f00b2471c1f580cf2e02416c759903f20c23cb483281670c460f344d940cf81fe01cc155800900b20eac3b382f500da063c35e86bf06f6046c13e80cf1dea3a0c7d28f910c4607cc0b38946819f04bc0c480031e963d2479c80cf07e21ce208dc11b255635cc74981a90472252c0f990fa8473423c29b909280b303fc03982ab0ece0bd4036818f0d7a1afc153811b25563a4c11c80452e02457c18480590353250c4b589d912f2275c2e2847480b3032c0d480591e9a14e47a5405980b204f476f90ed1fc2424487380790e0e0fc490a423980da0a9c9558e93027203fc03982ab0ece0bd40c786bf0012123c1b4848b203a5bfc4e9830881ff01b476680cf0472471c85490a3007a0f341908f3f286e1b8c37491e70ec21e14392837b075642bc85282fb01fd0c86854806d1d9a471c85183cd276e010c1bd83ab22be42bc85280b301ca0fc417d90830c46054c3c091e706b215e40f693e8847342ac09e81371e7e47fc7cb407380e601b43b380452e021c948af837b0642565c8ac92cf2152420c7669049215a188c03c8238864301cc857423980b208e4388431390d209642dd89d08613418c09e8f2c81ff03fc19185a302a501ce039806d05324f42039c0730d6e1c94269854505320a9c90e945480e725d4b7940198272132c37880730162006409342a7854e04bc09b8f4c854f3bd409e8fa684b3309c0d68258850f4bcc9d44259884e30aa126cfff03e63fc2124c483025502762d4809c84634f2431941fd8cce53b20fdc3390d0900de169803683bf127436581d78a46140c97841bf8912121c8b6416d8cf21a520adc3ef078e1fe20a9c37d1b5d04e6095812d003202c48af404b8186012a099c4a9094a3362051c1392299012e0588286802f002415580170cee0a6401a93910146155c149804b0cc21abc47e817c81470a6400482ab006a005c09993910cee0a4c0a9805303f6075c92881bf0145054eb5783510cb61a34025413380120aac00b867705264d0439280350532056c26b868f02a61abc606813282b700241558017053200d435b804b02da589c32d850f0cee077c2cf815a83bf17e4118818282db196c33b850f2896056e9a7926080bb08b4141403580120aac00b867702da1a34025865b0aae157401a805d00a60d2c2e1926080bb0a6400482ab002e05b4346804b0cb6155c8e5803480970a4c33b8783014618248ef80c7121100d614980090556005c33b934102da135c149872500120aac346849d0532005c33b803522d6242494c952f018e02d406291df025a092427a850d03be533c038824d10be017452e8a6514c6299c46e8a5e806b005c00482ab0cee0a640b6868d0526056c30484d70e4a0024169968b054e207436c80350a06202c2eb82590b3e4724930812b009607f42a4425998a2002440e88cd226206ac12c415b8c1219842ae84d70de61984281880b062605a48e48f0902b60314a0242a78e4a0802124c8b5121107f614186d905a60924749838f23d226920b6c29900120aac00b867705261a3c357816d03fa0d4422f81b900a61824219893482db002415580170cee1a3c35b86af0d5a0a4c392829902da0a9c9a0815282db0a4c33b81d3275239d40ea929722d605b448442a7989a0024153413385a61b640994277a8aa150a117cfff1f2204d470740a38cc21084a984071818e48da01ac6eb17fa30045fb898517f217841fd4017806a009c095801700e6007c14c83a2806b0024155822f006a1ad414c80712b3a028c74d95bb1041028e01a8009055601c4117829905261ad4051868b09ae143ca25817d199e12bc27293b0814700d400482ab00e2567411783470e4a054c03882990e4a51c401a822f00120aac36c82d3014631343228e3120c607d487b40a38d6a56741a3872528e2143ca25817d199e4aac7d680a307861a741158528849b217c52d407185320a4c01a822f00120aac038868b049a014c18492730df60d2a126c8210fce1c94004824d09ae1bcc39294710d6a002436c82d306424724a0f85f103be18f48f282591d2604043c193bd25560f4a12cc25904ed0c8600484d705a61bcc36c872528e204ac19094dd14b609dc42f8259239e056c74943218256135c379872528e2072c0e885f1006618f418891e507a501c614c8725001208bc03892fd07961182038c29925fa0a64392800900e231340a982a78db20b4c80d8e3102763d32038c2990e4a002401a822f0de601c436c82d30c964aac09680b1299e0a9c7498844854f43847e58258849b0b4c12688f1106e) (q (ReplayFast.packedGroup 6 0xf3401e8c670f021dfc8f387610dc24f3c060803f012a3dfc21f8f2b02ba516a006c00b20a2032c006904d01363ac406c80e5207a3fbc073904b079a00f482b862302a61dfc3b986e101ad03d631b8c8081cf471c06cc0310015035e065809507ee0c8204dc00b01c200c2030c47f026a3dfa02bc2c505be26dc17788a280633fbc1358dea801b002c168905128fe11ec8259057001a3ac407080e31bd621fc81e80d70c461b7402387c3209e5be42bc80af0b99003605a800b20ae51fc825847b05a2414406583cd001a40f40728deb0062018482c80572df2413c6ea888c80c30fd41c54057a09641441e6800b05a2032c95084e3209e0fbc20e852f259d00c67f7877f0dc201840f0400d8016414404480b520ae11ec168825d0c4600341d580e6801b4ca44848c810b1e18da005d05120aa002c29b8fee8017415402b904d00163ac47f7807900b64144168800d0e2200c46f580e5207a01363119056801b00340188deb01ca40f411b91d9206d00c603280b102e9003682c800d207a03946f58fef00b60b4482880b1006201343fb877d0f3603646f4813b08ce079a026c00d207a3fbc0c680e51bd641441f98603009a1e7428e404d85a202c48f3835b1026119c7bf813b03cd00c67f7905900f2414416887110c32415a006c07900b64144168823d0c3a1c447f7400b80ae413402d905505a24144071903d1fde002c827807f001a416411e861d0e21003682782ff1fde038c81e80e11bd6016c828905507e60b4406585fb001a412c01883c5083a1dfc3b9969a801b0fcc01c815b078e4f343c0877f001a58443b08773046e093a018d04f00fe3fbc0c680e3207a03846f5805b20a20b440269037046e1ff40188710809b0134071903d01c20b4482880ad044a06ec9d29459048e415c43f862314ae0cac0e440318af2185c489400b81c640f482883f305a20dd47f780e100b641441f982d101961e043be91e70062061c88f800b1bd23f341ab8467265900c6071903d016a08f411b9059206e026c1e1803120d1026e071903d046e40dc11e809b20b1015e82a805701ea413c18583491d62038c81e823d046e416481b84070137026c1294349a0aa41441f9837d0dd21e141a4903d01ca3fbc1b98dea86fb415402b80f5209e0c2c056837d1bd6039481e8fef047a08dc82c9037080e0f14a1b85071e565c1c0dd859286fb3fbc1b9c06102763caa030cfef00ca02c403040f5a0a20fcc058837d0f021dfc36d87730dc203d481e80e301ca3ac47f78deb079250dc7958061828237a4829848300c103d61689051047608f411b904920b240dc21e8eb1079206ec8ca904b00a6111c6f580f503c23fba07ac0b5015a0c0c1d4803306e645dc2c480f4888f3e247b8443da06e08948c3424f849e12fc191437d85a24144065841d07923ac407183752079015e828905507e6015c75880e101c640f41a48deb00aa3fbc82883f301961df488f81411bd23f349e9905286930b441ba905080af414482a83f305a2032c05a807906923dfc02b81970f5a1bd43be874d083a0f34825851b08ce11ac7d4905286930d247f743758ffe415a1a4c07920a241541f9834908ce0dd40c38055027237aa1bac2d120a2032c05a877d083a0f341e4904b209e3ea48b59053075205046f54349a0aa063403c905107e6032cad082d100aa37ac1a483ab06cf414c09e91ff1e550d2645f88c109061512168d05105a2414c1ce90568683015c7bf43218562413a168d051016a0b4482b83a1072637ac82580e501c23ea4a3f903d1d623fbc233848320aa14dc0c68f7f00ae0c8482883f300f2032cad04321847646fc82442d186f64144035904d06fa5a0c82542b182c2139c7e6427580c23dfa135cde9027611fc48d8f2a83cf018479541e1a86e3caa0bacfef1bd637a409d871b1e5504a60f3817503c2284c0ff826b08be1b5c12f812904ea44aa094c12900de158213ad6390bde5b741ba426b82ea117c0f081e704c61b5c0ff8a1283cf04a42cc41b58d6a4e520bacbe709ee2f52094d639025200740ba8a0f295200220bac36702ea04a400e8a0e82eb13d4180904709ea0c040f3812903c2171419087d90f121a1c8bd83ec82530d0413a81e109ea0ac4154884f274205d4094830119aa111c13081b482530aa49d0817527e60dd40f0820f09320554094884f0d3e1a8c135855128e61e54a3887b1051a19cc0ee86c705a20d2427e842919250d2616887f519850b4627b84f90fea3212158c2a904ea13d41ba931f0be656740f093a10562123c2cb87990a8615a42ae8261225907e60fc947285630dd49d0947109ea4c7c2f993f312fa56740f086a50d5207fc168844f1592154c146860b03ce3e8ca4582b085a307840ff93a109ea4c7c2f986a50d520b4423092b9087a0a342fe82b1058a25d2168c1e106d613d498f85f3141d09d61ba84f508d24c7c13a959d0be60d2426b82d1055214fc27293a108ea505c3d887a31bee14a22cbcd0f09ee33722b4c48f0b76157654684f714e9150e68a84f719c914fe1a485bb09c914a65e684f717bd139651484f7144d135e5e784f717c1123e67584f71a3911d659d84f716790dae13085bb0ee10b461b58bca83c358e41ba82d103a2027cb4481cb06ea0784168446997a613dc5f24461942213dc50a445f96fa13dc5c9434390de) (ReplayFast.packedGroup 6 0x1274263812900de550c77b93d1007d00ee05783af0a9a0d84a6183ed006606fc01d404d804e01148af80ad06562442013d7010a3e0114007802707520184026808f22be0aac489800a811f01bc6a1404d808a009c1d483ad00c20ce419a97010a3e003c1bd806d22be1d9c026808f237e0bba047cd4312260a640eb81df27a206dc68b8aa113c206b4153406b93d616bc4a4404d808a457c48980cb016a02c4059876700da00bcb80846707863c340268299011e02bc049806b034a02fc1e48095096e445204ac58122a612f4839408f9c6601ac02a808f00e621dc1e4852f1dc6078c75c406ba04e024c88b8f6523163ba2005c06b0015024e83791210b024442047c05700aa01cc20b83c9174a536c5564073a0e215fc889406bad8e1652030d7010a3e01148af87672ccd017e9f490ae80b7593c8044057891a2a4202aca690b5e32f2013d701004e147c022800f22be1d9c05880b303a61c9c31b804d00de38cc22b908c809b0b6c1774027804e01148af84c709865c0428f800f055639e4022915f016602d430782ab02521d9c036849d00ca074c14c91bf05ea01cc0c7968b009a350c7198d4b009e172c765833b0972138433385af0ad90136b459543007f32dc057868129461fc422e8721007e0b0c4da89ed12963bb44ed403f940e583c5954027875e0d9421c802f004e122c07c935509e5009e1d783652e02147c00780270bda488435e82aa804f074c013402d94f618145be4027ae02147c21c803f092a00bc013802d008a003c14c89671b3e040c273804d1c66350c305806d0ece01542b79033025e3ef202ac3e300aa015c0748cbc80af16bc76585472566138202acf65027a40d2026c02f0872125402280271b3e00b414c810309ce182c057915f0ece02cc1038585096e06dc0478d46807f0ebc21c8655091215dcb9986b1298613aa01dc54508a9003e2658679001e00ec21c96d101f619842b983ae8077003c33c84cb27d600ec022915f0162049a01dc00f09960eca007c4cb243a1abc33c800f170a4aac98a40319bea1a4c72a400f83aa074c90e86ad2362132c0b686790d720d8424394110aee19740df848b06d20d9435791271e3a158c1bd82990386082c007942500660f5464484e703ca1c0c16982830c16096c43380cb00625bcc1538039034e12cc41b4039849a407a018c8692cba3c642e590171d46406480a803b01fd003e05b819f07aa00ca006c729261100160028fee801701140074005800a002c6f5800d1efe04bc4038f2a801f00148af400da0ae00340058deb0062003c828403180160d9c6f5400f81ba4cb4233819b27a6471c6c0904d209641541fe83811c1214dc8f387810ffe1fdc20e903d0c320f1c82c8193209d00360058deb000a0034795813d20a64a1c8e3904b1f9a3cac0af921f20aa003c1bd83ab20a20ff406e8537009a01b4758400f800a1bc2006c00b1bd600143e6400b80ca04ec0a08de91e56414c0788249001a01940a090530062415409d8f2b1bd241341fe800f007e002c41e8459209624b401c81a120923f3403d818d01e2035402a805723ca05949088eb1041e09040b0923080af0bec03d818d01aa015481e823b0dde479c1ab84670255002e0d080c320aa063407880d502ba04ac03290491f9a0ff402a846708f2121400581c7041900fe0328174801f01949558de8801b04ec01f400ba09a40dc8ea899d001e479c0358356800b00140068fcd00163fbc0af803e801b0014005815d0da1002e7f7800d1d624144005905507e6001416880cb016214dc0548f7f009a412c0978f2b1bd204dc06c9052809b0f34907926c801b001405880a901c237a2005c04d001a3fbc00280b101c23ac4060800a801b01340ae800b80ae412c002800b1fde026c32e865905a2414406580b101ca038481e8eb1007a0f34936800d0dca1b9c37487130e6a1e1478190591af6412416f823b036609bc208805f0682025a02bc00500163fbc04d82d120a2032c0308deb01ca038481e8eb100f20254829947f075a413402d83f101ae0364795803b001a024c36f80570f5a412411e8d7b20b103661d693b681af0014058815d018305849568fcc8137062c0c490491b8a3dfa04acfef0016001432e8659016204dc02f8f7e80c30194026c00b000a197432c80b100be37a2006c0050cb2197c059820f04220132005c00d1fde002c826847b0916414c09b8f7e8017002c82580e11d6200f482883cd08ce38243b287730dc20252006c00b209641446f58061209a37a423f90530ebe0034758406188f6122c4dc404d82de40da005c00b1fdd00fe14b8f2a8017002c6f5803f238e414a01fc0b1027a04dc795871b1efd00360708deb1fde002e030800a800b3fbc0028deb001a002e0a09052800b0034829800b05a2414406580e11d623fbc29c800520960f3401f82b1209e0fbc1bf9194807f03847589051000a412c1e6800d20a63fbc29c80e5207a0b44065926d0dd21e140268424800b001482680e5207a002c1689051016a0c0c1d4966906e2121c82b92a10c4603d2002c0e11d620034829800b20a200fc8258005078a0f24b77904e800b41441f88fef01c23ac4006905300160b440588c670f021dfc8f387730dc250dc7958095000a0d5c233846d04e902560708eb101ae3fba01fcfef01c23ac416890510196))))) (q (q (q (ReplayFast.packedGroup 6 0x1d44a1d414f8cce49c2066d58d268501f615d856c80f70afc06640778586033200ec077003a0b7403740798bb2557200ec01d00ee02bc03c401d921a01ec49588870136007403b914711fd01ee30b801d00ee221c4288875125501e60a78920803b22cc0b6807900ee007448640798fd6074c3a0872b113e218c03d807900fa0aec15b821d042a0a342f5825d10fa21ac35e948082db22cc03b801d121a074c43187eb0e561794428807900fa08620a7d4170f924afa03bc20f116601dc0a7886280ef214403b82c100f601e403e825f02ee05b410d86a502e61c343ab921282ef06ac03b416d8e5a1d54909407780ee20ba0afc15f0369053e44f8077105e24c403b816d029e23fc267859f0609053e0b6893111fe239c78e88f7029e1d0c3c59366829f053c03d9247110d05b60a7807b00f21c24443414f841e22ca03fc665292501de498820f029e227c03b817711660b4c03d807f00f201f415c8863110e0b1c1598fdf1dba1d140bc872d0f8a05b449586b51dd6243495f892082ef01dc0bb807900fa2824459886303821d44395816d048e24aa0e0c8ff10a2097caa7417782ee139c03d807d1166227c1698887058e3f4a0bbc8ff00fa07040bb8ff9036222ca0bbc07702ee01ec03f807d11fe28244598863113e1a6c15a87450e8e1d043e287511242177c2ea82e30c7e14c435541c180ee59da0bfc539219905de459889f058e221a03bc17700ee05fc0e08fc5085e225496c81571f0d07060e9807f00fa04a4459889f121a248415c948882ff1424b9881c111fd05de0bb85f12db905de0bb88ff1256027c0bf841711b105fe03d807f00fa3f9c7ea82231ed23f5c7f5861b1fd105de0bb86b511fe027c46c817f1156225c04f807b00fa1a6c15c892b11b213e496285e30eee1de48f787e50c820ada0e0c8d9125605fe490807f00f20f443bb87bd23de178c03d807d0baa227c45986512c5105de0bc9268829f1adc287814f24d21adc3ee807900fa05dc74691f129863af427484e729623b049968e7f08de23da0bbc2272c4d053e10795d7029e1adc0bb84c9002e211a0bbc50f21e9053eaeb814f022a0444b13807f00f201f42ba8347069a0f5c1ef87331d7d053e08a96270bae143c35b95d701da09040bf8177029e21440e081fd050615349d884c904020bf499541c1838201a403c8386838301fc03c807d29863afc6c381c103e23ad20fec07f00f23b0c7638d7f0706530c762414f80f201f437588a310b6296c45e88b7057e097c0a781fc82ff143c0bf850f2bae589c35b854d0992005c03d807d048608a47e8424380f601fc7ec42418a1e575c07696270d6e01ec03f96c50bde578426480170482090c1ed8fd8848701ec03c8c951d2a35dc747916b08a2081a120c177265a090427393b0848301fc03c8ea71b0e04d4743416182c21c52107c9310d720aa441c820f1232221c03088508153045405492fc830704540c1851302f9060e08a80850012060a11ec3970c8d060e04285132b3e0aac955818327863662008c2ab2022024c00889d080b70b4c02d40858986072c144408189860f9200fc01f01020214041858b273a2152066c5510b52033211bcca11a1908960f680c72d8508862d4871e842302cc05a827f2c85083e3ed935905e1082e935820b093a3164108841b03a6157a105c2110136083c34c820b015e0d3c2ad4211847e18ea107c4ad1a0d083666684fd1931082e62c849d2dae19a4256849d0416273c27f8ccc84170f948db8339002216da098cf930262384a0add5d502b508260c1806d0745081e52d8c8104c255da06ec2bb0d3603720fcc8392e19079e34d82b92131079616092251101078e216849683c30ae49f641dfa58e131400b41d7a9be132400b41cd89521e920e3c50b11c60942022c5d90b5e01120e1c5a904be07e20dfc2b9090106de5358501129606ce26796d680ab1da40a04053aa1e015402941a1abb20f4a0cdc513092505b615f816c8327074c2b8418b815e25a20c4c6650845061e0178242817b12dc05e41758d6259ca0b8c5e30c5905be160817082db1794966416583aa0f9a056c0ad11710586269800882bf57640adcf1d002d054e35a91af1d36005c0a84141918e0a6400b813dab3e03fe3578e9c81d30a4c46d40538bda03a4a8782570662014a07cc4170c5d03d6b0b8b9081d30cbc12b40e7a66604b2072c32b275103864019267078e3f0a06ec5e5100103668148aae81af4f0cb4183ea81ab51c403040cb88022732060c10f022e0f9a05fc553074902a626882ab11d5026e2f685b0812f041c0d596da812b15ec5b74093987a34940d789ee811f2db420b8ba680e708d40e5822080d73aec3a5406183ba001202bd4710009014e9d48e7500a6499202ac3a71ce9013671a8285203d01162fe82670c4d00fe95594552af613b201dd6ad1b29002e030800a804f350cb27805e8017009c022915f015a013400583af06c22442005c03b004e01148af80ad1ba601342bb86b1039a02cc10483772e02147c05a860f01621d9c036800f0756131c0058183007e38cc02a80732241015671983f90882015402b806b035a3ab2005d7010532002a01fc5770d5a3a7c037403b804e01148af80ad1ba601342bb86b110461ab40e680b304120ddcb80851f016a183c3b3806d00ca003c6a1933f0076) (ReplayFast.packedGroup 6 0x88e287822d25790876269871481ab03546a14215a5124692103c6bf0012133492142019de6148c742818da5560bb206dc10726ce1294a7140ab88ce02bc5cd890b195e19bc25e86810fe21fcc16a87ab0e0a05c4a3e808b0bfe18040c680db0f3e02aa0cccc3d1562074c69c8199036222c4692814b0de6352c2f085bb17e635242a983430f6247bc9238ba883332fcc0e98d39156206643798d4b0b76178461e81e10ea235243d985530685066669281d31a72199461e8ab10bee0f14100801302521b04ab08d490c2e176c5f982b927764cd46ae85c10331080604f81151d9d07ee011812883f307ec1a541f1abb2340a0ccc3f30f9644c437e8751033236a4aa7823b04ca07c20efc6652269008e737802280b719d46fd4023a36e1334199882124f221cc0ef830f0046470c364805a83bf08048db84cd03be52a44398d3903f25584a91804f1a4a081c27d89ee840f19943f187b51562080e6a584f11a9108060ef94a903f2548c8db84cd10e61274057823f247e0804354820313bd0806057923f2a46080429e89de840705ac1618b2480474c4c01141f983be10ec19988212706072c92e405b80de0aac02d41dfa36e1334199851124f207e403681de83f310bc1998821270649e4087867d03f23f141c241f98666208408b9383021e0ddc93c867d1c75077e0ef83b0829b182c0a68e331f7d077e21796f91eb2102429641d19c163fec09a8f8c838b111401b418980b240220b6d5d90429054e2d68036828312ec01b4123863620c401b4119882a00da07cc31d006d03b62f694a9066a2acc09140e9863e071204ec5090bee027c1e0832707d101ee01b872500d2593c1698e18806f01ec01b8215023100de0048c03023203e404e96dd006e03a4637866514b62d7c64082670bc25c645de4037813a0b7427a812922ca00da074c09d02321bac029814103a632040948c5715e2199c8b286c4813b319416e807b02321bac4d481af013a31bc02981d303f2320457882071abe05b204ec1af03a213ec52d86eb0ac6199403f8c81013a2bc407494e880ff4fb43ac807e813b06bc08c867701f21ad492c81b5093a077ca688c572dbe3e041014037823246bc08a80ed002e303401b407b98ee0024601807b043a2d7c04e8c7d02a615e407c81190dd6296c0ee804500ae320400b80530d6a060c637914518ae16a40c48c4a843b002460182b9177902764d4809d03a30b040e8409d98fa15540a986eb043a31bc2ed809d14b508760e9807a843751c4832407b823201ec0298c8103a22bc413182bf05ba054c2bc86eb0c161f4452d85af0ada0a0c6b4407b94b6054c63781d10dd601ec578421983ba3cd20a9c57914b62d7c0ee84f501f2046402b80170d664c04346812918ca46b48f540f994b6054c08c86b12e62320400480f904ce300a07cc1530bea002436c81190d625cc46408c6f0b7619942fb85d703a2312c5de82b92e2e03e427e93490366315a0a9c21b02a6087452d41538012300c5788c7d14b6086c6378153177a04644078c771e3a0bf20a9c2230d620464ac98a5b0436002463786652ade175c37586d905a608a43f282270f6e054c10c824104be2b9c9a18aec84832fd49a18bfe82a7046435895930012321c0a980170bd24022114c1191886054c0944227843631bc33280092ade175c375914b0d562b4c5ff872f1755088e52d821b043b00246378c810506081c2dd86d905a6425210dc0092ade1ac408c95370be60a0c103821b001232042eb86eb0db20b4c8418d63211e005c10e914b17ea105c5fd421d8232310c8d7812884371ac408c95371902002414182070db20b4c10a860b2846425a10ccae904be306a070c55301c103e63758c4b01f2319208cc34b190503a663e85df15e1033e2a885a90b41014e074805329b21034067405384321ad42f6821b0ed2487402982a927e221ec0ea81650cae1964017829b1b4a3d0408c421b8012086610c81d301d24a04a6c40e98d6a014c92c8557272a03a473a42198bda1ad431e405380a6496208cc119295613ca02dc09300b5011e0238e18842b1adc78e8017272900c60698030841f0e647dd4201847e344a00ec01d238907f600e86cc83e3007491940ab803a02aa06cc0d924522b941338a0683a3002460141c1986238b460d41a383de4a920bcd2dd104105dead38d9082e70744481416d8bca06bcb93816c81a7034c0f881f720e5034e2ac909c81975bb426582aa80871ae417b87670d724dd433c897f05ee010c9d086c901962a9436493a126ea19e402186b905ee25fc0659359000a07d46d9860b1c4e034c30c8e1e81a734040908b9c81974d64002857d0c1614aa021c6b926ea19e44bf8fa105ee404413c80cb22be010c0978f4481971ae49ba867912fe58ba060c22728b100f60d88cd8802b4e0c00a810f0b7e00f200ac33903aa073c00a403d807a145c060833911aa07ec0e98505060e13ac0d1915507820c2cb87829901965aa4356854f0126115c5dd40cb8c1638cc76d840f019500f60878911021e030408b8dd306722354183850503f6074c2b18299007a034c18a835f0a59034e19c88d5060e4b3c91a830b076100f617c83e5093a141446a837b087e35bc2758d6d216e0f041858b2f2e1e430476b803d064a1d843718781219a0fe41f880d3079a49b4562841c82db)) (q (ReplayFast.packedGroup 6 0x515a0e7c01b1265065e00d8b6a8327006c6074191803632f20c6c01b16f5062e00d8a90830f006c5584179803630f20b8c01b1a9505ae00d8cc082ab006c5f941498036343208fc01b1a4903de00d8cf281db006c5a240e980362b0205ec01b146502e600d89ee815f006c53440ad80362812055c01b148d027e00d8a78813b006c677408f80363522045c4f9096603a2037c8310011019e2d380368083006c5d4403f80362cda01dc25f169d00ae14c8002803b07d4710401b803a006c0fc801d00360d2c015806f0cfe21ec19c830702f220840e7829724ba19f4188402b80360d2c00e96a90d5a3bf4b55806f10ca16343b6401b803a074c01f801d0326006c01d802b0cfe0d2c0e78a03295202bc4ad804127521ac4606838d05320822020c1911a5500fe00e801b007600ac1a58a03041652a4094968b2a72062a015c699003a006c01585d9069600fc501820a807f007400d80af00760d2ca5480bd007e04a434394a30fe21fa43f9855f05760b5439b87ab039e2c045618b1d104a1c14a3e828d162a17ec28b805b0a12076424d403f815e2f9c5688bd504c212c43618f0b006e52a45e3402b8d3200ac01d8129015e00fcafa808e807f007400d855700760d2c7029539007e554c739851e807f04a405788048057006c01d8129003a02bc1a581cf104a082c34387eb0e7e00ac15d8b35161a0b8458a402b97e22f541708bda803700ec094806f003a02bcb45801b007e019c0158b29011500fe00d803b00de007405e81d32a8600ac0208b31007e2cd2020d68b2a8604a4057804117de0aec047d52722790106aa181290bbe00fc1b682bb17e100ae20180ec80375a2c01d812900de007405780bd28e200ac2f686c90d7a39e4b3b80410036023c2ef836d05762d1c0ea81dd014a40ec1098eb6811f04a4b45954317de02bc15d95392279006e0578b3102522b4458085dd00361fac331889327ba2582020cb2b2d1604a405780410117294c1b6404192ca2bca015d68b025202bc331801b0fd61e9c3e581d300562f9c15d8b1c805702bc00d87f105aa550c5298041007e00ac5984041815e351c3188bf1086e023c312403f813a16f201dc01d007617cc01f960d00dd00fe033803b003a0104114803e8083018c3e0403f803a026c0339527007602bc05e803f008208b43f54041815e091c00d403f815e00fc3f586830cde16ca01fc69f2a4e010478d8b0d19da00fc67840418d3e549c4b089e913da00fe130924b048e2ad201dc50300de0d2c01f852300764c5201fc01d0a0601bc95e8575039e33440ea834b01161afc04d80af017a19fc1059705007e1a043f58741013e00bc055815500820ec41b1867d042e0a4c25140ab803a140c0378cd101165c14057820b0d021faca9c80f70abe08b204fc1930c6a0754a9c89111b3e12640c380f72d16157c89788d102962cd45d38d4709222fc2020c6bf00824acc14c9722813b17f4184408b803a0d2c057850b10462064266820b2d01019e0e9801d869601bc033801d0116008c4d6809d047e48fc0578207135e05aa04ec0670485022e033801d047e0d4c057823f0116027491f823f0861027600e823f14ed022e033823f06b1019e00e80af047e277c0458ce300ce082c67f866d0d021fac39f936680cf02f400e8067069601bc35f8f810401022e00e80bd00ce08fc48780730695019e11f8d33015e019c11f8d1313be06b425e86870fd61fcc3d5823f1a26277c331834b004632bcb97808b0172223c69b4067847e277c68984fb1a6602bc3318ce309621a1c3f587f30e7e1f1c3d58067195e2244b9780b9035a041cb6f83cb011611241e38d370c9e18e42e84067815e08fc6898ce306960dec4ef83c509621a1c3f987ab0dfe1fac39f84fb047e3a940d681072dbe4d9c1e581490b2211241f98067032e10ac19185210f361d7201dc18d0b0d0076037823f015a02bc05e81fb1a6634dc5f5823f0042344c487834b06f6107c6718129003a142404f809d03964a2a00ec4b1047e2e6c33788750fd21cdc0ed828d0fe61eac3c987f105aa10dc65780ab02e21c14a3e8cff04d2047c090803b003a4d6a0fdc23f17d608fc59282bb2a4648fc0578249069608fc91f80af049e528c0fd9506849308fc1a5867f0d7e112c38b8ce3173605ac343866f0aca1fa476487930d7502b6124850f00de02b401087cf02b24d3c14c80a527a109261268248846748d42e78232849f08fc24e820b235a23ca126c06f0be21af49ee424980de1af485e806f069608fc91f80af048204a40b58243847e19ac5f54241815a0454011960927a102f61218241017a14bc1a581d303f24cc401180af0b4a0cf45038a6b0bd612f4a514241847e2a7451a81d30b56074c99880bd0a5e04a453d8a070962587c1204247a9520d2a120c0af294503b6076834a817b01bc11f80bd1526026c54e40bd952602f411f81c783a62a7205ec1c7015e08fc54e834b155e0a8c5038a7b0bca12dc34387eb0b92252c16180bc838f0d2c12084cd0486073c42981c6848329b40578240848708fc54e42418d0e1fa43c987eb0e7e2a1c53d866d08524d9c4a58a871442048423885172d4908ee1338a7a845b198c3e586430c9a322c3a795ea82df041c0b7422980460d2a113c5e72351088e18c8036816702ccb5340218446008435f850f2415) (q (ReplayFast.packedGroup 6 0x1ec035809d0de6027c358816b0136094418f814902421294aee9248813f01ec28192bc813b01ec047809b04a201ac38c8f010de6065a03bc07b0012032408f402b82e200ac082810700ed022615d808b032d01de05c808f00f6100c3648155008200fc35e80772cf2094203bc2bb014205ac9a180cd0f62022428491ef0c220602015c02b013e01ea015c07b001200ac25981ad014e0da4047859d02b201dc04e816a814f010406d8148805701ec015809f896602e42848159060205ac047809d9e020942015c07b0d92057401f815902d60244053802a80f702dc0b880f700f602e40bc80a103f647343a888e5030d021e07c808680f705540bc8041017e03bc14682b90252081c05b82ab013a02bc09a807a813b04a405b84fd013a027c133807b80f6006c10a8567047d03be1698207016e02841558d6b042e5c5a05fc2d3040e02dc05080bf033208a41418420817f0b4c10380b7025202fc2fb81d307720aac077829d18d642ba05fc0b7045200fc794808e816f055405b81d304a203dc05f80b702d204a4050808f0aa603ec18b80ff02f205ac0fd866710021c343e5875102d217c4283940f07c20edc976809305c602e4157816e81ff090c15c940f032503ee05b8169025202840c88010817f023c0bc80b703a6094415c94d2816f05e405f81e901f6026c647803f030e097c0fd80a101d602da07dc03f03f605e409480a101ee061cabc811e81d71bcc09440cd83fe033205fc187014205ac0bc803f01ee13f412f8667007e07ec0f480b7840244fa058c5e703a60942050c0a104a2176c04740a1811e177c0cf408783f2149a042c5830c49020ea6e81d08103024c8074077886a37f203ac3690b3900ce03b82508023023c0fd80be80030204041800104a20a5c04380831c0600cc0c18001002100ce0408083006636dc00482ab051100ce0418001010200240d481510021009e8048e190a8204ec38d8f3e8003020c04081a90102020c042938d25ee009c0508000804f17b40428081010610b4b4980332a1e118c08786af018e031411881ed05b60024155802680670204041808500665a0c0d48d98806700cc0758485024e03ec96f403381d60d142f696930102020c21680b700ea12140928dd32e2200ca03ac0b100ea03fa075c085271a020404180ea821f1abc91040eb837a002415580932022403c13c80ea81ff002415140eb8556024c806408781020022042c08101060a64004807b030d020600a8081010a472458140818106021412884c3049a46b404086a100ed020604181fb098646b401a8251049a15440118085042615ac0404077806a061c01f80770171020e0758679085a04f408b8083010a4982041c083098a19e409e81e3085a021c18182052475020e041808781fe54ca041c4c50cf204f40f1836f085a043c08b845b1382020c04380b726ca12548c8874881d704f43b48679098a10b408b810f03c63abc0754205818a1c6cb4e41d181220a0c1148d5324bd067e0e9803e83230ae40bc414b82e2105c08f41358322064c13380ae81c721941758d7c8193140c291870e8167140c2918435098e13ac10284ec80df402c09a8f9a80d701ac004821d01ee002410e806f020e02e2037c6bf0a1e152435f8105256601bc07180b305e901be082850f02fa052c95d814b107e0414287817d00de399c959814b02c236040368d9905d20e3c010823d233a24bc0cf80c904aa074430e885f155d052e4ba80210d7e0414287960d0bae4acc0be82f504ba052c044808f008200fc0aa849105764b2c10f41d184020742037c50f269e0414037823511924acc01086f3237e029211ac50f02fa067c8ce8525125101be287949a80d701bc082800900d6142c0828009104e008c40c82350bf24af2151c2ab04e211646cc429784e6061a055c24d04a216a405586c91a7d0a3e1478a19173a16ec5ca428f851e16bc2d48b98851f2abc2d18a1682a7054c13a8aae8513433c3928e2504ca00dc86a90c3098257cc3928e2520220a3c26d86b705110a3e22c813b1e890a2626d84270d2100de1c48036850b0e5401b427f874200da13cc39d006d01a6034803684eb16d401b42738b8200da137c393006d09b61cd803684d712d401b4269883200da132c39f006d098e1aa80368483171c01b41f98b7200da068c10501a1075e34581d6821b20cc22540158ed20052070c2410011035e2d180e0806b09a41328023006e09ac13184f5085e0efc64d8371006a094419f85f304da0b3c14c881a806b09940118c9b04d6098c21783bf06e200dc27a810d0bde002401a80d705a6081c2e9410d82e20994011803704d616e401a81f9021909ae1328e0304c509a605c850102d5099605c84ff01ed098e08f84fb0171096e18d803684af104c01b4253823e05e426f80b8831716a40c340d5831602bc04f85e70115006e00d80d484a3006c69c4199803606620a6c01b0299080e00d8202849f006c453407b803601ea00ac01b002908de00d823681eb006c07a40278036009a049c01b0125093600d8d428493006c2534247803611da121c01b0721042600d81088143006c05040fd803603f211fc01b051d08b600d827283d3006c0f4404f8036013a114c01b08ad085e00d906a8427006c250420b803638ca103c01b2c9d080600d965683f7006cab041f98036) (ReplayFast.packedGroup 6 0x4c35c88de803f32d40ee8b6c8027000c01a80532cba006c0d380130e4a074cacb82831196007c478947100c200cc91a92cf2111007e0018677272a1ab41434013800600d4029965d058a004c03481d30ed20a0c00f887f28e219dc9ca84530aae075435681b905364d5c07281c8802700d40e98003006a014cb2e82831196004c706403b84ae09a465f4035acba238401a82730e4a01a471240358006238400d81a72cba565c4148035007a002c2dd88f1036a00ec61d888517e100f60018f452b2e0a6c148812b1f4204bc80840358006565c414965d0036069c0828035007a0454b768837094a4c843c387910e6e1c0401f803b089a2d4201dc00311c200ecb2e403f82423e2c7d08143028a06c40fa8bb5055a016a01ec0032b2e006c0d3902f007a2624001882911c2597400d800b0b7623c40da96ed04b256e201ec003205e2384b2e801b034e06b4808803b801616ec47881b5174d00d6b2e801b034e0b149038005006a40bc908887f23fe00f4b8e803a807b597400d81a703e606b47fe403ba02206bc5a84035acba481c0889459018248440dd823310fd00ae68184a91a35006e0019159003600ac392965d00d200d447082731c4900d6001801b00565974034872500a6074c0b68283119651c44788e0d00c200ce130803a803700ac00d402f800e2a92015c1610005006e169801a8053428c14290a8804342a413f90ae8037000c474801b003b0a6c3f790388037000c47496ed0036134c39285408037062408e4015a1ea000a009c26107fd004601e8c1a801723842d4965c80130f64001c01103a6004400d809b0026002c00a800300020aac25580088037000c1148283055600746e840138016004400a80208023004400580010026006c0a840138016004408a85130026594c0cd40138022002c08a9295039605ccae78001003a1374008800305a6002c000944b18d6004a00dc01b002d00860a88001002d006e00180a90015004600d816b0022008400181fb04a21994058800b003a2d8412940218036008405c8003048603f41288665006a07ec3558759000606ac10b82e68043000c0bc40118036004401f800304a2199405c808302d5004600d82130006042401a8251002202e401f816b0122000c0bc82510cca002c09180930042497c12f81868043002c282842f0092354200ec003040d006e00d82510016008c14b401b8006002c0118001040e0b4c009c017215d0026001800b0002137404040038016002400a825100460b74001801300361b2405580fd00160004095824d003a1e8c047820b029a4544020401d8f62062c991401b8016002400a80130002000c33e801b03f600cc126401b8016066c23e401380160004001867d001200540178291086612ba001c01b0016002400a800301c2013c01a8251011e154c0fd8023048e004c00580090046023c00d80150006038401a82510cca091c027842f10ca47242a98117080a388c1948363062a0edc10092ec802715ac41040038036002c0048023002a091c00182510cca17e4009851311d60454b6b847d0cae044cb57929310c249441d380210a96166a00dc00b0012008c00a82470006094433280010d92072c0098513252a066c4758115181a05cc14981570205004e0fd8035001600040a4816b0172093c08f8155029612a4b6440038016000435f8009099a142c13b81cf045a01cc005810d01720024011816b00d61b3c01f809100060a64740400b80f6002c004801d01ee061c01485af0b760934128801300d601045018237029208b49c384a50f0e1e4439b8701028a07d4152828d02a9004e0aa8187001600a42d7824d00f600242dd8251295205ac30b814b023e155c07b8667003600fc130801d01421a6c15d80dd029e1f2c3c787970daa1f5c31485fb2aa638540208237029208b4046801303b610a40e688bb08e614640fe4029805603dc3338187003600fc00e8029001500ae03d80090056015c50181870016006c01f82610c2e08b4037806305322f0a037c0f700f60024015805714060524252822d2952075400d806b020e136405c817b1f75018e79e80e71dfd015e0058617041500ae00d8251030e002c01f826102aa1dc4047402983f601f40aa402185ea063c9a780a4803b01ec0058129003a018c128808f003600fc0c3836b02a9007607b84fd02d5006e0c380f703a6094400585bb003605ac11387b90f561e3c3bd84fd0492055434d861700f602848b882bd017200840a5811f079e36441db81490a1210d42758517002651f200dc01b0cce03da00dc10b030e02e401a8155057a07ec005861701421f943db81d304060942005c18702e200ac03b807b0d7a1b4c002801b00161364b91801d0719006e1ae800b80f61b240058029001601ec364800900ae23e403a81590035015e03d86bd0da60024201801b00ea4a44aa8401b80f61b24005825100ae1af43698005014203d400d818d01d20224076405780f61b2405680bd05760352005c07b0d92002435e800b0176280c4328eeb049a015c56e890702ca05d407a829b01e603c417982712c5e0b242bf84f3023641b4037853a80ef01ec0b886c900ee002426380e30a8901de0b8802b0136094403d86c901ee1f3c01a88f905161bcc0b5831f011e08dc0fd8553029212943ef402b81ee05c40158077023e)))) (q (q (ReplayFast.packedGroup 6 0xa079c0132cb9012e009804a81e3004c0d340ef802620a2076c013141103a600989d081cf004c81740e380262382070c01311e1037600988ca81b3004c7e340d7ae62000a06ac01310d1033600996f28193004cb3e40c78026473a062d62700050306aec8002817f577c00140bda362000a05dd59d000502e6b0a8002816f487400140b589a6000a058c4cb000502be3478002815b1adc00140ab8d16000a054c6790005029e33b8002814b134400140a18d6a000a04fc01318210276009898c8137004c5da40958026265a049c01314810246009888a811f004c612408d8026306a044c013147102160098c0a8107004c604408180260b4a03ec013050501ee0098a4280f3004c4fa407780262d4203ac013187501ce0098c3080e3004c61b406f802630d2035c0131859018e0098a2280c3000c0099169018e02d4038840b1085017e001921d0779015e00980d880ab004c189404f80063c740f84049805226ea021c02912810106135814119b100ee003804100761c9400d8013187601a40d88de080030124001800109a2008e00b8004800f004c0018a49000e2a4c0d88023153a014c5578043140e0afca1d8751009e015453d81290cce01e4555404f8006004c5248007152606c40118a9d00a62abc0218a0728761d442f282bf050603644a584fb1abe0b32021c1c70047004c5248007152606c4510866500ae29ac01181290086013a02bc0130cca29240038a930362288427c85e7009f079c51a4007a662001a024d2fd005f0a6400240078026001c54e805f009229ac002802f04b6005c1a880012cba29ec1a3826b21c100be0018013155601245358007153a179c33295d9154a013c53d8063036620c49818aaf005e035a027c0031442576455286730092001c54e805f14d613f418f8033150e10a4252812111761e1c3c995e308e1001e001801300be1adc02983d9154a015c3b4800f14f62a1c305800703a612940274057800601245358053155e1adc02f83d9154a04640a9805714f60004543867104c60182031c003009206da030caaf1556001c2aa808480af004c00186b700be0f64552805302a62abc0248a6b1492199c27e9331000e0a8402b405f8006132454384cf14f610a4269849d009229ac555805f153a305c03381f9154a0bf4557405f8026000c0248a6b1556133c53d84fd09922a1c269822311761e3c33386b7149253d402bca070a064fd2027c0d90506427a024c0470a1a000c002801709920052011c0050002008c00b4047aba6000a021c5db15550106001804100a6344c02182731525010e009872506a22a4c0d3803e8083004c691872506a22a4c0d38241007f01a471a403d84d638c2014c01316fa306c0168cd9005222145ea402d94f6004c0018b7d0052119c60d82c1000a005caec81ab024200b401a829f0e761d4c3f682e519e2097412f91db161900d60098836805300a401a8128805300a46718003002629ec666800f00a6306c160872506a220dc01e826704821fb43aa82d5007e13240b681a50c1618ac71b826521f100fe0098cd9002209a480c403d8006014c678403784d20cb2014c02919b200d666680339e3a000a014c0290026306c0d782c114f657ac03f40298026306c0d78003002629ec6668cf123621c941a88069106e376a013c24100d2369a012c0f90e7900865a3812117b5007602c8db4803701a41208e528027000c1548004801b3d3c0fb8d9a800b000c0138021000a006c02981b510124c5c26886590026084436488f923ee1424006401b8006004c35c80430ed9004e16980058036004c00e80052dda3e5a002c005004a1d8c00dc0050042009400d8d1b0006132c0098dfe800b000c01080132b2e007400180210026009c8ef8005006a565c41c801b2dda3e5c0c2864903624022010c01306a21c940108e18804b004c01283510af2009c0f680050082004c3928e190af200cc92b80288067004c39280371c3100960019597000615e40138013006600f438a8809004a184c0f7840d08160fea012c003007a1c54013857903da0014009801b004a068c0204025800615e4019803d004a5be401f932d09e613bc32b8162807f00cc01e80250af2004c01f90ab1f2e11ac856403f8006009cb7c871503de0b641bc819d061a13ca012c0030e2a009c2bc81ed000a004c00d96bd0c1a068c012403d804e15e40f6803f12fa00f404a403f8066009c2bc81ed002600fc0238613018a1034205812d2d7e42b2023c0050af2011a01fc579009d00ce013857903da00cc01f8049009f009c41f8614809300142bc80130092011e30b805f006a5be41d383ab214e428c02390a8809315e400986130816017a01fc003004e004c00d87151012184c67c81ef081a0122019c97d004e15e40f68013003600cc01f804f21620b2c04a404f800a15f404a801300360b2c857403f8006004c00d8715034637fc67c4033804e15e40f6801b006600f467c803f009e05fc869404f8a6a14dc865403fa026009c2bc81ed007e0012024d0ad0a6642aa01ec005075600f2020d0b10afa42ba01fc57d202100f6b17857d0a5500ce013857903da0252012c005004a466423591c0804f000c013824b12e200ca01bd0a5006e42a2013c0c3004d00d685781d903e609f43b390828067030c16980278026062401340138006) (ReplayFast.packedGroup 6 0xcc001850f01c230342d78208803b0094006801d006603f401080ab005238c409d901a8053008402c901a803b0004012800d000a041c082801d008212cc01080b7013a00a4016c06d031d0076003801d00521c9402c802e8053001c0148007004a0034002810702ce00b404a401d803a04b409c80c300960eec0b3401d804a023c03b8121003a01647b9402f8162406a00ec01d00190096003802500520034082802f04ce463c1c792ab0a1205f2017c02504ce00a40068005020e02040738fff027601647074029805e003403e81cb240a074c088804b000a041c3b380e7003a04b40198239001a04ec02a8e34804b0094014802f801a041403e932704564f4200ec195025e04ec00e4029826a0204016802902cd00b6000800d020a5c048dd802d25563c1c09681272c42145405b9189023100b613d8195045e07dc097801c8053016401c4025801a001408389ec800b0014000808d047633c2002c001000a074c0468025025233640d88cf116fa338c33285e103ce2f52013c001005100960008005001a00cc07e80ab005e00b408280c50a1e026402e9235004d0016000800d020a01f408b8005004a00cc05a802f004e01b49598001005900be00080ad04ee143c0144027820a04c409f88ee804b00040468cd90362000408b807d006a02047ff40058002023400283510e4a018c07e80351c1e42540948cd904fe0472010c001011a1294047400f808a34ca006c00100ae0034040800f000a008c392806301fa04a401081d3004a03cc01381f91512024c0178a2a804f43dc7a7901f009a046c06a9365118a5912012c001010201a412080271c6a037c0418e4080430004007800501fa04a403187250102015c0068037000e01a471a803501c200940104037800204a4120815301e628b403d8a8b005f0ae401b400f80ae0034007800303a603d40178007000200cc040805b010a199c252808f009e03bcb908d71170e2f6c10681be810b000404080350c16069487e405b800216ec2d78087094a336a017c00f001a03d401981d3016a000c0408057005e3d3487b96ed051e37c4043402f800200d407080e30e160432007c0010102015c006800f011a199c03584b3000e01dc04d869b051a022403f802f014e021404784292642048433a87870e6e1e4c363805b050211ca017d47100020034007808d00d612cc03b8057000e0204044807f01c200bc10c40a383ba086a044c00703a601cc2dd901f1e9e021402c96ed00990216058802f1ec101fe2dd802183a6038a007c05700422f9c07882b9001e001c5c98cf904ce31b2007c00f000233643338129000e2e4c16b971a80430004094805703620084af58079001e001c5ea8ce3057201fa03cc001199a2f544428b7c804306c402b84b3010a01e499080070f221d6438081e10042050a042c00f016200042598667036204a402b8007010a2fac2dd9030810b099c040869b057254b403f861f01c643da03cc0010cce04a402b8007170e2f6c13397190bb2341a031c001093a010405680ae80af2abc040813502821d9c025812500ea04d4040813d00ae00cc05a812d0145015e0d88d22801b0514042800d00fa018c01980b50182015c03c828f010e048404484a51e765bb47c94089800201f40178ef12dd200d479c40878066013c2d185af14fd01e679e909d2dda3e5409b900480c7021403c807d000e01cc02b806280f301f4006808500ae0004043807919c5021e000812900f2344c5928b9b096606c42f282bf019604040588cfe80f3001c031c5bb02910036000800500fa021400680fd01e64cc423284430252010407f80790d8a024c03182bb010d01e6000812900f2047c4fe4085828a0214044400d8e4a0d4406c800d04c20372044c72500fa001c02b80d8810b000403e8145001e052c046808f094a015c08a80770242021407680ca810b0004046800f09ea04a427e80ad008e000c05a808504ee02242d78fba829703b40a2800f00fa015c0a58ac3162a03746368ad0829700040408007001e17940a5802f1ab23cf479c85af006a038421484a5018204a4734414b810203bc0178f38829300bc79e40cb824210a42528e691ace356c0658d58828b020409a8aaf00fa05060068059027b00bc78c400d805e003479c412586a21c945578069024a04d6b0d8074824b00bc6cd40d980d2090470b409181b20242091cd03173e2fb4442806e817f1ac405f411f9af21daa08ec1b11d564b6a030c30300c100f6034803c802f00d425980f0800b005c00240df81be0012065c0cb000903f607e800481f703ec00240ab8156001208dc2950009032606486068233046408d826f050a38d208dce2f04da43c208cd0df1c5209fc87141019aca359ca9640e5800a1abc35680a70aae03944888299020205f208bc08d0f425a52052c0b5014a3362016c02d138904562ec80708227142406b40878bc2021a088c04b2481040608091a2821f029c9eb40ff811a284451380ff2e3100a601489c4821b04345b640a9805226f200bc0a9002d020e01a80f901c5004e04680f90446020a008c0130021002e009800a821b004c38e400382da000a084c15f0005014e02980028207004c0e040cb8026032a07fc01313b903f60ad800281f7075c001400f801e000a07bc1a10005006600c800280bb004c02e40f58b3e)) (q (ReplayFast.packedGroup 6 0x5a2c0ef40218006044c4c1401f80160004003800f0006030403e802700ba01fc0ef81130071003e000800d801600140608031000500060058005000200a4003800d1736077400789df000602f400e80350176044ca38800b000a00b465784fd173604843338073000e2c944d6801f016a344c91f94e8803f034c7c280c70259003e0058005000e2e6c01680730356036c00e800f1a6d00360058029000e15442d4801f004e0034012807500ee008404a80bd020e023c59180db013e03dc066402580160034014801f004e00940e581eb006e2e9c4b980bd0be20b040d58b8700ae4d9a01bc00b000e16a40ee803713da00d47fb9073016a033201bc1ab1fed00960058027000e00943918961166a06ac05e80db162900960058027000e2e9c4b98ac3017a51cc26a8b86803f00340058029000e007c0108035004a2e9c39184b3094a2cd46918d0b021602ca01ac00b093a02f401a8011006500860058075017a008200fc00b0052001c2d48551003e012c03a80bd0176023c2d0809e803f002c01480070b521544000803d007e04ec02180410176001c2d48551164600dc00f81c28087002c0128d231646011c65f403f805200f400580070b521544736803f017600dc020c0a5006a01fa01bc00b017a00dca258cf90b42329201fc665174e2cd408586ed00c600fa01ec0070b521544332852f036201f4736803d174e2cd408586ed007f079c5f8403d801602f405d80790077002c05e8113006f2c542d08b00805300140058b9f006e34b4037802b001a350405e80290176340c65a82450f0e1cdc74b8bec8057002c01b806f173e27940d580db009e340a014c00b093a02f401a802a802314bc04484b30051000601d852f002202040008ddb0a7238ba01dc03b009e002a01dc011093a00cc01ac00b0012017c2a2403380fe129467c401381e22f9c14686531cd5004600580050022000c05a8013006301cc00e8d13005f2e6c4428bea8027002c0088003016a02c4009808f00d6006e00d80cd009602ec04f817700e1006e03b81210096036c0a380950dfa1cfc12280bb013d004e009800b0022029405880788027002c3328011016a01f4058801319f206c45c3801b1932179c011c1e717b5006e0058011000602e412e85ef016a02c467c81b10cca01f46a78d0700aa176c0f289ce8027002c00880b500fa001c0018013002e0c7c12280970f0e1e4439b87590e02006c5c989730362484c0898ac28037002c00880b502423a5c00d8146802f2db46528885178d004e0058011000602e412e85ef016a01f43328013002e355c0f2805512e5005e0058011000602e412e80b500fa5c6400b801b83622f9a00bc0030bde036c02a89828027002c0088003016a176c5d18d1f0362036c05d89e88023002c0048003017a001c00882250062005c1da40118766002e005800d8c2e000a005c00d00060d44392804b0022002c029801b017601340098e2900d2024c03d806721c5006e0258011007a002e029872501c203cc005808300d2390402680bb01ce01440838da68023014c3928109002203cc071808301e209cc0348de71c8206b4017804c8023014c02580070022004c2f7805500650046003805306a21c9400880bb009a0162008c0070066012a006c3510e4a006c006800300a6042402681190e4a03cc04180f100d23772006c01b0006014c08485ef00fa003402a8011004603cc04180e700d2025a011c00700a600cc008c351006a0044024804304e6407a00dc01b004600fc02280bb007500fe00d802301c2000c2f78055007b001c019c05306a21c94034803d007e03ec13980e91bb5008e011803302a6001c09a803e8067001c0298275008203e40198275007f0d44392803e80830d4439280e3007d00ce034826b011a025c017c0bb01cd008e01285ef00aa009a00dc01b008200940298007006a00b401780230066021c2f383dc8083006c001872500a6013402080f30016020c0348e408083014c0268351000e09d402080f921c5010613a8351014601341a8872516ce01a41118e288037001c07083510e4a006c01d805300d20104026945f1c51006e07083510e4a000c029804d003601660348e288037088c02c401780360182000c001002d012600080488107000404140138002004a046c00101d50046000801081130004099405f8036017a021c0010085021e00081c4810b000408140098036002203fc00119b101f6000812880c7000419b40518002014202ec0012bd5016e00d958480b300046534035800200d202bc01b29a1015600d9144809f006c05b404d80020d1a025c0010119011600080a88083000466d403b8002339a01cc001161900de0008ce880670004648402f80022df2016c00119c500a60008ccc804b0004678402380022f5200ec0bd19fd006e0508002801b0004020400580a6000e0408025001a00140838105000e007409a80e70122000c0788023005a3c1c01482690e4a006a014c0b1005100b63578515016e00ea011c00d000a041c073802328aa4c340954023804600340828025026a001408380e700060244014802d00fe16ec2d7807d01ba038c0708261071e5c041d5810e805b0034002810701ce04148c783a28053000400b8105005202bc017802d01a100be2dd85af01c603940704029814e03842d7820e8007) (q (ReplayFast.packedGroup 4 0x29c67c801f0b3a00645c98ca50046048406493c71131001600680050016004400a807f000e003c05e801f0026344c67c80cf1949003e002800f001a004400380151a262e4c16b81dd04410056001800b017e16c2009c00d0016000405e8033017e1d9c92a4011801a002c68d80b50056143c00a400d8006002c007852f017a003400880130036023a009c013001b001400e800d1a59004e000800b0026008400483ad0756007c01280232a72022c00580bd0a5e005c64c40238046002a012c00b01da008e2f8805a8043002c05e8123003b0014005800f002614bc03e80070042000c05e801f003a2e1c0478c990aa216a42598723063e00ec04b89ce8043000c0028013093e001c00f8021013e021403985e711e90086002802f003e004c24f80070a5e15442d485a1002d007e00087670171004e005804b009e01e2007c0650003002c0008003009e0304007804b00ee023c038806b0046027c2f78055019a036c04a400f8016003c3328001009e030400f8021172633e468f95a908521a642a980128043002c00f8001000e003c00180c100fa013c0108d5717462e1c0ef8ac301ae008c2838b6c804705dc0074021801600040078665018201f402781b10042341c2ed80228043002c0d8801f0002001c00780c100fa221406d802115a2) (ReplayFast.packedGroup 0 0x58001001a0014004806d000603041d583ad009e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33253 : (runProg 6 (evenMask 217) (s33253,get4 s33253 0) p33253).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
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
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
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
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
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
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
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
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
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
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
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
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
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
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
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
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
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
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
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
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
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
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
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
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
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
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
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
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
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
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h63 h64 h76 h80 h82 h84 h90 h91 h93 h94 h104 h109 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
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
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s33253 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3876,(R (R Z7439 u80 80) u104 104),(R u1 Z5 1)⟩,⟨Z1038,(R (R Z5069 u84 84) u117 117),Z1038,Z1038⟩,⟨(R u7 Z1997 7),Z5595,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2829,Z6822,Z2829,Z2829⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4362 u91 91),(R Z7687 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1229 u84 84),(R (R Z5161 u84 84) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2223,(R (R Z5706 u63 63) u127 127),Z2223,Z2223⟩,⟨(R Z3092 u64 64),(R Z6907 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4676,Z7799,(R u65 Z431 65)⟩,⟨(R u1 Z1674 1),(R (R Z5267 u63 63) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u62 Z2368 62),Z5808,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3439,Z7055,Z3439,Z3439⟩⟩,⟨⟨(R Z703 u94 94),(R Z4977 u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1821,(R Z5475 u91 91),Z1821,Z1821⟩,⟨Z2632,Z6722,Z2632,Z2632⟩,⟨Z3691,Z7218,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4098,(R (R Z7466 u80 80) u116 116),(R u65 Z25 65)⟩,⟨(R u82 Z1103 82),(R (R (R (R Z5101 u63 63) u84 84) u91 91) u127 127),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2054,Z5620,Z2054,Z2054⟩,⟨Z2891,(R Z6844 u28 28),Z2891,Z2891⟩⟩,⟨⟨Z294,(R (R (R Z4420 u63 63) u93 93) u127 127),(R Z7732 u116 116),Z294⟩,⟨(R Z1363 u28 28),(R Z5184 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2244,Z5735,Z2244,Z2244⟩,⟨(R u62 Z3183 62),(R (R Z6936 u28 28) u80 80),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u12 Z503 12),(R (R (R Z4719 u63 63) u117 117) u127 127),(R (R Z7848 u104 104) u116 116),(R u12 Z503 12)⟩,⟨Z1734,Z5300,Z1734,Z1734⟩,⟨(R (R Z2427 u45 45) u63 63),Z5850,(R (R Z2427 u45 45) u63 63),(R (R Z2427 u45 45) u63 63)⟩,⟨Z3512,(R Z7078 u80 80),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z748 71),Z4996,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1837,(R (R Z5503 u91 91) u117 117),Z1837,Z1837⟩,⟨Z2665,(R Z6743 u104 104),Z2665,Z2665⟩,⟨Z3756,(R (R Z7255 u28 28) u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4168 u84 84),Z7581,(R u65 Z62 65)⟩,⟨(R u7 Z1143 7),(R Z5121 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2141,Z5654,Z2141,Z2141⟩,⟨(R u57 Z2937 57),(R Z6861 u116 116),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4485,(R Z7751 u28 28),(R u71 Z329 71)⟩,⟨(R u62 Z1516 62),(R Z5220 u91 91),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2269,(R (R Z5752 u63 63) u127 127),Z2269,Z2269⟩,⟨(R Z3315 u127 127),Z6979,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u12 Z564 12),(R Z4911 u84 84),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1756,(R (R (R Z5427 u91 91) u93 93) u117 117),Z1756,Z1756⟩,⟨Z2481,(R (R Z5867 u63 63) u127 127),Z2481,Z2481⟩,⟨Z3591,(R (R Z7132 u28 28) u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z849 65),Z5018,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u109 Z1902 109),(R Z5535 u93 93),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2682,(R Z6762 u116 116),Z2682,Z2682⟩,⟨Z3795,(R Z7294 u80 80),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4250 u63 63) u127 127),(R Z7600 u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1195,(R Z5141 u84 84),Z1195,Z1195⟩,⟨(R Z2186 u122 122),Z5687,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6888,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),Z4580,Z7772,(R u71 Z361 71)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5244,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u109 Z2325 109),Z5777,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3373,(R Z7020 u116 116),Z3373,Z3373⟩⟩,⟨⟨Z654,(R (R Z4936 u63 63) u127 127),Z654,Z654⟩,⟨Z1793,(R Z5454 u91 91),Z1793,Z1793⟩,⟨(R Z2556 u117 117),(R Z6307 u80 80),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3635,(R Z7168 u116 116),Z3635,Z3635⟩⟩,⟨⟨Z940,Z5048,Z940,Z940⟩,⟨(R Z1971 u104 104),(R (R Z5568 u93 93) u117 117),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u62 Z2783 62),(R (R Z6788 u80 80) u104 104),(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3835,Z7366,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3881,(R (R Z7444 u28 28) u80 80),(R u1 Z13 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z5088 u84 84) u91 91) u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u71 Z2021 71),Z5602,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2858,Z6826,Z2858,Z2858⟩⟩,⟨⟨Z247,(R (R (R Z4368 u63 63) u91 91) u127 127),(R Z7694 u28 28),Z247⟩,⟨(R Z1234 u84 84),(R Z5172 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2232,Z5711,Z2232,Z2232⟩,⟨Z3104,(R Z6912 u104 104),Z3104,Z3104⟩⟩,⟨⟨(R Z465 u26 26),Z4688,(R Z7813 u116 116),(R Z465 u26 26)⟩,⟨(R u65 Z1695 65),Z5274,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z5814,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3451,Z7061,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z710 7),Z4981,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1825,(R Z5488 u91 91),Z1825,Z1825⟩,⟨Z2651,(R Z6726 u104 104),Z2651,Z2651⟩,⟨Z3708,(R Z7225 u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4112,(R (R Z7477 u80 80) u116 116),(R u65 Z29 65)⟩,⟨Z1112,(R (R Z5108 u84 84) u93 93),Z1112,Z1112⟩,⟨(R u57 Z2086 57),Z5633,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2902 u64 64),Z6848,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z298,(R Z4456 u117 117),(R (R Z7736 u28 28) u104 104),Z298⟩,⟨(R u90 Z1433 90),(R (R Z5188 u84 84) u117 117),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u12 Z2249 12),(R Z5739 u117 117),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u62 Z3193 62),(R Z6942 u80 80),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4726 u63 63) u127 127),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1740,Z5304,Z1740,Z1740⟩,⟨Z2434,Z5854,Z2434,Z2434⟩,⟨Z3527,Z7096,Z3527,Z3527⟩⟩,⟨⟨(R u12 Z765 12),(R (R Z5001 u63 63) u127 127),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1848,(R (R (R Z5508 u63 63) u91 91) u127 127),Z1848,Z1848⟩,⟨Z2670,Z6748,Z2670,Z2670⟩,⟨Z3760,Z7262,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4179 u84 84),(R Z7588 u28 28),(R u65 Z66 65)⟩,⟨(R u71 Z1161 71),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2159,Z5661,Z2159,Z2159⟩,⟨(R u57 Z2941 57),Z6868,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4502,(R (R Z7757 u28 28) u116 116),(R u71 Z333 71)⟩,⟨Z1564,(R Z5230 u93 93),Z1564,Z1564⟩,⟨Z2274,Z5758,Z2274,Z2274⟩,⟨Z3322,(R Z6990 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z4919 u84 84),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1760,(R Z5431 u91 91),Z1760,Z1760⟩,⟨(R (R Z2504 u80 80) u104 104),(R (R (R Z5871 u63 63) u117 117) u127 127),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3609,Z7138,Z3609,Z3609⟩⟩,⟨⟨(R u65 Z856 65),Z5023,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1928,(R Z5544 u93 93),Z1928,Z1928⟩,⟨Z2686,Z6771,Z2686,Z2686⟩,⟨Z3805,(R Z7300 u80 80),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4324 u91 91),Z7612,(R u12 Z161 12)⟩,⟨Z1201,(R Z5146 u84 84),Z1201,Z1201⟩,⟨Z2194,(R Z5694 u117 117),Z2194,Z2194⟩,⟨Z3018,Z6892,Z3018,Z3018⟩⟩,⟨⟨Z387,(R (R Z4588 u63 63) u127 127),(R Z7780 u116 116),Z387⟩,⟨Z1637,Z5248,Z1637,Z1637⟩,⟨(R u109 Z2339 109),(R (R Z5782 u63 63) u127 127),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3380,(R Z7036 u116 116),Z3380,Z3380⟩⟩,⟨⟨Z664,(R Z4957 u91 91),Z664,Z664⟩,⟨Z1799,(R Z5459 u91 91),Z1799,Z1799⟩,⟨Z2581,Z6529,Z2581,Z2581⟩,⟨Z3647,Z7179,Z3647,Z3647⟩⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5053 u63 63) u117 117) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1975,(R (R Z5573 u93 93) u117 117),Z1975,Z1975⟩,⟨(R u62 Z2790 62),Z6806,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3858,(R (R Z7390 u104 104) u116 116),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4064 u91 91),(R (R (R Z7451 u28 28) u80 80) u116 116),(R u1 Z17 1)⟩,⟨Z1079,(R (R Z5092 u84 84) u91 91),Z1079,Z1079⟩,⟨Z2038,(R (R Z5607 u63 63) u127 127),Z2038,Z2038⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6834 u104 104),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z267,(R Z4388 u93 93),Z7701,Z267⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5176 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2236,(R (R Z5716 u63 63) u127 127),Z2236,Z2236⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z6922 u28 28),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4696 u117 117),(R (R Z7825 u104 104) u116 116),(R u90 Z483 90)⟩,⟨(R u65 Z1703 65),Z5279,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2391 126),Z5840,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3471,(R Z7069 u80 80),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z719 7),Z4986,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1829,(R Z5492 u91 91),Z1829,Z1829⟩,⟨Z2657,Z6732,Z2657,Z2657⟩,⟨Z3715,Z7239,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4120 u63 63) u127 127),(R (R Z7484 u80 80) u116 116),(R u65 Z33 65)⟩,⟨(R u82 Z1121 82),(R (R Z5112 u84 84) u93 93),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u121 Z2117 121),(R (R Z5642 u63 63) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2913,Z6852,Z2913,Z2913⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4466 u63 63) u127 127),(R Z7740 u28 28),(R u71 Z320 71)⟩,⟨Z1469,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1469,Z1469⟩,⟨Z2254,(R Z5743 u117 117),Z2254,Z2254⟩,⟨(R u126 Z3207 126),(R Z6961 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z4731 u63 63) u127 127),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1746,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1746,Z1746⟩,⟨Z2458,(R Z5858 u117 117),Z2458,Z2458⟩,⟨Z3545,Z7103,Z3545,Z3545⟩⟩,⟨⟨(R u12 Z777 12),(R Z5008 u117 117),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5518 u93 93),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2674,Z6753,Z2674,Z2674⟩,⟨Z3775,Z7268,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4187 u63 63) u84 84) u127 127),(R (R Z7592 u28 28) u104 104),(R u65 Z70 65)⟩,⟨(R u71 Z1169 71),(R Z5131 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2166,Z5666,Z2166,Z2166⟩,⟨(R u57 Z2946 57),(R Z6875 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4528,(R (R Z7762 u28 28) u104 104),(R u7 Z337 7)⟩,⟨(R (R Z1600 u91 91) u93 93),(R (R (R Z5234 u63 63) u93 93) u127 127),(R (R Z1600 u91 91) u93 93),(R (R Z1600 u91 91) u93 93)⟩,⟨Z2282,Z5769,Z2282,Z2282⟩,⟨Z3335,(R Z6995 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R Z625 u45 45),Z4924,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1764,(R (R (R Z5442 u63 63) u91 91) u127 127),Z1764,Z1764⟩,⟨(R u57 Z2509 57),(R Z6043 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3615,Z7146,Z3615,Z3615⟩⟩,⟨⟨(R u90 (R u82 Z907 82) 90),Z5036,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1948,(R Z5548 u93 93),Z1948,Z1948⟩,⟨Z2740,Z6776,Z2740,Z2740⟩,⟨Z3823,(R Z7333 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4332 u91 91),(R Z7626 u104 104),(R Z190 u84 84)⟩,⟨Z1207,(R Z5151 u84 84),Z1207,Z1207⟩,⟨Z2212,(R Z5698 u117 117),Z2212,Z2212⟩,⟨(R u57 Z3032 57),(R Z6896 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4604,(R (R Z7789 u104 104) u116 116),(R u65 Z415 65)⟩,⟨(R Z1654 u94 94),(R (R Z5257 u63 63) u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R u109 Z2346 109) u125 125),(R (R Z5787 u63 63) u127 127),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3386,Z7042,Z3386,Z3386⟩⟩,⟨⟨Z675,(R Z4964 u91 91),Z675,Z675⟩,⟨Z1813,(R Z5466 u91 91),Z1813,Z1813⟩,⟨(R u82 Z2593 82),(R Z6595 u116 116),(R u82 Z2593 82),(R u82 Z2593 82)⟩,⟨Z3661,(R (R Z7192 u28 28) u80 80),Z3661,Z3661⟩⟩,⟨⟨Z976,(R (R Z5058 u84 84) u91 91),Z976,Z976⟩,⟨(R u7 Z1984 7),(R (R (R Z5585 u63 63) u93 93) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2813 126),Z6812,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3862,(R Z7414 u80 80),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4076,(R (R Z7456 u80 80) u104 104),(R u65 Z21 65)⟩,⟨(R Z1099 u18 18),(R (R Z5097 u84 84) u91 91),(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨Z2047,Z5614,Z2047,Z2047⟩,⟨Z2884,(R Z6839 u28 28),Z2884,Z2884⟩⟩,⟨⟨Z287,(R Z4412 u93 93),Z7717,Z287⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z5180 u84 84),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2240,(R (R Z5724 u63 63) u127 127),Z2240,Z2240⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6926,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4707 u63 63) u127 127),(R Z7838 u116 116),(R Z488 u76 76)⟩,⟨Z1723,Z5295,Z1723,Z1723⟩,⟨Z2408,Z5845,Z2408,Z2408⟩,⟨Z3501,(R Z7073 u80 80),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z725 7),Z4991,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1833,(R Z5496 u91 91),Z1833,Z1833⟩,⟨(R Z2661 u116 116),(R Z6738 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3724,(R Z7249 u28 28),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4132 u84 84) u91 91),Z7569,(R u1 Z39 1)⟩,⟨(R u7 Z1135 7),(R Z5116 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2125 121),Z5650,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2928 u104 104),Z6856,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u71 Z325 71),Z4472,(R (R Z7746 u28 28) u116 116),(R u71 Z325 71)⟩,⟨(R u62 Z1504 62),(R Z5211 u91 91),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2259,(R Z5748 u117 117),Z2259,Z2259⟩,⟨(R u126 Z3303 126),Z6970,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u12 Z555 12),(R (R Z4907 u84 84) u93 93),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1752,(R (R Z5418 u91 91) u93 93),Z1752,Z1752⟩,⟨Z2472,(R (R Z5862 u63 63) u127 127),Z2472,Z2472⟩,⟨Z3574,Z7119,Z3574,Z3574⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z5014,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R Z1893 u45 45),(R Z5525 u93 93),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2678,Z6758,Z2678,Z2678⟩,⟨Z3782,(R (R Z7285 u104 104) u116 116),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4206,(R Z7596 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5136 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2177,Z5673,Z2177,Z2177⟩,⟨(R u121 Z2957 121),(R Z6883 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4551 u63 63) u127 127),(R Z7767 u28 28),(R u7 Z341 7)⟩,⟨(R (R Z1604 u91 91) u127 127),Z5238,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R Z2291 u76 76),(R (R Z5773 u63 63) u127 127),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3351,(R (R Z6999 u28 28) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u109 Z638 109),Z4931,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1788,(R Z5448 u91 91),Z1788,Z1788⟩,⟨(R u121 Z2541 121),Z6127,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3619,(R Z7156 u116 116),Z3619,Z3619⟩⟩,⟨⟨Z917,Z5040,Z917,Z917⟩,⟨Z1957,(R Z5553 u93 93),Z1957,Z1957⟩,⟨(R u62 Z2774 62),(R (R Z6783 u28 28) u80 80),(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3828,(R Z7356 u28 28),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4352 u91 91),(R Z7648 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1222,(R Z5155 u84 84),Z1222,Z1222⟩,⟨Z2219,(R Z5702 u117 117),Z2219,Z2219⟩,⟨(R u121 Z3047 121),Z6900,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4620 u63 63) u127 127),Z7793,(R u65 Z424 65)⟩,⟨Z1659,Z5263,Z1659,Z1659⟩,⟨(R u62 Z2362 62),(R (R Z5801 u63 63) u127 127),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3425,(R Z7048 u104 104),Z3425,Z3425⟩⟩,⟨⟨Z687,(R Z4972 u93 93),Z687,Z687⟩,⟨Z1817,(R Z5470 u91 91),Z1817,Z1817⟩,⟨Z2613,(R Z6716 u80 80),Z2613,Z2613⟩,⟨Z3675,(R Z7199 u80 80),Z3675,Z3675⟩⟩,⟨⟨(R (R Z992 u18 18) u28 28),(R Z5063 u84 84),(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,⟨(R u7 Z1992 7),Z5589,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2821 u117 117),(R Z6816 u116 116),(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z3868,(R Z7431 u80 80),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3877,(R Z7440 u80 80),(R u1 Z6 1)⟩,⟨Z1041,(R Z5070 u84 84),Z1041,Z1041⟩,⟨(R u71 Z2016 71),(R (R Z5597 u63 63) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2832,Z6823,Z2832,Z2832⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4364 u91 91),(R Z7688 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1230 u84 84),(R Z5162 u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2224,(R (R Z5707 u63 63) u127 127),Z2224,Z2224⟩,⟨(R (R Z3093 u28 28) u64 64),Z6908,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z436,Z4682,(R Z7801 u116 116),Z436⟩,⟨(R u65 Z1689 65),Z5268,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 (R u109 Z2377 109) 126),(R (R Z5810 u63 63) u127 127),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3443,Z7056,Z3443,Z3443⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R (R Z4978 u63 63) u93 93) u127 127),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1822,(R (R Z5477 u91 91) u117 117),Z1822,Z1822⟩,⟨Z2634,Z6723,Z2634,Z2634⟩,⟨Z3694,(R Z7222 u104 104),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4100,(R Z7467 u80 80),(R u65 Z26 65)⟩,⟨Z1105,(R (R Z5102 u84 84) u93 93),Z1105,Z1105⟩,⟨Z2055,Z5622,Z2055,Z2055⟩,⟨Z2897,(R Z6845 u28 28),Z2897,Z2897⟩⟩,⟨⟨Z295,Z4423,(R Z7733 u28 28),Z295⟩,⟨(R Z1364 u28 28),(R Z5185 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2245,Z5736,Z2245,Z2245⟩,⟨(R u62 Z3189 62),(R Z6937 u80 80),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨Z519,(R (R (R Z4720 u63 63) u117 117) u127 127),(R Z7849 u116 116),Z519⟩,⟨Z1735,Z5301,Z1735,Z1735⟩,⟨(R u109 Z2428 109),(R (R Z5851 u63 63) u127 127),(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3515,(R Z7079 u80 80),Z3515,Z3515⟩⟩,⟨⟨(R u71 Z749 71),Z4997,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1838,(R (R (R (R Z5505 u63 63) u91 91) u117 117) u127 127),Z1838,Z1838⟩,⟨Z2667,Z6744,Z2667,Z2667⟩,⟨Z3757,(R Z7256 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4172 u84 84),Z7584,(R u65 Z63 65)⟩,⟨(R u7 Z1146 7),(R Z5122 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2145,Z5656,Z2145,Z2145⟩,⟨(R u57 Z2938 57),(R Z6864 u104 104),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4490,(R (R Z7752 u28 28) u116 116),(R u71 Z330 71)⟩,⟨(R u62 Z1520 62),(R (R (R Z5221 u63 63) u91 91) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2270,Z5754,Z2270,Z2270⟩,⟨Z3318,Z6984,Z3318,Z3318⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z4914 u84 84),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1757,(R (R Z5428 u91 91) u93 93),Z1757,Z1757⟩,⟨(R Z2501 u104 104),(R (R Z5868 u63 63) u127 127),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3593,(R Z7133 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z851 65),Z5019,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1920 u117 117),(R Z5537 u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2683,Z6763,Z2683,Z2683⟩,⟨Z3799,(R Z7295 u80 80),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4251 u63 63) u127 127),Z7601,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1197,(R Z5142 u84 84),Z1197,Z1197⟩,⟨(R Z2187 u122 122),Z5691,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6889,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),Z4582,(R Z7774 u116 116),(R u71 Z363 71)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5245,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u109 Z2332 109),(R (R Z5778 u63 63) u127 127),(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3375,Z7021,Z3375,Z3375⟩⟩,⟨⟨Z656,(R (R Z4952 u91 91) u93 93),Z656,Z656⟩,⟨Z1794,(R Z5455 u91 91),Z1794,Z1794⟩,⟨Z2560,Z6497,Z2560,Z2560⟩,⟨Z3642,Z7169,Z3642,Z3642⟩⟩,⟨⟨Z942,Z5049,Z942,Z942⟩,⟨(R Z1972 u104 104),(R Z5569 u93 93),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u62 Z2786 62),(R Z6789 u80 80),(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3840,Z7367,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3966,(R (R Z7446 u28 28) u80 80),(R u1 Z14 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5089 u84 84) u91 91),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2022 71),Z5603,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6828,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z262,(R Z4372 u93 93),(R (R Z7695 u28 28) u116 116),Z262⟩,⟨Z1235,(R Z5173 u84 84),Z1235,Z1235⟩,⟨Z2233,Z5712,Z2233,Z2233⟩,⟨Z3107,Z6919,Z3107,Z3107⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4689 u63 63) u127 127),(R Z7821 u116 116),(R u90 Z472 90)⟩,⟨(R u65 Z1698 65),Z5275,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2386 126),(R (R Z5815 u63 63) u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3452,(R Z7063 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z713 7),Z4982,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1826,(R Z5489 u91 91),Z1826,Z1826⟩,⟨Z2652,Z6728,Z2652,Z2652⟩,⟨Z3710,(R Z7228 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4114,(R (R Z7479 u80 80) u104 104),(R u65 Z30 65)⟩,⟨(R u82 Z1114 82),(R (R Z5109 u84 84) u93 93),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u57 Z2091 57),Z5635,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z2903 u64 64),Z6849,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4459,(R Z7737 u28 28),(R u7 Z317 7)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R u12 Z2251 12),Z5740,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R (R u62 Z3194 62) u64 64),(R (R Z6944 u80 80) u116 116),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R (R Z4727 u63 63) u127 127),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨Z1741,(R (R Z5306 u63 63) u127 127),Z1741,Z1741⟩,⟨(R u109 Z2440 109),Z5855,(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3528,(R Z7097 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u12 Z770 12),Z5002,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1853,(R Z5509 u93 93),Z1853,Z1853⟩,⟨Z2671,(R Z6749 u80 80),Z2671,Z2671⟩,⟨Z3762,(R Z7263 u116 116),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4180 u84 84),(R Z7589 u28 28),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u71 Z1163 71),(R Z5127 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2160,(R (R Z5662 u63 63) u127 127),Z2160,Z2160⟩,⟨(R u57 Z2942 57),(R Z6869 u104 104),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z334,Z4504,(R (R Z7759 u28 28) u104 104),Z334⟩,⟨Z1574,(R (R Z5231 u93 93) u117 117),Z1574,Z1574⟩,⟨Z2276,Z5759,Z2276,Z2276⟩,⟨Z3326,Z6991,Z3326,Z3326⟩⟩,⟨⟨Z599,(R (R (R Z4920 u63 63) u84 84) u127 127),Z599,Z599⟩,⟨Z1761,(R Z5434 u91 91),Z1761,Z1761⟩,⟨(R (R Z2505 u80 80) u104 104),(R (R Z5872 u63 63) u127 127),(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨Z3611,(R Z7140 u104 104),Z3611,Z3611⟩⟩,⟨⟨(R u90 (R u82 Z895 82) 90),Z5026,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1931,(R Z5545 u93 93),Z1931,Z1931⟩,⟨Z2689,Z6772,Z2689,Z2689⟩,⟨Z3806,(R Z7303 u80 80),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z164,(R Z4327 u91 91),(R Z7621 u116 116),Z164⟩,⟨Z1203,(R (R (R Z5147 u63 63) u84 84) u127 127),Z1203,Z1203⟩,⟨Z2196,Z5695,Z2196,Z2196⟩,⟨(R u57 Z3020 57),Z6893,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4598,Z7781,(R u1 Z389 1)⟩,⟨Z1639,Z5252,Z1639,Z1639⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z5783 u117 117),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3382,Z7037,Z3382,Z3382⟩⟩,⟨⟨Z665,(R Z4959 u91 91),Z665,Z665⟩,⟨Z1802,(R Z5462 u91 91),Z1802,Z1802⟩,⟨(R Z2582 u18 18),(R Z6533 u28 28),(R Z2582 u18 18),(R Z2582 u18 18)⟩,⟨Z3649,Z7185,Z3649,Z3649⟩⟩,⟨⟨(R (R Z967 u84 84) u91 91),Z5054,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R Z1976 u104 104),(R (R (R Z5576 u63 63) u93 93) u127 127),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u62 Z2792 62),(R Z6808 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3859,(R Z7391 u104 104),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4068 u93 93),(R (R Z7452 u28 28) u80 80),(R u1 Z18 1)⟩,⟨Z1084,(R (R Z5093 u84 84) u91 91),Z1084,Z1084⟩,⟨Z2041,Z5608,Z2041,Z2041⟩,⟨(R Z2876 u127 127),Z6835,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z268,(R Z4400 u93 93),Z7702,Z268⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2237,Z5718,Z2237,Z2237⟩,⟨(R Z3120 u122 122),Z6923,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z484,Z4700,(R Z7826 u104 104),Z484⟩,⟨(R u65 Z1704 65),Z5283,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2393 126),(R (R Z5842 u63 63) u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3472,(R Z7070 u80 80),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z720 7),Z4988,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1830,(R (R (R Z5493 u63 63) u91 91) u127 127),Z1830,Z1830⟩,⟨Z2658,(R Z6733 u80 80),Z2658,Z2658⟩,⟨Z3716,Z7244,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4121 u84 84),(R Z7485 u80 80),(R u65 Z34 65)⟩,⟨(R Z1126 u94 94),(R (R Z5113 u84 84) u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2119 121),(R Z5643 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z2925 u104 104) u116 116),Z6853,(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4467 u63 63) u127 127),(R Z7742 u28 28),(R u71 Z321 71)⟩,⟨Z1470,(R (R Z5208 u91 91) u93 93),Z1470,Z1470⟩,⟨(R u12 Z2255 12),Z5744,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z6962,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z4732 u63 63) u127 127),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1749,Z5310,Z1749,Z1749⟩,⟨Z2459,(R (R (R Z5859 u63 63) u117 117) u127 127),Z2459,Z2459⟩,⟨Z3547,Z7104,Z3547,Z3547⟩⟩,⟨⟨Z782,Z5009,Z782,Z782⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5519 u93 93),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2675,(R Z6754 u28 28),Z2675,Z2675⟩,⟨Z3776,(R Z7270 u116 116),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R (R Z4188 u63 63) u84 84) u127 127),(R Z7593 u28 28),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u71 Z1171 71),(R Z5132 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2171,(R Z5668 u117 117),Z2171,Z2171⟩,⟨(R u57 Z2948 57),(R (R Z6876 u104 104) u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4532,(R Z7763 u28 28),(R u7 Z338 7)⟩,⟨(R (R (R Z1601 u91 91) u93 93) u127 127),Z5235,(R (R (R Z1601 u91 91) u93 93) u127 127),(R (R (R Z1601 u91 91) u93 93) u127 127)⟩,⟨Z2285,(R Z5770 u117 117),Z2285,Z2285⟩,⟨Z3337,(R (R Z6996 u28 28) u104 104),Z3337,Z3337⟩⟩,⟨⟨Z626,Z4925,Z626,Z626⟩,⟨Z1765,(R Z5443 u91 91),Z1765,Z1765⟩,⟨(R u57 Z2512 57),Z6059,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3616,(R Z7147 u104 104),Z3616,Z3616⟩⟩,⟨⟨(R u90 (R u82 Z908 82) 90),Z5037,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1950,(R Z5549 u93 93),Z1950,Z1950⟩,⟨Z2741,(R Z6780 u80 80),Z2741,Z2741⟩,⟨Z3824,Z7334,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4334 u91 91),(R Z7628 u116 116),(R (R Z191 u76 76) u84 84)⟩,⟨Z1210,(R Z5152 u84 84),Z1210,Z1210⟩,⟨Z2213,Z5699,Z2213,Z2213⟩,⟨(R u57 Z3033 57),Z6897,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4612,(R Z7790 u104 104),(R u65 Z418 65)⟩,⟨(R (R Z1655 u80 80) u94 94),Z5258,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R (R u109 Z2347 109) u125 125),(R (R Z5788 u63 63) u127 127),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3388,(R Z7043 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z676,(R (R (R Z4965 u63 63) u91 91) u127 127),Z676,Z676⟩,⟨Z1814,(R Z5467 u91 91),Z1814,Z1814⟩,⟨(R u82 Z2596 82),Z6713,(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3663,(R Z7193 u80 80),Z3663,Z3663⟩⟩,⟨⟨Z977,(R (R Z5059 u84 84) u93 93),Z977,Z977⟩,⟨(R u7 Z1986 7),(R (R (R Z5586 u63 63) u93 93) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2815 126),(R Z6813 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3863,(R Z7419 u80 80),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4084,(R Z7457 u80 80),(R u65 Z22 65)⟩,⟨Z1100,(R (R (R Z5098 u84 84) u91 91) u117 117),Z1100,Z1100⟩,⟨Z2048,(R (R Z5616 u63 63) u127 127),Z2048,Z2048⟩,⟨Z2885,(R Z6840 u28 28),Z2885,Z2885⟩⟩,⟨⟨Z289,(R Z4416 u93 93),(R Z7723 u104 104),Z289⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5181 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2241,Z5732,Z2241,Z2241⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6928,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z493,(R (R Z4708 u63 63) u127 127),(R Z7842 u116 116),Z493⟩,⟨Z1724,Z5296,Z1724,Z1724⟩,⟨(R Z2423 u45 45),(R (R Z5846 u63 63) u127 127),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3503,(R Z7075 u80 80),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z742 71),Z4992,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1834,(R (R (R Z5498 u63 63) u91 91) u127 127),Z1834,Z1834⟩,⟨(R Z2662 u116 116),Z6739,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3750,(R Z7250 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4136 u84 84) u93 93),(R Z7576 u116 116),(R u1 Z40 1)⟩,⟨(R u7 Z1137 7),(R Z5117 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z5651 u63 63) u127 127),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R (R Z2929 u104 104) u116 116),Z6857,(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4474,(R Z7747 u28 28),(R u71 Z326 71)⟩,⟨(R u62 Z1509 62),(R Z5216 u91 91),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u12 Z2260 12),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u126 Z3304 126),(R Z6972 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u12 Z557 12),(R Z4908 u84 84),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1753,(R (R Z5421 u91 91) u93 93),Z1753,Z1753⟩,⟨(R Z2475 u64 64),(R Z5863 u117 117),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3575,Z7124,Z3575,Z3575⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z5015,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1894,(R Z5526 u93 93),Z1894,Z1894⟩,⟨Z2679,(R Z6759 u104 104),Z2679,Z2679⟩,⟨Z3783,(R Z7288 u116 116),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4207,Z7597,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1177,(R (R (R Z5137 u63 63) u84 84) u127 127),Z1177,Z1177⟩,⟨Z2180,(R Z5676 u117 117),Z2180,Z2180⟩,⟨(R u121 Z2961 121),Z6884,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4564,(R (R Z7768 u28 28) u116 116),(R u7 Z342 7)⟩,⟨(R (R (R Z1605 u91 91) u93 93) u127 127),Z5240,(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R (R Z1605 u91 91) u93 93) u127 127)⟩,⟨(R Z2292 u76 76),Z5774,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3353,(R Z7000 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z646 u93 93),(R Z4933 u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1790,(R (R Z5450 u91 91) u117 117),Z1790,Z1790⟩,⟨(R u121 Z2542 121),Z6191,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3620,(R Z7158 u104 104),Z3620,Z3620⟩⟩,⟨⟨Z922,(R (R Z5041 u63 63) u127 127),Z922,Z922⟩,⟨Z1960,(R (R (R Z5558 u63 63) u93 93) u127 127),Z1960,Z1960⟩,⟨(R u62 Z2777 62),(R Z6784 u80 80),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3829,(R (R Z7357 u28 28) u104 104),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4356 u91 91) u117 117),(R (R Z7650 u28 28) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1223,(R (R (R Z5156 u63 63) u84 84) u127 127),Z1223,Z1223⟩,⟨Z2220,(R Z5703 u117 117),Z2220,Z2220⟩,⟨(R u121 Z3058 121),Z6901,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4664,(R Z7794 u116 116),(R u65 Z427 65)⟩,⟨(R u1 Z1663 1),(R Z5264 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2364 62),(R Z5803 u117 117),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3427,Z7049,Z3427,Z3427⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4973 u93 93),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1818,(R Z5471 u91 91),Z1818,Z1818⟩,⟨Z2619,Z6718,Z2619,Z2619⟩,⟨Z3677,(R (R Z7200 u80 80) u116 116),Z3677,Z3677⟩⟩,⟨⟨(R (R Z994 u18 18) u28 28),(R Z5064 u84 84),(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩,⟨(R u7 Z1993 7),Z5591,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2825,Z6817,Z2825,Z2825⟩,⟨Z3873,(R Z7433 u80 80),Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3878,(R (R Z7442 u80 80) u116 116),(R u1 Z7 1)⟩,⟨Z1044,(R Z5071 u84 84),Z1044,Z1044⟩,⟨(R u71 Z2018 71),Z5599,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2850 u63 63),(R Z6824 u104 104),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4366 u63 63) u91 91) u127 127),(R (R Z7692 u28 28) u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1231 u84 84),(R Z5163 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2225,Z5708,Z2225,Z2225⟩,⟨(R (R Z3094 u28 28) u64 64),Z6909,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z440,Z4684,(R Z7808 u104 104),Z440⟩,⟨(R u65 Z1692 65),Z5270,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z5811 u117 117),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3446,(R Z7058 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z705,Z4979,Z705,Z705⟩,⟨Z1823,(R Z5479 u91 91),Z1823,Z1823⟩,⟨Z2635,Z6724,Z2635,Z2635⟩,⟨Z3696,Z7223,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4104,(R (R Z7469 u80 80) u104 104),(R u65 Z27 65)⟩,⟨(R u82 Z1108 82),(R (R Z5103 u84 84) u93 93),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2056,(R (R Z5624 u63 63) u127 127),Z2056,Z2056⟩,⟨(R Z2899 u64 64),(R (R Z6846 u28 28) u116 116),(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z296,Z4448,(R Z7734 u28 28),Z296⟩,⟨(R Z1365 u28 28),(R (R (R Z5186 u63 63) u84 84) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u12 Z2246 12),(R (R Z5737 u63 63) u127 127),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u62 Z3191 62),(R Z6939 u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z532,Z4722,(R Z7851 u116 116),Z532⟩,⟨Z1736,(R (R Z5302 u63 63) u127 127),Z1736,Z1736⟩,⟨(R u109 Z2429 109),(R (R Z5852 u63 63) u127 127),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3522,(R (R Z7080 u80 80) u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z751 71),Z4999,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1839,(R Z5506 u91 91),Z1839,Z1839⟩,⟨Z2668,Z6745,Z2668,Z2668⟩,⟨Z3758,(R Z7260 u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4176 u84 84) u117 117),Z7585,(R u82 (R u65 Z64 65) 82)⟩,⟨(R u7 Z1148 7),(R Z5124 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2151,Z5658,Z2151,Z2151⟩,⟨(R u57 Z2939 57),Z6865,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4492,(R Z7753 u28 28),(R u71 Z331 71)⟩,⟨Z1553,(R Z5222 u93 93),Z1553,Z1553⟩,⟨Z2271,Z5755,Z2271,Z2271⟩,⟨Z3319,Z6985,Z3319,Z3319⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z4916 u84 84),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1758,(R (R Z5429 u91 91) u93 93),Z1758,Z1758⟩,⟨(R (R Z2502 u80 80) u104 104),(R Z5869 u117 117),(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨Z3594,(R (R Z7135 u28 28) u116 116),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5020 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1924,(R (R Z5538 u93 93) u117 117),Z1924,Z1924⟩,⟨Z2684,(R Z6764 u80 80),Z2684,Z2684⟩,⟨Z3801,(R (R Z7297 u28 28) u80 80),Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4252 u63 63) u127 127),(R Z7603 u116 116),Z141⟩,⟨Z1199,(R (R Z5144 u84 84) u117 117),Z1199,Z1199⟩,⟨(R Z2188 u122 122),(R (R Z5692 u63 63) u127 127),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6890,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4586 u63 63) u127 127),Z7775,(R u71 Z366 71)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5246 u63 63) u127 127),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u109 Z2334 109),(R Z5779 u117 117),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3376,(R Z7030 u104 104),Z3376,Z3376⟩⟩,⟨⟨Z657,(R Z4954 u91 91),Z657,Z657⟩,⟨Z1796,(R Z5457 u91 91),Z1796,Z1796⟩,⟨Z2563,Z6517,Z2563,Z2563⟩,⟨Z3644,(R Z7172 u116 116),Z3644,Z3644⟩⟩,⟨⟨Z943,(R (R Z5050 u63 63) u127 127),Z943,Z943⟩,⟨(R Z1973 u104 104),(R Z5570 u93 93),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u62 Z2787 62),(R Z6790 u80 80),(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3841,(R Z7378 u104 104),Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4052 u84 84),(R (R (R Z7448 u28 28) u80 80) u104 104),(R u1 Z15 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5090 u84 84) u91 91),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u71 Z2023 71),(R Z5604 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6829 u28 28),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z263,(R Z4376 u93 93),(R Z7696 u28 28),Z263⟩,⟨(R u57 Z1248 57),(R (R Z5174 u84 84) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2234,(R Z5713 u117 117),Z2234,Z2234⟩,⟨Z3116,Z6920,Z3116,Z3116⟩⟩,⟨⟨Z473,(R (R Z4691 u63 63) u127 127),Z7822,Z473⟩,⟨(R u65 Z1700 65),(R (R Z5276 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2388 126),(R (R Z5816 u63 63) u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3456,Z7064,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z714 7),Z4984,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1827,(R (R Z5490 u91 91) u117 117),Z1827,Z1827⟩,⟨Z2655,(R Z6729 u116 116),Z2655,Z2655⟩,⟨Z3712,Z7237,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4118 u63 63) u127 127),(R (R (R Z7481 u80 80) u104 104) u116 116),(R u65 Z31 65)⟩,⟨(R u82 Z1115 82),(R (R Z5110 u84 84) u93 93),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u121 Z2112 121),(R (R Z5637 u63 63) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2904 u64 64),Z6850,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4460,(R Z7738 u28 28),(R u71 Z318 71)⟩,⟨Z1458,(R Z5190 u84 84),Z1458,Z1458⟩,⟨(R u12 Z2252 12),Z5741,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u126 Z3201 126),(R Z6945 u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R (R Z4728 u63 63) u127 127),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨Z1743,(R Z5307 u117 117),Z1743,Z1743⟩,⟨(R Z2452 u127 127),(R (R Z5856 u63 63) u127 127),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3531,Z7098,Z3531,Z3531⟩⟩,⟨⟨(R u12 Z771 12),Z5005,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1859,(R Z5515 u93 93),Z1859,Z1859⟩,⟨Z2672,Z6751,Z2672,Z2672⟩,⟨Z3763,Z7266,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4184 u84 84),(R Z7590 u28 28),(R u65 Z68 65)⟩,⟨(R u71 Z1165 71),(R Z5128 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2162,Z5663,Z2162,Z2162⟩,⟨(R u57 Z2943 57),Z6871,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4510 u63 63) u127 127),(R (R Z7760 u28 28) u104 104),(R u7 Z335 7)⟩,⟨(R Z1578 u63 63),(R Z5232 u93 93),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2279,(R (R Z5760 u63 63) u127 127),Z2279,Z2279⟩,⟨Z3328,(R Z6992 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z620,(R Z4922 u91 91),Z620,Z620⟩,⟨Z1762,(R Z5436 u91 91),Z1762,Z1762⟩,⟨(R (R Z2506 u80 80) u104 104),Z5959,(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,⟨Z3613,Z7141,Z3613,Z3613⟩⟩,⟨⟨(R u82 Z897 82),Z5027,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1937,(R Z5546 u93 93),Z1937,Z1937⟩,⟨Z2691,Z6773,Z2691,Z2691⟩,⟨Z3818,(R Z7322 u28 28),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4328 u91 91),Z7622,(R (R Z188 u76 76) u84 84)⟩,⟨Z1205,(R Z5148 u84 84),Z1205,Z1205⟩,⟨Z2198,Z5696,Z2198,Z2198⟩,⟨(R u57 Z3021 57),Z6894,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4600,(R Z7787 u104 104),(R u1 Z392 1)⟩,⟨Z1650,(R Z5254 u117 117),Z1650,Z1650⟩,⟨(R (R u109 Z2344 109) u125 125),(R (R (R Z5785 u63 63) u117 117) u127 127),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3384,(R Z7038 u80 80),Z3384,Z3384⟩⟩,⟨⟨Z666,(R Z4960 u91 91),Z666,Z666⟩,⟨Z1805,(R (R (R Z5463 u63 63) u91 91) u127 127),Z1805,Z1805⟩,⟨(R Z2585 u18 18),(R Z6557 u28 28),(R Z2585 u18 18),(R Z2585 u18 18)⟩,⟨Z3651,(R Z7189 u80 80),Z3651,Z3651⟩⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R (R Z5055 u63 63) u127 127),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1977,(R (R (R Z5580 u63 63) u93 93) u127 127),Z1977,Z1977⟩,⟨(R u126 Z2809 126),Z6809,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3860,(R Z7412 u80 80),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4072,(R Z7453 u80 80),(R u65 Z19 65)⟩,⟨(R Z1097 u18 18),(R (R Z5095 u84 84) u91 91),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨Z2042,Z5610,Z2042,Z2042⟩,⟨(R (R Z2877 u117 117) u127 127),Z6836,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z269,(R (R Z4408 u93 93) u117 117),(R Z7703 u116 116),Z269⟩,⟨(R u90 Z1317 90),(R Z5178 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2238,Z5719,Z2238,Z2238⟩,⟨(R (R Z3121 u116 116) u122 122),Z6924,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u90 Z485 90),Z4704,(R Z7828 u116 116),(R u90 Z485 90)⟩,⟨Z1706,(R (R Z5284 u63 63) u127 127),Z1706,Z1706⟩,⟨(R u126 Z2394 126),(R Z5843 u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3498,(R Z7071 u80 80),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z722 7),Z4989,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1831,(R Z5494 u91 91),Z1831,Z1831⟩,⟨Z2659,Z6735,Z2659,Z2659⟩,⟨Z3718,(R Z7246 u116 116),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4123 u84 84),(R (R Z7488 u80 80) u116 116),(R u1 Z36 1)⟩,⟨Z1129,(R (R (R (R Z5114 u63 63) u84 84) u93 93) u127 127),Z1129,Z1129⟩,⟨(R u121 (R u109 Z2121 109) 121),(R (R Z5646 u63 63) u127 127),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R Z2926 u116 116),(R Z6854 u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4468 u63 63) u127 127),(R (R Z7743 u28 28) u104 104),(R u71 Z322 71)⟩,⟨Z1471,(R Z5209 u91 91),Z1471,Z1471⟩,⟨(R u12 Z2257 12),(R (R Z5746 u63 63) u127 127),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u126 Z3301 126),Z6965,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4904 u84 84),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1750,(R (R Z5311 u63 63) u127 127),Z1750,Z1750⟩,⟨Z2461,Z5860,Z2461,Z2461⟩,⟨Z3550,(R Z7105 u116 116),Z3550,Z3550⟩⟩,⟨⟨Z811,(R (R Z5011 u63 63) u127 127),Z811,Z811⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R (R Z5520 u63 63) u93 93) u127 127),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2676,Z6755,Z2676,Z2676⟩,⟨Z3778,(R Z7278 u104 104),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4200 u93 93),(R Z7594 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5133 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2173,Z5670,Z2173,Z2173⟩,⟨(R u121 Z2955 121),(R Z6879 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4540 u117 117),(R (R Z7764 u28 28) u116 116),(R u7 Z339 7)⟩,⟨(R (R (R Z1602 u91 91) u93 93) u127 127),Z5236,(R (R (R Z1602 u91 91) u93 93) u127 127),(R (R (R Z1602 u91 91) u93 93) u127 127)⟩,⟨Z2289,Z5771,Z2289,Z2289⟩,⟨Z3339,(R Z6997 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u109 Z629 109),Z4928,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1773,(R Z5445 u91 91),Z1773,Z1773⟩,⟨(R u57 Z2518 57),Z6103,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3617,(R Z7153 u104 104),Z3617,Z3617⟩⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R Z5038 u117 117),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1955,(R (R (R Z5550 u63 63) u93 93) u127 127),Z1955,Z1955⟩,⟨Z2744,(R Z6781 u80 80),Z2744,Z2744⟩,⟨Z3826,(R Z7338 u104 104),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4344 u91 91),(R Z7632 u116 116),(R (R Z193 u76 76) u84 84)⟩,⟨Z1212,(R (R Z5153 u84 84) u117 117),Z1212,Z1212⟩,⟨Z2216,Z5700,Z2216,Z2216⟩,⟨(R u57 Z3034 57),Z6898,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4618 u63 63) u127 127),Z7791,(R u65 Z421 65)⟩,⟨(R (R Z1656 u80 80) u94 94),Z5261,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2348,Z5796,Z2348,Z2348⟩,⟨Z3390,Z7044,Z3390,Z3390⟩⟩,⟨⟨Z678,(R Z4966 u93 93),Z678,Z678⟩,⟨Z1815,(R Z5468 u91 91),Z1815,Z1815⟩,⟨(R u82 Z2605 82),Z6714,(R u82 Z2605 82),(R u82 Z2605 82)⟩,⟨Z3670,(R (R Z7197 u80 80) u104 104),Z3670,Z3670⟩⟩,⟨⟨Z980,(R Z5060 u84 84),Z980,Z980⟩,⟨(R u7 Z1987 7),Z5587,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2816 126),Z6814,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3864,(R Z7420 u80 80),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4088,(R Z7458 u80 80),(R u65 Z23 65)⟩,⟨(R Z1101 u18 18),(R (R Z5099 u84 84) u91 91),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2052,Z5618,Z2052,Z2052⟩,⟨Z2888,(R Z6841 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z290,(R (R (R Z4418 u63 63) u93 93) u127 127),(R Z7728 u116 116),Z290⟩,⟨Z1358,(R (R (R Z5182 u63 63) u84 84) u127 127),Z1358,Z1358⟩,⟨Z2242,Z5733,Z2242,Z2242⟩,⟨(R u62 Z3181 62),(R Z6933 u80 80),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u12 Z496 12),(R Z4712 u117 117),(R (R Z7844 u104 104) u116 116),(R u12 Z496 12)⟩,⟨Z1726,(R (R Z5297 u63 63) u127 127),Z1726,Z1726⟩,⟨(R (R Z2425 u45 45) u63 63),(R Z5847 u117 117),(R (R Z2425 u45 45) u63 63),(R (R Z2425 u45 45) u63 63)⟩,⟨Z3505,(R Z7076 u80 80),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z745 71),Z4993,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1835,(R Z5500 u91 91),Z1835,Z1835⟩,⟨(R Z2663 u116 116),Z6741,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3753,(R (R Z7252 u28 28) u104 104),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4140 u84 84),(R Z7578 u28 28),(R u1 Z42 1)⟩,⟨(R u7 Z1139 7),(R Z5118 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z5652 u63 63) u127 127),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R (R Z2930 u104 104) u116 116),(R Z6858 u104 104),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z327 71),Z4475,(R (R Z7749 u28 28) u104 104),(R u71 Z327 71)⟩,⟨(R u62 Z1510 62),(R (R Z5218 u91 91) u117 117),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u12 Z2261 12),Z5750,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u126 Z3305 126),Z6975,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u12 Z559 12),(R Z4909 u84 84),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1754,(R (R Z5424 u91 91) u93 93),Z1754,Z1754⟩,⟨(R Z2477 u64 64),(R (R (R Z5865 u63 63) u117 117) u127 127),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3579,(R Z7126 u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),Z5016,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R Z1897 u45 45),(R (R (R Z5531 u63 63) u93 93) u127 127),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2680,Z6760,Z2680,Z2680⟩,⟨Z3784,Z7289,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4232,Z7598,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1182,(R Z5138 u84 84),Z1182,Z1182⟩,⟨(R Z2183 u122 122),Z5678,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z2962 121),Z6885,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4566,Z7769,(R u7 Z343 7)⟩,⟨Z1606,Z5241,Z1606,Z1606⟩,⟨(R Z2293 u76 76),(R Z5775 u117 117),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3357,Z7003,Z3357,Z3357⟩⟩,⟨⟨Z652,Z4934,Z652,Z652⟩,⟨Z1791,(R Z5452 u91 91),Z1791,Z1791⟩,⟨(R u121 Z2547 121),Z6245,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3632,(R Z7163 u104 104),Z3632,Z3632⟩⟩,⟨⟨Z926,Z5044,Z926,Z926⟩,⟨Z1968,(R Z5566 u93 93),Z1968,Z1968⟩,⟨(R u62 Z2780 62),(R Z6785 u80 80),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3830,(R (R Z7360 u28 28) u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4359 u91 91),(R Z7671 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1224,(R Z5158 u84 84),Z1224,Z1224⟩,⟨Z2221,(R (R (R Z5704 u63 63) u117 117) u127 127),Z2221,Z2221⟩,⟨(R (R Z3069 u91 91) u127 127),(R Z6902 u80 80),(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4670 u63 63) u127 127),(R Z7796 u116 116),(R u65 Z428 65)⟩,⟨(R u1 Z1666 1),Z5265,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2365 62),Z5804,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3433,Z7050,Z3433,Z3433⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z4975 u93 93) u117 117),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1819,(R (R (R Z5472 u63 63) u91 91) u127 127),Z1819,Z1819⟩,⟨Z2620,Z6719,Z2620,Z2620⟩,⟨Z3689,Z7216,Z3689,Z3689⟩⟩,⟨⟨(R (R Z996 u18 18) u28 28),(R Z5066 u84 84),(R (R Z996 u18 18) u28 28),(R (R Z996 u18 18) u28 28)⟩,⟨(R u7 Z1995 7),Z5592,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2826,Z6820,Z2826,Z2826⟩,⟨Z3874,(R (R Z7434 u28 28) u80 80),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3879,(R Z7443 u80 80),(R u1 Z12 1)⟩,⟨(R Z1072 u117 117),(R (R (R Z5072 u63 63) u84 84) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2019 71),Z5601,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2857,Z6825,Z2857,Z2857⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4367 u63 63) u91 91) u127 127),(R Z7693 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1233 u84 84),(R (R (R Z5164 u63 63) u84 84) u127 127),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2226,Z5710,Z2226,Z2226⟩,⟨(R (R Z3097 u28 28) u64 64),Z6911,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z453 12),Z4686,(R (R Z7810 u104 104) u116 116),(R u12 Z453 12)⟩,⟨(R u65 Z1694 65),(R Z5273 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 (R u109 Z2382 109) 126),(R (R (R Z5813 u63 63) u117 117) u127 127),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3447,Z7059,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z707 7),Z4980,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1824,(R (R (R Z5480 u63 63) u91 91) u127 127),Z1824,Z1824⟩,⟨Z2637,Z6725,Z2637,Z2637⟩,⟨Z3707,Z7224,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4108 u117 117),(R (R Z7472 u80 80) u116 116),(R u65 Z28 65)⟩,⟨(R u82 Z1109 82),(R (R Z5105 u84 84) u93 93),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2083,Z5632,Z2083,Z2083⟩,⟨(R Z2900 u64 64),(R Z6847 u28 28),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z297,Z4452,(R Z7735 u28 28),Z297⟩,⟨(R Z1366 u28 28),(R (R Z5187 u84 84) u117 117),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2248,Z5738,Z2248,Z2248⟩,⟨(R u62 Z3192 62),(R Z6940 u80 80),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4724,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1739,(R Z5303 u117 117),Z1739,Z1739⟩,⟨Z2432,(R Z5853 u117 117),Z2432,Z2432⟩,⟨Z3524,(R Z7081 u80 80),Z3524,Z3524⟩⟩,⟨⟨(R Z754 u80 80),Z5000,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1846,(R (R (R Z5507 u63 63) u91 91) u127 127),Z1846,Z1846⟩,⟨Z2669,(R Z6746 u116 116),Z2669,Z2669⟩,⟨Z3759,Z7261,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4177 u84 84),Z7587,(R u65 Z65 65)⟩,⟨(R u71 Z1158 71),(R Z5125 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2157,(R Z5659 u117 117),Z2157,Z2157⟩,⟨(R u57 Z2940 57),(R Z6867 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4496,(R (R Z7754 u28 28) u104 104),(R u71 Z332 71)⟩,⟨Z1554,(R Z5229 u93 93),Z1554,Z1554⟩,⟨Z2273,(R Z5757 u117 117),Z2273,Z2273⟩,⟨Z3321,Z6986,Z3321,Z3321⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z4918 u84 84),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1759,(R (R (R (R Z5430 u63 63) u91 91) u93 93) u127 127),Z1759,Z1759⟩,⟨(R Z2503 u80 80),(R (R (R Z5870 u63 63) u117 117) u127 127),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3596,Z7137,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z854 65),Z5022,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1925,(R (R (R Z5541 u63 63) u93 93) u127 127),Z1925,Z1925⟩,⟨Z2685,Z6770,Z2685,Z2685⟩,⟨Z3803,(R Z7298 u80 80),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),(R (R Z4316 u91 91) u93 93),Z7604,(R u12 Z155 12)⟩,⟨Z1200,(R Z5145 u84 84),Z1200,Z1200⟩,⟨Z2189,Z5693,Z2189,Z2189⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6891 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z4587 u63 63) u127 127),Z7778,(R (R Z386 u80 80) u104 104)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5247,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u109 Z2336 109),Z5780,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3378,(R Z7032 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z663,(R Z4955 u91 91),Z663,Z663⟩,⟨Z1797,(R Z5458 u91 91),Z1797,Z1797⟩,⟨Z2572,Z6519,Z2572,Z2572⟩,⟨Z3645,(R Z7173 u80 80),Z3645,Z3645⟩⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R Z5051 u117 117),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R Z1974 u104 104),(R (R (R Z5571 u63 63) u93 93) u127 127),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u62 Z2789 62),(R (R Z6791 u80 80) u116 116),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3854,(R Z7383 u104 104),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4062 u91 91),(R (R Z7449 u28 28) u80 80),(R u1 Z16 1)⟩,⟨Z1076,(R (R Z5091 u84 84) u91 91),Z1076,Z1076⟩,⟨Z2035,Z5606,Z2035,Z2035⟩,⟨(R Z2874 u117 117),Z6830,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z265,(R Z4380 u93 93),(R Z7700 u104 104),Z265⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5175 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2235,Z5714,Z2235,Z2235⟩,⟨(R (R Z3118 u116 116) u122 122),Z6921,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4692 u63 63) u127 127),(R Z7823 u104 104),(R u90 Z476 90)⟩,⟨(R u65 Z1701 65),Z5278,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2390 126),(R Z5839 u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3470,Z7067,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z716 7),Z4985,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1828,(R Z5491 u91 91),Z1828,Z1828⟩,⟨Z2656,Z6731,Z2656,Z2656⟩,⟨Z3713,(R Z7238 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4119 u63 63) u127 127),(R (R Z7482 u80 80) u104 104),(R u65 Z32 65)⟩,⟨Z1118,(R (R (R Z5111 u84 84) u93 93) u117 117),Z1118,Z1118⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5640,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z2908,(R Z6851 u104 104),Z2908,Z2908⟩⟩,⟨⟨(R u71 Z319 71),Z4464,(R (R Z7739 u28 28) u116 116),(R u71 Z319 71)⟩,⟨Z1461,(R (R (R Z5191 u63 63) u84 84) u127 127),Z1461,Z1461⟩,⟨Z2253,(R (R Z5742 u63 63) u127 127),Z2253,Z2253⟩,⟨(R u126 Z3202 126),Z6960,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z4730 u63 63) u127 127),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1744,(R Z5308 u117 117),Z1744,Z1744⟩,⟨Z2454,(R Z5857 u117 117),Z2454,Z2454⟩,⟨Z3534,(R Z7102 u104 104),Z3534,Z3534⟩⟩,⟨⟨Z774,Z5006,Z774,Z774⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5516 u93 93),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2673,Z6752,Z2673,Z2673⟩,⟨Z3764,(R Z7267 u104 104),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R (R Z4186 u63 63) u84 84) u127 127),(R Z7591 u28 28),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u71 Z1167 71),(R Z5129 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2164,Z5665,Z2164,Z2164⟩,⟨(R u57 Z2945 57),(R Z6874 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4516,(R (R (R Z7761 u28 28) u104 104) u116 116),(R u7 Z336 7)⟩,⟨(R Z1579 u63 63),(R Z5233 u93 93),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2280,Z5768,Z2280,Z2280⟩,⟨Z3333,(R Z6993 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R Z621 u45 45),(R Z4923 u93 93),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1763,(R Z5440 u91 91),Z1763,Z1763⟩,⟨Z2507,(R Z5971 u80 80),Z2507,Z2507⟩,⟨Z3614,(R Z7143 u116 116),Z3614,Z3614⟩⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R (R Z5028 u63 63) u127 127),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1945,(R (R Z5547 u93 93) u117 117),Z1945,Z1945⟩,⟨Z2735,(R Z6774 u104 104),Z2735,Z2735⟩,⟨Z3821,Z7323,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4330 u91 91),(R (R Z7625 u104 104) u116 116),(R Z189 u76 76)⟩,⟨Z1206,(R Z5150 u84 84),Z1206,Z1206⟩,⟨Z2207,(R (R Z5697 u63 63) u127 127),Z2207,Z2207⟩,⟨(R u57 Z3022 57),Z6895,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4602,(R Z7788 u104 104),(R u1 Z398 1)⟩,⟨(R (R Z1653 u80 80) u94 94),Z5255,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R (R u109 Z2345 109) u125 125),Z5786,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3385,Z7040,Z3385,Z3385⟩⟩,⟨⟨Z667,(R Z4963 u91 91),Z667,Z667⟩,⟨Z1808,(R Z5464 u91 91),Z1808,Z1808⟩,⟨(R Z2586 u18 18),(R Z6559 u28 28),(R Z2586 u18 18),(R Z2586 u18 18)⟩,⟨Z3653,(R Z7191 u80 80),Z3653,Z3653⟩⟩,⟨⟨(R Z969 u91 91),(R (R Z5056 u63 63) u127 127),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1981 7),(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2812 126),Z6811,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3861,(R (R Z7413 u28 28) u80 80),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4074,(R Z7455 u80 80),(R u65 Z20 65)⟩,⟨(R Z1098 u18 18),(R (R Z5096 u84 84) u91 91),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2044,(R Z5613 u117 117),Z2044,Z2044⟩,⟨Z2878,(R Z6837 u116 116),Z2878,Z2878⟩⟩,⟨⟨Z270,(R Z4411 u93 93),Z7704,Z270⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R Z5179 u84 84) u117 117),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2239,Z5723,Z2239,Z2239⟩,⟨(R (R Z3123 u116 116) u122 122),Z6925,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4706 u63 63) u127 127),(R Z7832 u116 116),(R u90 Z486 90)⟩,⟨Z1712,(R Z5294 u117 117),Z1712,Z1712⟩,⟨Z2401,Z5844,Z2401,Z2401⟩,⟨Z3500,(R (R Z7072 u28 28) u80 80),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4990 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1832,(R (R Z5495 u91 91) u117 117),Z1832,Z1832⟩,⟨(R Z2660 u116 116),Z6737,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3722,(R Z7248 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4124 u84 84),(R Z7568 u28 28),(R u1 Z37 1)⟩,⟨(R u7 Z1132 7),(R Z5115 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2123 121),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z2927 u104 104) u116 116),Z6855,(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z324 71),Z4471,(R Z7745 u28 28),(R u71 Z324 71)⟩,⟨Z1472,(R Z5210 u91 91),Z1472,Z1472⟩,⟨(R u12 Z2258 12),(R Z5747 u117 117),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u126 Z3302 126),(R Z6969 u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z4906 u84 84) u91 91),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1751,(R (R Z5312 u63 63) u127 127),Z1751,Z1751⟩,⟨Z2463,(R (R Z5861 u63 63) u127 127),Z2463,Z2463⟩,⟨Z3572,(R Z7108 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u1 Z823 1),Z5012,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,(R Z5523 u93 93),Z1871,Z1871⟩,⟨Z2677,Z6757,Z2677,Z2677⟩,⟨Z3780,(R Z7283 u104 104),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4204,(R (R Z7595 u28 28) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1174 71),(R Z5135 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2175,(R (R Z5671 u63 63) u127 127),Z2175,Z2175⟩,⟨(R u121 Z2956 121),(R Z6881 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4550 u63 63) u127 127),(R Z7765 u28 28),(R u7 Z340 7)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5237,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2290 u76 76),Z5772,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3341,(R Z6998 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u109 Z632 109),Z4930,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1787,(R Z5447 u91 91),Z1787,Z1787⟩,⟨(R u121 Z2535 121),Z6107,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3618,Z7154,Z3618,Z3618⟩⟩,⟨⟨(R (R u82 Z913 82) u84 84),Z5039,(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1956,(R Z5552 u93 93),Z1956,Z1956⟩,⟨Z2772,(R Z6782 u80 80),Z2772,Z2772⟩,⟨Z3827,(R Z7348 u104 104),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z194,(R Z4348 u91 91),(R (R Z7647 u28 28) u104 104),Z194⟩,⟨Z1217,(R Z5154 u84 84),Z1217,Z1217⟩,⟨Z2217,(R (R Z5701 u63 63) u127 127),Z2217,Z2217⟩,⟨(R u121 Z3046 121),(R Z6899 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4619 u63 63) u127 127),(R Z7792 u116 116),(R u65 Z422 65)⟩,⟨(R (R Z1658 u80 80) u94 94),Z5262,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u62 Z2360 62),Z5800,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3415,Z7046,Z3415,Z3415⟩⟩,⟨⟨Z683,(R Z4967 u93 93),Z683,Z683⟩,⟨Z1816,(R (R Z5469 u91 91) u117 117),Z1816,Z1816⟩,⟨(R (R Z2607 u116 116) u122 122),Z6715,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3671,(R Z7198 u80 80),Z3671,Z3671⟩⟩,⟨⟨Z989,(R Z5061 u84 84),Z989,Z989⟩,⟨(R u7 Z1990 7),Z5588,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2818 126),Z6815,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3866,(R (R Z7421 u80 80) u116 116),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4096,(R (R Z7459 u80 80) u116 116),(R u65 Z24 65)⟩,⟨(R Z1102 u18 18),(R (R Z5100 u84 84) u91 91),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2053,Z5619,Z2053,Z2053⟩,⟨Z2890,(R (R Z6843 u28 28) u104 104),Z2890,Z2890⟩⟩,⟨⟨Z293,(R (R (R Z4419 u63 63) u93 93) u127 127),Z7729,Z293⟩,⟨(R Z1362 u28 28),(R (R Z5183 u84 84) u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2243,(R Z5734 u117 117),Z2243,Z2243⟩,⟨(R u62 Z3182 62),(R Z6934 u80 80),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4716 u117 117),(R Z7845 u104 104),(R u12 Z499 12)⟩,⟨Z1729,(R Z5299 u117 117),Z1729,Z1729⟩,⟨(R Z2426 u63 63),(R (R (R Z5849 u63 63) u117 117) u127 127),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3509,(R (R Z7077 u80 80) u104 104),Z3509,Z3509⟩⟩,⟨⟨(R u71 Z746 71),Z4995,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1836,(R (R (R Z5502 u63 63) u91 91) u127 127),Z1836,Z1836⟩,⟨(R Z2664 u116 116),Z6742,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3754,(R Z7253 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4154 u84 84),Z7579,(R u1 Z44 1)⟩,⟨(R u7 Z1141 7),(R Z5120 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2136,Z5653,Z2136,Z2136⟩,⟨(R u57 Z2935 57),Z6859,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4477,(R Z7750 u28 28),(R u71 Z328 71)⟩,⟨(R u62 Z1515 62),(R Z5219 u91 91),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u12 Z2262 12),(R (R Z5751 u63 63) u127 127),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u126 Z3306 126),Z6976,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u12 Z561 12),(R Z4910 u84 84),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1755,(R (R Z5425 u91 91) u93 93),Z1755,Z1755⟩,⟨(R Z2480 u64 64),Z5866,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3589,(R Z7128 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R Z5017 u117 117),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R u109 Z1899 109),(R Z5532 u93 93),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2681,Z6761,Z2681,Z2681⟩,⟨Z3789,(R Z7292 u116 116),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4244,Z7599,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1193,(R Z5139 u84 84),Z1193,Z1193⟩,⟨(R Z2185 u122 122),(R (R Z5679 u63 63) u127 127),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u121 Z2963 121),(R Z6886 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4568,(R Z7771 u104 104),(R u7 Z344 7)⟩,⟨Z1614,Z5242,Z1614,Z1614⟩,⟨(R Z2294 u76 76),Z5776,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3372,Z7005,Z3372,Z3372⟩⟩,⟨⟨Z653,Z4935,Z653,Z653⟩,⟨Z1792,(R (R (R Z5453 u63 63) u91 91) u127 127),Z1792,Z1792⟩,⟨(R u121 Z2548 121),(R Z6305 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3633,(R (R Z7165 u104 104) u116 116),Z3633,Z3633⟩⟩,⟨⟨Z938,(R (R Z5046 u63 63) u127 127),Z938,Z938⟩,⟨Z1969,(R Z5567 u93 93),Z1969,Z1969⟩,⟨(R u62 Z2781 62),(R Z6786 u80 80),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3833,Z7364,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4360 u91 91),(R Z7683 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1228,(R Z5159 u84 84),Z1228,Z1228⟩,⟨Z2222,Z5705,Z2222,Z2222⟩,⟨Z3071,Z6905,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4671 u63 63) u127 127),(R Z7798 u104 104),(R u65 Z430 65)⟩,⟨(R u1 Z1672 1),Z5266,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2367 62),(R (R Z5806 u63 63) u127 127),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3437,(R Z7051 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4976 u93 93),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1820,(R Z5474 u91 91),Z1820,Z1820⟩,⟨Z2623,Z6720,Z2623,Z2623⟩,⟨Z3690,(R Z7217 u28 28),Z3690,Z3690⟩⟩,⟨⟨Z1032,(R Z5067 u84 84),Z1032,Z1032⟩,⟨(R u7 Z1996 7),(R Z5594 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2828,Z6821,Z2828,Z2828⟩,⟨Z3875,(R Z7435 u80 80),Z3875,Z3875⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33253 ok33253)
