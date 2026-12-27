import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s35316 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506557) (lf 104464342564896) (lf 90117)) (node (lf 15369347237) (lf 9150449837458353291292) (lf 15369347237) (lf 15369347237)) (node (lf 100344827939109294114897932) (lf 126450951569462) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040902862) (lf 1130534358420930582) (lf 16040902862) (lf 16040902862))) (node (node (lf 81000834017446539126980612) (lf 9329000502) (lf 936856486981271620) (lf 81000834017446539126980612)) (node (lf 11745452199) (lf 868406) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 1008911876761583680) (lf 14295916739) (lf 14295916739)) (node (lf 1153058410315186360) (lf 16845766704) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 46730922074117) (lf 868376) (lf 46730922074117) (lf 46730922074117)) (node (lf 4362592311) (lf 16643981402) (lf 4362592311) (lf 4362592311)) (node (lf 123160269340878) (lf 9150621000632472748108) (lf 123160269340878) (lf 123160269340878)) (node (lf 3277079) (lf 114358336749576) (lf 3277079) (lf 3277079))) (node (node (lf 6375612447) (lf 1026943867054456856) (lf 6375612447) (lf 6375612447)) (node (lf 125908377247941) (lf 1026915280154820652) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805324288167) (lf 138000118751274) (lf 135805324288167) (lf 135805324288167)) (node (lf 3457357) (lf 104465953177620) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597579) (lf 136348770959384) (lf 7010555471708161441828) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 8265096193911231774748) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707854109071898132676) (lf 954873077803057210) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974965) (lf 1130496975696117792) (lf 974965) (lf 974965))) (node (node (lf 385035) (lf 105560230330379) (lf 8560226103384309628990) (lf 385035)) (node (lf 106114751766673) (lf 112163071557696) (lf 106114751766673) (lf 106114751766673)) (node (lf 1761367) (lf 954873079682203720) (lf 1761367) (lf 1761367)) (node (lf 7986864223) (lf 1130534361105285182) (lf 7986864223) (lf 7986864223))) (node (node (lf 14362534034) (lf 6040240152) (lf 14362534034) (lf 14362534034)) (node (lf 1441187619047702560) (lf 94561892745260) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 123709890896033) (lf 1026937270790029396) (lf 123709890896033) (lf 123709890896033)) (node (lf 3195173) (lf 8781343810401557757964) (lf 3195173) (lf 3195173))) (node (node (lf 14966841503) (lf 116558702215196) (lf 14966841503) (lf 14966841503)) (node (lf 15503909071) (lf 126450682773558) (lf 15503909071) (lf 15503909071)) (node (lf 66528037642313) (lf 1130507969201946632) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211615) (lf 87970996813846) (lf 3211615) (lf 3211615)))) (node (node (node (lf 13221568645) (lf 12886040640) (lf 127554489745446) (lf 13221568645)) (node (lf 26941055082509) (lf 9150593952646429409308) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040730831) (lf 1008922871206674490) (lf 16040730831) (lf 16040730831)) (node (lf 2056403) (lf 1130514568150859812) (lf 2056403) (lf 2056403))) (node (node (lf 1140957193) (lf 123154631311456) (lf 8781650089261079969866) (lf 1140957193)) (node (lf 34638307680295) (lf 126457259802696) (lf 34638307680295) (lf 34638307680295)) (node (lf 12765570287955625000986) (lf 1026930673317609544) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3285391) (lf 15972868206) (lf 3285391) (lf 3285391))) (node (node (lf 85232590831888008332066826) (lf 1026926274868150296) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1153027620231053472) (lf 7379562415175108132908) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15369789603) (lf 1117010363386036310) (lf 15369789603) (lf 15369789603)) (node (lf 3244337) (lf 8560081960708442816524) (lf 3244337) (lf 3244337))) (node (node (lf 106113677893777) (lf 8264916049926136627228) (lf 106113677893777) (lf 106113677893777)) (node (lf 14027399305) (lf 109957203165238) (lf 14027399305) (lf 14027399305)) (node (lf 13355938164705535475786) (lf 1130514566540247052) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3359083) (lf 122055857782806) (lf 3359083) (lf 3359083)))) (node (node (node (lf 109960827576452) (lf 94561892663303) (lf 855785096081817648) (lf 109960827576452)) (node (lf 1062946280693858444) (lf 123156845821996) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 101553901350691461298454544) (lf 126450951569466) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974903) (lf 138001058709546) (lf 974903) (lf 974903))) (node (node (lf 14026940553) (lf 1035913683047514136) (lf 14026940553) (lf 14026940553)) (node (lf 11584834534455804051482) (lf 126458065109076) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 15101304989) (lf 963882477960216652) (lf 15101304989) (lf 15101304989)) (node (lf 3195149) (lf 93467615510536) (lf 3195149) (lf 3195149))) (node (node (lf 33537319477269) (lf 112157702848536) (lf 33537319477269) (lf 33537319477269)) (node (lf 46734412161093) (lf 918828889500385324) (lf 46734412161093) (lf 46734412161093)) (node (lf 1062977070778040516) (lf 9150612004428334268512) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3350935) (lf 10066509844) (lf 3350935) (lf 3350935))) (node (node (lf 6644129827) (lf 900805692213379100) (lf 6644129827) (lf 6644129827)) (node (lf 99740291233317385788735498) (lf 1117009263874179126) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906676909) (lf 2056212) (lf 15906676909) (lf 15906676909)) (node (lf 3506547) (lf 107762474844186) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 548871) (lf 3408255) (lf 8560172043696106668064) (lf 548871)) (node (lf 1368103) (lf 8265042150715703230492) (lf 1368103) (lf 1368103)) (node (lf 114912724082829) (lf 900825483422728250) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407076245678) (lf 1130496975293464602) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 95118293049477) (lf 105562444922938) (lf 13960151120) (lf 95118293049477)) (node (lf 16040452263) (lf 13422362682) (lf 16040452263) (lf 16040452263)) (node (lf 963886882651390098) (lf 1035933474928508992) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 958525) (lf 138001461477438) (lf 958525) (lf 958525))) (node (node (lf 1237015) (lf 94561892663320) (lf 1237015) (lf 1237015)) (node (lf 4228309023) (lf 15033303136) (lf 4228309023) (lf 4228309023)) (node (lf 1008928926440472734) (lf 8265105231896812109908) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3162395) (lf 130851011411976) (lf 3162395) (lf 3162395))) (node (node (lf 4228112407) (lf 125351439925272) (lf 4228112407) (lf 4228112407)) (node (lf 8412670172896167502018) (lf 1035922479812231212) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577781927) (lf 138003608412254) (lf 16577781927) (lf 16577781927)) (node (lf 3424597) (lf 12751192084) (lf 3424597) (lf 3424597)))) (node (node (node (lf 873787397950750852) (lf 918820095219302428) (lf 8560145024297365651492) (lf 873787397950750852)) (node (lf 783720904639398026) (lf 9150539909450900865052) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8707854107422429315212) (lf 1026930672914726970) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974947) (lf 1130511269347491872) (lf 974947) (lf 974947))) (node (node (lf 1187979) (lf 1008918473160097803) (lf 7674755369545411149892) (lf 1187979)) (node (lf 864788446912544912) (lf 123158187999296) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14967038163) (lf 8412679177889687191624) (lf 14967038163) (lf 14967038163)) (node (lf 210014640652350) (lf 16845979722) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 13745439023113) (lf 105557411708952) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691389089) (lf 1008900880973873196) (lf 106115691389089) (lf 106115691389089)) (node (lf 1153045214564941984) (lf 1117009263874408532) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3227943) (lf 7010501415318493364236) (lf 3227943) (lf 3227943))) (node (node (lf 53328528777241) (lf 125354795368476) (lf 53328528777241) (lf 53328528777241)) (node (lf 126458200178888) (lf 900825483422728246) (lf 126458200178888) (lf 126458200178888)) (node (lf 136904835899593) (lf 1130525561388253192) (lf 136904835899593) (lf 136904835899593)) (node (lf 3408225) (lf 7010555464011580047382) (lf 3408225) (lf 3408225)))) (node (node (node (lf 882795696314450053) (lf 1138778) (lf 8560081977201117233194) (lf 882795696314450053)) (node (lf 90673421238059478307602444) (lf 1035913683719208988) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1827023) (lf 117655261069370) (lf 1827023) (lf 1827023)) (node (lf 1728691) (lf 1130534359360454692) (lf 1728691) (lf 1728691))) (node (node (lf 2214731785) (lf 7517061131) (lf 8560289163674697580624) (lf 2214731785)) (node (lf 11437512784544503578662) (lf 116561923440716) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510321755) (lf 1035937872975020104) (lf 6510321755) (lf 6510321755)) (node (lf 3416479) (lf 1130534363923857512) (lf 3416479) (lf 3416479))) (node (node (lf 711654513434574986) (lf 918844280247222296) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 6644342851) (lf 864785693569187884) (lf 6644342851) (lf 6644342851)) (node (lf 1876069) (lf 123152819290202) (lf 1876069) (lf 1876069)) (node (lf 3408183) (lf 12349177868) (lf 3408183) (lf 3408183))) (node (node (lf 864779649745649808) (lf 9150359765465805717532) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 128106595131529) (lf 954875276826345526) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941613) (lf 1130525561656688652) (lf 1941613) (lf 1941613)) (node (lf 3506539) (lf 6272613645666841002010) (lf 3506539) (lf 3506539)))) (node (node (node (lf 221195) (lf 94564040146955) (lf 104465416306736) (lf 221195)) (node (lf 4228259887) (lf 11543642156) (lf 4228259887) (lf 4228259887)) (node (lf 1008921229322191048) (lf 7527172407557188288576) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16712130791) (lf 1130517867088445482) (lf 16712130791) (lf 16712130791))) (node (node (lf 1204243) (lf 11543085080) (lf 1204243) (lf 1204243)) (node (lf 4362575931) (lf 14362034262) (lf 4362575931) (lf 4362575931)) (node (lf 1008927826794610844) (lf 112157300310092) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3162383) (lf 936849886690279432) (lf 3162383) (lf 3162383))) (node (node (lf 85837127663781805736280076) (lf 116555346771992) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 55531042021381) (lf 9150539918246993887276) (lf 55531042021381) (lf 55531042021381)) (node (lf 1062977070777794724) (lf 9150621013826612281444) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3506497) (lf 765696601867108372) (lf 3506497) (lf 3506497))) (node (node (lf 15235063971) (lf 1026906483658801180) (lf 15235063971) (lf 15235063971)) (node (lf 113263389532298) (lf 123151745499190) (lf 113263389532298) (lf 113263389532298)) (node (lf 62129856929895) (lf 1130491477466808342) (lf 62129856929895) (lf 62129856929895)) (node (lf 3424633) (lf 8560226083593100328986) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 548899) (lf 3539327) (lf 122056528871456) (lf 548899)) (node (lf 10847144912193109417990) (lf 9150485866255372320796) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 130305886871693) (lf 105559156588602) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856913457) (lf 1130511268944838682) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 6346382602072256233604) (lf 9328869434) (lf 15570763880) (lf 6346382602072256233604)) (node (lf 62125695688749) (lf 737338) (lf 62125695688749) (lf 62125695688749)) (node (lf 12544308434414017740820) (lf 8412634141893413404744) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1711431637323710524) (lf 138004682702958) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 47832446984211) (lf 1026915279751708696) (lf 47832446984211) (lf 47832446984211)) (node (lf 12886466718) (lf 15301738596) (lf 12886466718) (lf 12886466718)) (node (lf 53332690051105) (lf 9150548947436481200212) (lf 53332690051105) (lf 53332690051105)) (node (lf 3293467) (lf 9395404812) (lf 3293467) (lf 3293467))) (node (node (lf 10805829783) (lf 136347495776280) (lf 10805829783) (lf 10805829783)) (node (lf 8412670172896167501956) (lf 105557411708982) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66527500755045) (lf 1130485978969063432) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359063) (lf 14898937876) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2483101701) (lf 11543085063) (lf 130852890460196) (lf 2483101701)) (node (lf 1417261) (lf 1008892084881145884) (lf 1417261) (lf 1417261)) (node (lf 6376005711) (lf 954875276826345530) (lf 6376005711) (lf 6376005711)) (node (lf 811059) (lf 16845635616) (lf 811059) (lf 811059))) (node (node (lf 1302667) (lf 1008923970718318603) (lf 8191291225207982391364) (lf 1302667)) (node (lf 3959873587) (lf 12885819456) (lf 3959873587) (lf 3959873587)) (node (lf 16577650839) (lf 1026930672914874440) (lf 16577650839) (lf 16577650839)) (node (lf 17249018049) (lf 13959602256) (lf 17249018049) (lf 17249018049))) (node (node (lf 1261025489527685128) (lf 123151745237016) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 141300197744801) (lf 918828887084318764) (lf 141300197744801) (lf 141300197744801)) (node (lf 1859683) (lf 8412724221582542372950) (lf 1859683) (lf 1859683)) (node (lf 3195179) (lf 7453250294686092181516) (lf 3195179) (lf 3195179))) (node (node (lf 87045020344130017658339344) (lf 136349911810076) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 44535120437257) (lf 105559156588598) (lf 44535120437257) (lf 44535120437257)) (node (lf 136355080077512) (lf 1130485979237498892) (lf 136355080077512) (lf 136355080077512)) (node (lf 3375461) (lf 1044936278686892054) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1122313) (lf 1138794) (lf 104465013653546) (lf 1122313)) (node (lf 130303739125901) (lf 11543167020) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535523156041) (lf 7516930106) (lf 44535523156041) (lf 44535523156041)) (node (lf 958549) (lf 1130507971215212582) (lf 958549) (lf 958549))) (node (node (lf 5436088337) (lf 85765531074584) (lf 5436088337) (lf 5436088337)) (node (lf 34638710399027) (lf 125358016593996) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510321749) (lf 1117002666804641864) (lf 6510321749) (lf 6510321749)) (node (lf 3547567) (lf 5903651732698609958920) (lf 3547567) (lf 3547567))) (node (node (lf 86871821664394) (lf 1026930672914726936) (lf 86871821664394) (lf 86871821664394)) (node (lf 13624713411) (lf 8412616112101741101100) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304280612) (lf 125351842578522) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3359035) (lf 8560145011103226118156) (lf 3359035) (lf 3359035))) (node (node (lf 1008911880453062800) (lf 918820090991263772) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 58829174317131) (lf 1035940071326974006) (lf 58829174317131) (lf 58829174317131)) (node (lf 7315742765) (lf 137999446966292) (lf 7315742765) (lf 7315742765)) (node (lf 3441009) (lf 7010528444612839030810) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1269899) (lf 3892756491) (lf 114361021104176) (lf 1269899)) (node (lf 7449468971) (lf 13422362678) (lf 7449468971) (lf 7449468971)) (node (lf 1008921229322158224) (lf 954868681233039424) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2039929) (lf 1130534359763107882) (lf 2039929) (lf 2039929))) (node (node (lf 10403111059) (lf 13422362648) (lf 10403111059) (lf 10403111059)) (node (lf 4362575901) (lf 14362165334) (lf 4362575901) (lf 4362575901)) (node (lf 6510338139) (lf 1008918474234003532) (lf 6510338139) (lf 6510338139)) (node (lf 3293455) (lf 104462731952136) (lf 3293455) (lf 3293455))) (node (node (lf 120957017759898) (lf 1008923970718318616) (lf 120957017759898) (lf 120957017759898)) (node (lf 117111747289283) (lf 1008900880974168108) (lf 117111747289283) (lf 117111747289283)) (node (lf 65428391780391) (lf 126451354255462) (lf 65428391780391) (lf 65428391780391)) (node (lf 3490121) (lf 765699900402040852) (lf 3490121) (lf 3490121))) (node (node (lf 12013887651) (lf 7379562406379015110684) (lf 12013887651) (lf 12013887651)) (node (lf 51132727140427) (lf 7516930102) (lf 51132727140427) (lf 51132727140427)) (node (lf 7584211047) (lf 1130500273559961622) (lf 7584211047) (lf 7584211047)) (node (lf 3539321) (lf 96767761055776) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1335429) (lf 94560952975371) (lf 8781695102167609573408) (lf 1335429)) (node (lf 15436406946) (lf 918820093004709916) (lf 15436406946) (lf 15436406946)) (node (lf 121510062301325) (lf 105560230330426) (lf 121510062301325) (lf 121510062301325)) (node (lf 13577312605488510992464) (lf 1130525562596212762) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7527046286980775231620) (lf 7516667915) (lf 107764890763326) (lf 7527046286980775231620)) (node (lf 11216124826914795126800) (lf 868410) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14765695186) (lf 954873078205808712) (lf 14765695186) (lf 14765695186)) (node (lf 2105581) (lf 1130517868430622782) (lf 2105581) (lf 2105581))) (node (node (lf 84023517546408279848181766) (lf 3892756504) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1581121) (lf 136354877866086) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600452128) (lf 1117009263874228308) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3211553) (lf 7010456379322219577356) (lf 3211553) (lf 3211553))) (node (node (lf 12819095707) (lf 10469457948) (lf 12819095707) (lf 12819095707)) (node (lf 15503843529) (lf 117653516009526) (lf 15503843529) (lf 15503843529)) (node (lf 66527500755017) (lf 1130494775062216712) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391835) (lf 5903651740395191353366) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630683653) (lf 1138742) (lf 107763280150566) (lf 4630683653)) (node (lf 59926672416811) (lf 8412724189696705167388) (lf 59926672416811) (lf 59926672416811)) (node (lf 7449862223) (lf 112157300195386) (lf 7449862223) (lf 7449862223)) (node (lf 2023651) (lf 1130494776941264932) (lf 2023651) (lf 2023651))) (node (node (lf 1695903) (lf 9329000538) (lf 130855037943876) (lf 1695903)) (node (lf 12349489316) (lf 117661166649416) (lf 12349489316) (lf 12349489316)) (node (lf 52232909905947) (lf 8412724213885960978504) (lf 52232909905947) (lf 52232909905947)) (node (lf 3219847) (lf 1130534362313244752) (lf 3219847) (lf 3219847))) (node (node (lf 50031738724379) (lf 136347495383064) (lf 50031738724379) (lf 50031738724379)) (node (lf 141300197630113) (lf 1026915279751823404) (lf 141300197630113) (lf 141300197630113)) (node (lf 6778806307) (lf 9150611998930776129622) (lf 6778806307) (lf 6778806307)) (node (lf 3375405) (lf 8781415867995595816972) (lf 3375405) (lf 3375405))) (node (node (lf 87046201075363972785569808) (lf 7379472334386467536924) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 14027399365) (lf 105560230330422) (lf 14027399365) (lf 14027399365)) (node (lf 61030076801099) (lf 1130494775330652172) (lf 61030076801099) (lf 61030076801099)) (node (lf 3506533) (lf 107762206408726) (lf 3506533) (lf 3506533)))) (node (node (node (lf 9740205138888510980100) (lf 16643981319) (lf 114360618450986) (lf 9740205138888510980100)) (node (lf 792728653582860428) (lf 112161729380396) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62128917192781) (lf 1117015860944044090) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147479) (lf 1130525563401519142) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879456909) (lf 918820090991050776) (lf 11879456909) (lf 11879456909)) (node (lf 34638576115739) (lf 117661971955796) (lf 34638576115739) (lf 34638576115739)) (node (lf 6241820701) (lf 954875278302806092) (lf 6241820701) (lf 6241820701)) (node (lf 3227913) (lf 8559982879317617229832) (lf 3227913) (lf 3227913))) (node (node (lf 33537319477275) (lf 954875276826345496) (lf 33537319477275) (lf 33537319477275)) (node (lf 1728707) (lf 7822338316140471222316) (lf 1728707) (lf 1728707)) (node (lf 130307766132933) (lf 7517061210) (lf 130307766132933) (lf 130307766132933)) (node (lf 3506491) (lf 127552744914956) (lf 3506491) (lf 3506491))) (node (node (lf 2886000675) (lf 85769020948508) (lf 2886000675) (lf 2886000675)) (node (lf 58829979607107) (lf 1026937269984591926) (lf 58829979607107) (lf 58829979607107)) (node (lf 7315693645) (lf 138000520839188) (lf 7315693645) (lf 7315693645)) (node (lf 3539313) (lf 7453340374375221149722) (lf 3539313) (lf 3539313)))) (node (node (node (lf 24740152582149) (lf 112159514787894) (lf 12752191550) (lf 24740152582149)) (node (lf 11879702699) (lf 737334) (lf 11879702699) (lf 11879702699)) (node (lf 6107603027) (lf 105560230543424) (lf 6107603027) (lf 6107603027)) (node (lf 141303956299961) (lf 1130507971886301232) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 14161240211) (lf 737304) (lf 14161240211) (lf 14161240211)) (node (lf 35738356244527) (lf 15301640282) (lf 35738356244527) (lf 35738356244527)) (node (lf 6376087583) (lf 1026932872743518284) (lf 6376087583) (lf 6376087583)) (node (lf 3227925) (lf 8560172030501967134728) (lf 3227925) (lf 3227925))) (node (node (lf 1302559) (lf 1117010363385823256) (lf 1302559) (lf 1302559)) (node (lf 125907840344261) (lf 8412724198492798189612) (lf 125907840344261) (lf 125907840344261)) (node (lf 135805726957799) (lf 137998105485324) (lf 135805726957799) (lf 135805726957799)) (node (lf 3260747) (lf 792723697592205332) (lf 3260747) (lf 3260747))) (node (node (lf 11611185315) (lf 8412580074508629049372) (lf 11611185315) (lf 11611185315)) (node (lf 59928820162629) (lf 1117015860944044086) (lf 59928820162629) (lf 59928820162629)) (node (lf 61030076833871) (lf 1130517865746268182) (lf 61030076833871) (lf 61030076833871)) (node (lf 3391869) (lf 855785095008075808) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 155653) (lf 3539325) (lf 8191210140623480274976) (lf 155653)) (node (lf 125905692565637) (lf 7527172387765978988572) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912724082885) (lf 126451354222646) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040902830) (lf 1130491477735243802) (lf 16040902830) (lf 16040902830))) (node (node (lf 95117487743109) (lf 7516635147) (lf 13154844740) (lf 95117487743109)) (node (lf 12819226795) (lf 917558) (lf 12819226795) (lf 12819226795)) (node (lf 14295916691) (lf 1008911877164236864) (lf 14295916691) (lf 14295916691)) (node (lf 140754200477880) (lf 1130525564072607792) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10182728842672787832836) (lf 917528) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 34638576148527) (lf 125359358771296) (lf 34638576148527) (lf 34638576148527)) (node (lf 1008928926440472734) (lf 112157703094348) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3293463) (lf 8191291192222633558024) (lf 3293463) (lf 3293463))) (node (node (lf 2080595991) (lf 1035951066443415576) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289221) (lf 1026915280557473836) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257831) (lf 138000521404464) (lf 15638257831) (lf 15638257831)) (node (lf 3178833) (lf 1507348) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1335443) (lf 10469212171) (lf 96768029491236) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 8412670146501176623132) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8117504253868195217548) (lf 963880277192015930) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958563) (lf 1130500274231050272) (lf 958563) (lf 958563))) (node (node (lf 647199) (lf 105560632983563) (lf 122058542137406) (lf 647199)) (node (lf 864788446912544912) (lf 116561118134336) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1540295950055694418) (lf 9150539933640156676168) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 7986864191) (lf 1130514570298343492) (lf 7986864191) (lf 7986864191))) (node (node (lf 14362591383) (lf 125351036895256) (lf 14362591383) (lf 14362591383)) (node (lf 1441187619047604256) (lf 864785690750533676) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 141302345375905) (lf 9150611997831264501844) (lf 141302345375905) (lf 141302345375905)) (node (lf 3227941) (lf 6272613637970259607564) (lf 3227941) (lf 3227941))) (node (node (lf 8191210140627843104918) (lf 117658213859356) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117661570236610) (lf 7114014774) (lf 117661570236610) (lf 117661570236610)) (node (lf 136904835916005) (lf 1130514566271811592) (lf 136904835916005) (lf 136904835916005)) (node (lf 3277151) (lf 828755799991205910) (lf 3277151) (lf 3277151)))) (node (node (node (lf 11074117765) (lf 14362001415) (lf 130853024677926) (lf 11074117765)) (node (lf 59926672416805) (lf 1026906484061798428) (lf 59926672416805) (lf 59926672416805)) (node (lf 1695947) (lf 116555346772026) (lf 1695947) (lf 1695947)) (node (lf 2056371) (lf 1130517866685792292) (lf 2056371) (lf 2056371))) (node (node (lf 2214731789) (lf 123152819290123) (lf 122059750096976) (lf 2214731789)) (node (lf 34638307680279) (lf 13422641224) (lf 34638307680279) (lf 34638307680279)) (node (lf 12765570287955624935450) (lf 1026930673720262728) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3293443) (lf 16846274670) (lf 3293443) (lf 3293443))) (node (node (lf 85232590957989897477251082) (lf 1035933474257109016) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1153027619828400288) (lf 7527136367765052981292) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15504007363) (lf 1026943867054456922) (lf 15504007363) (lf 15504007363)) (node (lf 3260721) (lf 882806691430170636) (lf 3260721) (lf 3260721))) (node (node (lf 123705863938193) (lf 8412490002516081475612) (lf 123705863938193) (lf 123705863938193)) (node (lf 15638012041) (lf 1026930672914726966) (lf 15638012041) (lf 15638012041)) (node (lf 13355938164705535475754) (lf 1130517865075179532) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3391851) (lf 127553416003606) (lf 3391851) (lf 3391851)))) (node (node (node (lf 13422895236) (lf 94561892663307) (lf 12349472816) (lf 13422895236)) (node (lf 1433647) (lf 125355869110316) (lf 1433647) (lf 1433647)) (node (lf 123709085573321) (lf 126451354222650) (lf 123709085573321) (lf 123709085573321)) (node (lf 7986798679) (lf 1130507971483648042) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879587985) (lf 85769020735512) (lf 11879587985) (lf 11879587985)) (node (lf 11584834534455803985946) (lf 14227947604) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 14832804045) (lf 9150548943038434689100) (lf 14832804045) (lf 14832804045)) (node (lf 3244301) (lf 96766150443016) (lf 3244301) (lf 3244301))) (node (node (lf 51129505521685) (lf 1117004865827602456) (lf 51129505521685) (lf 51129505521685)) (node (lf 55530505183301) (lf 9150503889449974857772) (lf 55530505183301) (lf 55530505183301)) (node (lf 1062977070778040484) (lf 123152819372128) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3375425) (lf 999881586956746772) (lf 3375425) (lf 3375425))) (node (node (lf 11208532131) (lf 918820090991296540) (lf 11208532131) (lf 11208532131)) (node (lf 113813212455107) (lf 1008923970718318646) (lf 113813212455107) (lf 113813212455107)) (node (lf 15906480301) (lf 138003608223764) (lf 15906480301) (lf 15906480301)) (node (lf 3252619) (lf 8560172040397571784730) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286731) (lf 3441023) (lf 114359947362336) (lf 286731)) (node (lf 10846928735012479320070) (lf 8412616103305648078876) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 121509793849541) (lf 918839882200645690) (lf 121509793849541) (lf 121509793849541)) (node (lf 131407076245678) (lf 1130500273828397082) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 112710479093893) (lf 109960491499578) (lf 1044949475108126800) (lf 112710479093893)) (node (lf 16040583343) (lf 13690830906) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 105560633327680) (lf 1744981) (lf 1744981)) (node (lf 893021) (lf 138002266783818) (lf 893021) (lf 893021))) (node (node (lf 30238247673875) (lf 864785690750451736) (lf 30238247673875) (lf 30238247673875)) (node (lf 96111964126363120197550110) (lf 136354475212896) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122609909481630) (lf 8412679184486756958292) (lf 122609909481630) (lf 122609909481630)) (node (lf 3195163) (lf 8560289124092278980616) (lf 3195163) (lf 3195163))) (node (node (lf 6375596055) (lf 125351842578456) (lf 6375596055) (lf 6375596055)) (node (lf 7822338331541218279556) (lf 94565517049900) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9076870068535266394278) (lf 138004682154094) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473749) (lf 13153894420) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1089541) (lf 1026906486276390940) (lf 114360215797796) (lf 1089541)) (node (lf 95669055742090) (lf 963856089278496796) (lf 95669055742090) (lf 95669055742090)) (node (lf 8707854109071898083468) (lf 109958276907066) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974931) (lf 1130514567882424352) (lf 974931) (lf 974931))) (node (node (lf 1302673) (lf 112157300195339) (lf 111063828348996) (lf 1302673)) (node (lf 105564995960976) (lf 125357211287616) (lf 105564995960976) (lf 105564995960976)) (node (lf 14430134423) (lf 963880278936961096) (lf 14430134423) (lf 14430134423)) (node (lf 210014640521278) (lf 1130525565817438282) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 18143619768329) (lf 109955995090968) (lf 18143619768329) (lf 18143619768329)) (node (lf 141300197744825) (lf 1116987273641377836) (lf 141300197744825) (lf 141300197744825)) (node (lf 9445746397716005126304) (lf 1026938369496268886) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3260711) (lf 90169349013516) (lf 3260711) (lf 3260711))) (node (node (lf 53330676293661) (lf 126454307012636) (lf 53330676293661) (lf 53330676293661)) (node (lf 126458200178882) (lf 918839882200645686) (lf 126458200178882) (lf 126458200178882)) (node (lf 136355080093924) (lf 1130531058946473992) (lf 136355080093924) (lf 136355080093924)) (node (lf 3440993) (lf 96767089967126) (lf 3440993) (lf 3440993)))) (node (node (node (lf 73735) (lf 15033171975) (lf 12349423658) (lf 73735)) (node (lf 97318390292645) (lf 85769424027676) (lf 97318390292645) (lf 97318390292645)) (node (lf 1958095) (lf 1117010363385823290) (lf 1958095) (lf 1958095)) (node (lf 1126035161941164210) (lf 1130496976098770982) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 3288473609) (lf 136348770959466) (lf 127558247841886) (lf 3288473609)) (node (lf 11437512784544503578646) (lf 117661435084876) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6241869909) (lf 9150620998433449492552) (lf 6241869909) (lf 6241869909)) (node (lf 3449251) (lf 76974940848136) (lf 3449251) (lf 3449251))) (node (node (lf 711654513434574986) (lf 954873077803057176) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 5570650179) (lf 864785693971841068) (lf 5570650179) (lf 5570650179)) (node (lf 59930162520133) (lf 1117015860944044122) (lf 59930162520133) (lf 59930162520133)) (node (lf 3424567) (lf 999900281742016524) (lf 3424567) (lf 3424567))) (node (node (lf 1008894837821505680) (lf 85765799723036) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 128107132035209) (lf 112156226453558) (lf 128107132035209) (lf 128107132035209)) (node (lf 7584194667) (lf 1130534357749841932) (lf 7584194667) (lf 7584194667)) (node (lf 3285391) (lf 7010483408616565243930) (lf 3285391) (lf 3285391)))) (node (node (node (lf 352267) (lf 1008900880973791243) (lf 8191210149419573297200) (lf 352267)) (node (lf 7449485359) (lf 136350985551916) (lf 7449485359) (lf 7449485359)) (node (lf 8265082710607389065360) (lf 918839883140268096) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16712130775) (lf 16845717546) (lf 16712130775) (lf 16712130775))) (node (node (lf 1543675923) (lf 442392) (lf 1543675923) (lf 1543675923)) (node (lf 4094124077) (lf 123159664394326) (lf 4094124077) (lf 4094124077)) (node (lf 1826911) (lf 112157702963276) (lf 1826911) (lf 1826911)) (node (lf 3211535) (lf 12349145096) (lf 3211535) (lf 3211535))) (node (node (lf 88521223397517) (lf 116555749425176) (lf 88521223397517) (lf 88521223397517)) (node (lf 112713432342723) (lf 8412679162496524402732) (lf 112713432342723) (lf 112713432342723)) (node (lf 1892455) (lf 125351842627684) (lf 1892455) (lf 1892455)) (node (lf 3522881) (lf 855768595756695572) (lf 3522881) (lf 3522881))) (node (node (lf 11476983971) (lf 85769020981276) (lf 11476983971) (lf 11476983971)) (node (lf 113263322349706) (lf 125351037190198) (lf 113263322349706) (lf 113263322349706)) (node (lf 7584211051) (lf 1130493676490096662) (lf 7584211051) (lf 7584211051)) (node (lf 3449251) (lf 127553684439066) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 85771235328024) (lf 127554087092256) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 7822338307344378200092) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121510062301381) (lf 1008911876090232890) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129856716849) (lf 1130514567479771162) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7526974222789667537028) (lf 7114014727) (lf 15973417070) (lf 7526974222789667537028)) (node (lf 62126769446957) (lf 15033172026) (lf 62126769446957) (lf 62126769446957)) (node (lf 12544308438262509764628) (lf 918844282260521032) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2105595) (lf 1130511271360757822) (lf 2105595) (lf 2105595))) (node (node (lf 47832447049751) (lf 94565113888792) (lf 47832447049751) (lf 47832447049751)) (node (lf 105565935485086) (lf 136354743648356) (lf 105565935485086) (lf 105565935485086)) (node (lf 53332689952801) (lf 1008922871206723668) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375389) (lf 5682272791614206427148) (lf 3375389) (lf 3375389))) (node (node (lf 12819112095) (lf 136347495825432) (lf 12819112095) (lf 12819112095)) (node (lf 14430052547) (lf 109955995090998) (lf 14430052547) (lf 14430052547)) (node (lf 57731273498697) (lf 1130488177992351752) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424599) (lf 15570108436) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630585349) (lf 11543085067) (lf 7453250308979743342630) (lf 4630585349)) (node (lf 26941055131685) (lf 85769021243420) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449747535) (lf 963882476215304250) (lf 7449747535) (lf 7449747535)) (node (lf 679987) (lf 999887086058979360) (lf 679987) (lf 679987))) (node (node (lf 1433739) (lf 117657073172566) (lf 8560226106682844512324) (lf 1433739)) (node (lf 1466531) (lf 136352327729216) (lf 1466531) (lf 1466531)) (node (lf 1108007568553951382) (lf 109958277054536) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17248821441) (lf 16846028880) (lf 17248821441) (lf 17248821441))) (node (node (lf 1261025489527668744) (lf 125351036928024) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 106115288670369) (lf 963864884029112364) (lf 106115288670369) (lf 106115288670369)) (node (lf 6913040483) (lf 1008923971389489238) (lf 6913040483) (lf 6913040483)) (node (lf 3244331) (lf 93467883945996) (lf 3244331) (lf 3244331))) (node (node (lf 87046200935750735069642768) (lf 774704901438930972) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 57729259970569) (lf 1008911876090232886) (lf 57729259970569) (lf 57729259970569)) (node (lf 61030211084363) (lf 1130488178260787212) (lf 61030211084363) (lf 61030211084363)) (node (lf 3391845) (lf 1071957876451164182) (lf 3391845) (lf 3391845)))) (node (node (node (lf 40133852274697) (lf 917511) (lf 8191210146121038413866) (lf 40133852274697)) (node (lf 97318390243469) (lf 11543199788) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843434569) (lf 1026943867054456890) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023543) (lf 1130514568285077542) (lf 2023543) (lf 2023543))) (node (node (lf 5436219409) (lf 85765799510040) (lf 5436219409) (lf 5436219409)) (node (lf 34638710399019) (lf 13691076684) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510321741) (lf 7896161338824648720460) (lf 6510321741) (lf 6510321741)) (node (lf 3383707) (lf 7231817306008113594376) (lf 3383707) (lf 3383707))) (node (node (lf 1286173) (lf 109958276907032) (lf 1286173) (lf 1286173)) (node (lf 14161584323) (lf 900814490588217388) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076773038304034852) (lf 1117018059967332442) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3391803) (lf 107761535320076) (lf 3391803) (lf 3391803))) (node (node (lf 1335331) (lf 954848888547098652) (lf 1335331) (lf 1335331)) (node (lf 50032947060803) (lf 112157702848566) (lf 50032947060803) (lf 50032947060803)) (node (lf 7584194661) (lf 137999715434516) (lf 7584194661) (lf 7584194661)) (node (lf 3457393) (lf 93468823470106) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1400971) (lf 9328607286) (lf 122057602613296) (lf 1400971)) (node (lf 4228243495) (lf 13690830902) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229187940496) (lf 963875879414054976) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1693419988264583272) (lf 101166881873968) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12013723795) (lf 13690830872) (lf 12013723795) (lf 12013723795)) (node (lf 4094009373) (lf 14362214486) (lf 4094009373) (lf 4094009373)) (node (lf 6510338135) (lf 9150593979034708475980) (lf 6510338135) (lf 6510338135)) (node (lf 3326223) (lf 7453367386077380771848) (lf 3326223) (lf 3326223))) (node (node (lf 990879889489084556) (lf 1026938369496236056) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125907840311491) (lf 1026915279752085548) (lf 125907840311491) (lf 125907840311491)) (node (lf 13208400242012188368994) (lf 1117019159479009382) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3539273) (lf 855771894291628052) (lf 3539273) (lf 3539273))) (node (node (lf 15235113123) (lf 7896071240443822080028) (lf 15235113123) (lf 15235113123)) (node (lf 59928820162635) (lf 136347495645238) (lf 59928820162635) (lf 59928820162635)) (node (lf 62129856897103) (lf 138001058545686) (lf 62129856897103) (lf 62129856897103)) (node (lf 3187075) (lf 8191147090228696973344) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597573) (lf 3892510731) (lf 7010528450110397169700) (lf 1597573)) (node (lf 126455515504802) (lf 918820093407363100) (lf 126455515504802) (lf 126455515504802)) (node (lf 130306155323533) (lf 105560632983610) (lf 130306155323533) (lf 130306155323533)) (node (lf 13577312605488510992432) (lf 1130534358689366042) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 139275) (lf 136348770959418) (lf 8560172060188781084734) (lf 139275)) (node (lf 91882494649641645491191824) (lf 917562) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14295908548) (lf 8265096218100487585864) (lf 14295908548) (lf 14295908548)) (node (lf 2105565) (lf 16845881406) (lf 2105565) (lf 2105565))) (node (node (lf 84023517546408279781031942) (lf 105557411676184) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35738356260913) (lf 917610) (lf 35738356260913) (lf 35738356260913)) (node (lf 1585320401323032608) (lf 8412724220483030745172) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3244321) (lf 7453178237092054122508) (lf 3244321) (lf 3244321))) (node (node (lf 14966579355) (lf 105563585773596) (lf 14966579355) (lf 14966579355)) (node (lf 15503909065) (lf 6040272950) (lf 15503909065) (lf 15503909065)) (node (lf 66528037642341) (lf 1130496974085505032) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440987) (lf 6272586621870053474326) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630814725) (lf 475147) (lf 111061815083046) (lf 4630814725)) (node (lf 33538124898341) (lf 8486511165991677591580) (lf 33538124898341) (lf 33538124898341)) (node (lf 14027448523) (lf 112157702848570) (lf 14027448523) (lf 14027448523)) (node (lf 2023635) (lf 1130496975964553252) (lf 2023635) (lf 2023635))) (node (node (lf 1695919) (lf 7516930059) (lf 8560289157077627813956) (lf 1695919)) (node (lf 1507506) (lf 13422510152) (lf 1507506) (lf 1507506)) (node (lf 52232909840411) (lf 1008916275210747976) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227907) (lf 16846143582) (lf 3227907) (lf 3227907))) (node (node (lf 50031738740763) (lf 900825483422728216) (lf 50031738740763) (lf 50031738740763)) (node (lf 869299194036617376) (lf 94565114003500) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7181492323) (lf 9150621006130030886998) (lf 7181492323) (lf 7181492323)) (node (lf 3457325) (lf 7010555458514021908492) (lf 3457325) (lf 3457325))) (node (node (lf 106113677910173) (lf 7527046286976412385308) (lf 106113677910173) (lf 106113677910173)) (node (lf 15638012101) (lf 1116998268757737526) (lf 15638012101) (lf 15638012101)) (node (lf 61030076801067) (lf 1130496974353940492) (lf 61030076801067) (lf 61030076801067)) (node (lf 3408231) (lf 8560172038198548529174) (lf 3408231) (lf 3408231)))) (node (node (node (lf 9740205143287027277830) (lf 16643981323) (lf 122057199960106) (lf 9740205143287027277830)) (node (lf 1062946280693907620) (lf 116559775957036) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62128917192777) (lf 125351439925306) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121147447) (lf 1130531060959739942) (lf 8121147447) (lf 8121147447))) (node (node (lf 14026940557) (lf 954848888546885656) (lf 14026940557) (lf 14026940557)) (node (lf 34638576050203) (lf 14227816532) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241755165) (lf 954875278705459276) (lf 6241755165) (lf 6241755165)) (node (lf 3260681) (lf 87970057289736) (lf 3260681) (lf 3260681))) (node (node (lf 51129505521691) (lf 1008918473160097816) (lf 51129505521691) (lf 51129505521691)) (node (lf 1859779) (lf 918828888023990316) (lf 1859779) (lf 1859779)) (node (lf 130307766132901) (lf 136347495776346) (lf 130307766132901) (lf 130307766132901)) (node (lf 3522875) (lf 130851279847436) (lf 3522875) (lf 3522875))) (node (node (lf 3422871587) (lf 85769423601692) (lf 3422871587) (lf 3422871587)) (node (lf 99739700883462732043010058) (lf 1035944469373550646) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315693613) (lf 138001460477972) (lf 7315693613) (lf 7315693613)) (node (lf 3359091) (lf 104463939911706) (lf 3359091) (lf 3359091)))) (node (node (node (lf 42334217805837) (lf 6040240139) (lf 999903583229689918) (lf 42334217805837)) (node (lf 11879702695) (lf 15033172022) (lf 11879702695) (lf 11879702695)) (node (lf 6107619411) (lf 105560633196608) (lf 6107619411) (lf 6107619411)) (node (lf 136905775456441) (lf 1130511270421233712) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 945853788618670227) (lf 15033171992) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 4362592315) (lf 15435874394) (lf 4362592315) (lf 4362592315)) (node (lf 6376054863) (lf 9150611993433217990732) (lf 6376054863) (lf 6376054863)) (node (lf 3277077) (lf 7674755336560062316552) (lf 3277077) (lf 3277077))) (node (node (lf 2214846491) (lf 123151745499160) (lf 2214846491) (lf 2214846491)) (node (lf 125908377215173) (lf 1008900881645305900) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040927463) (lf 137998776573974) (lf 16040927463) (lf 16040927463)) (node (lf 3342667) (lf 792726996127137812) (lf 3342667) (lf 3342667))) (node (node (lf 125905692565667) (lf 8486367050803601473564) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535388872717) (lf 125351439925302) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960527) (lf 10067288086) (lf 7449960527) (lf 7449960527)) (node (lf 3416479) (lf 12349341728) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 286725) (lf 3359103) (lf 8781505950983259668512) (lf 286725)) (node (lf 15369281669) (lf 7822320292945868685340) (lf 15369281669) (lf 15369281669)) (node (lf 121510062301387) (lf 1117019159478976566) (lf 121510062301387) (lf 121510062301387)) (node (lf 131407076245678) (lf 1130493676758532122) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 95118293082253) (lf 105557411708935) (lf 1044942878038360132) (lf 95118293082253)) (node (lf 16040452267) (lf 16643981366) (lf 16040452267) (lf 16040452267)) (node (lf 14430134467) (lf 1026926275271098432) (lf 14430134467) (lf 14430134467)) (node (lf 136905708339384) (lf 1130534360165761072) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 83418980732527781374738436) (lf 16643981336) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228341815) (lf 126458870415456) (lf 4228341815) (lf 4228341815)) (node (lf 123160269340830) (lf 1117004865827848268) (lf 123160269340830) (lf 123160269340830)) (node (lf 3490073) (lf 122054918258696) (lf 3490073) (lf 3490073))) (node (node (lf 4228112411) (lf 123152416636952) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311429) (lf 9150611975841031946284) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007335) (lf 138001460928574) (lf 15504007335) (lf 15504007335)) (node (lf 3375445) (lf 127555697704980) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597587) (lf 10470121500) (lf 8560081973902582349860) (lf 1597587)) (node (lf 90068884532267570048622602) (lf 954848890023739420) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8707800064226900869260) (lf 109957203165242) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958547) (lf 138001058627616) (lf 958547) (lf 958547))) (node (node (lf 647215) (lf 112156226453515) (lf 127556100358206) (lf 647215)) (node (lf 105564995961004) (lf 117660629778496) (lf 105564995961004) (lf 105564995961004)) (node (lf 12618104422856248672278) (lf 963880277460566088) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7449862207) (lf 1130534361507938372) (lf 7449862207) (lf 7449862207))) (node (node (lf 117658348609682) (lf 7113981976) (lf 117658348609682) (lf 117658348609682)) (node (lf 1441187618913386528) (lf 900814488306368556) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1153045214564942032) (lf 1035944470044786772) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3162407) (lf 7010483400919983849484) (lf 3162407) (lf 3162407))) (node (node (lf 1318945) (lf 10469720092) (lf 1318945) (lf 1318945)) (node (lf 126457663258818) (lf 7516667958) (lf 126457663258818) (lf 126457663258818)) (node (lf 128108608659657) (lf 1130517864806744072) (lf 128108608659657) (lf 128108608659657)) (node (lf 3318163) (lf 7453250300183650320406) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221601413) (lf 737287) (lf 7010555475006696325162) (lf 13221601413)) (node (lf 33538124849165) (lf 1026906484464451612) (lf 33538124849165) (lf 33538124849165)) (node (lf 14966972619) (lf 116555749425210) (lf 14966972619) (lf 14966972619)) (node (lf 1859795) (lf 16845668388) (lf 1859795) (lf 1859795))) (node (node (lf 3288473613) (lf 125351842578439) (lf 127557308317776) (lf 3288473613)) (node (lf 34638307581975) (lf 13422690376) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765561280206010400794) (lf 9150611991234194735176) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3318163) (lf 1130531064717836382) (lf 3318163) (lf 3318163))) (node (node (lf 85232590957989897410068490) (lf 105560230330392) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1597507) (lf 8265006130714777223212) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 1035951066443415642) (lf 15504007331) (lf 15504007331)) (node (lf 3309873) (lf 909828289194442764) (lf 3309873) (lf 3309873))) (node (node (lf 123708011454621) (lf 774704904928591900) (lf 123708011454621) (lf 123708011454621)) (node (lf 128107132035269) (lf 109958679560246) (lf 128107132035269) (lf 128107132035269)) (node (lf 13355938164705535279146) (lf 16845471756) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3441003) (lf 130851950936086) (lf 3441003) (lf 3441003)))) (node (node (node (lf 13422952585) (lf 864785690750451723) (lf 1044936280431722544) (lf 13422952585)) (node (lf 3288719403) (lf 126455380754476) (lf 3288719403) (lf 3288719403)) (node (lf 123709085556937) (lf 7517061178) (lf 123709085556937) (lf 123709085556937)) (node (lf 7986798647) (lf 1130511270018580522) (lf 7986798647) (lf 7986798647))) (node (node (lf 14027071633) (lf 85769423388696) (lf 14027071633) (lf 14027071633)) (node (lf 11584825526706189451290) (lf 14227996756) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 14832803997) (lf 1008918473160212556) (lf 14832803997) (lf 14832803997)) (node (lf 3260685) (lf 855785093397463048) (lf 3260685) (lf 3260685))) (node (node (lf 33537050976269) (lf 1008922871206674456) (lf 33537050976269) (lf 33537050976269)) (node (lf 55531042054213) (lf 954857686116761644) (lf 55531042054213) (lf 55531042054213)) (node (lf 1044961022799544484) (lf 1117015860944175200) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3408193) (lf 720660604922314772) (lf 3408193) (lf 3408193))) (node (node (lf 11476967587) (lf 963856087936090140) (lf 11476967587) (lf 11476967587)) (node (lf 927853687049044106) (lf 117655261069366) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 130307430383788) (lf 138004682096660) (lf 130307430383788) (lf 130307430383788)) (node (lf 3375481) (lf 111061009776666) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 286739) (lf 3473791) (lf 8560226086891635212320) (lf 286739)) (node (lf 10847144907794593103878) (lf 900805694495195164) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130305886871749) (lf 954868679756480570) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856946281) (lf 138001058578458) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 112711552835717) (lf 112155286781959) (lf 1071971072872398928) (lf 112711552835717)) (node (lf 8781505959783715651750) (lf 14227767354) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12544308438262509879364) (lf 7822338331533634011208) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 892989) (lf 2056376) (lf 892989) (lf 892989))) (node (node (lf 30238650343447) (lf 918828887084204056) (lf 30238650343447) (lf 30238650343447)) (node (lf 105565935485086) (lf 126459138850916) (lf 105565935485086) (lf 105565935485086)) (node (lf 1843297) (lf 963886875604074580) (lf 1843297) (lf 1843297)) (node (lf 3244315) (lf 765688905285664780) (lf 3244315) (lf 3244315))) (node (node (lf 6375858207) (lf 1117018059967332376) (lf 6375858207) (lf 6375858207)) (node (lf 8412634141899923931268) (lf 1116987273641803820) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908841) (lf 1130480481410842632) (lf 1908841) (lf 1908841)) (node (lf 3490133) (lf 13556596756) (lf 3490133) (lf 3490133)))) (node (node (node (lf 872488965) (lf 85771235967004) (lf 122056797306916) (lf 872488965)) (node (lf 94569476931722) (lf 963856089681149980) (lf 94569476931722) (lf 94569476931722)) (node (lf 1695823) (lf 109958679560250) (lf 1695823) (lf 1695823)) (node (lf 974899) (lf 1130517866417356832) (lf 974899) (lf 974899))) (node (node (lf 1433745) (lf 112159515033676) (lf 8560199085085080240196) (lf 1433745)) (node (lf 105564995944592) (lf 126456722931776) (lf 105564995944592) (lf 105564995944592)) (node (lf 16577716439) (lf 9150548940839411433544) (lf 16577716439) (lf 16577716439)) (node (lf 210014103650366) (lf 1130531063375659082) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 18143619751945) (lf 112155286781976) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115691323553) (lf 864785690750566444) (lf 106115691323553) (lf 106115691323553)) (node (lf 1153045214564843680) (lf 117655261102166) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3309863) (lf 8560027917512914272268) (lf 3309863) (lf 3309863))) (node (node (lf 35736342700049) (lf 10469851164) (lf 35736342700049) (lf 35736342700049)) (node (lf 1646665) (lf 954868679756480566) (lf 1646665) (lf 1646665)) (node (lf 128108541542600) (lf 1130534357481406472) (lf 128108541542600) (lf 128108541542600)) (node (lf 3490145) (lf 855785094336987158) (lf 3490145) (lf 3490145)))) (node (node (node (lf 188423) (lf 15301959780) (lf 1071957877793341482) (lf 188423)) (node (lf 97318390292621) (lf 1116978477548781596) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 123151745499194) (lf 16040845519) (lf 16040845519)) (node (lf 991349) (lf 1130500274633703462) (lf 991349) (lf 991349))) (node (node (lf 5435957257) (lf 10469212184) (lf 130856782774366) (lf 5435957257)) (node (lf 16711688377) (lf 13690945612) (lf 16711688377) (lf 16711688377)) (node (lf 6241869901) (lf 109958679838792) (lf 6241869901) (lf 6241869901)) (node (lf 3482023) (lf 9126969352) (lf 3482023) (lf 3482023))) (node (node (lf 86871888846986) (lf 963880277192015896) (lf 86871888846986) (lf 86871888846986)) (node (lf 6644392003) (lf 9150449846254446313516) (lf 6644392003) (lf 6644392003)) (node (lf 57731139018789) (lf 1035953265466703962) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506487) (lf 7453340366678639755276) (lf 3506487) (lf 3506487))) (node (node (lf 1008911880453079196) (lf 864776894657511452) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1044949476249731208) (lf 1008918473160097846) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7315742821) (lf 137998775795732) (lf 7315742821) (lf 7315742821)) (node (lf 3375473) (lf 87971265249306) (lf 3375473) (lf 3375473)))) (node (node (node (lf 614411) (lf 1116987274916986924) (lf 8560145030894435418160) (lf 614411)) (node (lf 3154468903) (lf 475190) (lf 3154468903) (lf 3154468903)) (node (lf 941365585509941392) (lf 8265060184905422045248) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16577781975) (lf 1130525563669954602) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812111379) (lf 475160) (lf 1812111379) (lf 1812111379)) (node (lf 4094124061) (lf 125358687682646) (lf 4094124061) (lf 4094124061)) (node (lf 53332690034775) (lf 1117004865827717196) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244303) (lf 1044936277747367944) (lf 3244303) (lf 3244303))) (node (node (lf 121506840682637) (lf 1117009263874179096) (lf 121506840682637) (lf 121506840682637)) (node (lf 117111478853827) (lf 963864885371519020) (lf 117111478853827) (lf 117111478853827)) (node (lf 61029942616103) (lf 1117018059967381604) (lf 61029942616103) (lf 61029942616103)) (node (lf 3547567) (lf 10334978068) (lf 3547567) (lf 3547567))) (node (node (lf 12013854883) (lf 85769423634460) (lf 12013854883) (lf 12013854883)) (node (lf 1679437) (lf 126450683035702) (lf 1679437) (lf 1679437)) (node (lf 62129856929871) (lf 1130494776001740822) (lf 62129856929871) (lf 62129856929871)) (node (lf 3473785) (lf 8191120068630932701216) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1138821) (lf 196619) (lf 8560289137286418513952) (lf 1138821)) (node (lf 11678310562) (lf 918820091930968092) (lf 11678310562) (lf 11678310562)) (node (lf 130306155323589) (lf 1026926274868150330) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129722695729) (lf 1130517866014703642) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7527046280383705464964) (lf 7114014731) (lf 1071978769453793374) (lf 7527046280383705464964)) (node (lf 62125695672337) (lf 15301640250) (lf 62125695672337) (lf 62125695672337)) (node (lf 121510330785989) (lf 918844282663174216) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056429) (lf 909831586185822270) (lf 2056429) (lf 2056429))) (node (node (lf 84022336846697872777953286) (lf 94565516541976) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105565935485086) (lf 15435907174) (lf 105565935485086) (lf 105565935485086)) (node (lf 1585320401457348688) (lf 116555346821204) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3490077) (lf 6125012663782550487052) (lf 3490077) (lf 3490077))) (node (node (lf 14966595743) (lf 94568469331996) (lf 14966595743) (lf 14966595743)) (node (lf 15503794371) (lf 112155286782006) (lf 15503794371) (lf 15503794371)) (node (lf 66528037642343) (lf 1130491476527284232) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490135) (lf 15972810772) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1409392645) (lf 11543863340) (lf 12349390886) (lf 1409392645)) (node (lf 33538393350187) (lf 85769423896604) (lf 33538393350187) (lf 33538393350187)) (node (lf 6375989323) (lf 112156226453562) (lf 6375989323) (lf 6375989323)) (node (lf 13651122103079349665842) (lf 1130525562998865952) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1695883) (lf 123151745499147) (lf 122058944790596) (lf 1695883)) (node (lf 1466515) (lf 112163608428616) (lf 1466515) (lf 1466515)) (node (lf 52233044189211) (lf 109958679707720) (lf 52233044189211) (lf 52233044189211)) (node (lf 3187075) (lf 1130525566220091472) (lf 3187075) (lf 3187075))) (node (node (lf 1269787) (lf 7114014744) (lf 1269787) (lf 1269787)) (node (lf 141300197695665) (lf 94564040261676) (lf 141300197695665) (lf 141300197695665)) (node (lf 7181475939) (lf 1008923971792142422) (lf 7181475939) (lf 7181475939)) (node (lf 3260715) (lf 8191120057635816423436) (lf 3260715) (lf 3260715))) (node (node (lf 87046201075363972919820304) (lf 774704901707366428) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 57729796874249) (lf 1026926274868150326) (lf 57729796874249) (lf 57729796874249)) (node (lf 61030211084331) (lf 1130491476795719692) (lf 61030211084331) (lf 61030211084331)) (node (lf 3424613) (lf 104463671476246) (lf 3424613) (lf 3424613)))) (node (node (node (lf 9739988966106397196292) (lf 917515) (lf 107763548586026) (lf 9739988966106397196292)) (node (lf 130304007577741) (lf 105564659515436) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750395977) (lf 123152416636986) (lf 53331750395977) (lf 53331750395977)) (node (lf 991351) (lf 1130517866820010022) (lf 991351) (lf 991351))) (node (node (lf 9731940489) (lf 864776894657298456) (lf 9731940489) (lf 9731940489)) (node (lf 34638710399003) (lf 13691125836) (lf 34638710399003) (lf 34638710399003)) (node (lf 6510321693) (lf 954875277229064268) (lf 6510321693) (lf 6510321693)) (node (lf 3178761) (lf 7674539163777948139528) (lf 3178761) (lf 3178761))) (node (node (lf 18143888236565) (lf 109958679560216) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235326147) (lf 900814490990870572) (lf 15235326147) (lf 15235326147)) (node (lf 128108474425509) (lf 126450951569498) (lf 128108474425509) (lf 128108474425509)) (node (lf 3440955) (lf 111060070252556) (lf 3440955) (lf 3440955))) (node (node (lf 2617548835) (lf 85767947206684) (lf 2617548835) (lf 2617548835)) (node (lf 58829979623499) (lf 1117004865827602486) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584194637) (lf 137999849668628) (lf 7584194637) (lf 7584194637)) (node (lf 3482023) (lf 7010555466210603302938) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1663115) (lf 105557411676171) (lf 127555160834096) (lf 1663115)) (node (lf 7449468967) (lf 14227767350) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 1008911876090445888) (lf 1728595) (lf 1728595)) (node (lf 1693419988264583272) (lf 138001058758704) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14161207443) (lf 14227767320) (lf 14161207443) (lf 14161207443)) (node (lf 1564735) (lf 136353804124246) (lf 1564735) (lf 1564735)) (node (lf 6376087639) (lf 8486529206778466173004) (lf 6376087639) (lf 6376087639)) (node (lf 3178773) (lf 107761266884616) (lf 3178773) (lf 3178773))) (node (node (lf 120956816408716) (lf 117654858416152) (lf 120956816408716) (lf 120956816408716)) (node (lf 125908377182403) (lf 94565114265644) (lf 125908377182403) (lf 125908377182403)) (node (lf 108203214782563847118798886) (lf 1117019159479058534) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162443) (lf 10737680404) (lf 3162443) (lf 3162443))) (node (node (lf 1351717) (lf 864776896402423836) (lf 1351717) (lf 1351717)) (node (lf 44535388921869) (lf 1026943867054456886) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584211023) (lf 1130507970141470742) (lf 7584211023) (lf 7584211023)) (node (lf 3219847) (lf 8560081971703559094304) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204363) (lf 125353654517784) (lf 93469494558756) (lf 1204363)) (node (lf 1400875) (lf 9150503880653881835548) (lf 1400875) (lf 1400875)) (node (lf 121509793800333) (lf 1116998268757737530) (lf 121509793800333) (lf 121509793800333)) (node (lf 13577312605488510795824) (lf 1130493677161185312) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 253969) (lf 105559156588555) (lf 111063425695806) (lf 253969)) (node (lf 11216124835161333678096) (lf 16643981370) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 120960574963908) (lf 8412670170690432434248) (lf 120960574963908) (lf 120960574963908)) (node (lf 1941725) (lf 1130525565012131902) (lf 1941725) (lf 1941725))) (node (node (lf 10604437650) (lf 109955995058200) (lf 10604437650) (lf 10604437650)) (node (lf 35738356162593) (lf 16643981418) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025212065) (lf 1008922871877861460) (lf 123710025212065) (lf 123710025212065)) (node (lf 3277089) (lf 84671790792716) (lf 3277089) (lf 3277089))) (node (node (lf 12819095703) (lf 109961632350236) (lf 12819095703) (lf 12819095703)) (node (lf 15503843523) (lf 123151745237046) (lf 15503843523) (lf 15503843523)) (node (lf 62129454227529) (lf 1130500272620437512) (lf 62129454227529) (lf 62129454227529)) (node (lf 3473755) (lf 7010456384819777716246) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9463472261) (lf 1138746) (lf 114360350015526) (lf 9463472261)) (node (lf 24741897609229) (lf 1008892085552283676) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712335) (lf 963886874261880890) (lf 1712335) (lf 1712335)) (node (lf 2023603) (lf 1130500274499485732) (lf 2023603) (lf 2023603))) (node (node (lf 927837191354318986) (lf 136348770959450) (lf 8560226109981379395658) (lf 927837191354318986)) (node (lf 1458340) (lf 123158724870216) (lf 1458340) (lf 1458340)) (node (lf 50033349713947) (lf 9150593976835685220424) (lf 50033349713947) (lf 50033349713947)) (node (lf 3252619) (lf 15570215016) (lf 3252619) (lf 3252619))) (node (node (lf 50031738707987) (lf 963875879145439256) (lf 50031738707987) (lf 50031738707987)) (node (lf 1153027620231119024) (lf 94565516656684) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15504023779) (lf 117655261233238) (lf 15504023779) (lf 15504023779)) (node (lf 3178801) (lf 7674638245168773726220) (lf 3178801) (lf 3178801))) (node (node (lf 123705863954589) (lf 7822194192156302082076) (lf 123705863954589) (lf 123705863954589)) (node (lf 13490495625) (lf 918844280247222326) (lf 13490495625) (lf 13490495625)) (node (lf 61030076604459) (lf 1130500272888872972) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424615) (lf 111060741341206) (lf 3424615) (lf 3424615)))) (node (node (node (lf 9664798852) (lf 16644137080) (lf 127554758180906) (lf 9664798852)) (node (lf 1062946280693907596) (lf 117659287601196) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 101553310987325458780586000) (lf 125351842578490) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974951) (lf 1130534359494672422) (lf 974951) (lf 974951))) (node (node (lf 10805715081) (lf 963856087935844376) (lf 10805715081) (lf 10805715081)) (node (lf 32439015923739) (lf 123159530176596) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101305045) (lf 9150539935839179931724) (lf 15101305045) (lf 15101305045)) (node (lf 3293449) (lf 90169080578056) (lf 3293449) (lf 3293449))) (node (node (lf 15944730714125) (lf 1035940071326973976) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235375299) (lf 8412634126500250615852) (lf 15235375299) (lf 15235375299)) (node (lf 128108474179749) (lf 1026943867457142880) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244351) (lf 8781650055176219508748) (lf 3244351) (lf 3244351))) (node (node (lf 6644097059) (lf 1116978477548355612) (lf 6644097059) (lf 6644097059)) (node (lf 99740291179273090748661770) (lf 116555346772022) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315497005) (lf 138002265882644) (lf 7315497005) (lf 7315497005)) (node (lf 3391859) (lf 8191210137324945391642) (lf 3391859) (lf 3391859)))) (node (node (node (lf 80999653353768227677749252) (lf 9328869430) (lf 1044939579503476798) (lf 80999653353768227677749252)) (node (lf 12819243183) (lf 15301640246) (lf 12819243183) (lf 12819243183)) (node (lf 5839151123) (lf 8412724209487914467392) (lf 5839151123) (lf 5839151123)) (node (lf 141303956185273) (lf 1130514568956166192) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 46730922074131) (lf 15301640216) (lf 46730922074131) (lf 46730922074131)) (node (lf 35738356211759) (lf 868442) (lf 35738356211759) (lf 35738356211759)) (node (lf 105784551419033653416149022) (lf 1035940071595622476) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162391) (lf 111059801817096) (lf 3162391) (lf 3162391))) (node (node (lf 2214846487) (lf 7516930072) (lf 2214846487) (lf 2214846487)) (node (lf 117111478853765) (lf 1008900882047959084) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407277777063) (lf 137999447662624) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375437) (lf 11408850964) (lf 3375437) (lf 3375437))) (node (node (lf 15369281699) (lf 864776897476165660) (lf 15369281699) (lf 15369281699)) (node (lf 100344827939109294114947140) (lf 125351842578486) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449960495) (lf 16845553686) (lf 7449960495) (lf 7449960495)) (node (lf 3441021) (lf 1071957877122252832) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 548869) (lf 3383707) (lf 107762877497376) (lf 548869)) (node (lf 1026915284114751620) (lf 900805693421453340) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130306155323595) (lf 7517061174) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040706222) (lf 1130494776270176282) (lf 16040706222) (lf 16040706222))) (node (node (lf 112710479126669) (lf 105557411708939) (lf 936859785516154954) (lf 112710479126669)) (node (lf 12819226791) (lf 12885426234) (lf 12819226791) (lf 12819226791)) (node (lf 14430134419) (lf 1035933474525855808) (lf 14430134419) (lf 14430134419)) (node (lf 140754200363192) (lf 104465953628222) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 10182981046451145187332) (lf 94561624227864) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 4228309039) (lf 15033253984) (lf 4228309039) (lf 4228309039)) (node (lf 123160269275294) (lf 1117004865827897420) (lf 123160269275294) (lf 123160269275294)) (node (lf 3522841) (lf 127552476479496) (lf 3522841) (lf 3522841))) (node (node (lf 6375596059) (lf 123152819290136) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182341) (lf 1035922479409578028) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911015) (lf 138002266234954) (lf 16040911015) (lf 16040911015)) (node (lf 3391829) (lf 909831583300042772) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597603) (lf 864776894657298439) (lf 104464611000356) (lf 1597603)) (node (lf 90068884532267569981440010) (lf 954848890426392604) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707854109071898132620) (lf 1008916274136809530) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958515) (lf 1130507970812559392) (lf 958515) (lf 958515))) (node (node (lf 81605370723245044590002182) (lf 112159514902604) (lf 130854635290686) (lf 81605370723245044590002182)) (node (lf 97318457409680) (lf 12885639232) (lf 97318457409680) (lf 97318457409680)) (node (lf 1540295949585891350) (lf 8265105225299742343240) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 210014640652382) (lf 1130517869235929162) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 18143619768341) (lf 136347495350296) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115691389105) (lf 954857684640120876) (lf 106115691389105) (lf 106115691389105)) (node (lf 1013431976714698912) (lf 116555749605460) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3211559) (lf 87970325725196) (lf 3211559) (lf 3211559))) (node (node (lf 35736342732825) (lf 123155772080156) (lf 35736342732825) (lf 35736342732825)) (node (lf 126458200129730) (lf 136347495383094) (lf 126458200129730) (lf 126458200129730)) (node (lf 136904835915977) (lf 16845438984) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375457) (lf 93468555034646) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13221798021) (lf 737291) (lf 96768432144426) (lf 13221798021)) (node (lf 90673421238059478307651596) (lf 9150611967044938924060) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040714443) (lf 1117009263874179130) (lf 16040714443) (lf 16040714443)) (node (lf 1859763) (lf 1130525563267301412) (lf 1859763) (lf 1859763))) (node (node (lf 5435957261) (lf 125351842578443) (lf 130855843250256) (lf 5435957261)) (node (lf 65425170161687) (lf 136352864600136) (lf 65425170161687) (lf 65425170161687)) (node (lf 1810525) (lf 1035937872572366920) (lf 1810525) (lf 1810525)) (node (lf 3326211) (lf 1130534363252768862) (lf 3326211) (lf 3326211))) (node (node (lf 87421711769747) (lf 105560632983576) (lf 87421711769747) (lf 87421711769747)) (node (lf 5033730115) (lf 8412580083304722071596) (lf 5033730115) (lf 5033730115)) (node (lf 1035953273856082082) (lf 123152416637018) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3359031) (lf 936849886958714892) (lf 3359031) (lf 3359031))) (node (node (lf 123708011454609) (lf 774704905331245084) (lf 123708011454609) (lf 123708011454609)) (node (lf 114912455598217) (lf 1117002666804314166) (lf 114912455598217) (lf 114912455598217)) (node (lf 13355929156955920744490) (lf 999876090942701580) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3457387) (lf 6125039693076896153626) (lf 3457387) (lf 3457387)))) (node (node (node (lf 106507) (lf 94564040146951) (lf 7453340386469849055280) (lf 106507)) (node (lf 3288719399) (lf 11543593004) (lf 3288719399) (lf 3288719399)) (node (lf 123709085524113) (lf 136347495825466) (lf 123709085524113) (lf 123709085524113)) (node (lf 7986667575) (lf 1130514568553513002) (lf 7986667575) (lf 7986667575))) (node (node (lf 14027202705) (lf 1116978477548142616) (lf 14027202705) (lf 14027202705)) (node (lf 11584834533905444192282) (lf 136353669906516) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 14832738461) (lf 1035940071327088716) (lf 14832738461) (lf 14832738461)) (node (lf 3293453) (lf 882806691161735176) (lf 3293453) (lf 3293453))) (node (node (lf 85837127663781805736280084) (lf 1026937269984591896) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 55531042086981) (lf 954857686519414828) (lf 55531042086981) (lf 55531042086981)) (node (lf 1062975421309026468) (lf 1035953266137808996) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3440961) (lf 747682203089190932) (lf 3440961) (lf 3440961))) (node (node (lf 12013838499) (lf 85767947239452) (lf 12013838499) (lf 12013838499)) (node (lf 927853687049044106) (lf 1117010363385823286) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1957999) (lf 1130488178931875862) (lf 1957999) (lf 1957999)) (node (lf 3408249) (lf 114359544709146) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548883) (lf 3506559) (lf 8781587015776552484896) (lf 548883)) (node (lf 10847144912192639614982) (lf 900805694897848348) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 112713566560397) (lf 963875879145439290) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856913489) (lf 1130507970409906202) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 112711552966797) (lf 112159514787898) (lf 14899675230) (lf 112711552966797)) (node (lf 1450033) (lf 14362001466) (lf 1450033) (lf 1450033)) (node (lf 12544308438262509879316) (lf 918844281186779208) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 761917) (lf 138003608961118) (lf 761917) (lf 761917))) (node (node (lf 47832447000599) (lf 1008900880973791256) (lf 47832447000599) (lf 47832447000599)) (node (lf 12886466734) (lf 15301689444) (lf 12886466734) (lf 12886466734)) (node (lf 53332690051153) (lf 963886876006727764) (lf 53332690051153) (lf 53332690051153)) (node (lf 3277083) (lf 855760899175251980) (lf 3277083) (lf 3277083))) (node (node (lf 10805829787) (lf 7517061144) (lf 10805829787) (lf 10805829787)) (node (lf 8412670170696942895236) (lf 1116987273641852972) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129454243941) (lf 137997836255240) (lf 62129454243941) (lf 62129454243941)) (node (lf 3539285) (lf 13959299092) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1409359877) (lf 1116978478823964700) (lf 127554355527716) (lf 1409359877)) (node (lf 95668988559498) (lf 9150548916650155622428) (lf 95668988559498) (lf 95668988559498)) (node (lf 5436465227) (lf 1117002666804314170) (lf 5436465227) (lf 5436465227)) (node (lf 811091) (lf 10738376736) (lf 811091) (lf 811091))) (node (node (lf 1695889) (lf 1117004867103031372) (lf 114362363281476) (lf 1695889)) (node (lf 1466419) (lf 12885770304) (lf 1466419) (lf 1466419)) (node (lf 14967038103) (lf 1008916274136957000) (lf 14967038103) (lf 14967038103)) (node (lf 17249018081) (lf 1130534361910591562) (lf 17249018081) (lf 17249018081))) (node (node (lf 1261025489527685140) (lf 117653516009496) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 141300197744817) (lf 900814488306401324) (lf 141300197744817) (lf 141300197744817)) (node (lf 1153045214430625952) (lf 1117010363385856086) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3162411) (lf 7010528436916257636364) (lf 3162411) (lf 3162411))) (node (node (lf 53330676293657) (lf 10469900316) (lf 53330676293657) (lf 53330676293657)) (node (lf 57729796874309) (lf 963875879145439286) (lf 57729796874309) (lf 57729796874309)) (node (lf 136355080093896) (lf 137998104690700) (lf 136355080093896) (lf 136355080093896)) (node (lf 3514795) (lf 12349259798) (lf 3514795) (lf 3514795)))) (node (node (node (lf 319495) (lf 868363) (lf 7453340383171314171946) (lf 319495)) (node (lf 95119232770189) (lf 1116978477548830748) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 7114276922) (lf 1712209) (lf 1712209)) (node (lf 958565) (lf 138001058676774) (lf 958565) (lf 958565))) (node (node (lf 3288604689) (lf 774704900767711256) (lf 130857453863016) (lf 3288604689)) (node (lf 16644571321) (lf 123158993305676) (lf 16644571321) (lf 16644571321)) (node (lf 6241869853) (lf 1117002666804592712) (lf 6241869853) (lf 6241869853)) (node (lf 3514795) (lf 82472499068936) (lf 3514795) (lf 3514795))) (node (node (lf 85772310036618) (lf 1008916274136809496) (lf 85772310036618) (lf 85772310036618)) (node (lf 1614019) (lf 7527172396562072010796) (lf 1614019) (lf 1614019)) (node (lf 107598678076773038304280644) (lf 125351439925338) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522871) (lf 104463000387596) (lf 3522871) (lf 3522871))) (node (node (lf 1008911880453079184) (lf 900805692213346332) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1663051) (lf 1026932871938015286) (lf 1663051) (lf 1663051)) (node (lf 7315742797) (lf 137999044263956) (lf 7315742797) (lf 7315742797)) (node (lf 3408241) (lf 6272640667264605274138) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1155211) (lf 3892756487) (lf 107763951239216) (lf 1155211)) (node (lf 4228243499) (lf 12885426230) (lf 4228243499) (lf 4228243499)) (node (lf 1008921229322190992) (lf 918839884616663104) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 136356019618006) (lf 1130531061228175402) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 1812127763) (lf 12885426200) (lf 1812127763) (lf 1812127763)) (node (lf 4362575917) (lf 126458199326806) (lf 4362575917) (lf 4362575917)) (node (lf 53332690034767) (lf 1008918473831350348) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260687) (lf 7231979435594699227144) (lf 3260687) (lf 3260687))) (node (node (lf 87971467575436) (lf 117653784674328) (lf 87971467575436) (lf 87971467575436)) (node (lf 125907571876035) (lf 9150548925446248644652) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029808365607) (lf 1117018059967430756) (lf 61029808365607) (lf 61029808365607)) (node (lf 3408201) (lf 999883785980035092) (lf 3408201) (lf 3408201))) (node (node (lf 15235080355) (lf 1116978477548388380) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921925) (lf 7114276918) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856929839) (lf 1130496975025029142) (lf 62129856929839) (lf 62129856929839)) (node (lf 3506553) (lf 7674638256163890004000) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1204357) (lf 1138712) (lf 8781650066171335786528) (lf 1204357)) (node (lf 126455515504802) (lf 8265060165114212745244) (lf 126455515504802) (lf 126455515504802)) (node (lf 114912724033677) (lf 1035933474257109050) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129454063665) (lf 16845586458) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7527046286980976582794) (lf 9329000506) (lf 7674728344649111994430) (lf 7527046286980976582794)) (node (lf 11215908654132681342992) (lf 15435874362) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 120960574963908) (lf 9150503904843137646664) (lf 120960574963908) (lf 120960574963908)) (node (lf 2056413) (lf 1130514569895690302) (lf 2056413) (lf 2056413))) (node (node (lf 84023517438318590189256710) (lf 1116987273641295896) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819218590) (lf 15435956326) (lf 12819218590) (lf 12819218590)) (node (lf 1585320401457348640) (lf 116555749474388) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3178785) (lf 6272586616372495335436) (lf 3178785) (lf 3178785))) (node (node (lf 10671579287) (lf 10469425180) (lf 10671579287) (lf 10671579287)) (node (lf 14430101705) (lf 116553870164022) (lf 14430101705) (lf 14430101705)) (node (lf 62129454243913) (lf 1130493675550572552) (lf 62129454243913) (lf 62129454243913)) (node (lf 3359067) (lf 1071978764487606292) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483134469) (lf 442379) (lf 8560145025396877279270) (lf 2483134469)) (node (lf 26941055131661) (lf 1116978477548650524) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 1035940071326974010) (lf 7449731147) (lf 7449731147)) (node (lf 2056439) (lf 1130534359092019232) (lf 2056439) (lf 2056439))) (node (node (lf 1433759) (lf 7114276875) (lf 127556503011396) (lf 1433759)) (node (lf 12416606373) (lf 116561655005256) (lf 12416606373) (lf 12416606373)) (node (lf 51133398212635) (lf 1117002666804461640) (lf 51133398212635) (lf 51133398212635)) (node (lf 3195139) (lf 1130531063778312272) (lf 3195139) (lf 3195139))) (node (node (lf 50029725442067) (lf 7516667928) (lf 50029725442067) (lf 50029725442067)) (node (lf 141300197695649) (lf 1008900880973905964) (lf 141300197695649) (lf 141300197695649)) (node (lf 6778806339) (lf 9150593984532266614870) (lf 6778806339) (lf 6778806339)) (node (lf 3309867) (lf 8560054939110678544396) (lf 3309867) (lf 3309867))) (node (node (lf 87046201075363972919787536) (lf 7084324429206577840156) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1477237857751474244) (lf 1035933474257109046) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 59930564976683) (lf 1130493675819008012) (lf 59930564976683) (lf 59930564976683)) (node (lf 3457381) (lf 8191210135125922136086) (lf 3457381) (lf 3457381)))) (node (node (node (lf 79791760533807327459983364) (lf 1138800) (lf 111062083518506) (lf 79791760533807327459983364)) (node (lf 130303739076749) (lf 109962706092076) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843418185) (lf 123152819290170) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121147495) (lf 16845684774) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805715085) (lf 900805692213133336) (lf 10805715085) (lf 10805715085)) (node (lf 33539064422427) (lf 136353133035596) (lf 33539064422427) (lf 33539064422427)) (node (lf 6241820749) (lf 8265096220299510841420) (lf 6241820749) (lf 6241820749)) (node (lf 3211529) (lf 84671522357256) (lf 3211529) (lf 3211529))) (node (node (lf 18143888236557) (lf 1117002666804314136) (lf 18143888236557) (lf 18143888236557)) (node (lf 1663171) (lf 9150485875051465343020) (lf 1663171) (lf 1663171)) (node (lf 125909316706469) (lf 126451354222682) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473723) (lf 122055186694156) (lf 3473723) (lf 3473723))) (node (node (lf 2885984291) (lf 1026906483658768412) (lf 2885984291) (lf 2885984291)) (node (lf 58829979639883) (lf 1008922871206674486) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584194605) (lf 138000118136852) (lf 7584194605) (lf 7584194605)) (node (lf 3506545) (lf 12349292570) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1155085) (lf 109960491499574) (lf 130853695766576) (lf 1155085)) (node (lf 7449600047) (lf 14362001462) (lf 7449600047) (lf 7449600047)) (node (lf 5839167571) (lf 1026926274868363328) (lf 5839167571) (lf 5839167571)) (node (lf 206716307161204) (lf 855780694075883568) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 12013756563) (lf 14362001432) (lf 12013756563) (lf 12013756563)) (node (lf 35738356244535) (lf 15033172058) (lf 35738356244535) (lf 35738356244535)) (node (lf 6376087631) (lf 1026932872340865100) (lf 6376087631) (lf 6376087631)) (node (lf 3195157) (lf 8191237149027105013768) (lf 3195157) (lf 3195157))) (node (node (lf 120957017759884) (lf 117655261069336) (lf 120957017759884) (lf 120957017759884)) (node (lf 117111747322053) (lf 94565516918828) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257891) (lf 136347495825514) (lf 15638257891) (lf 15638257891)) (node (lf 3195211) (lf 765702099425329172) (lf 3195211) (lf 3195211))) (node (node (lf 1315075282931302404) (lf 8265006121918684200988) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 42336231399437) (lf 123152819290166) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960551) (lf 1130514567211335702) (lf 7449960551) (lf 7449960551)) (node (lf 3375485) (lf 8781442900588476366880) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1335435) (lf 9329000472) (lf 8560054952304818077732) (lf 1335435)) (node (lf 58827831877675) (lf 954848888949997596) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886822541) (lf 918844280247222330) (lf 130305886822541) (lf 130305886822541)) (node (lf 13577312604388730732592) (lf 1130494776672829472) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 385041) (lf 1008911876090232843) (lf 114361960628286) (lf 385041)) (node (lf 106114751783085) (lf 109964048269376) (lf 106114751783085) (lf 106114751783085)) (node (lf 14765695172) (lf 954873079279550536) (lf 14765695172) (lf 14765695172)) (node (lf 140754267504860) (lf 1130531062570352702) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 117658348609682) (lf 112155286749208) (lf 117658348609682) (lf 117658348609682)) (node (lf 1441187619047702576) (lf 16643981424) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 123710025113761) (lf 1026937270387376212) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178789) (lf 8191048000041778364428) (lf 3178789) (lf 3178789))) (node (node (lf 14966579351) (lf 112160655638556) (lf 14966579351) (lf 14966579351)) (node (lf 15503909059) (lf 125351036928054) (lf 15503909059) (lf 15503909059)) (node (lf 66527500738633) (lf 138001058430984) (lf 66527500738633) (lf 66527500738633)) (node (lf 3490139) (lf 8191048005539336503318) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11074084997) (lf 12885426187) (lf 122056931524646) (lf 11074084997)) (node (lf 33538393350181) (lf 1008892085954936860) (lf 33538393350181) (lf 33538393350181)) (node (lf 14966989007) (lf 116554273030202) (lf 14966989007) (lf 14966989007)) (node (lf 2056419) (lf 1130507971080994852) (lf 2056419) (lf 2056419))) (node (node (lf 1187857) (lf 123152416636939) (lf 127556905664586) (lf 1187857)) (node (lf 1507492) (lf 125357748158536) (lf 1507492) (lf 1507492)) (node (lf 12765570287955625001034) (lf 8486529204579442917448) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3260675) (lf 16846225512) (lf 3260675) (lf 3260675))) (node (node (lf 85231410240267290920763402) (lf 105559156588568) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1153027620231119008) (lf 1116987273641410604) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15369789635) (lf 1117010363385987158) (lf 15369789635) (lf 15369789635)) (node (lf 3211569) (lf 96766418878476) (lf 3211569) (lf 3211569))) (node (node (lf 123708011454623) (lf 774704903854850076) (lf 123708011454623) (lf 123708011454623)) (node (lf 15638077641) (lf 954873077803057206) (lf 15638077641) (lf 15638077641)) (node (lf 58830516477995) (lf 1130507969470382092) (lf 58830516477995) (lf 58830516477995)) (node (lf 3457383) (lf 114359276273686) (lf 3457383) (lf 3457383)))) (node (node (node (lf 109960827576452) (lf 94561624227851) (lf 130853293113386) (lf 109960827576452)) (node (lf 1062944631225090188) (lf 11543461932) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 101553901283135817486237712) (lf 1117018059967332410) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974935) (lf 1130500274902138922) (lf 974935) (lf 974935))) (node (node (lf 11879456905) (lf 1026906483658555416) (lf 11879456905) (lf 11879456905)) (node (lf 11584834534455804051498) (lf 125358553464916) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 15101305037) (lf 8265105227498765598796) (lf 15101305037) (lf 15101305037)) (node (lf 3178765) (lf 91268592222216) (lf 3178765) (lf 3178765))) (node (node (lf 18143888187405) (lf 112157300195352) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 918828889097732140) (lf 1613893) (lf 1613893)) (node (lf 130307497435301) (lf 1026943867859796064) (lf 130307497435301) (lf 130307497435301)) (node (lf 3277119) (lf 693636807732150292) (lf 3277119) (lf 3277119))) (node (node (lf 3422904355) (lf 864776894657544220) (lf 3422904355) (lf 3422904355)) (node (lf 99740291233317385855918090) (lf 116555749425206) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906676941) (lf 138002668584980) (lf 15906676941) (lf 15906676941)) (node (lf 3424627) (lf 7674728324857902694426) (lf 3424627) (lf 3424627)))) (node (node (node (lf 81000833945388945089052676) (lf 123151745204235) (lf 909834889216999492) (lf 81000833945388945089052676)) (node (lf 16040468655) (lf 15435874358) (lf 16040468655) (lf 16040468655)) (node (lf 14430150867) (lf 8486511185782886891584) (lf 14430150867) (lf 14430150867)) (node (lf 140754200477928) (lf 1130517867491098672) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 46731190542357) (lf 15435874328) (lf 46731190542357) (lf 46731190542357)) (node (lf 35738356211743) (lf 917594) (lf 35738356211743) (lf 35738356211743)) (node (lf 123710025162911) (lf 1035940071998275660) (lf 123710025162911) (lf 123710025162911)) (node (lf 3227927) (lf 8560199052099731406856) (lf 3227927) (lf 3227927))) (node (node (lf 4228128799) (lf 136347495645208) (lf 4228128799) (lf 4228128799)) (node (lf 125907571875973) (lf 9150593961442522431532) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577798375) (lf 137999716098084) (lf 16577798375) (lf 16577798375)) (node (lf 3391821) (lf 11811553300) (lf 3391821) (lf 3391821))) (node (node (lf 11611185285) (lf 864776897878818844) (lf 11611185285) (lf 11611185285)) (node (lf 100344827939109294114947084) (lf 1117018059967332406) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449927759) (lf 1130525562327777302) (lf 7449927759) (lf 7449927759)) (node (lf 3473789) (lf 7453340377673756033056) (lf 3473789) (lf 3473789)))))))
set_option maxRecDepth 524288 in
private def p35316 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x478c1878317042a0c6405880b902f206840cc802703a6078c0b983eb0d92219c7118e0b1b7a38f472f8e831cfa055c25d823d137d219e026921f23fe219c11982371b6d47fe02691fea43f1a5c0b98dbb1c7638247108e671cda09040ab84bb137d1b260ce80b123921b246f74409850e4694204521d8fc61bfa644cc8b0bee322290dcaaf0bd62ac290cc5eb1205485e37f92158fc61bb23a2c26b24163694362c0a70c260a6e378829b0d8a1d12909c43d1cd148462de8afca41f16f46fb520d80d201ac704520b81a6032c6d252098c860aea903ce09030637ba204c409240b0a1c10a51e1809a4782901c04d0062032409591b980aa029c8dc86d4a4031f2c387486784e201ac21b85bd16ea088c39886b90dd6029c0678e03097638d2364c0232386009c05c81a1033a0fac6f88deb1bce37dc6ff82330b7a12ec5ba440988123b0a360ca670bee2992204c0232386009c00c8695050e01bc204825b04120bd418791ab062e0c6404a8091017205e40d0819d03260fb40a983eb0d8237c46f78de91bfe37ac6f38df704d601ac0678439097608cc43391bc8d831a5412d804d0d8247fc2de86c9150147fe138806b1cfa39047158eab0466033c21c91bc8d9316f45338a9915fa0bac158866105921d24364875305c212ec72382331d051b067108e5f1c1239b473380cf04d601a4077843909761b02204c1eb045d00ee0eb806b082e10247528eaf00760d1c00951fd864e0c3a8fdc267009e47e68de91f786320c3a8e3d1b7237a3ae48d991c6a3eb05ac8f251f38fea1c2a8f8c69504ba0984039828323d947be13091ed83ca08ba3bcc7f50dd51b060a0870b0e1e1ae436086eb0ef2029c00483daa3d7064c13e832d062547a638b81b2a3cf029c8dc8716a3cb01c40a651e383260ca418951e181de029c37486eb0dda1ad435c86bd0e2e1c2c37f81b3028213b408b51c38332465a229c0cf2386013c0d887170e361c7435a86bd0d821ba439286d90e86029c106805b00aa0a742b5845300663ae488a8ea4a3bf1c048eec7cb0e55476e08a805523b31bf43f986d4a3af1c643fa86f6a3ab0fb41ed51d3900e1f6a8e4c0732391474620483e8a25f01d489751cf807a01728e6c7fb0f85472e39680a70d8a1bc28e4c2830455471e8898ec6a38b0ca418751c382f205ec0be8e1b1c0246fe03891bea383076410551bf81e205428dec2972377029c39e91b98fe61ba28dbc0d3052e1cf435a86e9014e10bc8d851b582aa37928d9c4352363340475751af94d2165453251ada34a39228d5c0ab235302b418b51a7850e46960f18214a34720343e9c61b0d9b1b343e951a18caa1aa48758672a33f01041e3519d81aa01828cdc6970c820dec24b5199889e10828cbc07102a143be32a90ee8623190431b83a5074e1124259430f862202dc187519586ee1d3e27184968da31b443a741ef83da07bc32551938b4e19fa8c8c48f0f1a19dc367c6cf0fdd463e26a81a90a2d45ce3b1832082cf04e40b346d38fca1b4c40286550d5545a68b487508a331a4428c91730ff1463631586aaa3171eb43678769064146263698762a30f1d8c36988052305461623f8498a3071984355518188fe45fe2728498a2fb1d8c8bdc8070e8d45e605d8508a2ef14548bac78722e71fec3d451718c9a19da8b7c10f05951e263f58788a2db03dc32547058d9e1c128b5c79f0f5e1d623cbc8070f2d45a640387e48d971b2c3a582ca8fbf130431a879b0fd61f7a8b3c7850f23201c3c851658cce458e08784a4a2c318fc884515f850208a28aec4e30bbe0e04210515b8d5e19fa8acc6a70c32201440387cc8f571454239c7e90fd61eaa234c469015e11ca8abc5610d3a125a8aac66106020b228a9c65108ee12328a8c017004a0e2a8a7cf53048241ba8a6c07303ca0a0c114514b81be01728a4c35707c9340603a844306ae0faa67accf52292163c2cd8d00a293341c2c88cfe99eb33ec67c859519e9451e3578686a28b0a6439287f30e79450e05580af0a0d450605780b9039544fe1d2866d074544f61d2913b8aee15fc3255139816a00a289bc64f0aa644d634887b50fd61ff20f3c1e703d2192a899c443074544c603a8da9225f11141f5512d8cfe19a433583aaa257137c21351298c72191425951278d621a1a892c6690d09448e2788518a243037402e41d189be10aa0e6c1d10156073288fc5e30d3d447628f843f08e1446e2d885ad0cd21a0c349864aa2330f24030452381c60ccc15543e580ea110c1f245218a46148434f51179b4612ec6d4510f80ea0d448875115887a0ee4282c34f0749140628280b90a01444e0ca851f087e141a888c43d07820e921e3c0e1078e017a887c40308760f92886c691063e1fe43fd8764a21708140fe8028a213139c34f5107900e1fda882c2850455440e32686750aa244063f387b38ff61eca87fc6910e761f543ff50fd8c8243ee2f190f989be1a7a87bc649057543d626484c0a1e703e40b850f188c6119c05e50ef8cea43b635490eb8fca43a64038804a1cf193432c8676829703e40a550e58c9a438e32d8676a1c30bc41798b4aa1bf27fc17789c6a1bb12042418028a1b3436486dc5d1163543661008a688bdf17b42f780a6a1af175c149861ea1ab0ac417b82e905bd434e26484ed08f612fa339c64d0ce5434622b845b19e5) (ReplayFast.packedGroup 6 0x214434b92c10cee380c8df8199238605346f48dd1002e05dc48092730252365233bcde125824b1454c8a81061e0ac433082cb0e8e1d2440387fb0fca1d4c17086890cee4a7a962cdf3237e3832961c7950f5e203a6f0c901024e37823c3c7fb0f0d4b067138e0f237e37d46ed812712014ae61178e6297730c645dc92b8a57f184c63252bd9772306295dc6a51c312ee618282fb1771462618f91890ea14ae61808ba2a56f07141a052b5844e1ccc3f18729245a4ace2b58600a563197c27986aaa55f340474b52ad9d2e10dc75052a980e24aa2955c199062d4aa6116822b004602dc8cb52a783a608b2952c18f23e946fe0cb91bea54700bc6ed52a185620c14170529f859a2c7294ec4410c0d1bde37b87f50dad08261048ec314ce17ac534529b9c1216f47095117a22e364a104c2090d914a6609d84f91c314a5e226860684130824147819324554a3e22080bca50309941338e4aa4fb10d4936420984120a3c935927d0516497a93ec209051e49ac931c28b0c0d36be931927d1b5e05546d9527d82be055c6e752639ba2380c0ae8db4a4b7067408e5145885a181a104c209051645148a7c0b90c0d451610486c985160c5a104c45f02f208243649197002e448422f82090d9205e48cb801700e2053434b927302ed3ade715817d1bed1b260bc86c9002e48c475b811d1c893ade19480dd03910826533845f1d8647248e282090d81391692d8de702f637a2360c1791c4205ec0be8e09237e37ba104c2670412013c2de86c10ad636de2f58d012289117e147845e8ef3088c397c0a70ef21cc235ac7f30e5d117e761926b009e09ac93e80cf0bfe4a3c94b806d014e1ba435a878308bd29269408db71b75117e22f86c9a356017222fc1a524d610247618697002e00f48e1817708be4a6431f863707860f042c592631c2a3adc2b68a4888bf00f48f88041007e033c2048ec30c7e18dc3099299075a0f0c22f858b07de1b248a78e44a53346ac03252979a023aa2947c433086e340475391fb81c20f04032519d886e10cc6808dc11d4e0f0435ec03d233917fe93e8ec324d617fc35e91fb086e49da8fdcec324d617fc93e86bd019e47ec6cd806b251947ee0398283045608bc1188023238647ec0348d928d7b033c35e8073050608ac11791f10046009c8e1928f252201a440a812b1bcd4a3e2168433086e10e41f58ea71d56036c0d080bc8d7b4a3c35e84371a0237dc09585fb12014a566808e66a51f01ac40a812b1bdd1af6067804f04d6029c37486ed0d6a1af436a8729251a37bc0958055120200142fb820ca51b013c13580a70dda1af439486e90d6a1cf4946527da4d63b0c93e91c519124a3c949cd011c554a3e027826b00da10dc05386e90dda1ad435e873d0e524a3c710929180e60a0c115823123f54a3e027826b251b48b42f8830f25170c6414e52898fc61ca2943cdef1bae366c942c12902294a0e06580c51b194a0612082371c7549f693e8193065203740e4805d246249fe00b9196a4fb013c135927d00ba02ac05680d501c20c4c8f88db51c5a0c648e480670d8a08dc710527d8d2e005c01e803f238647c46da81731c3a3744701815d048226522ffc19d238a0c3c8d58317063202cc05d82830bfe033c0628c89239e36d22ffd1bf241a1a5c2ff8e091c42047400b805d1bae05c46cd8155025a233293dc71b24f31f8c36c45ffa37e17fc70191bf023a005c012805d07d6373c6c98e13025a16f448045ffa37e1a5c08e8017004a01741f581710bfe1ad436a871724fe49e493e8ddca4f349ec93c527f9c5649f62de8a9915fa04e44d6527b825a369a93cd2571b2a05540d845ff809e09ac3748725014e17fc91652779a02368a92bc04f24ad49d62de8e52a4e7035402e5271825606c2937c43724db3404729526b8812395a934c04d014e485c08d526781a6029a932c8070ea1498e30986111d6d498606580c5241647446c6525f81720c5a644c0cf01963652643cc870be2322292ec5f10531496e0be81831c0536de1198db6a4b3301c2f88c00a4af00bc02a525583260c5a929c7f50dc146ee8dd8298a20f18d434891070fb5494635588058d22441c402524fa1d21ec2926d2391d69492e91c8dc8a49315448e9c63523a61ec2923c0db247f010c04851f980da48fc027819d247239b40c3924723f148fe05f80d3019603147348d9b247e36ea923c19d247239b425d818700da013c8df82310d72029c05f80d3019603147348d9b1b76318c1e092328d7308c4036804f0dd61bb435c86bd0e161ddc394820d001a00448d5831702820f6c059815307da01ec04b8dbaa48b01ac02781d9245a088c921c72724831fd4398523f807a48f61e0805ea42b4854394523b809e48b291cc449244545167298da3245a032c8a2523782f6055c053807f246b1ba43f986de98c701bc01e80909493355c6318139149148ce02f92318d2e00f40ba51d188764742917c1d3045d48b60ec820ca3a301bc8e8522b8d260d0c1875229804608ba913c283045d39d673a830ea44b47d47115223895e142a73ac3291ce9488621b8d011cf91b265c485f71715102676184090d92482290fcb1b043e2a6a8ffc05500060452362c0d308661b1214dc29b014d1d163a284331b49374e02e803f1ba5478e03e8867852e1b843fa873e8d9347c48e482870d2e)) (q (ReplayFast.packedGroup 6 0x99c1368275000a00c498a820f262215ac3058e70843704ac064800b02f202dc8ed826704da382c9888e088233002c0a9812b019205e40258e0700d203bc97c87010dfe1f2c3f186ef0e1a04fc0a0926d00d205e425d8e59034239445dc82f907ae029a005c0b9016e02c40cc819b031e002c962821b02324c147288e591c3e4d049a28e4b255208bc1188023004e053c1f581531ca601b46e8831d266e393499a93110f9636e4372807c9ba304ac97493031ba9046605c80b725fe480c2c3933f0231161e035806d2529046697f818f033205e402585871cc638840648dd10232029a6e8d2ff017202dc13b86071ce10466962818f25fe388409580c92406086c0bc80b100961bb43f186ff022a03a40a781530231161e962818f237e4b9499d821b258a06640bc80b70162012c6e8814f004603a408a87010f961bbc053826f04e2085c2c38ea0a677030499d534b84de099473c4dd182a6480c0cc8179017202dc025934b26760464053826f04e2181c750411984364b140c7817900961ba437687f30fc61c5c37f8115023203ac6e884f303654cee09a814d031e02e405b80c9019a38b46da91d1267638aa9a5c18f0d2e01dc0bb5203a5fe086c962818f033606640bc804b1d3a38d473680c9025601ac1379203014e1bb43f186ff022a03ac6f1520383364d1a10dd2c50016063c0cd819902f2086c72c8e9d1c6a4bfc736806b04de48bc7239203268f4d1c9a4cd011d554d1e05c80b7086e4ccc76342fd8b7a3aaa10dd2c50016063c0cc8179017202dc058804b04364c147288e1f025649f49a093451c964aa411782310046009c0a783eb02a6394c03682fd0fea1b8403e8db92622393418e826923790bf63758719014e0bf40d85345801604d40a680b9016e340472985bd2687181c72e5341805e375210dc0b9016e086c99fc4390c0e46ca99ec2771ce14cee2de932c8437086c97f92c5031e06640bc80b9016e02c402582150046009c0a783eb02a638ac74b8e67019204ac035826f014e1ba43f98717060206c210dd2ff258a04d40a6818f033205e4036821b0b7a398c7108277245e38ee9018e3aa45f02dc8d2421ba45e086c2c391ad816e46b210dc0b9016e086c30581e31c9148be03692ff258a063c0cc8179017202dc91793338b0e182a917cea11c6e39c41379202814302dc05891c1041648bc6f7400ba58a063c028800b014203246448e22814302840c791bf02f24ccc13991db25cb4b940958dd0a65f02dc05891c1041648bc71051db809647fc3d2872d0416003400291da801702840c7819b02f202dc058804b266609cc997800b1c6a04ac8ff87a50e5a4704105922f1cd947fe02586dd0e0647fa997d33304e602840c78179016e012c06480c11b6a4c446e88e21025203ac8e091df0229002e9998273014205e405c80b700964cbc3e586ef0e56082c108800b0ad6029c3059339887246ca997d33301424ce499a932ea42b4854108532f831e02e405b932ea673028453c5333814206640c7819b02f202c402592a31c4e3a74064812b00aa1b5436c87f30fc61bf438d8115023203a42799332a66f0bec5cd53358e3a1c040bc80b1009604ac08a811901d213b4999c14f02a606ca998c6a51ce14cbe352932d8c0e38da050c0a125894cae05580b705554ca61828886a58b46fc0cc8df5016e4b12993d3111b614c9621a93239a0237da050c18f033202dc058804b058a4a8c71380c90256015436a86d70fe61fd437486e126460284133826d1cf2398c9549311045e08c46df802300fa054c0a753238332063c71380c903363a740bc804b1a023a5c0369321886a029a98fc435255d4c7673c82c51be14aae13e92aaa637487438653199772306298bc6f104421cde3d28736a62b38f472f91ed80e647b2989d3131c354bf60f292fca6270b6c738531180de0934115530f885a49bc72e930d84fe181a985d235014d4c263fa86eb014d4c1e017804b0192055402b86f78dee040a982c0c90182387c9528db8a60703b40758e07237e37b2980ce5f05b639e297fc07305010a8e06c82a2a5fb01cc125822ca5cb04a497252fba4f606c270ec0c90182388c70e923f1b694be60778114a5ef0b6c11052f5899211ec27684c0a5e701ac11052c9a592029a706c64d1c194bc617482fb063d4bbe34a826104be4bb613c822ea5d720243a9c7fb0ea54ba602580c902fa06c408a921d0e354b9e3e58734a5cb04b46f452e381c60aaa970c73725bf1e94373523f80de0364129923ea5bb47ac70552db8fd21d9a96cc1f505794b5e34b8175246249ca140c1eb050208ba96ac73700261b0e3d286c2a58b46fc96252d384f6085233ac67525a31a443f387fb0ff14b3e01f82bca59b005c01e92cb82ee053a8f3d1e703694b263e586ee9c6337f4718812b1b4d4b1e35286071c354b1605c819b1bfe1a94960c6071c014646326847909964642367c6cf0f19463613d91a4a2e711cc28b4e0d8caa19d23ccc8090ea31fec3cc4677877e11b20a6ca990cee06940a68aaf05f60ba45408747a5421d444039172829b19dc3a3814d1c1e0ca4706414d8e8e19dc0d28afd10a2063c0a681c5160e13c4264851709e21ea43d687fb0f5e1e64407918d21e91d1e3a38a988fd31fac3f4529f8de2029a6f0ce0f237e37d233bca990cee1d1e1828a808cef) (q (ReplayFast.packedGroup 6 0x16f4627822307be0f8416b82dd0d42056a181c3031c4d17e62de8c4e8617016c0c8819d0142002c05b80c9019603040668e031c4e38d471b8e231b6a38b498891d11c420c0e71582db0b7a12ec627405b8142016c0058179016e02c40258de71bda37fc034830b264a0c0c6f7822f004e4c1470082750bf217bc06580c1264e37c22fcc0b90c6e19042b584b3075517be8e5820c8607016c05c80b72582016c6f6826d014237fc992830b0016379c0348d7b02f202dc0258d011bee12ec2de8c4f0d421a9416b82dd1bea49546f480c9014e1bac3fa870b0e621ddc11183df07c2056e2ee800f06960d34883815b0281028602d819f1bda06846fa81951bd202845dc85f30616002c6f3806904e603240bc804b06061cb43d286f1014e0f5c991430384e60c0410540a180b6067c6f6830b0016379c03481a11bea09cc0ca8de9019205e405c80b700960284106856b0bde182c6f88e011a0237dc21b80a70dd21bac3f987f50dbe1cc41818def05b616f411345ef8616002c6f380691bea05e4349828f06824af49828e010bf2321a185c0b70162074c0ec822f1bdd0286025805b033e06846fa800b1bce37b40ca8de901920284034827302f202e405b86930e5a1c943d287f30de21cf4185931d06820a7495e85ef25810c2e0cf805b032a37a4064800b1bce01a46f681a11bea09cc0bc804b0e5a1e9437880a70e521f8c39986e7017202dc1818def03b20b6c11385fb25810c0e005819f1bce01a40ca8de9019202dc058822b262208c417c8db0814301a41398179017202dc05880a10e5a1ca43d287e30de21d74053830b05b637bc117802707d637dc21b92c080b7016c18192df26064b1c5d88dcf058a0bd4084800b034639ec07782c504e602e405b80b100961d0c16d93350422082c2b581d30c1608bc998533582f21cb43d28703023613cc27a8453037e2fa28e3c437252539ee17a800b03463a3c741833308a639ec5c84bb180b60c0c96f9303058a4b1c02580cb260a2ec46e791c71d8d373e6e792c6a38f01a413991c71cda0b6c53651c782f202e405b80b1045e08ac013823107d646f421b8eaa9763012c13982c501964c149638069001605e405b80b117621d0c35291c726264cbe118822aa58f002c05c80b7258e2e623a1c74317354c0e9818e9aa65b16f47314c8784ea012c06580a70dd21bb43f987e30e7a1ca414e820d0bd215ac6435303816e016c98a930306064954187800b1c0601a40bc80b9016e38941938e2301964cb4711843925224a347105315832a068471352dfa5be0c641878e9aa3bb0e941d680588fbb1fec3ee86349763012c084817900a22ec28e0d1dd23814c0e74e92551c694b7e18182c51c9d39ee0348273016e02c402582db027239b4117822b2622074c1188dc904160304016807d25be1cb2727c2fb14d9373e1628273021205e40258051032a2ec671892f90e021f2c395932e973338640ca8e028e8713ac08486370c8213d42598b988db30c045cc45f386024cda181c0b701720c0c9a1445397620c14608430380b6387c0ca8e59016e495408cc6a51ca1016e08c830300b6114c8fe8e4e88a70c0c08c805b017202dc303926a80b704ac064804b266a4cfc6e7871b0e3a1f8c3e586d90dfe1ca4377874300aa04ac0bc804b0006045c250812b019202e405b804b00b60eb4229931504da48b42b583a888a700b40028001005603240bc80b9016e012c1339303053a029c10681530be6181c2294dcfa66a068409580c902f2012c0db81b102a6373c37e87010fe61f2c36a873d0dde1cac02a802b00020014016803326063a0c2898e7aa60705e405c80ab016e02c41338297053a029c10682310be602443038dca9cf702ac0588dbd1cf64c0c73f4dcf82f2032409581b1036e0684005804b26763864279811701d6373a99fd335025603240058179016e02c402592c50daa1b643f987e30dfa1c6c3a081b703624cec7058267052e08c4119822b1c114cee0d0817901de055408b84f31bc54cd68fe8e8ca58b012c96243039d364cd40bc812b0606032413991da8bdb2fbc2f68bf0a66b0c0c00581190256381c077930f25d14b9616d830a86070694084800b03464b947038e5106064c3e0aa8dd4a60b02e405b8606a50349e43a04303a50236e40058e07023204ac0648179016e02c402581b1041e1c7418182db0f96392c3a1822b262208c414b8e4ca503002c7038069023204ac0648179016e02c402581570362083c38e82db0f96392c372822b046200b403e420f81de01a4940813e82330c6408c830f25ca083a95cc0b70162074c0ec92b8a607105c04952e5858a3a6a940c70d0e161f8c3fa86ff0e32045c901c1b309421434280420f8632046418783011ca1046618c812b0192002c0bc804b0232083c703806925f21bf438087f30f961b543779203014e4a0471c92c580620152940c0c9015602c40258055005600b46dc923f01223934127928085f300b417c5203a4fa39640d08e51063a4c3c726420f801605e405580b71ba2083c1558e0a841f05e46e8820f0256032402592f90dfa1fcc36a932b1b7a00b402a4dd18256032413391da85f3055c03e421b9ce24bf4724411982321a5c0d2800b02e6083e025812b02f2086c97c86fd0fe61b5438087cb0e5604ac0648179017202dc02591db00aa) (ReplayFast.packedGroup 6 0x1ba437586ed0fe61fd43f187170e161cc43bb86ff1c7634040ac8e37262a38ac5d885bd07ba08941f6807b0462025c6da4159826e133c0cf81a102f2012c0ac81551b9a04ac95c92f9094211ec280850d036e16dc6c585b50b7616f474b8d870585362e5dc8e9a8b6f362c75091b1177216fc2db82c29c77002c02d92ff241a05e402580a70dda1f8c37f86e90fe61c5c11c8e631c4237bc73891b3247e38ea17cc00b00b64bfc906817900964c0c99a82f903464c947618271014e1ba43f98717264e47846ff91f71c694786993805b25fe4c0c00582f9264a3b0c1389335241a05e425d8d011c5637dc09591e0a64f4cc425d8d011c5605546ee532580b602e405b933285f3016c99a92ff2606002c90681790096067499182db04de029c99386eb0fea1c2c3989305027e0034113932505f23b1a99ac0b9016e181c99c9346a64f06749829327266338d40aa8de2a64f4c8c992c4bb0d4a46c2991ce9d1a0212ec74b5303a52a12ec73652e98b7a3a5a96fc5eb18a14b1e0778deea407398c1388ea08e871d0c0959203257147de09591f703614b066e78e70a573012c0958116a52702dc153525d83c2077c90dc5dd220d477602d92ff0016472e0a6929b1c350f862de83e09c130b6416a9106841f002c02d92ff1c1205e4025820ea367016c97f8e21001638240bc804b1b76055c3528e6d041f067c6f7812b25f2083c17b81b09cf709bc99e4d7b8256083a643d1fd1d1d08e602d80b9016e08e46438e7926661022643c239017202dc64392210c0e3a12643c05b25fe08e472f826f0016382c16d8d83241a05e405c80b70096029c37587f50e161cc43bb8d011cfa2ec49998e850b7a313c113822507ba1a8c25b84bd001a07840ef85dd027e0bcc8834bb184de0b6c0078011028a0f64113475d8d4a3a0a11cc0b9016e181c3ae800b00b64bfc9068179009610241858bb1262a389c7078d851d42398c74e8191058e37d405380ef0dd64abc3fa85bd09761c2c3988777028a05041ef83e105ba0b5c26d86a100220d341a5823904452ec65d8805b25fe1024185875d00161a4c73d82c71af6380c710834105b6321c60c42c7886e0b1a6bdc1950eba016c20492ff06162ec473d800b241a05e402580a70dd21fcc39e86a51cda48bc6bd8e469cf7002c02d92ff241a05e40258e371ce2065476391b3014e1ba43f9873d235a35ee11982969763016c97f840906161d74005920d02f2012c5d88d7b1c3638dc9898191032a380476380ef2366029c37587f50e16056c0a24d7b8096002c02d875d08124bfc1858bb11af639ec643c5bd0d4a4d240ca9292858f471c21c8c8685870b1c16191069d3f0dcc2b34d7b829a35ec73dce21032a373e3528e6c9af70b6c54c4c87832a4d225d8d2ff241a05e498a8e271c1e36147508e631d3a064498f8df5014e03bc37587f50e161cc43bb92af0b7a12ec1f0834b02820f7c0088145069a0bc426d86a104460b7411cc239220d1d7602d92ff017202dc05886930d2a0694303840906821d745d88c87063a3a8473186111d3e35ec01381e307d6096c74b85bd14cd35ee02d80b70b06085a643c05b017202dc30384090d2606941a0875d17624bfc185800b0d2a35ec6438e1b1ce21bc412d81e300b602dc10a4c878016016c97f920d02f2012c6434d7b8016016c97f920d02f2012c7508c878bea46f25d8c0b9016e181c1498bb124363a825d8c293150e0a4c05c80b70c0e002c02d92ff24364c4a3aec693034a016c05c80b70c0e10241a092ff00161d745d88c7b1836322c10f8e711c12398c352813d02720c14736819f1bde04ac9744bb1a5fe0c7490f8e628ebb016c97f80b9016e181c204830b0d2606941a0800b02f2012c3ae920d0536306c64585fb26263a823aec31d1d421d7421b92ae8ebb002c02d92ff241a05e402591ba8e873a740cf8df48e3f1ba405346f1863a0b6c596430ba69609a4731405b817202dc303805a81430b6c626405b80b606740508119823209d413b8e50823339741398ea081430c2c02d8191033a02840058179016e02c402581191c3638dc7508ec7236601a405386e90fe61c7c3788e71045e08ac0e981e50462392401881f68de3002c70d806902f2012c8d980a70dd61fd438582db236a050c0adc4bb23610466185805b033a028400581191cb23a7470c815b1cda0b6c3788725886e4d22378c15b1cda07640058e1900d205e402580a70dd61fd4398822705f316f49a4415b801638640348179017202dc058804b045e009c0e981e507d6391c7558031086e1bc208cc30b00b6067417c815b0e4a04643a1819d0d4a4ae23a1c43902f2012c03480a70dd21fcc39e819d0bde1a9405b80b11cc639e4115823124b91c9602d819d00161a94707415b8d26016c0ce819105f20d0421c800b02f201ac0ad8e071c1e380c70581d9063a321a17cc4390616002c17c814d1c0e1c94680929a8e4b002c0bc80b9016e02c4025822f2622009c0e98db300ce00b4378c0a70bde1ba42b587f30daa477217cc05b0322067417c86a51c4d0be621c830b02f2012c03480a702b61ba43f986df00b606743528069016e02c4731822b262208c417c8dbe8dcf1a94731415b88720c2c0bc804b00d2029c37587f50eee1cc4385805b032206746808069087205e418186a51ca24ae46c28e970976)))) (q (q (ReplayFast.packedGroup 6 0x184475a8ec5058202b405d83bf08da0fb418d43d38b72441a18dc437014e1bac3fa87770bd617c41ee80110bdd0b06005843d07a1090e0398277014e1bb43f187290dd21fcc39e8d89053a46ec18d8231045a074c0f285ef0416391c2b8856f0582090c883413780e61bac3fa86b70dd21fcc36f91b300d2012c13c9311045608bc6e4823103a600b48da807d07a604dc0095203806201628fbc0af0555477603a91dca3c30d4406c842aa3bb10ec07380bca36734048d951b5805a02028d9c4bb027a4ce40c380691d5e47748d98e6723c23a5c143827d1c3a46d28f0c4bb027a39828d9d1dd027a12ec8d94e1d8192032c70e8e2a9d170ccc74551dd827a12ec0058e61062e3a5a8dace53251a39f28d9ceaf05061a9474b4e618d4a3aba09ecd011cc204f4034804b1d5646cc22091b504c609fc144828b050a3a0c72c8e9d1cda032c0ec818523ba0f5c95a51dd888238a60258e28a36b4a748d9ce611d5601a40258eb5019a10bc35d80bb04c60a2414582851cb23a7473681d9030a38a28d6c3271d1d398635d84bb030e01a46808e609d43032c0608dbc9cc30a14144827f04c602ec0258e671cfa394c06581d90c0215ac27b85ee9c534acc2f74e1da3d639f26c3cdc104ba1d0e11b86f087a31a54039822b045e02f40f283d08d77112c303413d827604f435d828b0e863a7235dc00b0e860c5c74e413d827a1aec14593228d771aec6c34dcd846608226c3c13d0976002c3648e968e8701a416d8e6d00e60a041428303045e396475581d304e61d0c94e8eb48e87012c066842f0bde182e2b5844b0c151aee2238606827b12ec09d806905b64c0c0398281050a08bc0e98303253a04f21e8c0db04c10c0e0398285045e009c22383ea827b012c7538e530896033421882730c16016e2b585ee80770a14303400b816e02e4005803b0182033402d8db31c2a474430391dc80b702e405b813d0326065468083030c0e016c1e88e9d1d563b1c16d85f887a3016c1818d01027a064c1e88c4f0d761a9497446bb816e02e43038ec287a3016c09e81931cc1016e05b80b900b6181c09e819503264bfc37943038172340409e8195032602dc991860702b20be409e819509763aea11cc2f91d5d04f601d80cb0192388c09e91fd1c4904f601d80c9018236d40668e2d23a238ac02d92ff1c424c1471b85bd1c4e04f416d8347189e38a41e98417187104f601d80c9018236d40668e2d23a238ac02d92ff1c424c1471b85bd0196027c005920d0d2e389c18182db1c6a067c6f480ef027a05c470e413d809600c40eb92d5044d00ee02d80b9016e00ec680933323b900ee005805b25fe48340bc80b9016e012c09e803b0322064c0ca85b7266a029c37587f50e161cc43bb9333047205041e892c684733404379820f1c7603bc0a282ed05b60b746c28e9d1d2e16f41f083df00220d2c1a684db0d42486c111420f9c023a8407782db028900ee09e800b00b64bfc9068179017202dc02582390342067c2db93050076340410783d10e161fd437580a71af64ab416d8c4f0e8617ec71b43d18282050c07782db1be9083e05b80b900b606842db800b25fe48340bc804b0b6a083c053403ba60a08e40cf81a1027a002c02d92ff241a05e402581531b9a361c6808d7b255a03bc16d8c4f028a17ec3868e3723621f8c0ab842f07a21aec6e58eb9186a00ec8d64d8782a6373498280b70172016c11c81a10b6e067c09e800b25fe48340bc804b014e1bac3fa870b0e621ddc6c38d011c7603bc0a28e6185b63a6a71dcdf51bee2ec41f04dcda60a02dc05c805b047206842db819f25fe16d471d423980b64bfc6e69305016e02e42db8ec304e208e48fe8e609b9b4c1402d8239266a04f400592ff241a05e402580a71b9a47f40ce8ec30016016c97f920d02f2012c05386eb0fea1ddc09e91b31a0246d400780ef07c237da8dad1b31c4a3404005805b25fe48340bc804b014e1bb43f186ff0dd61fd43bb86e90fe61b5409e8df3257204ac25091b507c23a2a8dac0b900960d1400383a3075a015a8d9c05b25fe39826e6c6eb0fea1ddc385920d02f237340a18141001e1bcc16d8ea11a020f8474b4dcd8de6361c6e68e2702aa376a6e6c2db189e362e68082fd8d4a0bf26c3d1b51c6d1bce9608e628b771bcc053413d8016016c97f920d02f202e405b804b027a06440c98195264616dc981933505b6029c37587f50e161cc43bb93051a0205640ad85bb01de04fa2ddc2c705f31a9475542c7899e0b6c2de84bb097a2ec4112822707ba362435182f324b9056e6ff84bb1bed05660ad8ec6827b016c0bc80b9016e0be40d0819f02b216dc09e85bb1a024ccc95682db1af61d0c1634d7b9c0210dc6fb4743809635ea2ddd2ff266616d22dbc5b704de09c49998ea08b6f4bfc73193331cf504f60ac82f9033e002c02d92ff241a05e405c80b70096029c37587f50e161cc46809333041e04f409f800d01de089c9078e00827b0be40ac820f0dda1f8c37f86e90fe61c5c0d084eb02f204f416d87431c4d083e37687e30dfe1ba43f987170342016c97f8e63041e38820acc159260a16dc163c2c71c6d16de0aa91b5086e34046ee45b5a52a10dc738415985f2068402d92ff264a0564161ce7b2405056617c81a1033e4c9409c81530016016c97f920d02f202ac058804b014e) (ReplayFast.packedGroup 6 0x1e04f80690096001c935922b1d3a39440c38d011d2e4c3408c8ec3014e1ba437587f30fea1b543bb933f068a004473a83ad00b60e92935c431085e4d22915c007261a04649748d0100d2061402580a70dd61fd43bb809f245649ac99b933b1d8549ae1d68069030a012c05386ed0fc61ca437587f50e16027c1a2800f00220e949938144a457340437587f50eee1c2c0c2809f00d249ac9a382db0286054c99d800b014248ac74853479a024cde37587f50eee027c0349337043548ae071922a9d77012c05386e90fe61b5402c80050bdd001e04f8069009602d405d842d1d763a746c281871a02112c74b81191d86029c37486eb0fe61fd436f870b0e621ddc99f8007001e00441a5834d028a050417693471cc60b742de822307be1a842ee83f1220d4d1e163822b1b7e08c41fa8080a67f0f841ed8e6307ea0b1c6df533b87c20be299bc6a51d5639b41ed82c707ea372275dc04b089610b403481850232029c75d8ea4a64f15ac18282129d771a9475d4ea58dd61fd4398870b030a01a48d8821b17623a92974ce590d4a3972752c6eb0fea1ddc3858185085a02bc05a809f00d246c410d83db05b60fb41f783f502863a946e58153008a024a935c6e90fe61b5473a522b8666072273ac04b266d17fe72582c71b71028622786930d2e14ac04f8ec71c6e086c28980a0844b36fc1638e62813f002c04f82250bfe02fc06480cb0182033499a92d525d209f48f5806f1c5a391621f80bc8bff027c2ff8e45267e0a1c94b84089c8b17fc005827b062e4cfa2ffce75013e002c99385070a1a142c25084eb026a014499d85e7267e4d1c988934d2226340491c8e45245638c493585ff238e35ec07792b90dfa0c3c3f983190e2e06da2ffc5e700d2012c05386e90dda1fcc3f186d50e2e1bfc2ff828326a64a3402a8def0006045a9a9d2d51be24d4607792b88bff002c0288313063217fc0db92d4a69b01a40058e551cfe483c68081831d4e10dc94692911cd14d1e99f934580164cf613e8316a6774c9c99d8ec2a4ab498c7614e75a64e39d4723925508124cfa92ad327013e002c283844f0d2e1a4c9a2933e9ceb113c04f800b264e141c34b8693267a3b0c99f93470a5e49541418e750c264d349a7c13b15354d3621980691cae4a3473553478a0e1a5c3499345a3d614ba9a1c0a7242e045a99fc2251d354cf6993933b844a498c74d5337800e016299ace992226389a999c17b062e389a998c07507d54c9e224809e98c32c5c2fb8b1a8ae315c4630531184d609d47264c378d2e1a5403b83f5084e30e42fb8c36844b027c0058225017e032406580c1019a4b5496382db25d201bc22492f91a024c448898e2b1c3e48e49868de91c6e4c9616293158b7a2e8a988c44909d63a9c9078e55058a4c345d185bd1d714be613d80bca5d3370c8898db4a5ab388c8898e7ea58f4ad48898e21058e36d295acdc3058e39a294cce71058e372a934c2db0b7a2a620efc70b0e621ddc0ef42259a02089292ec4331d67391c8d8428180ea0fac1a883e90d2a09ec8ee80bd01b20742112cea9013e0a04112842d05b610dc21783d71d66391c7614eb3801610b4759930d1af239741628ba29d670bd43498bb918320d048898eb2a4370c7460c4225850209bc0c280690096029c37587f50e161cc43bb8225013e11247618e472435493613d8606a437027c00584490a161284140826f00d2061472b81d9026e38a46bc520fa49a37e26bfc04b00b535e691c8e00826f06140348136844b077c75441e1815e02ec15341df85b609bc0c28069097a12dc5d885bd07ba089c44b822507da177400681d703c2077c11886a3027e054c179807b220e35e46bf8043013146ce2268e468f871f0c3fd8ec590121a9a188c43f089a3ae2140cd01030a027c0058c871d8a0c4421984370b6a48e47538073050235ec889926f058a38ac6e891b31cf90c461889203a5fe39aa188cec5013e3a3c907809f030a01a472b807304ee012c05386e90fe61cf400592391d020c441168231052e0a642f58bb886231bb43f187290dd21fcc36a804b004e074c0f2820d041615ac16283111bd60eb4901520f80e6027c00591b384f246b634b86930892141c05e80e701c614ba747c27700d206140058e4b247211247478dee9d8b027c6438ec29d1f142c07782c5094249a210dc6ed0fc61ca473880730502397417a81190016012c10d827903aa08bc1058023058a04747004e478512181a643c44d007639aa399c2c523b50c6e13482731c9904f6226930c826f03bc1629268813f340409e91b31d8e01a475581370192032c0608e351d0637248f58e9d058e39b42de82db013e09ec2918e8e813f032c74180c11b920b1c736809f1d8e39640ec82270e661f8c394831b0ae317c4632431b813e012c91642c784f24c4209bc13d23663b1c7558437026e3a741608e6d0b7a0b1c72c8c8708110b1e09e91b31d8e0b047368069026a0b1c741928d25322a62163c00b04fa46b418942c18016090e1418316826f04f48d98ec7086e01a4025818504ee029c37587f50e161cc43bb813725fe39b42de82db058e089c006813e826f04f48d98ec7086e01a40c2804b04ee029c37587f50e62396409b8e6d0b7a0b6c0ec8226826f46cc72c813d1d8e10dc0348185009609dc05384b7097a04dc74182430c26)) (q (ReplayFast.packedGroup 6 0x12c0a18119014e1ba437586ed0fe61fd43f1873d0e161ddc39485f9041e3a647288ec31a023a5c91683e10ad60d1c6c2d1151d25083e04f811905b6313c680820f24ea3972107c2c3242a01a404f82db028a03a4005804b245a38a408e820e8bf33a6c72b82c3242a01a402581430232029c37487f30e7a47ac04f85f91b0a3b0c714c5f70be2493462745f98286027c7388e8f0bf1361603980a70dd21fcc39e85ef03a617cc1168231052d1a8611682312375050e1619215000e01a422586a1269636140a18ea51ca1050e034804b014e1bac3fa87310e16112c8f5809f05b622440a28143001a054c1108231046e08cc7148e6e9b0b0b0c90a8069000e1a849a5844b1d4a3952350c44b0d4200ec73146a19b0a0b0c90a844b23d609a401d92951c961a841d680690096029c37587f50eee112c04f86070c0202b46bf846d0022475290ac18502f64cd47124e6f9b72491c71c4d85a3d60b0c72a8e691d3209cc0398285045606149114bb1887a0fcc9088e5e87e70a0c1e842c3813e002c161842d086610bc93591b124ba498c68092391d2e394c6438df707e30b6c1a6c2c517350b0e04f8e6f1d860b0c3098afe8587001c73782c31d86002c1a682431cbd0d366808e7d013e4842161ce6f013e47ac1f992ff07e20b0c3098c5105b639aa161ce6f07e64bfc16180690096027c8f583f1030a029c37587f50eee1cc438586e90fe61b5409a834c87e72ec400583f31cde04648f5809f00d2012c90a8ec31ca20fc43098d8500e615ac8dd85ef04624a9a90ace6f023201a402580a70dd21fcc39e91eb013e48543098c51249b0bec14e52159cde3b0a5d8d1eb1cde027c90a92ff05860fc40c28bb087e33b0c73186131a020fc25d8c0690096029c37587f50eee1cc438586e90fe61b5497f8e6f013e04d42248bb0a42b1124712809f1cde47ac6808119017602d4034804b242a3b0c74b86131ab246ec2de82310456398a90ac449017602d490a822b244708c4034804b013e17cc8de521580d2012c05386eb0fea1ddc398870b0dd21fcc36a8e6f013e04d45d8c2d70d4a0d368d88e7126262ec41a68c5108ae0f6a8f5c0071d0139be7378ebb8896498a737ce6f1d67112c7234e6f8016112c73783f3830a060c1f94e6f9d66112c0348e6f1ca200ec1338ea51cc539be034804b1d6609a405386eb0fea1ddc38586e90fe61b54225809f0c0239bc16d834d028a3144007800d08ae35fc1ed926c9cdf112c3008607050a1a842bd83b51cdd3ace00380691cf20614225803b1c8e397c726831b1d4b07647144d858c260b723aece790dcf1d7474246a180d2392c9598eba87e33a5c2de8d58869b027c034804b028a000c02c42dd9ab217dc6ab4281a6223b0a050c2db1521001e04f800b000e09ec050842d05ba181c99c8ec3086e0a0407380bd0bf622e2140ceb51d4e0a0428342dd885a10cc2178eb28143001c13d800b062e0284003827b25fe027c005821b0c0e0fc41a682dd0d410fc674c8ec301ce47741f880bc8d431b9c738421b8892112c2db821b0bf31a9416b45b7889610f475c42dd85b6224435280bd01ce3ae2050c00704f6002c16e80a1030a060c99991eb07e738949118df481430284003800b04f60c5a050c2dd000e09ec04f800b0142391c1a68ec31d3a34048d683f18bda3a5a1a6c27b25fe027c00582d71cd60b6c44891ac85af39b47638d0105b617e475540a180d2012c16e800704f616dc05386eb0fea1ddc97f809f069a02846c28e631d86340416b8e9681430b74003827b25fe027c09a800b0142038c05e88910d4a4c4a050c4eb0d4a02821a6c2dd249a001a1a5c3f5114d0b76003827b00160c5c16e84491c490b7600392ff08960b0c04f80690096029c37587f50eee3a946c28e631d8634042248e971d3a0b5e2de933f189e0f7c1a5834d05ba0b5c35083f107e6441a752c00725fe112c16180690096029c04f8ea50d4a485416d92df189d48562248e6c9c4b06140c38e9c800f002c99e80068e4b002c13e8313064e47ac712405ba42a029a003c05b000e10b498682fd9a024ab2003c00700b63a64034800b00960bf474e9335087e05ec986850b0232128405386ed24721f8c6fa86ff26a10bf6003805b1d32039c6c28e51013e01a4005804b030e0bf498681191d86029c37587f50e161cc43bb8d011d2e17b405e82791cc607642de83e1189e088c1ef800f06960d3416e82d70d4217740a084db220d17b6039932d11710bf6003805b043710f474c405b813e002c02d842d04364c3468092391af63b0c93782c50bd9086e10d93390e4a3b1a10dc42d2619016e72b805b000e11240c280690096002c04f930d0232029c37487f30e2e141c286850b094213ac0288137241e444c91c8de91c6217cc0db405b80b64c34974800700b64c3408c809f1a02086c99382db05fa313a993c00b24571a9475a8e6d01ce39d210dc18500d2012c05386eb0fea1ddc398870b013e3ae410d91b101ce0b6c0ec8bb107b622440a1822107da01ec0a98231012e372a02dc007089610f475a86a51d71001e74d8007085a10cc217930d2361001e0c28007089e027c034800b00961a5c349805b0a16141c250930d0232029c37587f50e161cc43bb8ec31cae340491c81371c7614bc74780e31ceb01cc13c80bc868b01d41f4405b8892) (q (ReplayFast.packedGroup 6 0x17bc10883d5000a075416280811bd6093c6d8420b809637c46ec834d1c990456038800b02a203a48df81150b69016e003800b1c36085c7058e131c0e01b421b805b0312003c91c8de680b7032c0398007029a012c05386ed0fc61ca41f98de7058a016c10585e903a61a821f9c007001648e495d43d187a23802185ce7d1cbe16f474240bf8896391c18591bf017e0fae0c48dfc817f0144225830b00e246fc00583e902a2181c14280e90636012c1f9850b09420fac7258ded1baa394c0358129022e1bf438087f30f961b5437780bf014d0fae22586010896002c1f9850b094201441858071237e0fa40a88607050a03a418d804b0ad60fac916806b03b21cb46bf87a50dba1c0c05f8df70b6f0b1408d40bf80a2001c0a68693085e0f5c05f845322260d021f9c05108960c2c8df83e90c0e0a1418d804b07e6392c9a08ded1baa3964035812924fa46e21f9c05108960c2c8df83e90c0e0a1418d83eb0c020fcc0ec806b009615ac6bf922d086a1cb46ff8de30f4a0b1409491fe87d7375c1f58dee8813394c1f9cdf71bba0fae162812923b50fa600580c901964894750409fa37e375c6f7809f1c950c2e0038e16828b4d2c1858e5e817f051472a8df91bbe027e094925680a3001c0a6822500a23b0c04f85bd255d027e028809f04f2398a028c22500161a5c34a805108124bfc13d80bf07e6085c227807507d20fac8f092f888133404112811900a2001c0a6800b081201c48df8151017e03a413c85b50b6e16f475445b7a37e399c6f78189022916d60258e011ce239740c482c501464704380411580e2002c0a880e9237e001c0a6804b00da10dc2de8e4b1bae37bc09482c5022a1c043e586ef014e03240608e2123ea36ea204c0070016386c10b807304f246b495d40bf8d2e02fa10bc00723950146003814d042e014497f85b7242616f4680843d1d4d0fce003814d0016385470d91dd25350146003821707e6003c05d80b5044a002c08c8409237e054401180e9045e3404028843d0289102621e8e1487e702ec05a8007029a002c21f8311088a385475381510b7a008c1178e68842f02ec05a8225000e002c224800f08124bfc73d83f3237e0544011821725fe39ec003800f019a10b40a6804b0b064b0403580a70dd21fcc36a8d8b0b6917e635293488b6b03340258e011bca3b240178129076a015a204c0070892003c1128119019a02ec05a800b07e646fc0a8802301d208bc6808051885a001c0a6804b00a201ac05386ed0fc61bfc05185bd1ca637dc1a68ddc8147012c7008de5069a3972028c42d017602d402580510146392c6f7806d058a029c90b928687e7033421680bb016a001c0a6804b1c36340494d8e1325fa0b1c115806d1c0a36cc11880a700620fd491a808087c306247008df707a316f46f7434d858a4a12161c6970d2a01c403780751b66109c1a58e12858309cc72540bf80e2479405f80bc844b09fc35d4145800e002c06480c1019a38b46e191f51c2902fe06c80e302ed0296220930c813f001c0058e0f1cc601c404f40a3800e002c7098e67013f48a40a8400f831206346ff91bf1c31001e005809f000e02fc06580cd001e028c7508e7f00de474470e80a517623b0a052c28b251d028e007800701921c92007c0a5013e001c06580c1019a003c05181451b7e3b0c8e892111d2d083e3ec876d0ed60c920a2c09f0142029600380cb019a003c06480a525aa1d72052c0070182089400380c101920334963800f2532002c915809f000e032c06080cd001e10f4051ce7f1d323ae495a82db189e16f41e8400f801e110498680070196002c04f80cd028a028473c400f800e033406080cb013e39fc74c80a12569001e04f800b000e003c21680a50146083c761840905020f841f982c10b69083e051800f085a498a051c00f000e027c349820f01464ce414083e105860b6c62785fb1d8e444c1a08e3705fb0c7460842c3801e0bf4051c00f01460a248a240a3869a083c00780a3014a10b4161800b009601442fc931f1ca23a742859335222612bc2508df51c6203bc95c86fd0e021fcc3e586d50e56015491680330ad636122fcc20f05b6027c54845ed846e2cd21a6c20f001e10b4161809f00163a6472382db1caa34047538435069a483a229c5f308a5083e0078007013e1a4c107933905020f8476184372692444c1a091c71a023a5c18e845287c3003c1618eb9086e0f466808ea685034884742420f801e00ec94a8435190e39b201dc42d0075051673f8e5f050a0f42007c007013e47ac00781451d861024140820f0583012c0288a9115fa17dc10f85bd1b6d083e003800f028a10241408ec323d60b0c04f8069026a002c025820f05820fcc7258afd0bee17ac94a91f9240e029c35c91ba8583003c161843d041f0b047344145801e050e145800b062d003e8f582c3000e027c034800b009648540a192ff0616029c37587f50e161cc43bb820f0bf2051474c8ec31a023a5c2f685bd07c20f7c007801107da05041118153046208dc6df80db012d051690a806905b6051407680ef1a02379471d86a524720b5a2fcd2030285083e161921500d2012c8f5800702864bfc18580a70dd61fd438585f91c52083c74c4e2985120b0c04f806905b60514076929d1bbd17e697f8e69041f11047234143858648548f5809f00d2) (ReplayFast.packedGroup 6 0xf66003805b1b450d36073843d01790d2e005807304f2056e0ad822e80b7001c6d684371b32013c02d42d597da30041ea8bd085870b6416a86a3220d0a1e0738e4482b7037c04e4143800e36b409ec6a51b51046e005844b04f2181a074c6950d2e109c0ad8df91b620fd461a83051795027600c805c80b7001c6cc8da51b2e3634139803707ea031c007d30b0101002e005800f239606140c18e25247237d2007c05b1c1e04f4007405b827a3892005d20d000e1a5c349869500b602748e580e90016368474b8ec301be16f4744811b0286086c283852f0782018401f803d246236bc12f8e3f1b7e08f44e2421b800e368499182870782018401e92311b5e28ca0a1c4490285046e06f833300f3086c0e4400b80160b6c03c8e531bee3abc02781d901de0b145d186a50bee3aac10984490a161cb425087a50e06046a03cc2db0016098c06f807905860d2c62783d10b7a0b1472e434b85b6098c06f80790532141c72b80df05b61a5c349804f058a38041e88d7b1be6077c5dc87f518321bac19980a70a5e37a41e080c300c200f46d842c38892050c160c29905ae114c35283331d210a6625d815b058a396203cc2db10de21cc5cd8ba307ae12ec1e885bd07b203bc72e8ec70892076428584a1026e046c38086ff0f961f8c35f87350e1a004c110813f005601e411881530122372a144c9cb0602277a131c0071b3236449928dac81d302748e5805b0016001c6cd8e631cce392c6f78e7101be10dc6e784490a16128409b80e922260f0471080c31b76089601e806081d3001c6cd80df0d2e1a5473480c71b7600f40748421077a0182074c03d00de037c96b8092817f0b6416a84bd096e1a8c2dc85b3220d027602d80070d2e1a5413f80a5017e05347078e131b26381c6f38e1501be0b1422580bd00de027416140bf814a09fc02d86970d261a5405f844b01d246b4283806f084e14bc74d82db10e6224444b888f06020f54745888881d3029413f86970d2a03a406f80bd00de109c1128e9726463a641a58dbe844b0b6c4398891112e223c0ad83d5058a394a074c0071b3236446d0911707e102fe052827f000e1a5c34a8d9b1cc6399c7258def01be0b1422580bd00de220443e809d884e0f5443c405b80b608948e580e9017e016c11291cb247203a406f800b04c63a5c71393231d8616f414383c12466027451981571b7d0a1e74e8e270d2e1a4c2958e990a26351a131d2392396483413185f905b648e408484370b7a224c62784bb03be38d43fa86eb014e030c0688dc9241e0f0404e426385b648e406f8e3702b2082c1e09233013a279c121c1571b95082e76386970d26082a10dd23100b9082e295820b1d7108462de8570828710f40a186930d2e14ac216800b04223a7472c8ec71c6a3ad416b804f01a24c240ef42118976086c1058e271d86144c2de8d4684170b6c3528c4d0a2638da0a1c2391d2d03a60038da11b4636b416d85bd189e48e488b40bf823a005c89040a3800e36540688da4813f183c601405b844a016a04ec03d01be018202dd2390de5014601e92728017002c137826d1ca1002e1608e62800f0144003800b017d001e68080510016082c03881510046489c105800b237e016c0288007029a050c761830b042247d48f88209013a16f411b8dc0813b01c4005815101d247940a991bf014602746eb809f1bde00bc09486f6842f1f2c37d42118146001c0a686c10b7a3ada0a1c14300a1082e028800b0486014475d821681473404028800b014602fe14383168147014405180bf25560fa205fc0cb0192014400392dd1c05028e028800b0146098c18b40a38146001c0a680bf0bf63b0a05fc0a3085a498c02840a380a202fc14180a300d601b473340a3800e053402d8051014602fc141828b06163b0c02580a70dd21fcc36a809f0b7a4a3472940bf80160c5c02840a380b601440038e0b1c26381c051842d086e4952051c0071c2601b4028800b25221b2410b405ba68a014602d92af000e016c707807100160544011814d00a2394497f8e630b7a3b0c144821480a301b4003805b1bc2383c0058ddb025247940a9805107d24a8c92b86d70fea1b84051818b02fa3a74713933523ea36fc1fa807e8147014402d8e79000e37847078071001605446ed812907d2495c36a87f30dfa1ba4133806d01d2012c0538117085a10d4250850b1d39016e6808007029a02fc02d92ff042e46fc1f080bf00b64bfc10b8071001605440748025004601441f491bf000e053473d804b014646c46fb8ddd1cce00bc094806b041617ec053420b80961ba437687f30fc61b5437f820a814702fc02d92ff042e01c4005815101d20094011805107d246fc003814d061639ec025869300da0f4405180a7086a10dc1eb842f1bca3b1c75c812922260d0471b831d127d028e003814d25fe0f4402586e90dda1fcc3f186d50dfe028c2de8dd7005e04a4105c057022e0eb42508115842a02ec1d140a38dd21fcc36a804b1bca00bc14c405b817e014408c805b237e0fac02880bf0232016c1f491bf081202fc08c805100b6045405184371d85028e954806d00e2002c0a880e907d246fc02580a70dd21bb43f987e30daa1bfc051820b04224d046f68dd5053304a402a421180da012c05386ed0fc61ca437487f30e7a1b7c1188007029a0a648de85e90be6))))) (q (q (q (ReplayFast.packedGroup 6 0xc7407480d5007a0f1c2268507247a14ba1ecc59722b10f1e60886970d263aac2788529182503a67338e7d0d2a361a050c00b01d20f1c8898e6b1d02084414c9113000e445c050421185b6002c18d818500d21a5412e83d9042208dc0628b3510c22cec25d83d71cb2029c0ec931687b3001c88b85ed1b190f1e074844100160c6c0c280690d260d041e38e4b1c9a387c16d831d019e221460c8c1107ae12ec0538e590dd2141c3f9850d0e2e4c3c0da43c78d26002c1a080e908820c6c0ad85070a1a0b04028834a869b1194030434b800e369a17ec00700a23672160c04f030a01a434b869504ba05cc16b82db03b20bf4160834b1b6a08dc0628b3b04420f5c397434b86960b6c16086970d2a0c743788c1914920f5401f8c0b078e10a21a5c0071b2a1d0c6c642fd85b6013c03480071b3a388c6de80e10186055c4da89eb13ce08f41ea83d7246e00d46e942d7830a01a472f8dbb1c42055c062831d05ab06d44fe89f50e3a0f5c96442438dde029a0adc69300160d040ac80510d2e1a5412e817302b60b6c12182c1097638d43a18dc88583304459a831d046e36d2121ce231b7a3a0c0ab84bb13cd056e72f8dbb1c4239b40ab831d097627d20acc0071b3636746ca911705b60bf2074c00b02b2056c72582db01d20a647268e4b1caa1a5c34a825d084e36e41fa8237166103a60ad8e4b05b6002c72686970d260d0470f831d182212ec0748e5882b7002c0ac815b04860a6416042c7885e499a160c44d0a0e143418d86970d2a09742138e6b05b60b0473f8dc3046e2cec59a83d516610b066e2842f05b60374027818500d2031c1fa80a716621ba411b823d0fe638f43c1803f08ba0eb402f424384860a6601e912084871a5c34a825d084e090c16d8211053239fc75a823709762cd2108c69504ba36f46e484bb04222cd214cc3f5166230d411b84bb1d05090e34a825d1cbe36ec7368e6909760fd45ad82119492068e01f912082b7002c0ac831b0d2e1a4c1a0815b01d2013c0c2806902f20b6c0ec82110dd61fd439882210462068a108c2111cfe38b475a80cf2641084621780a701a6034471141a3807a035403786970d2a318c04a9233077a10820bcc6930d2e14ac72f8e211cda39a418e84bb0a2631d20adc69300160d0434b8695084e05cc074869504ba1a5c349852b02b60b6c1a684bb13ce30d46268c11166a01ec0d58db482b71a4c34b852b1cbe36ec7108e6d1cd20fd418e851318d9056618d818500d2001c6cc8da51b36367402780d3085e0b6c0ec80a70dd61fd43858731044208c411b82331b1a365c037804302b2035c6c7809101da054c09f415985b61a5c34982f901d3113402dc52f0a0d002e00580b1016e05e402d8e0f1c26381c036804f04e64c148e58e1b25fa0b1c115822f086e38146d98231003200dc074800f01861a945cc40e9800e364c1fb83f51c220f1c70a405b8016016c074411b9d323a5c34b86951b7e109c0b983f502ae2862074c0071b4202ac32192cf00b9027e01f914a80b7002c05b80b1000e18fc31b83f300b6368c7298eaf01d237dc162811b1cce08bc01383eb0b163ab4888856d013e3a9a08dceaf05b62e8c08cc5eb174903a61f9805b1d5e0a64005405b87e6046400580b701621a5c31f863702b203a40ca811b25fa0b1c1178173004e016c1218069000e36646c88dad1b2a365c6c6804f058a10dc01b81570186276491b83d513a9016e00580b70162046c117822b04621a5c0748195058e05cc97e821d0c6e05641f9806902f218fc349869500b6109c1f5858b0ac619fc0ad82d5060a0fc41628e55186e17fa0adceb91b963b241fa8cf48237002c074819502b20fcc055811b02b60f04112869702e6068c16d82110b7a36bc4f542119cba38dc6e58e01058a055c4e541a39ce236047258dbb1bde3884162815713aa272c05f89d882b7046c0ca80ab0c7e18dc1a5803d07d2162c1f082db042218fc31b858b0d2a1a5c72e8e011d920b145d082dd174a10842cb83bd172503a631b815907e6002c0bc80b7016218fc0d1815b043a4bf4163822b045e08c401380e90286090e1f5858b222103a6034863f0c6e016c1f5858b01d1056e96082db05820f620acc3f3001602ac05b80b10322067c0ad8143078248cc1218019007a08bc0ac4243815601820acd2c105b6056416b86a513ce090c71b41598976056471a8dc90b7a055c4f543d997462e6c0efc5bd02b1056e005819f03220fcc08c8179016e02c40a1815b00d20f6416d820b1d8e0b5c71a8eb5086e16f40ef80d10fea1bac44980a6841712ec352820a87e74c1400543e18156001c8e78d9a86971a5c34a842702e60f8416d82dd07e20b1472a8e1f069636e21f8cde91bf20d2c6d843e19cd238847258dbb1bde0fd40ab82c513a10f6634986970a5639a471093031cda144c5f4830518990d366e48e351d6a0d2e0ab83f513c50be634986970a56001c88b8da91b4a36542898c4c85bb2e8c5cd83d517290a660cf82f884c70b6c98a411b800e366c16d82628017002c003834b1b25002e005800706963682005c0690236002c0398279045608c416392fd030a0d341a583d881d31a5434b842701d20f8416a8299058a0b7472a860f1cb50b5616a85f724b10f8672e82c507c10fae06f801907d30f0c03043e19d724a640ac83f51795) (ReplayFast.packedGroup 6 0x36740ac91b307c101e603c800b000e02846d0407980f2001c6d180a1001501e600580790142001c6d6800725fe49a46cd407980f2002c13d929680f3002c97f800700f2368474b8e6301be3acc76185bd043501e600580790142050a03cc00b25fe029403c80a1813e037c13d92ff0d2a0a9c04ed1cf04bd01e60038d9b05b60be2005c00b1c2d017e039910480173a6c034800b000e061418d80a101d204640ca911300f2368c7298e7d1d5e3a9c027843301a6184c05386e90fe61cf43c1809d01ba07240e792310a1a017a04ed28b1cf901e600580a101d2046404e819500f20d2a0adc2fb05b901e606e807880bf017c1d68460813b444c18d818500d20c640ad84370422088413180510346037403986950139098e0038d992416369402780a70c261ba43f9873d0539084603481850636056c34a9113042208e40d1825b04c6392c71c8e5505b608cc3098b3c84c7444c11c81a3086e0c640c2806900a2013c52486c51b860b5c7214239800e366c6d282db0b7a4afa108c28d032a001c6ce830b2602037444b82c082b70c648898195000e36b47428e5d1d7203740d1842f01a6392414c82c31b9608c41198c631ce2071417e85068233028411c815b01d20284003821102321a946d480dd00e6068c131805c84233b1c25d845282b703a4050800b0636061403480070632056c6d18e531cfa3aac0d1804f2672390416b80511b81056e00580e90142046414d821100e61a540ad80ad05aa068c04ec261013a08b216bc241018a46f216ac00702790a6e11083190636061403480071b5a3b1c0d19339053201446e542999c92031412082c2844301cc0038d9d01ba068c1108263803200f4977822c8443001c02e8d9c82330284074811904230a640a14119801603a474080a104221bca074c0a100160c6c0c280690d260d0407480b1016e04647298e7d1d5e38ac027831d019e3984755819f1bee4af41628b9105b617ec2f58e67265e0a6a08cc0e9016e02c4349800b0682028416a819f044208ac1318e1f1afa38dc6f482c50231098e1188453063606140348263063a033c95e83d705860c446f6804d05ad0c4695e804f05af17ac14d42c39cba013c8de42639c9a360c742931d0233098c5dc82fb0231098e22984b7097a0b0c95e42218d260d0418d822105ae387c7108e371bd20b1413142d788a612dc25e818500d20c7406792bd07ae0f4402680a70dde1f2c3af82d70b7a16e42d98d811c960b1409b8b910cbe382216bc1851cba39c416292e485ab002c05082d70dcd077e60881df183103a6349800b0682028418d818500d2001c34b80e91b46394c73e8eaf1c56013c18e80cf05aa01cc7308eab069a01dc1e985070a5e0c4438e87cb0dde467405343d3885a0fa21a6ce7d1c56033c03486971b8205cc0ad8157017627f428385fb0a1a479a16ace7d1c560c7475786930682399c16d8c19050317ac60d40e98d26002c1a080a101d20a0416b82d5069a001c0288d94858716e42d982c317210d36039831b030a01a400386970d260c74067834d1cba366493784490a0e14bc188871d0f961bbc053804d247237b21a6c0cf063a01cc0c280690d2e1a4c027834d086e029c37487f30e2e0f4c1f48507062214ba1f4c04f00e602ec115823123790f4e0c28069019e013c21b831d000e0f4c28584a1026e48e46c843d380e6001c05d843f045608c43a2434d809e033c18e8073030a01a400386970d2636b417e85070a16128429783110e361f8c37f8d7901de16da188c50d01aa00f40da8153069a024a17ec04f00e602ec188822b046246da16ac4eb06361a5c0b9815b0176141c285850d09420b5470f8e37238e36d40628137247237a216ac18500d20c7406782fd1b72055c41382d485fb0614034804f05aa055c6e58437026e492c6d842d78016028416b805102850b5e34983410d2e05cc16b8e370d4a38d216bc31d05ae1a946c48dc905b3055c4fa89df017e27f216bcec71b9612ec0ab89f485030c6c7268e2305023a143528e8305fa36f4061815b0176142c2508137247237c20adc0730d2a47bc11540e98d26002c1a080a1051a08840ad83e101d201bc06a82c1889202f2074c00b01421a4c1a082210d2e1a5412e817305ae03a40ad869300160d0418d82d9087e141c28682c085b31a4c34b815b0892016a16bc69504ba0c6c7388d811c9638846dd804f063a055c16b89f5136e277c4fe84c9097a174417582d90d460f4a1f0c0071b5a366c6ca85bd05b6486a110c30b26024c62050c22101420a148a742218d2a002c0508073050a08ac11781e504c2088406b844b01790886050828500e608ac118800b0636061403482211ca639f4715804f063a033c01d91bc8443002c0508285229e1a540398285045608bc0f28261003208c418d818500d2001c01d8221089a02f406a83e11b390886349834106360614034822124e60f860038d991b2a3224027831d2379088600386970d2636747118e8301aa12ec05e84410a5639fc2898c7505f63132050d305014103a670f87431b710286005831b030a01a400380a11b46394c733804f03b20b6c07482991cce39f40038da30d2e1a5412e8dc1046e031459a82210e621fd437580a709ee3aac8898ea7084e2cc422883fb165e0ef475140e99cce0b6c0038da31cfa1a5c34983411c56)) (q (ReplayFast.packedGroup 6 0xe2a380c02707191bfe0f382068dfb17e48f446fb822e4c6c0a046f9869e0eaa37bcf8d02523ef202cd27900b1141622585048de710f41d546f18bda0fa2377c5d307c111763c1845c8ddb0de42ef91610ac11bae0bd8155005e06da374c34f07191b9e06d841701291b861a7838e8dbb0fa436bc5ed06410d4e1aa83530c951b560218257083e0252304c60903ed1b261f385b50a291b1e13380c5006e0904362446b81ca11aa362c06723c5003e033800e8bdf013c2f746c380d64bda09bc273026d03b607693068d8305f46e846bf80ce46d235dc26d24891ae6003911680b3012c02c40558096015202bc04b00ad04fe034813e8103019c040422380d6088a0a0c069028101f6033807c87bb01b41ee4213809e084a106c04f0419045e026811687b701b41ed43df80da0f7a03fc06700fd1246328849089271944249448f8ca2123a113c06b044d1236328848c8d6f438486f45538c9e154a2a7c64f0a9d154632785508d471fac3de46a18fd61e4a348c7eb0e9518d63f587b487c31fec1f0460b8ff61dfa304c7e30e4517fe3f186f88bf31fcc38f45f38fe61dd22f6c76d0ed516e63b6875a8b6f1db438345b58f5e1eb22d9c7af0f3d15c63d787948adb1ebc3c644bd8f5e1dc225bc7af0e2911863ea87c688a71f543df44518faa1e02204c7d50f6d0d36403834c87e7201c3e043f18f961e8a18dc7f506350fae3fa872087d3200c34843e790021a421f0c7f90d210f5e3fb869087a71ffc34843d18ffa1a421e3c7e10c690d363ed863480271b1c009431b8d6e004a0dbc0c9009606da188c04b02f6032c096802f02aa06da185c66923250bf6335868285f301cc8af42dd81ca447204cc06f01310256037809485b301d41f3422f80e608ba114c073045108ae039822a845b01cc116409380de024a048c06f0121025e0378096829701c40a5414980e205220a7c071029d0b5e03992ec85ab001c93b42c786ae44ca161c0071b590b060038da48537001c6ce4299800e366a140c0071b31098e0038d968473001c6ca4225800e3642110c0071b1d086e0038d8c8423001c6c9420b800e36820efc0071b55074e38d81b0836f4bec02a41798faa1cea0adc0cb24ad054635990f8828b064408e41438bc6096a09ec66b0cfd046e35990fa823302b430440e9832a142a05fd2e70e1d029e072846c814b06248ed40a38ec21dea050c09d23fa002a03cc7f30e11016e00986c30e59002e02d800b00e2001c03c818f02a2005c8908da31b4201b40c791e502a647d48df80071b3a36449418d8d1b1e09a40268189006a028403e86e10fea1bac16380a71b4a10d48898da88143001c11882372552366a03cc00b000e029400580070146016c03c92ff028a1a4c1a0800b014201b48df80071b3a32246c88d95009a062418e8d8f01d6049c05f819b1b5210d405386e90dda1fcc3f187170dfe06dc08b84ed08a502fe00391bf1b22013403691e502a606c438d871d0fc61f2c37f86ef022e029c250842d086a142c6d440798016001c03c80a581423682051c0a11b4501e6005869300b60d0403c80a181461a5c02e92730156028203cd1bf000e36646ce8d911b2a0b1418e8a6e80b7016c0058135029a4b4c00c8023232e02ac02e805b25fe001c6d18d9b1d6616f46d6405b801601c402d818f02a2008c976800b00e2016c0c78151002e038c003807900ba368203cc071031e054400b91f5026a05348df864300f20aea04ec0071b3d01e6071833300ba114c00386970d2a36646d18d911b360b141ea85bd013a36b4052842680b7002c02d800700f23682051c0710d2e4b32050c17723c9016e02d800a813b056c5d5405b80b601e606f80710d2e01748e780172595016e09a814d237e01c40038d991b4636546c8827302fe0b1402d8dad0b7a366c13c822f0046465c0cd813c80b701b4027800704fe02946d280a3085e029c37687e30e52016c10981d303b208bc6cd405b84fe182a005c00b25fe016c75991ca80b701e4005805b013a39e40038da101ba4bfc7318e970d2e1a540d1805d1c7e096c01e9231008208cc6ed8dbf01423a4a04ec0071b42037497f8695013901e602d80790c86068c15e4079817e0b6c03c805b00164bfc0748a91000e46cc88b40e9800e36746d18dad05aa444c11c40bf80b6002c97f8079000e366c06e8e671cbe1a5c34a81a300ba096c01e92310082375c6dd8a491cca0286214815d07ee26ea03cc05b00164bfc34a80e300f202760d1809d01c609ec153407981c609ec15580070666367a02dc00b25fe001c34a807900b6368474b8e791cc63acc76185bd0142038405f8061007e00f4918825b149236bc4e240bf800e0f046d040a180b63a5c00592ff1cc63acc76185bd1c4e001c6d080510235016e34980790682002c97f805b1cfa38ac733831d05b630641e391b305023aba02dc00b00f21a4c1a080a101d2016c05f82db028604620acc1e3040d02fe070869306824bfc72f8e711c420c741e082251c42360434b817305b236ea02dc00b00f21a4c1a080a125fe03a405f82db0286056402e86970d2602ac057805a817f397c7388d811c4239a418e8613191631ec05f8c1a82b305e410582db1d0638d418e81de82871a5c34a803d246201046d7842913ce27ac1ea89e28233038402e40e99d66002a050d2ff000e) (q (ReplayFast.packedGroup 6 0x22b41f0884d0fce1fda456c4db099e229a415c65b00de01cc12f81f522e21f9c3d988ad1056174c6de882c9b8b01bc03985e11b8922b66e88da705b622b2428c06f00e6097412c85c90bc2215c0fa8851109a20e429a859b0cb6440a6fac06f00e601c40b7817506661a7412e4813902620f26f9c06f00e213940ba4de780de01c46f34ded89ba46126ecc64d060a43ba456c06f00e237646d3481f8f6e0f42409cdab059a21744098329103e22b410f8850915b02cc00f821500e601c47cd8fcf1fa20b1441c481f915a207a460c23d04663cea409cdab059a21744568ded1026207e41281391091204e054801500e2204c10f805d103e20b446081a91f323d940948ed0902701cc0388f9b00e601c47e48dd11ed2049c4094df19e5208dc8104def8a6a15426f6c6b3046202cc05880a9054e37ae18b83409ba301cc6e88deb02ae05747b84deb9ba201bc0398f0d02aa3c8a6f3c4e1038a05ca456c06f00e2379c45684e702e9379e175864d0bba379c6f4c3d10fd21f626f3c06f00e2379a456c2eb0c9a01bc038887921c61fa445683d11bcf131c0ba48ad8ba222b26f2c3d5097d378e23c848e9bc3199c8b74ddf843e0f548278fa5058a40ca6eccdd9058a3d7c7cc815f1e2537763488ddb82120b2a6ecc06f00e23f1c7b3815f1e29375e1e986cd0c31375623087568fa71f4c1e94dd387a610242a74dd180de01cc0388f171f92057c7b44dcf88c2170a6e5c25d1b9302cc6e44dbd8a6a36f26e4c0a905553716100825e8f8f1f1c2e14db5859636d43394dc3900a1aa20f9c2eb03e518761e986cd0c3936fe32382bc9b7b15442cd88569b4f01bc0388da59b4a369a6dbc65b1b6d36e67c4815d1e9d36966d28f7302ba3c92365c6cb1015369e6d38fca9b6f0b2c8b88db58da21fc2383c1390e0e0b826d9c471084d36c627884c09b5f01cc0388fd720960b6c83c4dad8d9e123a6d5c01d016204726d4c0b301520a9a3edc7db07a12216442848c8ceb193433a4da79ed6057c78c4da582aa055c7874da382ba3c9a6d0cf831fae05747a4454d8766153455f4d9f808a02526cecadf15920d8c55b41f38ba2087c1eb926505bd07c60f881f30c95366e0358265253d3666073846e8e770d3c39d45f980da10d42fc4d978cba1aa26cac0e31b27064c05e4d9186660a926c7d083076242226c6c43d08d9362e82a827920dd36262cf859b1991361e2e98bec9b0b16542cc85911985360e2cd85531b0344043394d7f85de0c821adc485095a0d6c3254d7d89c246123d1c0470e491bde32690e505de4b4236fc2ef0526443221bc61b07bb1b343f642718dee09c40948fc50b7a3e9a138cf7d0b7a3e52113c7990981004611b801082770ec47dc401180fa4b849794009886e16f413880c707ea01fc36f86b50be60f741ef800900221e8c09d82269af716d41f34d7981ee465a67ac04d2685321e0238028832f159c2ef85e1013104960cb80f1024931b622483a89663110c598479d8b66203c3ce84610bd6170431486a68bf70954156c0d901290a9615680ad054913de27b85fb0d4d318e18290e521d61aaa61bc4e7011e05da143c287068530d63478be909e630463c28c01a1d21a9a3dec2f50f790a1e143852e97db14cc2a84be988ee123a5d1c47717451a2634686890a6649225dcc4f325622ec628b8ba58b6a203a5d1d2b1091e1e244054b9b89ba125a5ccc5eb0d512e461bb849e966b125c3228560904f0ba44134b3186ae0e923e2c54f072318d43e243898712006c1c84a4987a61b3430f49df81b602524dac045081e224e1a8838a912319fc31c85629113191c2b348858ada0f9a43ec6af0d3d21ce27884c90a2d1ed62e687b490df1e1c3d9854f0c5e12322e2c5cb0b89209e17d82e2900f080415e480387021272400c37b0fff11fc24d47fd86f6127a3fdc6b30a491fe61c085668fef166c33945c58bd617123fac6b3038a0cfa3f9c3f30ef91fae1bd91568fc7150401447e189e2130a3edc789091d1f6632a91708fab0a0c18943ff88b217541ff47cb8a8214fc01447c787e60f5a3d2c4cb0f491f0696d83208387070c0de80bc848f0a4c1234713a4ca1c4a3dac06d00d61ed23dfc7e90f891ef60d2833e8f6f1fa48b847b58a6a171a3d7c6b30d3d1eb6158830505cd1e9623c84c48f4701b421b85f88f3f01bc06b80bc8f2b01140494793868a4cc41a881d08317062c0c1879283171e547ce818b1fb91e560c48185031a3e7a3c9c187030a3eda3c6c0cd0182032c79e478389c205da01ec03d0125181622086048f03178c214452d815e02b430345278a5a1a6c293477f81ee05223bdc0df0082446218ec31d02fe06da3bbc34f095e1c723bac2a7017611b202dc05b04191dc60c981ce8edb039c15345478a8e192a3b5c06f02e91d861ad83590c951d7e1a9838a8ebb0ce434f475b887a0e923a5c47f092d1d1619a869e8e87039c155473d88920eaa39dc3bb07491cd60cf811c8e6345f418f472f816e0722396c0e308d91cae271869e850f09f40d082868e5311fc8ca4719a4a61c62392c353071d1c8e0168157036d1c8626b83e88e3f112425783a88e3b11241d147178342142a38ac3c900c51c3e27184988dc70e3c2ef912a8c131824371470d887a0e8a385c2b70c951c2605680ab0625095e12b869e8e0f49941eb4703869e) (ReplayFast.packedGroup 6 0x33da5aec5d10b9e2d7250bca1722de284c2698a20a2df135426d8cd6942f135c26884d9142d4586021809299bb28a426d8cdca2bf06ac36e515786020c828a7c28f04b5451600d8092a26715b42494dd189e6374236bc6d7102144c629a85cd224744d42a84e2d8a6a1734716511d8666017404e4fcb815a02bc7e551198356069c4c051178272282a889c65f09ea4942882cba50a2943be2cd859f141d438e998843b08553b4676889f8a1c306ac47150df804a4cc2825c1a72095420e2cd859d199d415617b87c0a0970c043e050338cb2207a810c023004a08bc05d93309fbb02dc05c8fca9f4f174c7d34fd7834a0c827e8c44f1c953f3e33083010d513f362b687b89f9708bc7e4c02726611efe32b87bf1c213cee2ca8f9b1e76202a714c5951c513f1e1bc8dfe9f6f03942384fa78b3620d27d2c5330b1e174c6e94e6f8b4639ba7cfd1cd1f3b1f3c30c4f9b8cba17c43534cc98bd617dc6644d258bd617dc6924f99890e192a7cac5f7234109de13b800e9f1b235c6c7cd8f1dd53df607f91909ee70a841304f71816e073a239c4731c191b4e369917087b717ac2cd83da9ed70d948a94f698b16169c1d14f6788ca14927b2c3790acd3d7e2f591a09e7b118440686a88f831f048724203870a080c2b34f3b8fd238326cbc5f11b2d3ca60d58d7a9e4b174c1f44f238a6a3c3a78ac3910aa13c4e1b28d829e1f19548814f0d8fce19ca768c1a912813b1e2ce8e229d7317ac6ec4eb7a5d61aa2001c2690005386626d8e1898c7198463146c5818a1b12715c5911c5537c606e8064918323046f84c358cbe30d20b3c2ed02cd020601b80808f8717ac3e146e389be1b8a711c5cd1c451e762e5879c9b1316446c44d9581ce36323f0c27d1b291bae26487e08d8704b4375426f84de1b0a076c12d01d90866264912283db07b410c42f9885e0be203fc03500fd392e2738e4a9c23172c7084d878b1e361a75ac30123051afe06086be800f001c8984e1380d201b46808e129d67053c01291e501724cc40cc800a9d5f1abc17e4ead8336052a755c41104a23aac04a8019003608a405d82d89d5702b40578229004e0b62754c28f06811b3e36790e69d4f071470f4ea583c60862751c5d30a9d1efe3df91709ccb399430f431d825a00bc18e421383b2084a741c4cb1d0533e667c8ea30baa174c67b4ea399f235ac2ec8d0299f3172c2e785cd19f13a0e26c84d7142936e66dc8fda9b473a0c6d18fcc9d43137424c4e9d931625841b3896a999716746654d698b3a165c2d08d68998f17c42f58cc69d372b1c2ca8ac09d33037c1554d85957e332e2d08b12997f0d9c1b28ab49803163c2ce859b199503566628d85197d00f606a803c8c07031c219800e82cf133c0b345458a8a00a21edc65518010d1e1a7870c85f30d1c1f783da827f15ec09f41eb83d60be2078c0f124b5180630080bb0c053a5e02280909d27019403180af00360e8a748c5d90a9d38ae32b85331c5619ca747c5d922053a2e27381769d1305ac0494e85899611e42464d9b8d4e43ac8b84d7b9af6146a67ac17d019e33d239bd2f30e6e366a741c15f02aa3c72740c3250a3616d43b44e7f8bbe442273ec40308d91cce14982ef064906260c4873280ff057c061807e9cf7191424e4e7989c61d2a738ce0d07ba1862040c241010139be29e85609cdb087c86a4e6b8d9e3832734c5f10602365a732c3dd1c19398e0ec85ee9cc309b491d473f8da638321f5c3eb0e7d37366e682989bc7132c6f14c018ce630043f241db83ba076c1a64e5f869a1f9272ec5350b9a154272dc53d0ac539662d885af0a7a159a399c2730e65395e27191849cab04ac7b04e538aae1c2a728c47f1007138c4014e4d8caa1a9a725c5e3011e10aa724c4d10a2d391e2f0869e8f4f30043d34e458602460c721c31f1c8317b44084e3fa2ca1e443d34e3da2fa0c8271dc1d504ea0832388c01b0042009c372d0dd09350b6e89c83a4827f112c1d24119817202bc0e74011815e0462006c1ef0429000e16d82370dca04fc001800d00211b9638892010e6e1b94361800500f9004613280109c73035c0b58090842709b410946fb830603bc0aa81270df538de0d78e358f823832718c7890ecd38b61e984610b8138ae3f387b30a9d1f7e26782b102721f7a714c6570ce51bce37983cc9c4f12041c64e2386ca388629a854e9c3f13842954e158d324ada3e1c5cb09e23854317862b0f86170270ac4f10b961e7470a4e1d8ba613442ce8e1b86ca21ba5d1c4d1174538661798e189bff14f46ff48938ac6158402388929c33177403d845187a6114420047c58ba617ac29a87c50b81385e15a82bc9c2b132427884be9c2317a429d85c09c1f178c047825c9c170dbc1bf80289c130c046bf4e07808a0262702c33d051e186a701c6350fa136be6d7883c8dc701d40378021002a1b8c2114e0189b203fc5f44dff8b4a1582456c4d10ca222b26fcc5630c8e0ae26fbc4570c311c8e0bd87229beb02d405484709ba335ec28b4daf8fee36bc05980b1062d22b615888ac9b7b11942974daba1d21aa2456c30503e521762b6848c90af135c40f485189ce109a41ac3e110271f9c70647f79b560b3442e8813107a1fdc41a482b87d216e495047f79072214442b80b3003e085419983271b8a37d432d864d105617242f1882505da)))) (q (q (ReplayFast.packedGroup 6 0x1b068098f0720ea3f0c3609040a0b7417c352905a828f051c0b8819101f54c563268834a6270ba417d8320a6234b7c7c44bbba6060aea5d3cba717754c3e17d8b9285b70d3c16d52f9869e4c0a727d2f91c9e29ba985d069204e08cc828530981ea192a983cdbf0ac54c0e15982b500514c061ba92f28dcf011437352fd81720e9297dd0cf214a1a9486552f986020c1454350ed8caa43b26cdc6551b354b6696c9220977730741828bbaa5ef13cc69752f585f60ba435592eb05c54bce70b82bd056600a2977c2f705d21f02976c4e525d3437424c52e7859e0afa972c20104c11b6617d86d8a5bf3ed40948ef092df25bc4bd84f512e1303627984f115d105b60b6869e975b30341828bac974f0c0417d8ba6987f30f427a8c3ea5bb138443e52b38caa4aca96cc19502e14b5e2738780a5ab465c0b74e9b9d362b12524c4571491444e266911294931754524512f8baa19d242bc64d10ad1e4e27087ae87c744ac3c983e3225d4b4623c84cb24ad4b3e336858aa3df199c23d83d5099a13d48b191ef097d2e462708b90a59b08741e785c6a5970d3c1d352c98a6a1702963c5931ae94b0e2cf859b1589458e27a9162a58311e423b8d2c9d533d7c90582f51d514afe0878faea2c711ec8b1529f86ce4a7a2b9c5e90ae54ae635992b89f3b1ecc7ce52bd8d664aee0e284e10a5d4ad63308301256947162708eaf238a14a295cc5e50d3d495e92b83d6a26313ac29446a78cbe44c435352b58bd60a4c72152b38cbe19845f352af859a0cfa8c9c6690d5e464a956c6af1b794aae057850aa54f0c044028d96a547277c3c1529f86ca325a94dc58f0bd208d294cc6450902481a2a2c66d0c96150e2a1854488eb0d7c23a529586e21272948c047071a4a3e0138206a377197c0878eb522634b0c252423b8bd608ea369c6550da5440613480d3237937be2688ada9b63173488046ff808e1bfa3ccc4d109e236c43cc91828477166c11ac5db0c9e08d41f083d722621f3c1f9861b04664a0a11ac2350f9e1ecc8e68def04764a0a39bc2650e6d09ae069861304d646ea880c673220237ba946c7b325b237ba6d5c2cf05751bc617786f11afd1f366d587cca3630c0418f43f1860217ac8d8424384860fc427e528b8b9a167442e42278cbe11ec27a82270d554a1e31a8d86a46b04d40b84f158d620b3417e4bb197621aaa6bdc2ef0de238225c1c4591af508fe0fa82b8846b14d430d8235047e3c549414b8187c21d9491a47a79702172c2e885cd1705145e32f85eb0f4e145a942c4f109e634b24b7c4f109e625ba79ecf3d250714d42e15135a26a388270ec4d10992345a107c20f0c3d373e70e8f9c99ef0f4c29a8dce87fb0f541fe4b5d96ba33da685cbd912ce043c68546a188f613b435092f4a4fb193c8985277896649d622485069ea70d8485790ab07ea3d4a249ce31092549ce0578508a1db43b48b84d999b32039c05d82a8a4df03d40904e3f9c7e1452936c293154546661e79198a4d7049c28b461d85260bbc30e526985262a9a933c4450689497621d8344a41717ac9055259879e0d7c21047d385261f4a92bc797098139260d78e48a4ab081415e52538d620b34343524da462492e0228174a2cb11ec2769164a4930d8444252478bd63f3a922c2930c3548f61bf8564a47729841498aa8a47317ac33086a69d8b0f84762523786c2454a672c53d0ac9335e6728cd6a46b0a4c192523388aa1eae3d59170a46305c40ba80d7012948b62f586189cbf0064013838a99af335c26984c919a9335e66b84cd1a2536c623c8db09c53193432b853b1cbe38a281ac6610d5136ce0378075015202d46d940a59f5e40d477590631f0641e413982c50252032c052522b8a7617a42e1481f8c9a207a914c19302e1489e272849ea44b400484f851321451dae038876aa447073c0b9522182e205d406b81cea437006404a50e3a1c610a28ebc2790451041608291d70365485e2f58e4ca42b0f543e14b8b9716173c2e885cb16c12dd65ba8d590ba22dda5bac5cb0bae2dd2682cd050b9e17445b14d05971a177468252138d3219fa908c5a30d09390e72186a8a41f172c2e88b7c88eb11d424b520d89ea3932905c4371c19481e2c5920388960e8a7e3c5df1f8d48067e783011c85131609a84c4a3ff17ac2e086290d511f463c487d0a3fb0f843b28324a3eb13cc8c74b8ba3ea340c2ee8b8a8f3713542698a188d431e6c3509164a3f30d441f251f58baa175c5af51ef8d421e6a6b5cd6b0b3616846604d6b9ad6167c6664b81a3de175c2e98b80a3df35ac2ed8b8aa3d713542648a329a6f13d42788d36a3d347a46a584cf148147a626484d5146d479e26489a4a3c745cc8b84de98c9a37a28f0c66d0c9533ce6798a1d09a62902679c4db09aa33ca8c3d1870641477626d89a6a3b70c048864a21a3b613242678a20a3b7344c26a8a1ea3ab1eac7064d818b9a360471051cf8bb60f8242ec3651c421ee642e87b89463136451851cb899613446a351c78bb20d9c44251c186ca1232518c4cb09a228c28dcc047071d46de23c8884a36b0d9c4374ce58996135c2688ce4a26744cc3dc51b389e61a9a3f1c5690ac60e143f151b19c863f3a8d6c5710cbe11dc27984a2910b1944442519d8ca2167c41a516f808602625aec5cd16b933de67b85db0bb22d7a67bcb810bba) (ReplayFast.packedGroup 6 0x134c5c14f3f8bbe3cfa247c47901fe123a78bd0e522d243526d1c07500de01cc038807b1e623c5c1ea8139112d067e6d1819e9e7f138c1c093369c5b0dec3a547fd89ba1ff26d3c69b1e7d210611e82371ef120f63278e2c9073178c88446df8bae1b7a412cff902563eb23b5c1291f011b1601686c4861b20f46d781cf104a20e442080b301620bdc1868da7016202a40e441cf80de01c40b780b10152073c270876a9b67177c6d98379266d3ca626a8f288fc7177c3f14e7b8bbe1582062c4e3070239ec062539b8b9e136c1f04a2389aa134451147c58856109c1af83cf0f894e6612f91eb81b2024a0fdc54103f603126a3d1eb147a133c6a353978b96207a9cac2f309aa0f829c9c3670ff146262f59188a723174c33a4d838ba6360a9c7c1c50a51474e8e9854ea71b105c3ca52cf8a66374a89ac5cd2269498e967839b0b614626330830505da370a8accb99249e39728a7c2e905ee435418f821d229d443617b8faf85d244322a8c28f0aa13dd64378f0c8e0300643804f6f8bc2080472d4f6d8bc2158a2b9c5970ae537360b6841f0bc2367a1f5c69504b637320fbc0cb04ca075c0188233052e0fac0fb4e4d89e23932082c0eb02fa04127b1c04313bd0d4698c835100153d8618282b105bd379623d8de49d5b17ac2e1444d889a498a60bc5df0ad12ede272849c93f7163c2f8865d22b1201660b8305176d0a16142822e8c43172c31084610b8247fc31188048c4320341e986210d511c6621e83a88c3f435417b918887bb138c24f43478a4a039429441b98ca213641f041b5803601820cfcf111eda055c7ba415f81862c4c58f858f1631045e1ee861e8187030c58885951619030e2c8859b162d01fe061815f00fe1c640dc41079dd604ac7d7402180420e32077c0ef022d01660f8822880af07c4117403593f6069435984dd006a14a40cf8e54806b030c7568057006a122c286831903721c6c2ff810680af069435984dd0a5e27ec6f68ead068e3b34016805700b205ec0c08f63024a3dba02cc0c313f63ab41a38ecd005a0c6428681b500b21c6a02bc31900ae067c7b0405782fa04ac02b43479bda0eb41a3419f9bda13740cf938b8932120c08f4ead834a1acc0a9815702be3ab47b64f63830205f47b14ead89ba3ab21aac35507194e2633885b0a70f0c5c9c2c0ad08d93ab62948ead09314e0e7598210a7031a7c20a80e708d90ee61dc834696a3175c2e98b50a6ff02ac05c846ca6fb13742974a3b802e28ea9bdc2b105c1338e0cf812297ab01ac0348f1692c7258c671810f17a928ee012838c93f7069435984dd233e14ba470ca3b11c206bc4fd53798d5e14ba9bbc53d0b46158a9bad22126e706440b849f382460484055801700c1110e2218357075524f649e81af0356237249ec93d035227ca17cc61905f23a9a0cec19d02454dc626c881ea6df1abc09e536d8cd61a129b5ce411f9d448e32786750c52448a8abc2f122ad4da6324863d096547ce27e814123e61e826ecc5f10b2a3762702c5eb1f3a39725f6c5f117da361c3d982f50f9e3812629cc53060a2fd29b3d0dd092d4406218818d22010c1e0c683072699361e6cb924f1b0d4d9617683e0906b193417684db10694d3606984312379154629a840908c24d342a84f9f9f3e17029b1d16b098133de3278cf6a5af4b5c3ec536195822b0c2f48ac4a6bf1754569535d8b96173c56a46cb8cc21b2c8c1535b831e05229acc5e305490cc6198869e9b9f116c2e98dcea6af1e1c3b753558cbe1b2c958527b9c824c4a251c4d307c111f6075847d094906c623b84a280af03240d8927b00ad478e26891e287bb0f743395353855e0d326d6cdad0ce54d4615882f705914d3671081f5043a096a96bc7e70f0e454a964c37b1bfd3d9e26f8f66841b049c10652ad811e4b5a941c4df25593a9e2e692c89c4317349414a318d663a9a510ca311441080e2f182028ff3173471040c58bbe1fe2040c0c501014d2e1df8d94a447178491144259a02002a211c4250d3a108a106c17d263d001602a80050419473e32791cea69314545d286aaa68f0a8414f80bca68b13341e8523789ae48da9a1c2b505754d060fa8552a25f16548974f839f063bac0948faea67f098412f829f045d4cee27891829ee702147b95339808a05ba79fc07100de3cfa99bc06f00ea10a2997c2f7063d4c0629f83750ac1000e0628002a36f132c8db52f7838a1e0a48cc2fb123140c61c39300a05b409c8169030a44715040fd85629ee302b47b84d4b831e465a69bcd3725ee352a69fc1f31a7d416e1028bba84130a6c104821aa08f0dd4822c48109393e663368f98a047416c828501da65e426280dc8c1208a3cbc120901a9e7f02a405892229e573cac8238f3f047a408a795cf2b046609047994f2b9e5608dc80e4b2186020bec590502d8d4a40b26e6c29b0016373413153359516135c546533381c6073a997d0b50d4a42e2996c27904554c9e0208062a64b011c2b052d5856a4b52991c2ef1c8508268e48209046e0a620f2c1e504594c8672a896e9f431e5c3754e559f423dd472a8ecca63f03ac08b4fa1a63e3b3c0968fa0a63f049c0948eda9fc3401c77a906f1f160c447f0531d850608ba6e6d1c91b994c6e0138023232e470c05c9319a662002a955c0ab255512e63a987dd09720b8298bc4490749)) (q (ReplayFast.packedGroup 6 0x134c1ff4caf869e4112652cca509e632ba744c0d70f29060e06b8e8881df060c07753c189be14bc34c8420a77f1374870c6af0a49392e31c86470c7e3d02389c4df0bbe11941bc842087971ac438943c987960f247254945928a06a40d789fc928b43844a24f7589a60d9c7ba447388e6463a96dd31325b61f62740c1ab1d013f36299848d0b1e3f3468453bd89e64d229ddc2f70fe94ee62798e4096e3043c5b853b7821e3efa209c4130e89495e279830524a1478e0879256a2e745cc87344a589e24d2223ec4e50e9504ce07f813283a711dc32c84d122e2478c3f387e50fde1e1c3c885b517d2454c252847d0a2a00e40be8127020603442ff81d2a76b1be41e64509832a142292bc30505624d52720c1ab1c810f962ea83e48feb0ac46f047db8ca21f6a143c6b309c20a1c3fa5235899e04e492b4437886e19ca260c479246a13029d9c1a7262546d626b91b48fd719443f54dad81fe36b29c7c4e1271d4ec617985d707a11c1e1588706a75f0bc41e84e419d6a39048ab53ad868e11b42924d758b96482a6b9cd731aea17dc6bb4d738bd617c46b94825904a3b9287fc44108e10926179807b09b643fc12453a78c9e194464e53a384024b9a7cec5d30bd63e743fc533d8f9a186235ac5f10d691de6035877889871334261427d84fa0a9c055933ca6830c3c83052d78ab216b2389c2cd25ad059e09c82ed034e0bdc0b3871326f54b5e15c863d0d054ac62998d08967f0c1459f413185621f72026c04d009604c28d1c2fb25611ab68d186aca58f135c92852af88da14ba0dbc12b02fa06da927c6b1255d49261bc8c169b3b0bcc1768b3e997f32fc6ce8ad0a4831d841d1472f815a1cba91ec023004e397c3f1838e9b3b367465f8361157d32fe65f8d9ca457035c04b51f3a49e1fe28e5d331084538862f58e20a07f010c0ba42e7843e0b9a6eac5c31baa0b7a3e5c7cb04020442819c20125e53d063b083a69e6f0804444c69d2062222415e470b8e161a02796d3032632192a5d7c6d9175d35a66b4858f0b2e2afa6b4cac10b3a2c326b3c5931621035606a8d691e5a167c2cc8d669e5b35a46b785491ad24b1a789c5d31e253b0e0118017040d398e01f80629c6b0bb440f4e038f9615921f2c4590c310d761ae83e499ef173467b4d3395fa14d457c4d139b7e1592684c3671d21314e1c1874e989b14f42d2923c971f069c71a4b719c1a04bc38287ee92cb175492447eb89b21faa498c4d9140d1fae07f87da8f432e3c5bf845916c508de11b8f411e5a08cc79b41d188ca07423ced2851a9114268a085088deb3c1478486a51de11b4e2f1846c89870f543ce84c2889b113476146b58ba6163c29986191c06153a2c0c26d1cc5041e0838ffa89fb0e1c9794369856a201a173c5cb245505061bb83dc822317842b3410b8c7218ec3f5407980f218ec8bf4079a68201e40858d4309ea314c369410b82163dbc9a08a7b02222dc427a8c63166d04463368a7b0fb21f9c689875302164d04088868f239504463ec864d0c724b5c1af85610b9240cc17593a31899042e9a08a7b15ee19b4280858d1c1a1f943c885810ca611ec27a86d3094a0b1481f40bfa0820b147e1407980f21f9c329917080f329ec0a9864d0cda194c3a98787274e259449882b1060a042c23b93ab0fb236dc36990ed0fba1f94089811109ea14d429c917b059209d405f868f17d24b5c1b481030dea1ad403c822302820b9a05fcf612542088c05f8140821729ec498866d274e25943a986531a1219b453d83050562054c32989710fb236dc36990ed0fca0434085843909fa43a48bd91f30f420b24173924103b209b41118b991a693426158864d08f21f7429a8d3298830d7c1e792ac926319b453d89650cda2bac3ec8a7b126213d457b493188ee1f943c88653094a043c49849659a1231044b293ab860a0ac40878db6a74f1d4c53d93a71a3a31049d4c21f05620c1417582de9a27342468986530fb21f943c8916312c94e9e9d291cf0ea629ec8e5c4cb189a3d8410f91caa74b0bac54953a38fca1e44329916312614d063368aeaa5a30af4824c35f2681123623b836709ae1232812c1ff0579407e34d8699084210a406d80909cfb19449684d938516364a207c40f23f1246648c8301060a24a211bc237209208f48124237848208dc80f4d898d3605da600cd010845035606a8d891802334221dc34f07450f1621d83c486a70adc1a945f988da17e423885e30f5d0f161e28e7ca7434bfc8c6825e836b03840da511184f244429cfc3cb26111c560208714973f0d3c5cf45f988da137c2384589830217e22c2c0f701f216142c4864aa6130384032461f85d2187a962c0cb2589444612582a6836b0f040da9110990f03cc984435386a6321a890c0412241398e0358e62976b16945d0c5e11cb12e7e1dd813e810b02140bb4b2d965a2ed41828c14965b0c0417d8b9e900b201418082fb17412c8e5908b23060a2cb20f7c4a9095a07ba609cbb3060a304a938c0c924e1102e2058744a73b139c2104e8185e213547404f2985e23ca248dc19b23c9246648c891aa61f4cdc9874b9d85f60c045ce5337a66e06bc0d4899aa66f2aa40d389a6a61f23ec47781ab11994786180930ea2d30bc417489e09ff3037c0324f818032009c1c74f7988fe478210ccba50431215e32c88569707) (q (ReplayFast.packedGroup 6 0x1a3c3468bbf17262f04a0e886f05d611e4273835f098a2c9288bccc318522f0c32a830517323302604d117196124c64988c0914091c1e9d38ca3198a33445e38c2f196e284449885d30e0d421e5e290872853174c98a541b977e132c5e04c918fd21f9c9d38c9107c2506c64c9345191950765df8bc50c562ef25a8d41d16a2330a604c4d9099e32625d4d1e1175247841828c08a84f3ed4778812b200107c60f8822c9ba7193c6e9541f8892490294fc4d50ce945a602390dc991f133c26d8c8e940713345015087939e133c5e0507f893a4fc4241848103fe07e401449f1a2d227c46044f478322048a7a2c0af01720722648d29f283e32427a1c177008a17ea1fac4e509320fbe2418174847b08f47a283f507de3d0a7a2d07f07f63d1211ecf47210e0fdc8404175847a05d2925c4e50932127c2418481071a492c022823c8a3313b428c542583f24372713c4e527fa489c75080471c4d38f617b81af1c7a1fd2925d24b0719503e2d88d8521212d065a08c0905de2cba9bad1bf26e948a6a078c2ea0cb0a948324199833248a26d5c6491b55508e8df8fc281b3036404b47bba39a1eeaa10c2f1034e0c928b9c4ed22e5507e2ec85d31929504e6688c972316504c65e47b78cb21edaa0ec5db0ba62d52a0dc4cb09ae323aa0cc2eb103d27c617482ed13e1505e26c84d71405282626c84d114111ee610f8dd48c57166c34783671e1a18a431587b91d455056442862b103d3a4626b83671eea18a431587b91d21504e22c90ae9e1b46d47864fd186be3f4428d54118cb6207a262c08f255a05d41e784c49263132c498540f9852166c616540d8bc6023c12f45518d9a174c2a8861aa8172f142cd8bc6a813132c7d354078cb619d2970c1af0db947b68f6825c87230f541c84813a36a204a85dc44f09d628c25a0c2eb05d22d02856c0db08d93f8e85d90ad09763f8a94fc5d50bb2330a8c5cca3253e33126a5c29314ad09be8c5851a847b352c0bb407d806e08f40eb807d25c209ba643cc87023d2fb62c78bec8ae714ec2b947db88ee1f6a6fcc2010bc237e2a02c5df02a1500e2759294897f0fbc25f54018baa39929f8d3f105794ffe15e8649176d4ff615e864909314fee330830517614fe6195869ea7eb4fd415e53f788ee4a2a9fac6491d414fce8ad863b1d414fc6324849c82df02540b753ef89d6366a883c5cb220d4fb604785e304c13dd62ec8f748d9f1b3c26c91528983132c26053eba1ee2eda9f4c6690d054f9e26e8524a51b173494653e58b9617a430c53e3899e4d929f0c5330b1e153a7d2c64f1f494f7e17582ed13914b0e17582ed13712cd62ef838109c62cd2841c3791cf53cc607c92309e3716a41bd867f0d321a6c59a43f987f218626fbc5d51bed35de2a081e30ac50e463fc83911d4d35b6307861720ed35ae6b58d6d210635da244c4dd0911361678d92c31b0a2c4278dcb1f19962b1a1c5c38f0716177c72d451380ce01b478d442f8a2610ba113c139044d18862f586209e4f4aac2934d238c9e194469140d180d6019c0368f30818f031c0688f26a7bb137424f53cb8c8a4f2a9e4c5e303a1489629391dda44a269a772c30105e21b722e1cb1f14d60a4c559444d8a5e06542924437889a002a119c6730fce473421b82330b8533c620e879484db134c8ee422383b209b4111476b8ed63b922c4d3c914361354678442f885e03442c4845ca7b706643bf45c1815602e423843f987f20fbc2e050eba1ca43ac7e753d9a62e44a29abccbf2109487626d84d71409337666e84d909ae2872420c8411e214706863861120e145ae8df816ea26b470c0b750f581ce11c286fc4d706ce44cc68446d78dae365a222c19b088a3a5e86f9196970b18f4323858a884f109c74b842096c72d8c67d85dd17092d8e2ed85d916c539ae2ec8a589b9f454c9ab83b68d57197427886aa9b6f193c2e9936499eb193c89a42e18ea61d44170863321e91f068b586ea8e8f16746e746fb85ee1d1a010c34f262d005600a802089df167c73591c084cb262c640820d88b63ca20d9c2f7056243943e08db70fce1fc4093818101d608343a985ed243a43549bd831f0e3601ac13281550df6033c67a84ef03654f560378258a6c74d8c9bd51878602461a144d3d505114f5e0ae8002a7ab0bec18289cc801f0fd400753d388fe2e6a007c42f001d4f461a381c90a514f3e0d29130a2bf13548af53cd85ee1b729e5c0fb0a854f2626984db147d1b2635286c8a78f06ac8ab53c5835e4c4a807c1ab26253fbe9e28fef0c22403a9e2c6170c1e3fda356c5eb0d594f0e2b383bb0ac53206640898b0b9a263a640c5d30b9626224a2c945190228f40d38984928f261c4a381ab11c9477e31e86430c92015a730c59b0b4230a41768a0a81df4dec16f80ef23be3982142c6470c7a190c32481f125fe0a142c540f781ee053a938c305230549162eb9244a36b17648da448f8996123a6b3c5971acd470626891c0a367197c8d941cf859a073a756c5cb1d5937962668de493f7174c4fd418582fa49c2001c18500054e3e07390fea52b1acc9c751f189c64a52104d1f104113d9e3578f6697ab019c5ea538d81b64e32897c657225d3cf62e68f3c90bb134442e426b886609aa8ffc5cb23fd18762eb861c9ed319a47b451c58d5e47128b1c65f22c536f626f8dbc87ff) (ReplayFast.packedGroup 6 0x2d06877838b199a3e9c2c68ce51cb60d7c2ef8b41282a135c6348b4f19262ef478b8c1e871743bc5a58b5507162f1427081c51cc623c40b891bf1ca92f16538865b1586295c55e8a8909a20bac9cb438b96aa2d2c8778fa70b1a339472d85df1cbe2f141a7838a978b11a41168ab5157a32dc67e4b55a1de333452b8a71133a196c7b04b4ba1de2f147d3865b0a7a16345aa8ccd22e21f9c3c38c1b192a135c5a54c1b9cf60d7c7428cb4969750646164b3d96960ba41778b3c96972d2c1758c1aa1df16845348a9b05d643bc2658afea1df16847d38a830cb61634877881ea22f29a45418a9b21ff196ca0c50ef8b92436472d5087935e0bcc534438b8716011497b4ccda10e33342e88b54a1b74aec37392f6a10f172c2eb8b52a0ab136426b8a1a85c32c1c54c89ad05c22bf2826c2ed05d626527d3c6711b092ce617482ef16713c5e10f8f169ec30bcc9b84e618a86162a70ec3731cf536ae5c38595193d35c6021817699ff14f41a7920697130bbc1748a52970f2e1c5c44cc3998616549ae8b1a9987330c6b885cf19fd360e1c08e7a99fb116482c4c6f98de17745a54ccf843e41325c3c5cb0bae2e1a662c98f0ba22452661c5cb0baa33f2660c9af0b2a26aa65cce8515d22b3426b9152996f32dc2d08a571586087c5444cb7a43e29a2659c5eb18c12b86570859515c92b2656484db134132c62f092e4995316346894ca78bc24c1a652c0ad0f29328e07182a6994332842ca8b0509a22b82650ce1d1611327e86d8a68971335c42e88b8888df02b405d846e8b3316643388e9a8b3316842cc8b16993b0bac52a423d847a2ad264dc2090015326629690fe99232a341758a5a991f133c26d8ce6991b068493b498391c2069c0d5898298c7458412e4c2f9e562652615ce63264e15a260ac53f27b12d1e5a382eb182930a61ad9316894717642514c27804e006c1034a31a7de28c2612d149001530860559272981307040b84bc3a04a50925dfc64b0d2e12625c9ca91151e45cc5494b5786fa126a4f3c37d093d27964f284f513cd2d469cd9345143d1eae32a84c909e21eaa597c43d24812c962e68b1a94132a6c2a58a688493177412447eb88ee1faa113c4cf044d281e2ea93448c1f132432a84f11b36183c3d543998732181a502ca2309b228e22a2c2f10371121624285448e0f28243838a049407323c5018a069423505c90e8c8c941b32fc85b4a0ba68e273a1f2c5eb07c9222e32a84e1038a1acc44589cf051e045c227852e91170bd45e04105824e0412170c2ed060a4cec278813905c2202243bc6dd279e49420c9c1932352072a383ca0909aa326a2fec2f3239d152e17591ce8367329427884f5194d06b66d58ea08303196c9d58c6321d64b6c0d98181087217f40d69191048512e604784e702e512d6087935482632b1c6c2870702622a242a58305097212d45078e0d0fce1d4c9bd8139196912d62e984b4905704e4267882a896b196c339873f1ebe19d43f3875326f612d465944b98972330a383c1310a962f0ca0590868263361453881311512152c43b870712aa0c1470693ab0fca32ac8748d7d19764cec65a47078cb61c1c27285d30ce619d43f38753060a1cfc95084b5026a05c40e29185194921de09884e51b561262383cd8517860c144a893ab1c1a32a43f28d7d21d232e499d8cb08a9721dc2a5888b05da283c50590ef0e0d222e43b92290a9604c470687ef0b6a27841798b2f0cb624ac9148c291116309c8c784f11849222e44584dd20fe0d7c6c08c2a939f1acc95b4877826213942a5865b10ee2a2417593fd244e492c1fa81f506be023c6c18b5490ef1394614895127564614654454b82622e4c2a582eb164a21dc272907f06be2f0ca05868d1c1a1f9c3d9855303ea4ff2498c3050562195487590e520aa1f9c3f287f118c606043a9917b0bda10e47b082c925e2033c2c04707860a3d7c50645518bd6154225cc3051ebe3302098c13109722f1c6178a11060a0bb438344b99b0a273c0988931274e2d4432d8b57056219d470683050fce1d4c9bd8c090ba6328425c8cb496af30a49c88c2c939f04c44e792291cc20bb450749cf8262152c4e7830505da468450785eb1419273e098854b0cb619cc3f3878718422784612848f1255152e5c982ed139d04c66c293a70262152c6518cc519a22f1c6178cb70cc2174c158847909960f5c1a68535199d152e098854a897312e439f4b51978a2f0ca0d94288a974e9c5ab865b0ce62d445df83050cb619cc3f38753274e4dec2a58ca11932318c25a8fa68a970ac432d86730fca43a49d38c63097232d45cc8cb2897319cc3f387871d0a132c25c854b26292efe6108c2d281230925a8c7e70ea21e1c64e8cb1099611e4742931519220d7c2628b5096af4e9c5e28bc328363e9a143c1c51bce0a1c94a4131826233445e38c2f196e0c141758b57193e2efc4044c9f8cc22e646674bbf994611e4662868f0d1a1d44437835f098a462a098ce0d0fce1f94874911702622efc18287510d1e1a346108c2d184a21bc8da847906be307c2628b2f047630aa5e0d4030e7d04c670687e521d2445c3f38bbf0cb62f0455d865b1c1a1f94874813119422e6464f4131a74e38343f3865b05d61a3c346886f08f20d7c0988535197e1f9c3a88b53098b139c2624bc1985a2e646154bbf8ea2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x347426a8a248dab01e418086d521ae27145c78912966717ac79e4ae18c9247c4564cc5326051e6e18287f48dab46c430990ea8b231e6c56484db19dd030e1be90dd1d4101e62c880790bc2163410085630c8e201a03cc0c300f246bc1758a9b00f2030c8d782eb0b2a2a5a1c5c6d517bd01e61c58591166616346618dab07161644626918f00f207f415e407980f2330a536c8e905d623b21caca6d05d6294203cc38b018616445b38c91189a463c7e3853d061a0e6c65c8dff072a00a4570917300f21f943c88d1b05d623a45288a5d22ca297a68dc8ed14da2a448b28a8e99733f1c1af8cb90ada1fbc8b94cc39706030a64ec9a105e6296a5c1d04d13320bcc5294b618fce1f943c38791197223d456e8adb22ca2b62599c5910b1a19c41678df901862e2464e8a86964b35b48e04ae18d3a1a54798864a8b232b843388a830b2219540618903166606b45924b33935e0bb454d4b2595ca45c43f28791164a38545794b258ce20e2c1cd815e95c3166c54a859b14fa19c40af838b11fa0e6c9d58aec8c1f26a41768a948b23183c2c88a82898b0d7c2624acb94360bcc5b0460f8ce2057c2c889030c1e2bcc9d58a9a8c1f0e6c1c545918b362c0c2cd860f15f1030e06185910b2a29fc1c5859101862b2c2ca8ae1164a1ff47e38a7514e6135c1cd918a964b030c2c8859514fe2c940618acb07163f1c59985910b2a2b8432683d10f6e0e6c53b4b2595960e2c1bd85910b2a2b84061830d0c9a2edc53d899714fe23ac0d48fc7170629ca565c0c30b22166c53e40c381862b2c2c8859b164a2c0c2648af8946317ac8d940c394622b2c2c88671018606b41c5859b1985030e2c8864d071628c456590ef07c21f9c2cd80c30736439c5764cc38282396a660c989248e2502518ca31159616442cd8b2515be166c2688b0294632b2c2c88a31164932864b384d911bd307e2f590ea9463166c1c58adf161e136426b89a915a211942f590eb14622aaa592cacb0cb616442cd9397161d2b2e565838b164a2d9e2c6837b19ca0c3462681fd24392d2e0fe8c8e95970e2c5928fc71596335c1c585910b2a2b84a084b258b2216541c58ae115962c1432d830d1942207c1bd84d5176e3302570c5cb162a3f1c6cd4acb99860e2c3fe8591071650445708fc707362b2c56c8b2511e92b2e26b88f315962c969d5933495c3165457084cb15f51b566938b67275231122c8c38b183e2c942c8839b1a361b52592c65b0dab307c5928b4b09ca0e2c18686d519f21e9c86dc37720fd1b5636a8b09103e132457f4c1f861a2c945a5838b06f62ede9ff8bb7040a307a36acb4b164a19c40d6c4e5035a4ff475093dd0d66071497b864121b61a7c04286d4918f23243da88c696972d2c572867102be0e2c90f839b15e5487e4818a8321ca1f943c88e158cb611dc08784a6855b094c1564b4b8caa0e2c5a58fc71986207c56a84d715c92d2e5708a830cb6330c5a58ca19942207a5a5ca830cb60e2c186858d0ce2330c40f84d715aa0de473d92490bbe18fc29f8151169536ae2708dab0f5e37fc1de834a9b5731347b78fc7038a1e0c04a85fb015a02ac18b8e1499530de473d84df0bbe18fc34f4b25964a36ac1c5837b195207f4102830d243b43741bd849a9b572c94661838b0caa36ac6608fc719b6207a6d5c655164a330c6d5937115c136ae5928cc307163f1c66d8de899870e2c2c6921d198636ac1009248a43b3f1c7b78b8a964b26bc5928b1b0ce2057c1c5864d07362bcc87387e72736050456a50ef89ba172467c846506ee43ba516c9ed275628b28d0c47b09ea48d2592c655135e2b9426c881f164a2c428c8d26d14b5463e18690fea31719341e887e921ce207c32d8a76a2e7439c8728a76989b081462650ff872a4c0a877cd010841415626b88d89807133c66a459197fa16446014fa79f4e267c26689a49f4f136c2678acc9ec33d8451284d714313d8626c84db19b1336e82a8cda9cb726a426d8ad09b37172c9af4d8385da20aa28dc1a90a35346e32c865b17c9336e66d84db144d33f6324863d001a2e12041c1ff010609825a3c2cf1bf12ce659c8b46996f0c145484cb5932e0bcc5284c95a7b60aea649d3eb17af0aec5e6c37d06da4c0a599cb33179a135c5eb4b3389a613445e4426d84da2b3c26a899e93cb19548768d9b16662794175830513652cce3468e3505e630fc3678b32991f0acc15e4ac98f3628f24e9cac91792136c4e94ac989b2135c4e84a239d062b22502ca23140a346a634cad309b626b21c5c38b0b31318e64789aa969f318c12d438b8ce216345a7838b1ede04c2616c115240d307e0fe90dc96ab0e1c1ba802887172d541c58b4f0ce204c460dc30d09ca411c9fe84990906442a5aac58d07162d3c338813116aa280c5a78c1f1836196c666881e983f295c179899c98372d3c5384bc585e637a2395c5e30e552ef65de8a1b099a28d25dec4db099e33aa295d2ab0a552d3e5a785a1071637b45418a9b12064eac5794b558a7a360a5a7c58d169e3dbc2d0858d169e0e2c29e8d8317162a0c5848ad514d22a6c26990fe969f16842cf8b109683036c8b0420984120d0237bc4db099e2f2a1c5c58d1f4e3dbc1c58ab707161684572438b9f4e14f4877838b16822a7c6668b4f14ae29c455a84d70ded2d3e338830d0b1a38745a5c2cf20b5) (ReplayFast.packedGroup 6 0x4b5c34f4b6588ae2d9268dc34304fb09f419f4c038f0e1ea48fa4b6d89ba4dbc1dd874a96cf163c29990de96cb0d846e74b519a2e133c51341fb818a3cfc1c084e30bbe411c871804326ce07ec04880af01b64cc48ae4a138d1e2d446018a1296b326f426d8b58937f2d9426d84cd137d2d964dd84cf16b526864d284cb13412d7e3d991cd0ff2496475349d5934e133c57b49d18cb219d237bc6f713a213344ea4b5396be2d945b6923716a528f65b384d109b228f2662c07300de372a262c4c51d09322e10085e3057a322c3238e9e991708046e282bd25e6191c1014c858efe0aea63cc5d126292d462e78b5098e3191c15a82b30ace0dcc1c2802889fb411c27e93f085ff1af43bd826082270bfc08982ca983f17ac6fb4c198a6a1ecc3ee8e5d055e08fa23ac1f925e50d3629a854f08ea0d325e4cf371b8a08043e58807208e0e1c9814ac98bbe0af472c837326051f8e29f910b0fc5030e9ee80c303f24fd2519c5df1cb2305a1b4cdc504020da440386470566382c08849fd95920aea486c4dd1c5921be2e885cf12191fc62e58cc48dab0bc417788ce83a308041bd87ca830306045408181120206040e887f117921b5460f47f18302074443780790cb619cc3f885ed12b226b2437c1d103023064338886f27463212437c0790cb619cc3f389fd0c9a322c2e993e318f107460c08c1f03a231c403c865b0ce61fc42f6886e92632b4c9a28afc90df299c58d8a9905264cba0e8c6712746060460f81d110dd231658785d3163521be03c865b0ce61f948748b1b1cd224c454c41d18302307c03c865b0ce61f9c3d98671059e1a344628d1b161e0604571808f0bc60ba4347868d0fde16d43f3807910de386c1af917303a228ca68dc671059e060403c865b0ce61f9c3d9868d118a2c3c03c81810cb619cc68d87e6918b01e44628b0e9a372b8c8da8ad2983f060455748c59a360afa0c0c8c5030201e460f818114dd307e5418a51052635d2462c671274601e40c0867114fa173429a8f0f03ea4b9a0c0c18111de307c48141819c12307c70488c500f2060432d86730fd219344cd8a552762133c5534b4583522d12704cab1118a060403c865b0ce61fc42f689af14d2069c7044f798a7a3de2690c1a713fd23164628c1f1a413b460878a5c9a43231403c865b0ce61f9c3a9818114d239b454d48c5918a060432d8ab1154629545438aa705d6132c9cb41818ce24e8c0c04cc184020afa462c1810ce20b3c17bd3eb1be60dd42f74181a316060403c865b0ce61f948748cc11556307c7688a44830301e432d86730fca43a48c58cc12382307c7c2918b23820bdc28680790cb619cc3f391cd118e34844628fb1030231727d8c2e918b93e1603c865b0ce61f9c3d98671059e3ec417b84e10ce20b3c03c82bf192635f473185b1024a3e128c5c0790cb619cc3f387b31cba07d47fdc67125cd0bde33882cf05ee07349878ffa85ef01e432d86730fce1ecc33882cf05ee3ec2660ccc11315440617488ec9f630afc0fa8e5d11f90bde338807905ee0b3c27282bf1926398c9ba85b11f0b3bb47d881291f090bde8e0867100f2196c33987e70f660b3c8c5910105ed462e32d918b160606bc9778a94a31719cc3f391cd0b9a462c66b881f05d22a347868a8aa38319c403c865b059e19cc3f387b31556440672e81f5057d24461ba930285ef01e432d86730fce1d4c59c891105ee2a5278bd1df04b538de26a9314971f172c2f58d751ebe485c88086188dab01e432d86730fe217b43f686cd0daa01e44c78b8f149528ae5158a4296f3316c7868c38946728cc62d42f79e2e0bdc71b8b78a3630e4c9814911922239b4499518b8b9a462a4aed237021e25842b9895ca35f043c88c518f8242048c01180b7045d462e6d885351b0207d41af8a38a0ab136482a4125824604949b951199f86064609189f30322412e7c98f07025a404a0b7c123024a02ac0c8816ea06717449ca4ed185e2412a4ffc9ff035e28fa3e5ce170f960444323902498fb37142f093010ad20e1c81949f993f244647688c7c959319245644c158a7a30528b9c671026138f61748e3ca0b7007c82d47e38a7e1f8a818d031176f37cc5db4c939be6324a877c5d327c1387627293fc821716a4085453f8a7e3872289c0690a25348e3268d22a1d712048f842d784c20b5c12f42f98ba60be286bc4d10ce93e7e2e58f9ea0b7006491e4dcd81ae3732702c5d31c0921762e6885c9e6f371479b47cb9b8a1f2a2b9c6630ae517be82d82be80a7014c2f74a39a81a4b3495649f993f2237c0d78a38a09b4d0c09049eba09a0bcc17589eaa09b2cec17689c49fa30bbc1748908925324a417882e911a5235646a82f31215334e29a8cd294670ba4347868d00f2315451989351d2221bc0d78fd1187124a646a82ed125141262798472a06337cc8184cd388ee4d4c9464b4998e22d241758c1898e30bbc1748b3a97932f245a482f313f92f2617782f1138928ce62182e918e128ae03c8a191e1a28924ecc8e313b228ac8b18a3292b3069c8ab436386ca0d8c5e48959021e334a798c39f260538562348d8e9bf342bc8378613217136ae03c8cd72629366e70685510fd935b60618b9a9a3b022c0244d1ba0924faa5c7c301171d33be5be8d6317ee4ea462b4cc39be632e69ff8bcd0579314e0948fc296cf)) (q (ReplayFast.packedGroup 6 0x3d4c46c47f19c6a0bcc48447898c9a0f449618c9d13c2308c700892a836304bc0c9819d1caa4e241a58201280a2e2c0d8427d833e3f8446b88db06c223620d8c6b300f23aa44814193825e029415b86710b5e0d2c0c991410e59064e0c9812f27120804102855b0aba029415b86710b5e14f45a5827d0f120d0434d867100f238343f287910caa16bc1a582c70afe1db4210864b01322e2c6d580f901ea32740cf8e55264206c446e4789825e19c42d780a5056e0d2c79b872d8afe490213ec201025e01e42e081231caa19543f888f51706435c47d4193825e4e242ad855d014a19c41a5923f0e8a1cb427482c70845029615f812f271233041a5904d0aba156c43780a50a4250140df922b0f110296437827d025e4e245a5904d0326072c10a80a4839702b40e54193832621be13e812f271208142ae8cc1209a041c1a1833b0d6632541978f8d033e0264163901e865f3cdc2e091a908e109f609793890ab615746608671209a01e491f872d065e1acc13e81bf0f1332147c18da11f190cbe3c4832e839702dc0e5432fa09a041c7c6832f067e1a6c2158655142e21bc33a82f305da2422197c32f1a35247e2348df50fc51d0603c8297970619d2002c0cb04ce0a5c3a092792512001248bc43d21e91f468a083a28f13038c94981ca8edb15fc3b0c76122724902396c5b104021db43ba80bb21ea0d2ca02432d865a346a2afcee11e1216f477e449d808e0afa220c6b306664e0421dc43f0a510b9e3fd8449087507ee26e86b30b620e042ac87af23f2002c19491ab1e6e4aba01ac12f05ce07ec26e872d0f121f4401a93f109ba127201ac7d1089e0d7c9c6855f1c2e048401a838118fa241457a89b1150a29ac56b810f1bf6386201ac4dd123e1acc6c281df0d3e10542f28f59006a404c19481c705ba1b4c22092fa8abf443c26e891f122e0e042af82010eea326c3d74917808e137448f86b31b0a077c34f84150e02005497447d189ba247c2d887d11736120438648d3922e2dbc4698b2a8eeb039c3ba480395ea2a148f78b008f1304bc17381fb09ba247c401878927e2127624e8caf0c7619141d383a3240e02ec8d247898d661e2248fce63110b4c9c9f848038b6207ec26e87d11006190424e480389ba1acc34f855b27e11f4626e855906961eba396c1fb09ba1cb438683b920891cb63ce81fb0d661cb43c487b9910a1ee41da83af1dcd1ee677683b121091e261a783a308924f9a396c1fb0d6613743ce809d0d3e16c42ad82be8afb34e427a8d528af30dc44fe452d8fee4bca0fdc639163e07ec2968789240514b63dc8b35199617ac86741fb963e1cb42e5834b0b1a16c429e81fb08d243443dc8f010bce14b498285790afa072c643903d25664cf48058fbf058a04ac49347b988d243442f590c68e5b35cc30085af0e5a433a3cece63057d1e2e1c084688f130d3c38846399cc64c9c284c2bd0c92126a229cb25219e41d430990c485cf1ac4166845305ce1a0c33486012126331c65d8955141e32ac0d48cc91dd1114e1668e8d1b950b9e35882cd07961a0c893863b0c7a18e4401911a83234a143ce412f8a1204bc5638509025e0b9c0c88453120a2b9c0ce8af50b962a140878789136216343f58f6f1b3906763598123033a338c4f980b7015602e40df83410a4e0d2c2fc82a68f1337f4a0289b115ae38043e88c1e88a716bc57384531209064666585b10f121ee40c8878a920f2a140878af48f73332c3c58fc3120e043c3dc490793ba1e3c5ff48d3821e3ef43ddcad707aa2c02229c72d22322bd4087845313b91ee6517878f1a711e2e4738979131a13649fb478992da34448d78be08e5b165c58c42e78a122c7c097c6b3059a4fa4173812f059a180469442e7859a449c35982cd27d20b9a2b9c4770ca2172c33387bb1942237c8c4893285cf04bc35982e70b1a0b3482686010b5a2d2c6608d1b045a071c032809d280a1e243c58a770ae60bd419e82a701761cb42f58305211a115c619478b8f16043c22989cb136617ac667478b8bd63eca3c4c6510b9641543c5878911ba46244974789a0aa1e24469478b8ca2234448f8e9f120d1e26182878885cf0b3482686b327d216b461a8cc111ea2b6408782e68ae72a3c5c182b10b962bbc3dc8a5c88a738043c584530ae629fa3c4c7891199234e5b2892c8f130bb415888e9043e0b7c7d187550f121a8c4ae478f89b203fc3c747bb8ca2172c29a83652516474c26c82b111a50b9e5ed8b97164e15cc3dd82e68f7314ec2f487b8825f04bc579478f86ca44cc711412f935e2b944818e0101fe1e143c7917b0b6e04bc0d2924f05ea300c4814c358c0234947d94c0395361fd4541412f825e043c54145098a120b3458f8ae715ea2c2c48289b10b9617ac3f580ff186914266018fb11ffa142419d85eb212609fc94b90808a131424840cd37211d3ff62f58ebb212534a6663909298073ec46b28993149e35046948c031c013ec63588dce9f0b13642658a368f3b34d427a879c9e6f02ec92f407580de01d421145038892140a774c4f31ffa142484a4e9f88ae0d8470c4e2d955e386c58e4e15a2823eda401c55d1006398c70a4885a1163ba41d990808a9f26b41768a98881319441e9840906ca153c31788849c371ac4704c2cd1b9f1a0c31e82ba9b970b3435886830cd218ec89384dd1736) (q (ReplayFast.packedGroup 6 0x1f741ee87f7006a122402390dd0932138c374448987ba4b2c04887dd07ba122446d801b057a18f43238c2c91b71f743fb8e1707ba0d3c01447f18a9e24c201ac7f100f200d23f8c3dd01221f741c387f721ba0e042448ea108d215cc46c90c489130b342d883870aba0dd429643dd8fba0b341ee84891a2604c404883dd11b61d3c24483dd1a261fc2484c9af0c9a2bfc9f18a9a8fe3236c04884970d3a1fc246dc64905791fc63ee82cd01222e6c372c4691211122604883dd0fba1fdc16685b11cb21a7427e43dd8fba1fdc166809112a61b9400b801b040a361424d83dd093e122423487f111b500d618c80351c59254e3ee87f7059a02442d882050dc924ce23487b8925f140446c896f2185236646c898708ae256a491c97909ea25fa3eec7dd057d242672c8d850fe3148478383b121891f7604887f125961f723f8c0910fe2011c4848375177602d41d149098fa2503a473c01525f1238e47d88f31206485447c48db8366140486548d988aa116c4b048d18f7204c23f8c0910fbb43dc24d47d18d624fa23dbc19f11ae239447388d908ae50022b9c5731e0d09264ce8ab714ae2ad432882488f1f239446f88e711a2236c32d8f128f13175c71a476da7d216b2383ca511da223a2367d0131e0e04ac7e14521a16e42bc1da8ef485cf0b9c4744503a5a648141a0442b9caa09f2173ca6314ce26543c78a5a853b0a7476f42e185e6274214ed039076240f2052c55d0839024e1708a8080ab032c14e928100a902467498093063202441e585bf05ce3c1c716890115022bc488c812b014a2dc2173c09301220f2c2df834b063216c417387f71c5a10ac29094051ec22e2c2814521947a27ac98a85b10b922e2c2908e588acb0bcc98a442b81220f2c2d885af0a7a323c1a5842b057a18f40c9442b81220f2c2d885e10b5e14f40888093063238b42df8c8f1c1a1fbc15e8c8b056a4cfc0908e891caa1592173c2bf0123024c18c81f50122494c2df8ebd1e0e38b47c980a5131e238c4a9897512d2136432c87b71e264ec44c4820112250246048809306960c642c682e70b620804a028e2d17163d8470693150fce1f943c3879116a60bcc4ec42e781221acc704409181260c64048925308562b0c2df8f0705ce0d7c7168f93014a238c4ba86cf12d116fe03c8b1c8857024492981f5012635ac783842b0ae702947c9442b9322263c4a989691312195478940918696386c2d885af1696081421582b701221f44012876c8123024c70d85b1040228f418c8e2d0b1a157410280910a0515964ba8969235a2612281c9eb262902465c585031caa04840918025015602e42e080912395140e4c785d7122510ae0498e1b0b6208042c6904d13d63e0c4c8898f12ea25a44c289251226199c2eb90d6865f0cbc19d441da51e0e3a1fbc2ed23410a162158344833b46348d3833c81273a4c049412fa16e3c1c1d8871921890296094911881270a145a5812f00f20294783834b0632067481782bf0126501415e863d0c8e064c2b1822d0d3a417446e81f7066641d2049c19d025e01e405282851696107415f8093045a0fda20ec56519ca392a0cec285169604bc052834b040a08040ce841d280a1c0a20ec079083a0fde1fb905c883b4bfc8c78229229a41047e182790396429416286c087ef0b1c85f85bd069e480c86743638b7a433a0cec285040208140978079014a3c1c1a583190caa0d8c0ce850d280a3f0c5c580991eb20fdc50886751f2604a40b288d687ef42dc78383b1058e431485f843d07ee11b40728f932026395403f4363825e0a1432a820100f2029433987e70fd21e1c1738707199a1e22173d0b71e0e0ec486284690a7e1c32142c50306960a141c4815109be10541734285814a04bc03c850306c606747e1865522e640bc783864d063242dc1d882c7218a42fc38c82bd1f260abc14281290ce6417464087e703ee16fc73287dd258225aa1b1c5030d660d2c1b1804707120e3c87d928e86c704bc03c80a5216e140c3598f07069645cc0ce83b11f86431438680270036081c7c990fb02520d8c20e8e9c8a0704bc03c80a51e0e15cc8b986550a0619cc3f3878706be360450282bd1f260ad40908fc31a1604a48a989728e830ec438690c48ae704bc05280790ae6011c28191728ae704bc052807922e61b84281cf07216e0ec486285c119320cbc28192fa883b248c4b3857312e506c603c9090832704442f081b10f5d029609780790ce2029432a86730fd24e241a5841d280a1acc0c985af0a7a2d2c32687f1171608b43a0835f0ab21a7c26383d1210e17ac4f24741971601e433886550ce61fb436687e71cb21a7446e833324563cac3a0868f1422336c4e98b590372307c75c89e291bb1acc29785290eea4dfc21f938706811fc608885e10f5e4cfc744938d1e4e33c220ec0a5025e4e2433885af0326107403c89090fe22e2c46e49098ce2396451985c911bb285c437cb8326291fc69c486710abf1fdc290c3851591107629e8093022106c699f8045083a33c48f5875f015a3c5a049c5e1069606c43a28cb104b601145a5822f015a322c04941b18bc22d2c99f841d09d1064e09793890ce216bc5a5834b0aba156c1028201032650143d7819d0132131c0d885210caa01e433987e70f0e1fa45c5864d045a1e24163857b0abe09c41e88c9d0fe2) (ReplayFast.packedGroup 6 0x42948098f931e0e41d418e812d02c6058447e890511ea240c2e9919c81830af416681890fee0acc1f683190a0613bc97c80450b6236147ac8f0720ea40bc82080c104821afc133886689df0b3415e8131063216c46c285211f263c1c70a85c120261dfc3618fea88e317342e58b1088ab00941c743dd8b621222138c88909f9074e0e9845508b62b520e9cb0908ae2b3a0c4c2bd05660ad4166803503a6285c0c483dd039645040a2936909d606543cf8cb104523cac5288a6114b229ac1388a5687bb00d416682bd056a074c50b83710566062432387f706821a642b185670b1a4be4022826108e239541ee88f088e304748df80b7045206da1eed3691caa13ac48288fb11b247521b8c32924b64da472a84eb120a23ac47988fb11e209c632d923283130e24098821704e2140c1a09141028a32fc2358ef51f1642bc84c8fb920720334094818884e31a64372421787120c6419493db197e3f820e9c035057a18f415a864909321a6c0e98341028a4da40ca927683a718f4324925b191a4da20dbc19f185d062e336839f0a863cb20c2c4970d3a159a0b7c23714d626fc43741478a421d02095d0091df204ac7dd413b91c62402043cf071f86404c7ac8feb02561c8a01ac087006a018c03286bd002e070406f81159b1244d41a040879c36021a075cfbf02763b3a043c035010e045427380eb050e051c1b98db30bdd051e0b78087006a04540758147008e1b820a3cdf30af103ae08a8087006a062c0b782b70fee00d408a84e701d6021c0a9834b036206142ef8e7f0fc64fe43a2833721e6051c0918e550a0225bc78290111f22428c18e9072830b011c0c2841c8363139c61b8337223d061602384e706e21264976863b0c8a078c360416f806a021c0758115030a05bc0c5c1c5257a3a2c61b86e6830b177c983416f806a38740758d850ae604c447e890511ea23ec47b847709dd045601a80870206306c08a80470e05045604392cb006a021c0818c1b1cbe03ac15e863d19fe0d3c08a41038c720e2400a87011c3a45a424c40eb81d6021c2d8855d057d03ae04385b101d615742af40eb810e16c42ac803518360d2c3c981530632074c01a85b11836021c8a881210ab20d2c3c984690aba054c07583371caa00c2075c0350b62306c0439151024215641a5879308d215740a980311caa05bc1998dcd196100c618c88d91e023efc8158f8f006203ac08185ff042e1c6c36d8185258a402c199907082df45440908e5f069616c42ae858d06be39541998dcd23f208b4795816f1c1a234c5c6416f96c22942043c3dd010e00d40b78287209a36bc2f780250a7e247c29081b104e2255a0b7c3dd010e00d41a587f70316344c15b816f09ce501473d87e30c8a051c4788123036d05be01a83dd010e344c1028201031611c495e88f102de24c403c827088e311a494a843f08da036c97b418b806a148438c870d1ede3394012853f1ec64bdc48f4087810e062c8268f8311e1021e0c580871b1d062e01a808707ba062c34c83371cb2080410282b71b1211c4163939c88e316bc1a58095015e1cb20c5c03506960f7473f8035244e021c95e81530632062c0e9c1b303a50e062798abc84e332b45e38707276d06de28081b31e0a3f040948f9083170f742d787f7006a489c04392bd069616340a98319058e15ec2c1857f0316391c34f855b057a192415a81f1024206dc0d281bb06520ccc0e0828d19ae02f422486f5171624bc1c0852d04e22e4c1758a66836f395446c90af1e023efc7c7900b007206da0c5c5af0b060a742bf857b0a7a15ac1a5869d1cb2080410281fd056e05bc92087610c9608b405d80af017210b422480f9054e025418b86f503161e342c09022810f0f7401a808709c21acc1a594050853391c27081c511b9021e01a846909ce0f742ef808687bb16c4244803507ba1acc34c869b010f11a4163843d0852021c2384741a2e61d021eec03506961f7488483dd10074af420d92f687bb16c41ee84898a4204c21eec4890b6200d43ee834b09ce447c6c28c2707ba04c2244c5c10fba00d41a59109083616c4273911f024610f487a8d8509111f7601a92270b623614506474188d2504a290c5210e820ebc1d88f068e833c041d990c48e0f334464b8459197918e627284e70711074e5638ab9157a074c55b4091997e407201ac0910c7200d2281c50303960852213c0af084d14b698a838195ae24144018b1c85c3241c48240358e0e0b8429680910fba00d4166813124460e042b28079158d159666685648e0f0b8429687dd059a02442c681fb158e267455c88f120922af2170c52d006a1f7416682e10e0e07f409847078fba008c00c87f7059a380c09842e1806a02443ee82cd0b6207f4062852d140616bc5da8ccd0b1a295c563899d05c22ae22b2cab514ae2b1c4ce84db0ac914b604887dd006a009c166852d03fa07a40f185b10e0e1c0427184990c761b0690392ca817f429405f86c08e0f1f7416680350a5a07f46c285b1004e0f72296c7dd006a009c00c852c89133d6483a902f1f86090438341fb859a07ea1eed0b70e823c1a01ac7dd059a00d409880910fba1fdc1ee80350912011c86e838104020264750850103663d5c55a8a5700f62672498c4690ae6431446dc955129211644a7448981221f743fb82cd1c2e2d5409840358122)))) (q (q (ReplayFast.packedGroup 6 0x21e4c5836512d501fe02a82cd0912021c761800301ce03dc001807d026e039c043918d247e015419383330632444403f82cd1b0901fe1f681110a1a3e4c72a8f5900fe404a088d38f1caa3f0c852904102220b14492408780fa0154001832706661fdc166803506320af415a81310a42039c21e80d5010e03de949811c81ab106c20c8744810f0ad43248049031603dc06a8086826f101c2028744822342fc1b1905c8197201c10086471ed9025e13d800c80fb000c3fb803500fa032c04b82b7040a07f410081b701b30d3c0f083a4812f025c065807d00aa000c1938333059a0c6498385e11c0e0af415a82b323ae053c017819f00f226c204bc0cb00fa015400180970d3a4c1c1008774819701540658521006a1fdc03e8d13056e07f410281b700060ccc16684848197015403e8d1304021dd4001407d806a032c03e8389008e0d52065c05500060ccc1668319057a03dc6c28feb20263e4c3618f06805f00bc7f590130d863e4a04bc44108d101f602a82cd0912365400140558fee0b3401a8055056e07ea02ac7f7059a08dc0b1800306660af432387f7046e09c42c682cd006a4d2c2d78f3100aa15640228745051e13a42938777123639543db405582220364024402f9dae3bc47808ecb1dc23b7476d80c702ae01f2002d09f07624262001c2cd006a025c00182e7000a18fc7598211053608840ef802f0652002c105827d0402394473d81e5136a0a649eb821a805f01e47598211047205544d8400585ce000c04b82b70fee00d4002802f040a07f429f9405036e45041d2402f800a0cdc19482e70006025c1668d85005e078c97f850321f63b0c0ac935b00860572017c2cd1b0a001419b82e70006025c15b80351cae04c402a815121f63b0c01785210133011c20e402f828a0ca40df84a10a3e101c0a4802e80ab450470a8521008e1c941a7913e805f3c1c83a90a5208242fc8658fc31fd6032c21a8136800b0b9c0018097056e1fdc16680350632001410281fd040250140db8ea5005e39442cc80551d360ed40ad8161237e02620b0c5991caa24120adc53f0eb50156766890515ce03fc4d8402f9e0e41d47c99013208200bc096826700aa23ec4748905119a175c0b08e36818312ec77f4005859a00146c282e70006025c0fa80351cae04c47838f93202604b43c781551fd646fc05f922f1d4a16140a44005812e469c1738003059a00d418c8e570182005c0128ec3071e08c46c281311e0e41d47c9904120261484096875b0ad60012060c2cd006a025c8d382e70942496c72a8d851e0e41d47c9904120263f0c0ad817d041102667c7900b20e20c447f34003806a03046f680990652000c0b781930d2a18fc449800a8327025c0b7820103fa081400180c1006a02640e38ded056e1fdc16681b71b1a064a13ecd8503bd05be01a80c11bda0e2400182cd0912030404c81c71b19057683a8feb20ba42947c993d71eb1000e04b80c10132071c8b08329046e08040b78eb304220a6c110820b043607940ae8003053105be04b823703fa081401a82b70fee05ba104d1d9263d04ae5638ac1156a2b145c1912e8133025c0958201006a0adc0608205013208243fb81fd036e09f4614852684fb0304359834126fe0c5c79b938482df06dc0b7412b818200d46f682cd071208dc0988521012e2d04166803501821acc1a082370fee0fac0fc8d8503fe0adc18c812b237e37b41c48f9320263c1c096827c82574dfc6c2812b090e479407d412b9bda04ac17a8029073e0a0a1f5c0c10d660d0404b8ec324b645bc01a8ded06320e248e1842a82570e2465f812a8183025c15b87f7059a00d417380c106960fac8a0846b042e08140fe8201036e064e277819287d70b3406082e7012e0fac10b820508d213f624284ef8e061482242ce9b209623c21f5c34b012e0adc3fb803507d608140fe81b78a7a06da1f5c2cd01820b9c10bc469028d030601a83eb2282085c06087ff06ea0e92229cc270749085e04b83eb22820ca401a847f056e19b41cf93191ef2085a1f5c2e7012e03041008035056e081404c82091ef211fc1f585570c02192c23484b108a6395448143eb8ffe00d2104c6930411030604b8035018207fc1aac6e90ffd07ee11b820503fa15540fd42e7812e0adc3fb82cd006a08dc10281fd0aaa0d2c0fd4283920a23fc7ca8900846f0b342d8421789362efc0238354828f0e240a341fb8b5e06de7cc84850051064e56385990ac905be16685ae81834a443ff40978182085c04b9405191e3404005931d07d5025e10b80c1059a00d404b8ded057a344c64786430c7a191c0c98b8b045a381c0b785bf00f233745c187bb150a2c7c54e83050c4106261d08188812f085c06086b30fee0b3401a85af0cda14f40fd8c8f057a190c15a857b0b060e8404b8329038e06fc0a280bd26d20a3428e8e470459025e0608035057a0ad43218c8f042e1acc1a0925b27b64da427f8317015a0a0c0c98097036d07ee01a81fb27a5085e06082cd0b6236140ef86b3042e43ec0a880351bda323c0988237083e106c2904237826208b411b82e6842f0b342d880c1006a37b415e83890262085c0e384ee842f37b43598217068113be6c6852083130a3405e40c18fee0b340c480c102c728cc1b9838525e503060c487f7059a0af4570813101820cac19b85b11b0a) (ReplayFast.packedGroup 6 0x38e280896f214503565b78b7f1656199c9de402f8d360ce40b94003805e000c064c643006b398c15e402f805e000c73180630032019405686bd01be0af4324863d00ae08a405580dd002e04543bf801b01c202bc99387f7059a00d41388a3305b23cac0cf89bb13723d4c4de405780ae096201ac2cd000616c46c280650156037c06e8063003202b41148deb000601940558e63057a1af406f80dd00c6005c08a877f06560572017c79d000700bc0018287006901fe15f81ff177500d603f86b1006a000c17e407f9b5e000c03f85ef004a03243f18025123e006c017800305ee00d41cf84ef01a903266d7800300fe17bc01a839f0b5d01fe001803500fe503a03ec76b1f5900be0019209005e1acc00180351d5e039c03e90fb040216c46c28ded01ed01f6073802f0d66000c01a8eaf1b5e032419e8343038e0aec323807d1e6e34040719405040a45bc236811081c71acc79b819d184e0e940e38eaf1e6e364c93140c9800600bc359832d1b5e000c15d864701ce00bc01a923f231a1acc757833f01c60a9c13f807d1a020324a0282050eea044679885af0f7208f2064d263019103de1c4935681cf000c15f40d98d2e1a540058351050900be001803500fe00ba063d3df1b3a27ba04bca471aa6317c6c18bfe805f025c01780031b5e036415f82bb03ea191c03e85af1cf63614063813081b303646d78003006a0e841cf82bf05760ad403e910b0b6204c42908fb7065d03660178003122e36bc15f82bb247e0ad403e842306ae442c1ee40c79442031c049865508e236c4307867481ab16bc06a40c7963e2b9c5858b131ae61d1a04bc02f000600d46d782bb00fa39e2017c003006a00bc03fc6b105f900be03f828f0006025c06382bf057607d46d7807d005e080412485af1265035674d9090818f025c00182bf05760ad415980d4812f11a400180c70b5e0afc15d8daf056a025c098807d0f7103260f08452818f000c03f82bf05760ad406380c9179236a404b40c9857611a409887b9093a239a063c2bb057e00d42d88bc9040a36a4798407f80fe11a400182bf01b216bc0648201018e285c09540d980060aec15982b5057e01fc06ac035005e0e7c1028daf005103262348d85071232fc09881d3216501fe001807f22823cdc19d407f88d2000c15f807f040204c4063c1d3211101fe00182bb056a0afc6d7807f0b5e114c04bd10b26021a74823407f80060aec15a82bf006a11a403f839f00fa442c468407f85760afc01a85b1040a3cc203ec49d25f101260e28239001e273c018c29b1d76117a007c17b02fa08448df822480070d2c00780030062200c0a84031801e000c27387f7059a00d40188e7f06560cdc19a804906e60e149818e8b02e20af420b91bf03fa157472a81b71d4a02fc2828079164a264a024c5df09ce28cc15b820503fa05c40db91bf00fd00c6007800309ce0b342d8803106660cd43a288390262078487a8521083e3a2a018c031059a003c0018d850b6200d48c090751e0e06c404c8319205e416c0fb822d20b900c6166800f000636142d88f0720ea00c40988521083610f47db8e8a80633e4c273815322124fe419b90a5063a404a007c003001e0ccc19a807d006a0b343fb80030092003c0188469066646048a88e5f012e0adc102855d036e13f204bc2bd25f2011499c916b232e066c9b44031859a000c0078049012e1dd495e8030812f08045d08ca6806300d416687f70006003c199804908d2054c04b869d02ee05c42fd91bf1ae2395401888f0812f025c32382b70acd025e15e925503fa0ab40db916b00ff16bc60a85608093003c1998003009218e47a187448093000c007804906660cd403ec4e10a5e14a40738055887e11b2024c035000611f4166802f8b62085a007c003001e00bc27086b3085100be017800f000600d4024820523021c0a024c02f001e000c3fb80352062454415e834f25f2011408a814526d24c5c01a8003001e40c43fb802f057a454497c8045022a05149b481bb0742141a019cc531e0d00be0078003005e071427086b3139e05c47238199006600b601692bc806735e415e402f8006003c3fb82cd006a11a401782b7040a07f410081b70b5e148447884851d3608b419481c11f263c1c04a812928460572017c00f00062edc16687f7006a344c15e85af1cb2192431e82b505662ed434c81f10b060e841cf813f0052335c024837106820a340dd879e805b3d8c97b400f80060b3401a9181001e4af411b8146801f000c23481c509c21acc4e78529034210fc9c3400380060c9c21280030fee00d402a807d0066003c3f185df070a2d2c15a81b7260e080406c400f800601f401980c900fe0154193833506660b3401782310bc60a8488f8d8519e24e848629013214a3c1c7ac9041217e031c0bf804b005a09cc007402f806601f401a802f008e395c20e402f80060af401782b323ad00be01987f7057a00d497c8045059a01f4001807f00aa0c9c1998319012e4da48df8d85005d025e01982bd0c9218f41a78003012e01542249317261a2e12064c40d081501fe20a8412806701f402a8003006614fc60b8e7b247e14f4680875b084500ce03e805500060cd419982cd00fe43ec6c290b720263c1c064804b006612241999013064e42940bf82a104620fb42fc80d5271e10b47ac8277219d)) (q (ReplayFast.packedGroup 6 0x7040628ad08383031433881c1046e06b41228a95106a275c75c8a42848b291441a8c5c846f07040628237111612145fe42378382031411b824513ae291475c89e8848b20d454a42378caa347c2058a428383031467c409780f2000c23e8097046e335c0628655038211ac1758412846f025c66b80c514c607041758a94812f19c46d78237035a025a11bc0c516ba08dc2358473048a222c56a4245818a11cc70687e70f662d742008245091a154a200c4d70911091606284731c1a1f9c3058b5d03820914200848d86ce12264458ae48803100422792bc88e738343f38655144607042fe8c9d1e1a267a235ca591026296a11bc0c514c611ac6d780c508e6122411b848597820c1424244899b5e11ac23980c5262a0bac242c88b18b911f66d78cb908e511c64cf93b114b111ae0628b5c8877175c2ea8b42885310ec29744058b2228649b28c3886ff177467542858c9a19cc142867486d30c1499d436381be09821a1c50f0c310cfe13a8602854f066c05e40c5818a06160c083690005058e06287cb018a3fec0018c8f0bc20dfc1bc8163267e329411740c5830a03140c0800306c60af2062c6711b7e10a415380c51a2640c403c8e0d0fce1d4c1708b8b0302000c19784cb077e4af42029116865f29e457e8a5f27522a42170ca7514b62a349d48ae2854f06140c0800306fe0dbc97941a1a61e0682062c1850ce201e404b80c50302000c7e38655085218fca0286730fce19345c18a2106864c5464f8b870bae376452841859b5e060204bc097030a06045c182a716ba37a2153c0030d16131c5118e5b0e960d7c1cd8e2b18c5070632a8e0d0cea1f9c23e91cf1cd5061604b818108d62004001415797164c5204bc473030a025c15e80c71a462d8c66e83e70ada0a9c15780c71a462d8c66e83e70ada0fa436892b3090a0cfc18282cb0382258c2468156854f27bc6238c4b1c0224e204bc18508e60af4159864905c2000c6b68b63018e025c32782a6812f33cc1f385b5012e27bc49c8c4b23ea3162170c473057a0ad45d3830f02420b3c170418588e6061466e80c7057a11c40018363065d121e1828dc2830b11cc15e818508e111f653185dd15a111ce243847d057a121c0c080030c920acc6b6865508e5121e15e818108d6061632382b50566000c7058649030912164b68d110f362f8223eca2316ba2e0c6f44471861e0b3c152847088e72d745c1826d103d11c62e18ba720c10c5e167830f1c9e41e204bc3eb012e291c51b89dd145e287432783052225025e95980970c9e0f5c8bd831717ce46845f9431785620c1441583170595025e04b8bff1aa615f4312830502724d8a170c2e11f5911ae5c5865500f20a5e511829680133d3c8539051213a3f6c6dc8009213d114e23484ee888311c446244298bbe10a42b1409f80a2027c12e4223a486088a03dc9b115ae01ec535443592061164479442b85e2457a214cf650b5d10960f38546883b40fc91844199a1e043c5ef44159be641fc1be836d012b11d4014404389ca306c20a8175008602ac8cb8c08808702546cf804327fd10567618e16880b335c5c5840500f210545328a7f05d6501a20ac41514a2296c52f8a67056211e471444158cae5062202c07915322a5c5458a93152214ec2024413951a2a4c7ba8a8a8817353c7be89888813315c4f68473126d101e32d82b11b6910162f483d508b23e7a1fdc4590a3509be22d826e87d70fac51b84cd14390fae26d84cf19d90f7603c86730fca1f9c326862b19a630e21c7cc3d0c5630ca1c2c5a51edd0dc662b82ed147d0d8e62690fe86af191c9e543558bae174c5314351843e33da1a1ca5315262a648198998867f2f9c4ee8e01124d0cf603c8b7918850cbe1978b1d16322a1454e8af515ce2c7c29d82b108ee1944883433b853e0ccc878852e867306ac37d432f865e2f9c3318c04865f19943338d3a854f0a9c6a98c5f0272291a196c9a1099e136456d41cb83960d02195c59d081108f60ba823d24990ab61568a0105da307218ec29316d5074e2eb81d2862f34bc087897e86234a1c1e842fd88924ed2173c47f17ae126a156c2f105d227ba153cd611aa634e44c686a117fd0a6646c88da850b3d8474187e70fd2284a02ac27f255601540ce428390823dda13fd3ad01724f42112c1af044909f69f291990f7d09ee299857484ef2d4426c84cb1469092622c8f28847b01140b7423797b2135c5e74225834e2702110c5d907d1085e5ce8c1282f706bc137415182a205ec5a642098c9e4b3a0bdc15102f507ee0dc876483c30ba41f083e90eca16e48a741d385de1f4a0e3c4d7238d070662f898d17fe1fd469c41bf811e0dac9e441bb8892149a0dbc499230a18ec94c41b1825a3e220d0d00720160ec476d419d889a07242974199870e24420c9c193060a0c046054193972a0bec5d540e3861e038a0c5c3b5212d05be0ba80950156465a09bc13702de35ba0bfcf5121420fec84d417d975e0c1436c8c0e82f70bc44e4416f8ba617646834163a732096a0b0cf851a32133c514415d975a0bec1808b9682b721b410f889a82af312c69f8b6e82ab193c328896682a30bcc1778a00828f174c95341378baa174c67d4131a1ba35b2095c50b0a4d045635786828223426477883b3214900160028ef081ef1b5446a40e39232038a073c9831285) (q (ReplayFast.packedGroup 6 0x4f52021c181007b01e400180d3026200f402181ff022e1acc27092bd050e119c02e92f704ae094c0244117826200f402181ff03f2034c08b8df325d9045e098803d03ea38343f387b31cba045a021c131007a034c01680d3026215245ae803d03ea3c3c29a8043022d04c6069814d0006023c2f1823109ce0c640a981f707920d2c61b869f066e1d741988f491dd6418c09890788477139c6f990da83ef178c2738ebf21221a7c19b8c36829b034c001814d03af1acc0e28dbc829b034c70687e50f221f9c3a987b3000605343948cc303ea3974578832f160e24048b28a80829b38343f38753029a0e2c67784d1141105362a487a71c1a1f9c3a983ed00060eb418c82e10fce05340eb854b04762a620ebc4d109960fe4583414d8fca43a43f686cd14ce20cc4188b8e826309a436240f181e205c2069c18100f204c40698655029a36041af800303ae09dc3948e0d0fce1fb42f185510b9a193c17c81f703224d9420442f993b628b447242778d6643f45cd41d78262034c0a68e0d0fda178c2a881d71c1a1f9c2e6864f04ee4d941f241d78262034c0a68e0d0fda178c2a889ae829b04c406989ad0126000c70687e70caa1acc87d90fd029a46540eb8139126a3df462141d79ab2313c68a84d91b6d034e70687e521d21f9c09883ed0c9e15243d383cd00060eb41b483dd03ae29a42f580d327c6393459b40d387b638343f686cd0bd6186421886550fca43a45cc818d241609a406987e7239a1ed46c0864f07f20be426a80a326ca21842dd41d79c1a1f9c3d983dd1cba14d41b48003079a15243d387e521d21fb436691cd0caa193c1fd93e309ee29a42f583db24163ab430c84f901a621840eb873687f704c428683ad0a921e9c1f68a6907f319546c08e0d0fda1b343f391cd0bd60f6c905861905f2034c21885f308b90f765338369879a38343f387b30bfa133c1b485351cba0f7457f4369879a38343f385fd099e0bcc09883691a8e131c001846517de0c1439f84eb0ff50f7632a85eb04650f3670687e70ea626641e689ad2752265a1e6c9c513663ae44e343699c1a1f9c3a9832f099e473c98a85cd16750d364ea84d523cd07de0fb84c9099e28fa0fbcd4909aa28d2098c54903ee0da41a681f5079a1a342a481f70262193c32a8e0d22061f9c29a8404879b15241a681f502620f741e6912287bb152467c43cd869a07d4791859083ef01e41a681f50bb204c432a8e0d1d1e1fbc29a85b50b2226b441a8c55126a0fec6324131879a0da40c08003079a0d3432683dd03f207fc67c81f7026221e445388291b06223a0fbc3cd069a07d467c8655220618bc29a8cd9143207dc4af43dd869a0f7426e81f516ba38343f387b30aa60d7c5cd83f78c824ae21eec3cd0c9a38343f483dd0d1e11c456543dd869a07d45ae8a2322450f360c08079079a196c00185d9069a07d43268e8f0ce614d43f387b30aa60d7c1b38c69224627ac0fc81ff07ba4f4c09888b3117220b41fb889687bb28941768c42879b000c2ec834d03ea1bdc8918cb503f207fc2ec86551c1a3a3c3f385350f6622042a9813106ce2f72082c10505950e3e2f3936a86e3196478643698b362b521a6c03d03010cf600c847483830704001433384021f2a085c10b1e350b4e34986970a0214bc232925d0016118c38b40ef856203ba119c5d104650b4632791d2850b197c92b42458b963aa211bc5d317d907de26c8dac83831acc65441338632260a04bcc1b1c4d00f603c80030382031401e8cc3012e04cc70687e70f661fe429a8cf90fca43a43f686cd239a195466b931506e238845cc823705a62a2a099c1c1007a025c0018cc3022d025e0018cc3018a33e470687e70f66025c35981c502661fe47548e9d03ee09149c98bd318764eac6704245988a2f7c20c8305080d07de6f392bd17824a5423182f509fe282a099c0031986031467c86551116349c7868d02807b03140e08cf91c1a1f9c3d987ed00060eb404b8319007a04cc1b481f70ff215441af869d27e107de0628cf9007a16442a79314826733e470687ef0e0a1f9487487ed0d9a1f9c8e687b30caa0fe450b9315048a14d43fc8e5d1732482c1ed8e210bd608dc0fb826905a63a9c30c8c3113c624b4446842f0265091650b8655067a38d45154117960e2b4c7488ae2807b031467c86550d6600f4147828509ba37b41228117089e4f9c12cc52f089203a2122c6b309ba38343f387510f661f9432a864d177a091498a8259069a18cc60c83330a5213ac39f82d118a237946244285851e031467c8e0d0fce19541fc920b080100f604b93f500790966603898f18ca4eac69e403d818a33e470687e521d21fb436687e7239a1fa400186550ce20fe4142840b04b200f42008b9907b638841698c3f07ba0e3a01ec03d00de33e415e91b1073601142d583cd089e48b42a7440b818a33e48e6864d043a38843f844019ec228ac6db833c87f338343f387b30c9a336c12283f9106a31949c98c4487f3292c9c98a2686e319545728f0d15a90da670687e521d21f9c3268589262a0dc41fc936513b60da451a43f998a213c420443e58caa314462289ed1efa24da122ca1b26ca30ea11bc5eb07f1070603c80c515a2070470687e521d21fb436680c5152a091458883e5046d09165fa8d5d1d72357a11bcd5d17f6316c1b48d4e8383) (ReplayFast.packedGroup 6 0x1600182cf006a001429e85a3010e168c1d3400580060b3c02a8035000a387404281cf0cd20adc1b18047025e081c0ac81e906b10216272867d0d3e38748bf92270902120c02380a70719001600182cf006a19a400682b70f460014731805501b619fc071869b26ea021206dc003059e00d4334800d056e1e8c8ad800580060b3c33e8035001a0adc02a86691cc6000c1878339000a2ea40428ce30366428a002c003061e393c5978004810b0c3c9d38ba92622253c4958955123a25344a589511276134417485d30509003600182cf006a19a415e86490c8e021406d834f240e00341d140eb88da32fc84d818b1ddd036e02a8003006a13dc15e82b50242021416786690cfe0c3c35783a90222148448c843d1f6e3952042c055057a0ad400182cf0cfa021431c81030d3e029e20f8174810b000c167867d006a163402a82bd056a048427b8583010a11c406d830f014d036e21e84691f6e442420d8e8a814f0a740758005058a085c596817d02ba11dc42e8365029a301a042c00300aa13dc15e8035059e19f496e84e10af6160c32481cf0cd20c3c0428d1d022e4d6498181f1073a0a340e18783083614ba042c4e10bca096421e80a7010a11b2043c2b70cd20d648d280bb2481003605d800c80ab000c16780350cd2015415b80870cfe1a6c06d81b706c612640f1804709061d8206dc003059e00d433480870cfe1abc34d869900aa0adc73180db01da1e8c071cb2f0a41036e15b8669019639bc102875f058e49045978426810f01547318003059e00d42d180db039a021c0718e55024249bc00b802504b9038e00180e2810f000c06d81cd059e00d402a82b71cc603b40438e5524de44ea043c5a31cc619a40438c272372000c59781a0810f000c2d1858d1cc607d433481ff0e4a05540e6850112de42d47829011010e0ec41328e05128903b600180ec82572974552829315e5036e00182cf006a015415b86690006036c9208b2f0375036e7a2924080ab000c16780350cd2015433f86af057a073415a81211d263954071405580060b3c01a86690b460af4324864705660ad402a81cd01b601440328063264e02b405580af01be006c284821500ae05247b4822b0bce067c79589b9137a271c4e187471381036e0018055039a0af415a8121061e395448c930f2001015609580350b06000c16782bd056a0484324867d006a168c334830f00aa0a940f880db0d3a17940b7841b093a15ec27c416f833a4aac29240db80060a9415a81210d3e137c06d82c702dd036e72a922b09390156159800309d213f406d869d00a9036e16b80db1b1913f602a869d05ae13f42938449255645141d144fd8e5e4b8c78b44f9861e246498590a7122a17ac489449d861e121498843598c960d64903433989c22cbca0f852484b3138412c8524834307340d040bf817647da01ac003017e190c01a830f05ab002c1e782d481db07345d489f1061e40047788f89025a03b2134c07310ed05be47488ed11d623cc47c8ddf120103b60768338825701949cf80ab015e037409540bfa59602fa097c2b7008e07e431c810304d220e433c8724817f02fc0b78003059e04bc73182b7093911d699980b725c504be2d684f708ea1224097447589ee16b423a44f780a2019415e80ab01ba4b52277cac5153e1b5c56040bfa59602fa274c6af21f5115600b84548947233426c88f4891b193c3288ade8913359c6b48b16817f05bc00182cf017e398c15b848909450d8e24d849f0c761a6c33f40bf8b5a000c16780bf057a18f415a867f02421a6435781cd091a01441b18064891b0c3c1d48e551232044205fc003059e0a9424681cd057a07b474982b50242000c18785ad075202fc72a8d6711fd12362d686af0cfe18f415e447580060ea61878ba9214a4264813854d1de10e9e6df82bd0ac618f4909416fa59613a4001833308ea0b3c2468dbf057a39fc2b382b50d3a1c6463683a9074e149405c801b02de488223ac47509d30adc7318003059e127624e84898e321224290449d8c02000c24e44758e32000c167848d057a191c15a856702421a742ef84e91d2611d2274cc6d0a49128e300849da6c20c3c5d490a6891b1a6433e8568891319ec7a044859e562c8a23ec5df21f111c623888f088eb073472a8299261e402a239ca6f021e2a92238cabd14e22a7c5448e3d15710ce648e894f127624ac19c88d688d723ac47788ed119a0ce447d415b82b6232a132c8df128209944c044678b56057c0ef44638b461a0222eca6305262c42221cfef201a40643098ff48877240c474829311dd10be26b8964883313c48bb8de2882721cc8ba8de2881710ec63744099f8e110c38944078a761f1a202d1671bc5100627983f887f7392c965856087f314545d28f9a87b317c41ec43e5993e175c2e58a6687bb26c41768a9c87b7193c25143cd9206094c47843c987922b742658af6879313246f7438b9f3a31047cf43838cba197c577436989e6197c6e887bd24a10cc62e985db14d10906788884104823dea197c8f306ce23d2195c5f71d890be62f586a90b3a47ca170c5f11d8909de32785d3026109a69768383093d0976387838d0935095e3e6924484a7174c19541f78be2375a098c6630be204c20a6c45b215d04c62798ec480e7233426788f880df01cc037825c822f190c41c404980e6))))) (q (q (q (ReplayFast.packedGroup 6 0xc54f899d02ce2af40d584d50ca23b9411ec003153e0c044ce8167157a06ac1788353158a13bc2e981c3157d059e47883530d5e000c54f899d05e2059c55b84dd07162ae453891e1047a0ac4544438b82ce37b455b41678006267454f80ff157629c40b38a8886e706ac717824886df00141acd1850d3604f21a9cac70687000c0c041c38b460cfc9bb8699027a168c334833f26ee1a640e1433f94e21984562833f0006080454f831114ae0c04991433f8bd62b0a12fc7870ea2097a12bc6650be20c0412b4203860a080a19cc36f1bfd0c465628d4b153d0b0617982c0860f168c7b742ffa1de1ecc3e787b121d2174c2f88d970d6a3e6c73483070c350a162f5828485fb100434583d8810716a404140e78b46039a17cca4d146e0f5450e42dfa64a158a160c4db0bba0f4211cc5eb09ce178c11c428d89e6145a101c21f040607ca141d0f71d41098e2e585eb1ce104fe10f813e84bf11e4262425d8126318209dc4df10f9047e29d85f7027503d608f80f5093507c61dd92ca8343483c5bd85d71ac504ee2e8821f056207c2049c5f10bd62c52041c083027a1ac47274083873604f430086b126de0c3c0418093261e07346599004810704f4358830f0d32020c9b7825d077a0de409d930703424c4212ec69b0d321ac49b7856126ea44a20d0c13d0d2619ac9b684ab1ca5020e0418205027a1a649b6866b0d260e4c25480831ca6158407184af26de49dc058819b050600a2041c4af072e04f434c86b126de15a412f9249077a098c0e691430a0e1e5404180b7045e0b5c12e81a084d723a447786df1205098e1dd813d0d621a6c25684a9095e4b640cd927684bf15049e1424f887a19da126c10f139908e629a808f0f8a113c1c5421b8cca0c042f88e42840717ac345868f05be37542dc862910222e620cbc6b10b521bb20c3c68b0bd60d0c90b4143859a1f4209fc5350d161a3c79e862d1ba904ce147814281cf19a433f408d811a251a050c13301cd001e31f800704023db2003c697032e001c2ae824f1a021e02003c19725fe0b147598e130c8618fc31b864107da1784118828d06f20dcc17f938304c60a04027813f04c2086c050803708060c0c00382c10586061c19f413fa5fe0a040278231082e0934160829b040604fc16142038c2609ac9a78afe832f18fc10182c50bc2080412f81970286103c3bd80a0801f003c11c42c79fba465a162c08f0bc20804658940d1b7e159c13c837900061d0c1558fcb10a109262ea8248856b139483f42b39cee3eba14ec4c9094907a633081e8851b159c34a864a850b13cc88291b28507191432380fa84cb4dbc7b3846505f909761878485284d0906120828281c3006c1a580618d7a018405780e12356036212cc669242108f60878de10d961a4427587671fae14a2103c66908c507de93d91a283e30c146ea41e9a7520c1475b41e780f23c3a0f1c5cb00f2482a0e1c0050d0106d622e8aaa836711fc320863b0366169c0da81cd0d5e015434141b589ca0fba0d9c63b22b60fd40e640ef967e2caa075ca9f1c82267206fc003059d021e02881a501d646fc6d2808720f203bc16780df068236243598003078212bc8ee40dfa0f203bc167800300a2069406f805d002e03ac0e191bf010e1cd46d2839b036a4892077c0ef0b1a06cc3348051034a19fc35786b11b124cda077c1b3214a169c07741cf9cc613da0d9c1b300a2070e0d2916b01d506ce0d981c326de021c07541c3836606949cf852707861c7c07541b78d3a097c13082791d3106ce0d2924f266d04ce4708133035231fa077c06500c602ac00b811d01d73ed40938f88811b27fc0d48d211905020e34c82a5265639d412f400d859a19a447588ef11da0af432382b301de003414792d325e20e3c2c5400d83660af43218647036e03bc00688fb11fa0b3447788ed05d223ac04188f709e6468c8c38809261e0f6c9f688f2810706cc15e864701de192416688171c9e0c3c334839b073e0e844788f2d057a191c0db86690cfe1a6434d8261010646140288045011a03aa077c1b3057a191c0db88fd0c9e0ad43218649059a23bc47682e911d60ac433088171c9e19a42b585a7000a240c25085d31e62070c14781cf26d213ac75a86cb1012202c3a9869101de45520e7c8ed11d60ac4084811d059602dc3a4805707c2011404484c7093e128a0e1c2e90562198472292f109d61d9c0ddcddd096506de2d18f6c83670b3447788ed11d6205c727830f11d20af40d985a319ca0a9448192f9008a0a4c460861e83670b3472788ed11d223bc17488eb11fa193c2ed81b311f610ac46681b7198623d41cd84d1050a23da0dbc64f059a393c47785db0856233447682e9000a460447a84d1079906ce47e82cd1c9e0af432488eb0cc2464c75088f111ea240c1b282f9120100369f9919326de00320d0c92911f223b4235813911990676023804505ad062e272917f244e120c11e417d895244f20bac5d3062105be2e6864f19ea49f41e9835f03ea118451c4159870a000a0aac651258d053623b842e825f13cc268847723661a9c404880f0f0e16d49358be8822b0dec5db4111858e1c64965842081db0c3c00540e3895a12a40f340db802a28ec3808352814f19a408a40878242048c00b80ab00b902160fb8902806b24f44b84005800a190c15e8e630695) (ReplayFast.packedGroup 6 0x92447a8651029a135c05383e1232616a440488ff228e17c44758fcf03ed092601f802d0baa197c08580a708ae09241ec88ff04b319a42d1915a849313d447c4085810a37b401f4085810a23d4124825911e6135c6f4890484b32404042890500f200fc124802d24324c540f190ed09460a3c17a82c5139e10ea124c905005a175c19e408591ea19440168249010a172c480424991ea132c47c4085807e4dbc2d188ff0106029c0168085089e115c47984df21c213ac32e82e0810b00fc9b785a311fe1634042420d85e20cfa0cbc8e9120223b4175821f03e618c43e3403f805a0cec10688f7007e09ac12c88ff058a23a414c88fb049223d432883c906760bf409880a705de065c477426b807e0a6447d824911ea19441e4833b086a0a1433485a30cfe1ac4065826a807f23ec19d88cd007e23cc14286690b4619fc35888ef039a0dca142c8fb086a092410688f70792100447f403f91f6083447b833b04b223fc14280a70b520de4924853f04ba180427986f3219a00fc610805c850b0bf447d42599f8e001412c420d91f60cec04180a708b6092447a866b0ca20f24142853d0b4619fc34c86b105be30ac477820d119a0a6413582c508a509ae47788e904d60bbc364861c853317542eb88f3058a23a2106c45b02a606ac1068e81039a18548094285814e116c47f833507f1092619d88fb02160a1447b8e5111e611a414c802d1d62059c4668249067d0a1647d8347119a1354016833b0216029c47d845b050a24021a3c16706750bf622d865f09e60bf20b3c10b02cd0cfe78a88ee8677241447d833b086a1eac47c433d830a23a219dc90511f600b419e80a71f8e0cec47f433d8b42116c131890086773cec19ac4f111f10b2648082af11ee00b42c783ed0a6617a416488fb086a3e7c1ea88f885934f4c1af839111f10abe01688f9099a11ec27a89fb1f3620243d98751097e43ba0fbc2cd11dd00e60d781f6805b00b45588039150500b60168b1f1e2a2bcc1668a831206413495f402d95061f643f290e915fe00b4584933b060a2a6a132c5df18e1091e8c9826483b70eb424441c389ca1052089c4cd0225029617780a4837703cc0904163803e0cf208fc3350675044e2e783fc814b175c1234047808e0292086c667022500b6541802d156200e60868902805b00e4143811f163e00e40e286b3007a037c5888dbd018a0614016411f80720b341434039920600e458f811f163e1f640b187e721b2242208fc0d3162100e65418039059a0a0c572410d823e06bc0d38b09135e06ec572810d1afa2bca086c1bb15ca043475a880b0d220c041648de08377047c0d78b09034e26bc27081a50632076c357852909d62bfc75a88090ea21302086c1bb021a2bca0ddc11f034e26bc0d78d7d1611047e1578af303862c2408f8ae503760cfa0e1c1c309d6461c1748a9a83870abc5798349038635f457241c386922bfc1578af30ca2132c0e18b1f25de2a6a0e1c4e106021abc9b791c521c20d1c0e1939f041610f443e85c90da61bc4534434995fe0abc57989af22ae1d943c38ded091e2b9219fce41230226ba188c4b5059318cc8dd42af95360776989917d2775076e0c08b1e823f0c04330848b16120f240d781bb1761043627a8afe8073194478a82cd15e611dc3338aff22c615c401c82bb055e0f1a02dc7850f22129a029c2eb023d00e6188880f0a6200e457984f51d6a2ac43588003059a050c15f82bb162e1924321863d0a661c2c2d48b1080730c443a6880f0c62215442980530f0a3a146f18039069203f478a8ab11f9e45542b7827503ba016a029c31100a60c0478a8ab080a71e44188874d101e18c431484790ca2215499d82cb05922c24084810d03b60cfc7578353135e0e041c58ab103863f3c75a80a7039e15bc21c827500a63bc21c5c1c5257a4e7ca1343819d5e47142758eb5059a2ac21a9c3110ed20b344ac8ab0867f4dbc8b18af286231fbc8728b1e83c303ac34041c383862c245b6919315ca078417bc25d1f9d07868c98b170cd6456c2c6808316220c0440488110f6617b49588ad509be119494181a51afe097458d8a690bc62d7a0e1c903060206ec8c18e41101e26bc2da91811c922b920ddc4f115fd03ae8c9936f0009029e1a98003153e070c55f81e103ea2b1453891e10cc2029c00280eb26de16348ac8ac281d703ac0538005230223c40e18003153e478455f8ac50ba606ec17b40a780062a7c8f081e101d623c473180a7156e13948c0830f0ed604947d640a791e2070c0018a9f23c22afc56285d30376122c05382f7957a0f240d783110db9029e1a981e103ea070c5628abf00062a7c8f08d87014e2b020f0cac505ee2ad40f081c3157e174c538866100062a7c8f081bb158617ac6e1831185d22a2217bc2f714ae070c0758a710cc2000c54f91e1157e503410e8b3315850bde5388003153e0bbc14983f11585078607584d71c3a2ada0e1c003153e0d4c5628a7103862b040f08a57062208f6177821a83c30d4c075833f14e22b140b38ab700062a7c0dd82c50bc22ad426b85d503c22a220ddc0eb06a6193c3288abf156e059e5db903105ee15741b740eb94e2000c54f899d02ce2af40d583530cc20c041c58ab707022ae4335847f047a03ac8ab842b09d61d9c31381ba870326740b38abd00062a7c1c08e408717)) (q (ReplayFast.packedGroup 6 0x1b4035808b023a4b74068825120ae0474357883909c2063a083c06900d63f4a068c6af023a20e4270810701a21abc0c74107820e01a403380b11e39063e933925d0a490476036806700d6384c08e8dbb0162370208ece132636023c2c3931d045e002c05d834481171abc036806700d6022c70992a91b76399c95291d1088a387a045d2dd023a072411981cb0822106c20f808b031e38e49e0423383ca323c11641c9a5ba179435780e71662041c0c784e10d5e05ac9bc84292159047608e92dd0392452408341cb80ce01ac79941c980d201ac0e4816b031e3aac7e941c989c24de47b182bd0c7a0efc8ad418f80d201b47f2411da5ba1abc034806d08ca36f408e8c0102d610447f2411d80da019c206841f1ea9041e03680671ea903ee07381b48167217c33092f48163408416340a99c36216a04fc06d00ce01ac1ff87f30b89012686a86bb26a100763ff837d06f611fc8c08049003a02a4058805d023a36bc11b80a90162072400e811d059e041c41080d3103901261cd804903f21ffc1b682e706f608d423f8bcd084a19ac16791850d361a741be80291ada46042d5815f0166027c25880fb23ca063c11940b384964c740e5822e80931ffc1be836d25e602a405980491b5e0aaa11bc66b16da49da11ac7290d2e1d2c8fc800b061e386c8cd839b077a119a119c6cf00190086010871c844b3d1c6718528841b16a4448402188921cf42d3912c8037008451d870100360b6a010c47f0ffe0084259401b802e006c97e811c831315ec2c1818881e705140798f98840f4b2c29040e181c24c620fac93d035209320f3c02d261e110a0cbc201057105d617493cc82df05bc467890b0356243a0b7c225168a26da0b1c1a9051905366f982b4827f193c37741178b52032a088c4d7149103ae1829034812f041c0064085800a1a0a01fc44f09d64efa006c03f11fa00340168073012e0444482813f010a0b3435881430572240447f8117040d021600688eb012e03ac0168073007e23f42e980850c9e23bc480853502de0fa447485b91cda23b209fc09701d600fc47e808503ea49f44804111812e04440164097812e23ec26488f881d700b401f88fd0b3624142c788ff028623bc2ce80a7012e01cc2e9800d010a193c48080eb04760f241f0820c81d7240490c802d007e23f42cd89050b1e23fc0a188ef0ba6193c47488ed05f604fc0cb4097805a00fc47e809701d6163c0a6866911fd03ae016809702c623bc039803f11fa00344768901243208e417d88e9027e08d204bc03f11fa240429a8073005a174c00689050b36486432a823903ce08cc4744073805a003401f88fd11e603ac480817511f601cc11b82c927e6025c2d388fe846f021401f88fd0ba6193c1e8863511ea0cbc7638fa5014e464c47f417591e605d4480802d11de021401f88fd07b60836404924711d505d6075802d001a00fc47e8003059a3c540a18c9311ee23fc7e688f481d700fc47e802d0ba6021432789050b3638343f4934511f101ce26688f8801b01cc2518085007e23f4327802d0ba603ac00688fb02ea0b3478a86b106d223da103d29b11d1078e12980a682eb00b400688fb007e23f42e988cd010a01cc47a81b90eca23bc80788ec801b00b4075800d02c623ba075c03f11fa174c03984a3010a03ac48241638d6600fc47e82cd028623fc1e581f5046d003601f88fd005a174c03984a311ea02143278111120a0f9c2b681630cd2464c05383651ed623dc757814d226e07d4006416380e6128c016803f11fa174c042864f11fe4a9c475414d8b1a456a088c03f11fa174c04280eb8b364c52039c8cd007e23f432780eb014e000c47781110b3e38343f4802d0ba601cc9d74111920a23ac075800311de2334042803f11fa193c01685d30602198421588fb09ba1abc13440eb80e603ac0888905059a23ac016803f11fa174c47788cd010a193c0a38ee511fe464c9874111807e034c47e40eb80e600fc47e80eb01a62412075c03f11fa044407585a70c9223fc8ca82c911e503ae088823f01d50446042803f11fa4db48a3912511ee23ec016827711fd03ae042803f11fa193c2d3802d02ea23fa042c03f11fa1a34088808511ea058c482814d1c1a1f9c3d980eb1986324c91382b725a1058e088808511ea205c0f188cd09ca324c91389e7059a0db497688ef02c63f420f1c1e311e600fc47e820d05e223dc4778143055e23fa0f1c111010a23d41bb922701d7233417688ec810b021401f88fd01d623fc2c7802c81d702140a68905028603aa0a6c03f11fa166c0164085822200fc47e8085120a0534479837111ee38343f387b325620e6c47f414d94da021448285e3007e23f40168d9b12010216075848b0d1a00fc47e8f150d62050c16688f711d623fc1c184770a6623b417582ed056223a4466868905a207d41978117057100fe01f80850223000c075d10111dd00fe042803f005a03ac482818511d20bcc17788cd11de0714359890100f20912075c5a9010a494c47782ef019623a2042c08511ee03ac4828659005a19348b887e9022223cc50388f88223021401f840901d624140168185000610ec0f1890081d7053447985df007e137c0fb808501d6168c08840eb807e07dc357824701d6081a123c5df07f507de2d492832492068c123414d807e00b404288f70baa) (q (ReplayFast.packedGroup 6 0x1a203bc0030d7a398c0db888480d3000c0ef8069039a3d1427486af09ba4dbc074827e80d31b3c0e486af06de029c9b68123224a170410340679092001c03386990d3a46142d6800527d1019e003806700d207fc0fc90dd0932126c34d86971b9e19ec06d406983fe07e486e870e80cf0afc001867d01da1cac2848e170e020d3c0ce8028800f01a45e4802d00d2080406981f300ee001c1c292490b1a16a40b08d19163235cc6ad865100ce172c20387cf043a04cc30d400780d208046e2807704ca0ae4003830701bd001e0348077000e1784088813b0792000c05381f3154e29e457b930f060209ba088c0030b5e2d1a03bc069044204c405380030222064403b8ada822316342cb8f6f15f501de32881f307c2202403481fb060e01dc6738bcb1cd231aa03bc65108ae0d840888451051e01dc65841fb81a62c02098c0d30262020c5804131832204c456d41918b961754674413180d20e1411080d303e619441f08809019616a451b8b191a5e3e6c3f5892280d3034c580821903e6042c04180691f8e10245ba83c9032204c43288ada82632ba41f08809026235145188d54826304c457b41918792345c6968d591aae0644328865f065501a610c8083021607cc0fd8069146a07f468b8d2d0fd625f20fdc5a924a501a610c810b010607cc034840b13ea2a8c63987eb127d01a60598219021608840f9806916b6285466a85d703f6088a034c0b3043207cc4d285d502162b6c03485ed0447042c56d86512842476c49042219d06335426d8a1e843307cc109c003005a29e455380b307e22bf2069c21301a607cc0168a5f0bae37a2109c213065a05041a142139f4e084c0f98de88427034c5c541fd86fe2dda069c18501a62be20f9c9a505da2a42086c07905d631e2076cd0101d9033e0d38e011c62455a000c3010e921d9440491551bc2043418f8eb51f9e09d406784fb0001063e2f8865d07a2370c09f8dd71d8a1a8c3e7818d04f6186c139818e83a3032410541cb8b1e095a0e4c67f0d0e19ac00241ab84321aaa0d4c2230425036638480d88003000437e41958002090a0c7c0012699004e000801282f3000418d4169800246f20b2ce550019056e0ad81a9034e31d20adc93f035625ea08ec59315f50416566836715b503466a691931a8502ce9348a5e80d7175c0d5939500d502c665b8a78815310fc153407b83a2045403d8f3f10da20bc45e88af02b6368a03dc80106f609c410281fd26ce1a749648b190cba074408a90dd0e9e45bc34b93dd1a6e47a42808d0500f60adc337864b06ba18046b990c101523e5c7ae8ec502ca0be203dc11503a20dec9ee88010a0234dc0fe820521ba1d3c8b7807b1e9502a603d8dc6814b293c2f58a4c813f08ac11680ad243501b600082fe80d71d9439940698ca21c82033c5cb07c10006000806700d219cc03c800080d3195400040678fce473403388c70fce00040c28753113201a4036885e80d301a403582eb05ca0ac4441406d80d201ac3d640678fce4734036806b0b8a213a000c0a9107e000403381a71029019e00082f100d2019c04f8169099e211a04fc4b70ed220dc8ab80018002208a04dc1a70019022e3278220804b193c792400190b602a4045809f004a01b4033806b061e0344000886310e20c048278f4d11320a4c833827905450006012809f01a20c3c034806d00ce01ac41382fb0eae16e47ec8f4d1d2a05e4408816b1f0e3ffc0009271016602c2000c06900d6209c3ac85b300da000443f86eb10f50006034806b104e1d642d9875702f21d5434882fb02a601b4330800110d61bac43440018562026c000806700d6029408e83c90a22122c082411d83e62322068c06900da2194443889f10ea0bac95087590b661bac44e409f804a01a404f84eb01a22194443887505d64a84975927081a3027c275802500d2019c03580b11076209c97a87570cc205e4059c0a5110502c6034806b0166218a04fc025013e01ac058811d01a2019c79a816b1fda063c44381af1035063e035811d0162063c1878875060a414a0c7c025023a0344033806b01623cd40b58fed031e0bec0e5418f90d621940d78818823b0094034806b023a21ac4328863104e1d4c3b293c51031047608e806d00ce01ac0c788871132029439c90e907e647fc44a418f804a027c08e806900d60bac17187530eca1d5c23081790b7206540c781c8839701a403582eb05c61d5c0bc8067014a00b20e4c06700d6232405288a0832b01b403585110642228c2e288a0831f01b403585d10b8e188c1f4411d823a0c04994411d90ea0bec43840b181620342083c5f1005903460128107045608b405d8fc8813f01a4033806b113e2a4c43588270eae05e405288c2804b027c033806d1eaa009405d80b9088e0c4c08e80d0804b027c0ca8bd5031e4524707932b232e00949718c3705b1063e05b8e9681a30c3c04f818f01a106561818fdd0faa0476058818f013e01a40338f1f023a3c820c7c09f24ea066c0ca85130972452208ec6a51e310346033806b1e723cd43528f2e813f063c047806900da01ac04f88b5117e04742e284f501a21f2204fc06d013e22943e188aa831f230c034806d00d6228c44c88bb0f82209a04fc06900da019c1ff809f0efa3e8445b411d80d222a445f88c3098622d2068c5b311621e948c08adc8117) (ReplayFast.packedGroup 6 0x2a5c03c802d04fa2a6206dc093151603a401640d3801e03140c280d305d6036c52c80ed805a024c074c4590f56001a06dc7d90fda1b340c283430bbe139c7e3837914ca01e4016827d14cd034e32a8185012614341e4807907ca19d2062c185012614341e48b83132a03146f4400f8086054c0078b8305da061454a400f812614341e48043001e2a540c28de914a603162eb802c801f00b4049850d0792003c04ec4411bd1003e049800f0a1a0f246f485d5018a3f1c1a1400f812614341e48043013a2c3400786550f11027604986570b2a027494f40c580862b440c28b8a813b11040c283e4812706041a18043005a024c58181850caa29842eb80c5013a269c13682f3103d0276016809300862c0c0c28a610bae01dc04e40c594c2175c0a0809d87924e946f44093801a0d0c0218093030a02a442689a9013a2bb487387e70f0e38040618ade813b010c0c28655015226a41a1801d15be110426c8e351529024e0498079068600b4021809d14c60d5470687e70fd21d4406289a91afa0714270929515be001c27584c0818b010c32682f3058206e4568814115bd027606282050686034c04e81c525464af2069c6b308fa36f47e3860104ba068c161409d8caa0d0c4868b8b052d024e1a18671012605040d68b8b0ffa010c53189a91cb62f12049c079005a00340498a5d15b229dc57888430caa38343f290e90d6648e412282631aea3d7c0c681c508620a5414889a31efa0652049c02d1c1a1f9c3c386b3001a010c0498adf1c0226a40e28245161d024e70687e50f2200340499163000d024e016809303822e2c53a8a73072a215a049ce0d0fca43a41a185a5000e024c90640898992097a027d23b16f900ee6f980b280631e9c1f0400f830a2992005c0310d2a034c130805100621a54069825b25fe098404493ed0d2608c418c829b013a0a0402782670016003c1a08c8908be00ec0b4400b86320ca40c1800b04220d1493392611c4a10b40b440d38d2a00c47b980db05ae034c00c911c81b7023c028809d064e3092069c6970d2a0b5c98d8172806300c434b81a300a205da018c09d05aa0ca4193800f006102a6054805125ed02a605489cf09c2071407881648153000c0548de7038a13841439295023e13fc16940a9853e0a846f381c509c21ebc12a8173257a02a494a40d18e62378204ad025012902ce9138e1d22fe062c0818bcd178502960fc8c8e8117395421d407d9da612ec7794077822a0d0a036d19315dd01ae0439000807b20243d491b323ea0292003c03d000e386c553400780d6001c57c40698cd21abc0f04007800e00f4034830714be0bbc1094007800e00f40b38a790602198403482590a7a168c18380832106297c0598adb159a2e2c177815480d329e4036831915f600b473485f1101a1b3403b8069047a297a03bc03d000e0b140658117159a16346fb80a680db2be4035ca7900d6193c0168a5f15222bf4158820280d700b403585d3060219843278afd0bd6370c1748a9080d7001c1808319098e022c8c0806b0a02034403b8005024a0c3c83d807d12dd01ae01e800701164604263806d06020c643578acd10722e44187806b0415022e263806d007a0c0418c800707921abc566808b061e074488f406d800e01b426b8adb07da15240a6810301a3070c241917e80db0fb401e83010cc200b403680d301a216342c78afb0cd2456c57b80b308b24d22069c00706be053408240d18bb2152454882e91a66374a036c845005a17641f68007046219848c0810501a201b4548864f05d20f841eb8cf50e92499402440d1805a163c2ce8afb0736029a058c597014d022e04785e31ece11941f1406ba61201946f8852a807b2c040c08b01007a2be4548808b160201e470687e70ea601ac5bb8d5927522fc2045cb0100f2001c0458afd160201e470687e521d21fb4366806b15ee297c0c3810c81171acc0e2824515f901ae0c28b0080cf0d94053403f8c9e051a003c1fb1c36001c01f81fb134a01ac045864f2326019c53c8aa714be2bdc18085db0855022e0688bea80d7001c57c808b03e60cb4035408b816200fc31d919500ce001c0f98069011631dc6a88d4d04362faa058c1fb00ce001c058867f0b1a034c0168aa714f22bec0e58a5e81a72dcc63b8d511a9a095c5f540b183f61abc00381f315f20d34035406783f600fc0339193028602c451a8bf118f635249dc839b1a5902c60fd803f00ce464c0a1930f01a6174c0fd8067028600fc8c980d30c9e07cc553834d01621b72033c1fb1c3607ec069806703e601ac1a680ed09d1034e0038af880cf001c0338af881a315ac0a180d118ee4ee41cd8d2a80cf019c0fd8e1b011707cc7d3806b8c9e00b45538a79028e2bea033c1fb007e464c1368acd03f600fc8c981f3011617b403389a515ee4f1c53c406782862a9a01fc0d3160200fc00180a7000e269457c8aa715b60cb453c800d034e0d9407f849322ad00fe01f858d00ce000c0538007134a297c57c8aa714f200342ed864f023a069c6bd866922b60d3201fc0670006001c0f982a5001a01a406d8e73134a297c0168af9154e0cc453c806b034e083c722803f15ed036e001806700d20a9406d81cd134a056c7f840db9bda0012059cc0d15ed01a60598afe80cf0034033800700d2029c0ed866906de1a12034c07700ce)))) (q (q (ReplayFast.packedGroup 6 0x193c0b083e90bda0112029c025018901260128154807b190c105902500c100ae002907c804b36bc0058003028201ec09b8025001e193c00680b300ee0584015810d152604948c481048057058403b800b0012024c0158147026646240a1402b82c201dc0b1803d26ca040a012c0c3001700b402480ed00e20c14012800b00de060c006800307364acc02f80c700a600ac0758dc310161944348879b029901c6012800b00de060c00680030736017c063802b0112047c3f5814280df00b42f8806e80bf00b403b85eb00be0094001806f0736060a037c65d01da014c005802b01a601e404e82eb0ca2121a02fc07700de01c4047805f016e45e2038c06f005a17ac0768053004a000c015800d00fe0bac10f8071001e3f1c3008ec102b501fe0058111022a04bc06d407185d60d4202fc02d0bd601bc0a980ed0016009418c807f011e017c03881e5013e07ac99691c9205a3d6c82186c720ed017e01685eb01da002c02f828b012e055c0f4809c812f416484f821f01dd023e0378025001603b401685eb000608ac03883990c0101c6005807120be087c0ab407f8016113c237822b253a01c6029800b20be087c07780d480df009435984e1038a01dc898802d004a037c02985eb00e201bc06c4071805a17ac076800b022a07a408f406f8cbe30445f44053804a0f24029800303ae0582005c09d03020094015800b023a02a400381311b0603b2017c18d000d002e00580e9005a116404e80ed060a0274330829d000d002e0c08007005a01dc2f5802f079e002c2f18025000601bc08d84651d6610dc35c8051225501be005802b01da04c403c813905da04742788e7c805f00b40058161004a00ac01780770bd603b417683d3107a11840078e1102b100be098800b8bc60094001802d0152002c41c808f012e00bc03f800706d64ab41e780770f860472017c071005e01ba04dc40522c5024e044809323c603c204bc3371b11009603c80250262031401585450eca0554178809b064100960768025018901262f58076804b0274012804900a703a426b807880930ac4174830f02aa00ac00682cf1d0e0f8436e8749034a021c3308ddb1049009618781550056014c0128167054a0aca012c2e9005608c4162800f1a461984016813f004a370c95387490b7217ac0244053861e05541e480530bc60b1466282cf00fe06fc2d88d8520f9014e0b3802d05d20fc403b4045a7660032015c02d0b9601da00ec121003900a60e681e680373fa486484bb21790026004801b000500260048316803b073404b401b8012006c486839b00a6060c00793d306be00740a0816902be46040b081510411006e1cd8009003a05040b4818300f646040b080c70cba003c3278007020e045c76240159df612ec7814009a302063c70d8ded230a0d643ff8e57039a1a740cd801514761c0400d839f173e4524014830f029e00ac0228469032a08cc0cf82890011066e3ff83bb06b1006e72b87ff031e19ac00d418f831e0d643ff873b070e0dd42ae80b525e5063e2d1835882b7060c0ad80768303194403c415b82b6101a08bc4f10239014e08b85ab02be014c08d815b0c023b22029c18300ee0274069805301d9045e09b800f02be066c054802d022e0584118864f03060c640c0818e8337057c09b8183001e14cc327802d020e03a4069819b21de34241af93dd00f1066e3d887b30c6a43a43e782c11f36186485d813081bf386c06180791c36037c00680ff0261037e94a92f7257a13840e28171033602a406f846524fe277a06fc2871c36037a060cf0b01823b62061c28309ba000c3fb81410ffa3a8406183f68227163408983590771044e0e181cb222a113c1af8d8500ee05041cd800701d2044c1ea877d0f2e047486980d883a313cc180831083970dec3c541c994fe00b42c78a7c816302c401641c39bda0ee2053c3b7014d07061d880a683730ed405341b7875e029a0d6c3b3014d069e22d80a6833b1674053417d86b605f2059cc1b016500ee03d803a82c713540b141958032067203dc10b00f506462648518831b132c20c41778c8633f20acc15903050006180876500020c820b0c31702c205dc0a080028317419c7ea84bb20d5061e10380a6830b13c49fd400f801e2c4a01ec00f007901ee007807a81df003c0774183801e2c620c0c00f07b905de00783ea82e7003c1564151801e05420b4c00f1a0904de007813681ab003c06a4161801e0582063c00f018d059e00785c282b7003c6b94157801e1e820aac00f174d05360078d10828f003c6a04143801e2f9a099c00f189504c600789b0824b003c520411f801e2f8208ec00f1615045e0078858822b003c5b44111801e2dfa086c00f1ac904160078bf88207003c63340f1801e27ba076c00f153903a60078ad681b7003c5b740d9801e2bd2069c00f14d503160078ab2813b003c5424093801e28ba044c00f13b901e60078ae680ef003c58e4043815e0362007c043001e061403b8b8306860504049850d00ee09b403c818502ad010e0078043152a022402189a901260d0c0a08ad109a6195467c8e3481130d0c0a08043109a02ca007c0930086003c06289a9152a2b7c32a91710fce034c04e82eb14c60224003409d812614341e4809c81a7010c0768ad0818b034c3ec87ed0d9a003c062834301b6177c2738fc706f2) (ReplayFast.packedGroup 6 0x8e06080c9018a051c65180230792069456e865101be038c06e804f0182032406281a11af5013e5be804f24020c048ed860d20d9038e1778a6081bf030406480c5011d03765fb8b290bae2e02069c0a90086296a056c0c101920314056843d1f6d02b606080c91be2024c06280ad00b200b4061c1a7027902b67719071037241d2055c11f093249340b5813281230e240168cbf1bf1022e045908280e329940468043852600b2013c12b09e604f2011d1ab00e1007e07c916c803302a453a8a8d0286443200ac015015e009c1d24015802a02bc013801900860e8a00cc01f004600642a180c1015e009c8d58f2c808712ac0b24015815e02b43038027015e0e8c06b80e50086005434e80910216038c6474091802a1a7401180ab013a465c06f4015804e02bc1d180d701ca0e9400a809700123e0406180430d3e034c09b851d00060242069c0d701ca02bc01383a5002a025c1d180091f02030c021869f003e00640019303013a05f427380908187031c0154015804e02bc1d18009227e0e9406b80e5008603740558023003e00640698e610d3235dc0f78f81000e465c9988014800b030c002414f81d2019c0814069889200d6007800907561be48224021806a0082021c0350085013e01a804e801701a4005414d84b2002a0a5c307001504ae01a812a829300d46e44147806a3dc20a1c035232104f601a923a827707dc0054139806a10ea041c083001504de09d800a8267002c01a81b2826300d40da4125806a11d205fc035017d048e274800a824300d4239411f86c6002a08ec035042d046e01a8192823300d459c4117806a2d2208ac0351679044601a8f44821b00d49ba410ba1c2002a082c0350e5d040e01a8b2c81f700d440240f7806a4cda07ac0351b4d03c69bb800a81df456c00540eda6de002a075c035023103a601a815c81cf464c00540df806a488206dc87d0015036609e800a81ab0c2c00540d3a25a002a064c67f0015031e33e800a818b1abc00540c38cd6002a060c669001502ee01a8aaa816f00d455240a9806a2a8a050c0351541027e01a899a813b00d40e6409b806a2aba04bc5a3001502562d3800a812700d4152408f806a2aa2046c0351559022e2d4800a811300d452a4085806a2a1a03fc035261d01f6005808326de2c0a036c00b26de01b203ccaeb07362c1203bc00b006a03ea024c035009101c601a877080df00d41874059806a0c3c02c4065806a000c02c4063883e05b2030c00900bf001401540599c9e427a02bc02b001205040024055806a29ba029c00b0bc21abc015800504020832024c72f25c501160d3817a8037296c2ed8ade802b006c022804900a606b400a8ed480a742a425d8fde809306e40db807c808b01140dc81b71ded011678181ad2161006e0608fe30382006a020c9130d5a245201ec1af0826001a001c003061d00ae015803b806a393a015c02b006b386c005402b861e41e2014ca5d14b6026c528402589ea13c457540178f3a002c35e8003061e001473181cf00c601940648df11ff200243358017015a02ac0a482bd0c92015c02c80211b4a406c4ca4021923205741448b2301fe090200ec1af14f50046007926f0931003e005869b1c36002427184dd09ca001c00e867f0c76194c3348501039a003c008844f005611bc3028d9916ba0084012802909ea40547f98611202d00a60058e1b039a1adc27a80291c660644641402989ea38cc8c3819117ed00965528aef004a34d45f28301035500962f890191fee163c18e4021898e27e404680a102de0084327858f0be2074c552401180161a6c00e867f0c7613940078e1b09ba07343348653000e00240088025276a042c05d80af0172112c15481231caa00a401080348053002c70d81cd0a02110c4bb8029130d0046005869b003a19fc31d868709ca003c26e8e1b001219a4152800516ae004402e4021811a02842f880208053002c70d81cd0051008626389f9014205bc32785330bb613d4010803b05de3b1201dc4f508f600ec0fa86a6807711ec4fb8bb30fbe2a4a010c0f71d890076005869b1b9e00741e18020805313b480840218016386c27284dd039a002401487110d36007418583ab017203d472a84e30936052c32480bf017602d401080072292120c04a8315011624640c54029801619ec27284dd003a042c0048697092a1c5400786ff057a002c70d81cd00510076022801c805306ec0b2401d80161a6c341863b0936002c00e869b0012039c0f8401d80161a6c022876c801f2f240058e1b0d3a007424d84e3001200340078123014a02dc055932b045e2d3a007c00b0d36003c18584dd1c36073472a919f00ba1c548a58011802200a2007c00b1c3613740e68009264e003c72a402b8016042c234401d96ae126c24c84dd0e1e11a400584990082139426e869b002e002401280850016002470d867b00390096005867f0cd2061a007c4e314760482005c00b0012003c0128dc500f60ccc0cc8005032d00960128167054a0b3c0249340801f00f4007802b007a00ec005402b804a0c3c2d88d850092002c004802a807b018402f8053001605040048049007a36142d8805520f90186012830e80bf002c0a08009000a00940b38d850b624192029c00b028200246f98ae1000a0aea022c0090009003e029813101da00940b98137001e)) (q (ReplayFast.packedGroup 6 0x138400384e70dbe11e480081af1526298456782e90196071c581400b932e266433082b105961b4434888110ece365c98989ab001603da007c0051caa01bc01d806b000b00b400a801b0526003c02881a3224201bc01d91fb00b2185c7a89037205205fc0ea8004801f0064016801b05260a3c00980010066184430b805901ca003c00e830114a2032c0e4400f861a3cdc6c98f090252003a00ec01925be000200dc013034a00b401d83230ec643a46cb82f714fd006601180d91e8d005600981ed1d4a0af2008c00900020044065802d091a2b7c00485d3015229d4180806f151a00540ee817515b203b41e44015825a021c77840118012034c04980e900de41a2007cfab0c223f12002c0370c120202000c009005a003c0378001000a03bc1e48015029600ec852819d160602ec0088a94802b00b4000800501de0054037803b2149005600483c9016200ec54b808d160a004617480448003000400780ef0c6e048c0768053001601bc0168f89001203a407d810316ce046a000c009000202a4047806f005a00ec5d180b7010602ec852858f07360232000c011152600b400a800905d22b741e48a7b10962bac15880cf17d21e1c000401580120ba41e484a114f601f401f8078802300241e4802d035e00f400880830012005417493130eca04fc56f401580122a32008c00900222e5c0e88c3c8023002401c8ad8801f00b40498f7f00320044073800f026201c4083858f0c02433a008c009012600641e4801101523dfc09e801b003a02dc0138477025e00543098e3e803b0e6c0388601020e433a00dc009002202a40498f7f027a185c017401180120f24007801b0ca2007c2e9801105260bbc8fe91db00390046007801b003e174c3288a510602004200fc6510262298c00483c90bae0bbc8ed801f23f9006e00483c9001e2b740d7801a80330024002800f01de00ec24683550792006400886df0176021417581e2802300241e4808900422982007c009005a024c007805f000603b41e4803b00222e24012804514c100961498e770dbd004600480a900aa0214044808f115a026a007c00f00aa002404180b70cbe02a423b810f0022016c5f44011801202a41e484d702760282007c009010600b45c480110bae0a4c0078025256a086c03683c923b619446864025810629da007c009005a004414985d71712024c00780250fb629d2012c009079204ec0a68601004a041c83b402580120f240a6850d004a135c5e8402580122b740a68bda801f002414985d701060c0406886270dbe131c1e480c50276089400740118012020c0148006801f0024037810f1f52046c07484d70fb50026007850d006a0024007850d0021003e01d800900be002401880b7004a01ec06a814115de003c020802b152634c45f18cdf05d2193c2ec8661020e370c2668006808300240218aea801f01bc007403180de00c4030800f877e003c01280c90c76125c08990a4806300c402080438026137401280690a4901060188035802603ac01a403180560094004805f01aa015c5498007006a02d40598227134d00ae9be802580c21a6c012803513ce002405c938b015e0314075805d02c9009600980c5001200460038011244e01bc280803b00fe00948014011801200440308141077a3954039402197124b8200fc1af17e9005601685eb15010016002802a8027007c04a8061003e02540098097002a15ec048802b003e02546f88015012e0e242bd80212172004c2c1903904ea42bc77a80cd009610cc2b5828f0126148c0a480bf0fc2362c118909903b2452485585bd03520c243bc4021803e025c04a8cbf002b007c04a8df1069600ac02b8013003e02546f880c70062017c001809d02220124082839f000e137c371844d024602f43cf80150452036c5c180950b924cc4211835f008e010c0109068806300ac02b801f012a025c0188455028a031c0318839008e024c6f8858d00be000c88482bd046617249b484eb00764c4480d8139008100c6015801f012a004c018839f074201d406388390126000c03291cb01ae08cc0c481bd005a069c061811d20d1004e00f809500c2039400f824f003e025421e8fb70026048c00180e08027007c04a844f012e013c0098077009a3244033811880ef00ac04a80c70b1a01dc0698067022a3e7408b404f803e025c3d340138056007c6c88095012e004c0278003029e41a2027c013009b00ac00f80951be2364414d82dd0aee025c02f80f326d20af404c906e8027034c015801f012a031c03b80e50b060fb42b581a50272019c227858d014e00b43b78773097a3e743d987870b6e1f5c8db8ea30aa6013430c862f0a6e14e42fa8491020203f40bc80130e4e028c71d83df20720f1481d4043a36e034a018c01f012a017a00fc0c1019203140a3801f014a0854092809d01ea008c07586990c0e05dc2c59025057a0d5c0b591ec803f030406480c5003e0024075809d0d3602ac87581410745008e062809d0d36043200fc0230182032406280ad0792007c01d81a517720e6c05b401f8182032405680c5013a03d400f83c9034a00c400dca5b14ea006c2468d7a8063030406480ad018a02741e481a51712030406480c501ea007c01887a70ca22c8436e40318ca2010c19280310ec9007e34d86930d320304078853d01160ce4885801f0839) (q (ReplayFast.packedGroup 2 0x1bc002801100aa021401d8001026a46fc007808f0f32001a000c00500aa0ac4000800b0012003e07681211f69002600483c9011e001c15884f1030a049c365400b8002004407f8005013e015408480190d9605c4270800709e2023a002c03b0002004407f802d000a003c8df806f021219440058171098e) (ReplayFast.packedGroup 1 0x4001809504ba1804037803b214d000e00b80030076003400280131de206c480040058076000c00085ad000a097485340058002025c3004001801a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35316 : (runProg 6 (evenMask 217) (s35316,get4 s35316 0) p35316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4157 := (m.poolC true [19, 44] [2] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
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
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [43, 51] [57] 0 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h44 h63 h64 h74 h76 h84 h90 h91 h93 h94 h99 h108 h109 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u35 := (R u99 Z1765 99)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s35316 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3878,(R (R Z7457 u44 44) u108 108),(R u1 Z4 1)⟩,⟨(R u90 Z908 90),Z4989,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1950,(R (R Z5499 u91 91) u117 117),Z1950,Z1950⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6232,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z270,(R (R Z4356 u91 91) u117 117),(R Z7743 u28 28),Z270⟩,⟨(R u71 Z1167 71),(R (R (R (R Z5098 u20 20) u84 84) u91 91) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),(R Z5634 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3119 u122 122),(R (R Z6520 u44 44) u108 108),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z455,(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),Z455,Z455⟩,⟨(R u63 Z1560 63),(R (R (R Z5170 u20 20) u84 84) u109 109),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2448 u109 109) u127 127),Z5745,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3427,(R (R Z6874 u44 44) u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z714 7),(R Z4883 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1755,(R Z5299 u117 117),Z1755,Z1755⟩,⟨Z2648,Z5906,Z2648,Z2648⟩,⟨Z3675,(R (R Z7128 u28 28) u74 74),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4044 u76 76),Z7513,(R u65 Z30 65)⟩,⟨Z1044,Z5014,Z1044,Z1044⟩,⟨Z1971,(R Z5522 u93 93),Z1971,Z1971⟩,⟨(R u57 Z2933 57),Z6304,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4455 u117 117),Z7789,(R u7 Z309 7)⟩,⟨Z1222,(R (R Z5116 u20 20) u84 84),Z1222,Z1222⟩,⟨Z2189,(R Z5669 u120 120),Z2189,Z2189⟩,⟨(R u63 Z3228 63),Z6600,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u91 91),(R (R (R Z4805 u76 76) u91 91) u109 109),(R (R (R Z543 u67 67) u76 76) u91 91),(R (R (R Z543 u67 67) u76 76) u91 91)⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z5208 u91 91) u93 93),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2495,(R Z5776 u120 120),Z2495,Z2495⟩,⟨Z3489,Z6931,Z3489,Z3489⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4911 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u99 Z1808 99),(R (R Z5426 u91 91) u93 93),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2683,Z5996,Z2683,Z2683⟩,⟨Z3752,(R (R Z7198 u44 44) u108 108),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4140 u20 20) u84 84),(R (R Z7628 u44 44) u108 108),(R u65 Z65 65)⟩,⟨Z1088,Z5040,Z1088,Z1088⟩,⟨(R u71 Z2013 71),(R Z5544 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2959 121),Z6380,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4660 u117 117),Z7841,(R u7 Z335 7)⟩,⟨Z1352,(R (R Z5133 u20 20) u84 84),Z1352,Z1352⟩,⟨(R Z2318 u61 61),(R Z5694 u117 117),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3324,(R (R Z6697 u44 44) u108 108),Z3324,Z3324⟩⟩,⟨⟨Z621,(R Z4832 u76 76),Z621,Z621⟩,⟨(R Z1656 u94 94),Z5235,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u121 Z2542 121),(R Z5814 u120 120),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3547,Z6990,Z3547,Z3547⟩⟩,⟨⟨Z798,Z4930,Z798,Z798⟩,⟨(R u99 Z1851 99),(R (R Z5446 u91 91) u109 109),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R Z2740 u61 61),Z6080,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3801,(R (R Z7287 u44 44) u108 108),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z4197 u93 93),(R Z7688 u28 28),(R (R Z190 u67 67) u84 84)⟩,⟨(R Z1128 u94 94),(R (R Z5066 u20 20) u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2055,(R (R Z5577 u93 93) u117 117),Z2055,Z2055⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6456 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4746 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1470 u61 61),(R (R Z5152 u20 20) u84 84),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u126 Z2390 126),(R Z5722 u120 120),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3373,(R (R Z6825 u44 44) u108 108),Z3373,Z3373⟩⟩,⟨⟨Z664,(R (R Z4856 u76 76) u120 120),Z664,Z664⟩,⟨Z1723,(R Z5265 u120 120),Z1723,Z1723⟩,⟨(R Z2607 u122 122),Z5841,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3613,(R (R (R Z7049 u44 44) u74 74) u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u1 Z830 1),(R Z4967 u93 93),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1897,(R Z5471 u91 91),Z1897,Z1897⟩,⟨(R u126 Z2816 126),(R (R (R Z6156 u44 44) u74 74) u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3840,(R (R Z7373 u44 44) u108 108),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3882,Z7466,(R u1 Z11 1)⟩,⟨Z917,Z4995,Z917,Z917⟩,⟨Z1954,(R Z5509 u93 93),Z1954,Z1954⟩,⟨(R (R Z2876 u120 120) u127 127),Z6248,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z290,(R Z4372 u93 93),(R (R (R Z7759 u28 28) u44 44) u108 108),Z290⟩,⟨(R u71 Z1174 71),(R (R (R Z5103 u20 20) u84 84) u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2131 u109 109),(R Z5644 u120 120),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u62 Z3190 62),(R Z6536 u28 28),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z493,(R (R Z4770 u76 76) u93 93),Z493,Z493⟩,⟨(R u63 Z1572 63),(R (R (R Z5175 u20 20) u84 84) u120 120),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R Z2452 u127 127),Z5754,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3441,(R (R Z6880 u44 44) u108 108),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4890 u76 76) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1759,(R Z5304 u120 120),Z1759,Z1759⟩,⟨(R u99 Z2659 99),Z5942,(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3710,(R (R (R Z7141 u44 44) u74 74) u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4080,Z7537,(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1072 u117 117),Z5019,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1975,(R Z5526 u93 93),Z1975,Z1975⟩,⟨(R u57 Z2939 57),Z6320,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4527,Z7803,(R u71 Z318 71)⟩,⟨(R Z1232 u120 120),(R (R Z5120 u20 20) u84 84),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u99 Z2226 99),Z5674,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z6660 u44 44) u108 108),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z548,(R (R Z4813 u76 76) u93 93),Z548,Z548⟩,⟨Z1638,(R Z5215 u91 91),Z1638,Z1638⟩,⟨(R Z2503 u108 108),(R Z5786 u120 120),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3501,Z6950,Z3501,Z3501⟩⟩,⟨⟨Z771,(R (R Z4915 u20 20) u84 84),Z771,Z771⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z5431 u91 91),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨Z2706,Z6020,Z2706,Z2706⟩,⟨Z3759,Z7239,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R (R Z4160 u20 20) u84 84) u109 109),Z7641,(R Z87 u74 74)⟩,⟨Z1102,(R Z5048 u120 120),Z1102,Z1102⟩,⟨(R u99 (R u71 Z2021 71) 99),(R (R Z5556 u93 93) u120 120),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z2963 121),Z6400,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4711 u117 117) u120 120),Z7846,(R u7 Z339 7)⟩,⟨(R Z1363 u28 28),(R (R Z5138 u20 20) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2351 62),(R Z5699 u120 120),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3331,Z6712,Z3331,Z3331⟩⟩,⟨⟨(R Z646 u93 93),(R Z4838 u76 76),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u1 Z1669 1),(R Z5243 u117 117),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2560,(R (R Z5820 u109 109) u120 120),Z2560,Z2560⟩,⟨Z3574,(R (R (R Z6997 u28 28) u44 44) u108 108),Z3574,Z3574⟩⟩,⟨⟨(R Z805 u76 76),Z4935,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1860,(R Z5454 u91 91),Z1860,Z1860⟩,⟨Z2772,Z6092,Z2772,Z2772⟩,⟨Z3808,Z7295,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4223 u109 109),(R (R Z7701 u44 44) u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5070 u20 20) u84 84) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2077 u120 120),Z5587,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z3046 121),Z6476,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z387,(R (R (R Z4751 u20 20) u76 76) u84 84),Z387,Z387⟩,⟨(R u62 Z1504 62),(R (R (R Z5157 u20 20) u84 84) u109 109),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2396 u109 109),(R (R Z5728 u109 109) u117 117),(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3382,(R Z6843 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z676,(R (R Z4864 u76 76) u117 117),Z676,Z676⟩,⟨Z1732,Z5275,Z1732,Z1732⟩,⟨(R Z2612 u122 122),Z5855,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3618,(R Z7056 u74 74),Z3618,Z3618⟩⟩,⟨⟨(R u65 Z847 65),(R Z4973 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R Z5481 u91 91) u109 109),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2826,Z6176,Z2826,Z2826⟩,⟨Z3860,Z7390,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3886,(R (R Z7483 u44 44) u108 108),(R u1 Z17 1)⟩,⟨(R Z942 u20 20),Z5000,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1960,(R (R Z5513 u93 93) u109 109),Z1960,Z1960⟩,⟨Z2885,Z6264,Z2885,Z2885⟩⟩,⟨⟨Z294,(R (R Z4392 u93 93) u109 109),(R (R (R Z7764 u28 28) u44 44) u108 108),Z294⟩,⟨Z1186,(R (R (R (R Z5107 u20 20) u84 84) u93 93) u109 109),Z1186,Z1186⟩,⟨(R Z2160 u44 44),Z5657,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6568 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z509,(R Z4778 u76 76),Z509,Z509⟩,⟨(R (R (R Z1602 u91 91) u93 93) u127 127),(R (R (R Z5180 u20 20) u84 84) u120 120),(R (R (R Z1602 u91 91) u93 93) u127 127),(R (R (R Z1602 u91 91) u93 93) u127 127)⟩,⟨Z2458,Z5759,Z2458,Z2458⟩,⟨Z3447,(R (R (R Z6897 u44 44) u74 74) u108 108),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4899 u76 76) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1764,(R (R Z5418 u91 91) u93 93),Z1764,Z1764⟩,⟨Z2668,Z5964,Z2668,Z2668⟩,⟨Z3716,(R (R (R Z7167 u44 44) u74 74) u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4121 u20 20) u84 84),(R (R Z7563 u44 44) u108 108),(R u1 Z38 1)⟩,⟨Z1076,(R Z5029 u109 109),Z1076,Z1076⟩,⟨(R u7 Z1986 7),(R Z5532 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2946 57),(R (R Z6336 u44 44) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4595,Z7809,(R u71 Z324 71)⟩,⟨(R u57 Z1248 57),(R (R (R Z5124 u20 20) u84 84) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u99 Z2235 99),(R Z5681 u109 109),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u126 Z3303 126),(R (R Z6673 u44 44) u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z4819 u76 76) u93 93),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1642,(R Z5224 u93 93),Z1642,Z1642⟩,⟨Z2507,Z5796,Z2507,Z2507⟩,⟨Z3519,Z6976,Z3519,Z3519⟩⟩,⟨⟨Z779,(R (R Z4919 u20 20) u84 84),Z779,Z779⟩,⟨Z1831,(R (R Z5435 u91 91) u109 109),Z1831,Z1831⟩,⟨(R (R Z2718 u84 84) u120 120),Z6036,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3775,(R Z7255 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4176 u20 20) u84 84) u117 117),(R (R Z7656 u44 44) u108 108),Z141⟩,⟨Z1112,(R (R (R Z5058 u20 20) u84 84) u91 91),Z1112,Z1112⟩,⟨Z2031,(R (R (R Z5563 u93 93) u109 109) u120 120),Z2031,Z2031⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6416,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4736 u76 76) u91 91),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1448,(R (R Z5142 u20 20) u84 84),Z1448,Z1448⟩,⟨(R u62 Z2360 62),(R Z5705 u120 120),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3339,Z6764,Z3339,Z3339⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4843 u76 76),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u65 Z1692 65),Z5252,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2582,(R (R Z5825 u109 109) u120 120),Z2582,Z2582⟩,⟨Z3589,Z7007,Z3589,Z3589⟩⟩,⟨⟨(R Z810 u76 76),(R Z4955 u91 91),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1874,(R Z5459 u91 91),Z1874,Z1874⟩,⟨(R u62 Z2781 62),(R Z6112 u74 74),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3828,Z7334,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4315 u91 91) u93 93),(R (R Z7723 u44 44) u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5090 u20 20) u84 84) u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2081 u120 120),(R Z5613 u117 117),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3071,Z6492,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 Z1516 62),(R (R (R Z5161 u20 20) u84 84) u117 117),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u63 Z2404 63),(R Z5735 u120 120),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3388,(R (R Z6852 u44 44) u108 108),Z3388,Z3388⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R Z4869 u76 76),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1743,(R Z5285 u109 109),Z1743,Z1743⟩,⟨Z2631,(R (R Z5863 u117 117) u120 120),Z2631,Z2631⟩,⟨Z3658,(R Z7070 u74 74),Z3658,Z3658⟩⟩,⟨⟨(R u65 Z854 65),Z4979,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1926,(R (R (R Z5485 u91 91) u109 109) u120 120),Z1926,Z1926⟩,⟨(R u63 Z2830 63),Z6192,(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z3864,(R (R Z7440 u44 44) u108 108),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3983 u76 76),Z7488,(R u65 Z22 65)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R Z5008 u117 117),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨Z1965,(R (R Z5517 u93 93) u117 117),Z1965,Z1965⟩,⟨(R Z2899 u64 64),Z6284,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z298,(R (R Z4411 u93 93) u120 120),(R (R Z7772 u44 44) u108 108),Z298⟩,⟨(R Z1205 u20 20),(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R (R Z2185 u74 74) u108 108) u122 122),(R Z5664 u109 109),(R (R (R Z2185 u74 74) u108 108) u122 122),(R (R (R Z2185 u74 74) u108 108) u122 122)⟩,⟨(R u126 Z3201 126),Z6584,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z518,(R (R (R Z4799 u76 76) u91 91) u93 93),Z518,Z518⟩,⟨Z1606,(R (R Z5185 u20 20) u84 84),Z1606,Z1606⟩,⟨(R Z2478 u64 64),(R Z5766 u109 109),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3470,Z6923,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4907 u20 20) u84 84) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u99 Z1797 99),(R (R Z5422 u91 91) u93 93),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2674,Z5980,Z2674,Z2674⟩,⟨Z3735,Z7173,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4132 u20 20) u84 84) u91 91),(R (R Z7608 u44 44) u108 108),(R u1 Z44 1)⟩,⟨Z1080,Z5036,Z1080,Z1080⟩,⟨(R u7 Z1997 7),(R (R Z5538 u93 93) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2955 121),Z6352,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4636 u109 109) u117 117),(R (R Z7814 u44 44) u108 108),(R u71 Z331 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5129 u20 20) u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2308,Z5687,Z2308,Z2308⟩,⟨Z3320,Z6688,Z3320,Z3320⟩⟩,⟨⟨Z609,(R (R Z4824 u76 76) u93 93),Z609,Z609⟩,⟨Z1652,(R Z5229 u93 93),Z1652,Z1652⟩,⟨(R u57 Z2516 57),Z5805,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3527,Z6981,Z3527,Z3527⟩⟩,⟨⟨Z784,Z4925,Z784,Z784⟩,⟨(R u99 Z1845 99),(R (R Z5439 u91 91) u117 117),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2731,Z6052,Z2731,Z2731⟩,⟨Z3782,(R (R Z7268 u44 44) u108 108),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4181 u20 20) u84 84),(R (R Z7678 u44 44) u108 108),(R Z164 u20 20)⟩,⟨(R Z1123 u94 94),(R (R Z5062 u20 20) u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2044,(R Z5570 u93 93),Z2044,Z2044⟩,⟨(R u57 Z3021 57),Z6440,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4740 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1459,(R (R Z5148 u20 20) u84 84),Z1459,Z1459⟩,⟨(R u62 Z2367 62),(R Z5713 u117 117),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3353,Z6777,Z3353,Z3353⟩⟩,⟨⟨Z655,(R Z4849 u76 76),Z655,Z655⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5258,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2598,(R (R (R Z5832 u109 109) u117 117) u120 120),Z2598,Z2598⟩,⟨Z3595,(R (R Z7032 u44 44) u108 108),Z3595,Z3595⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4962 u91 91) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1888,(R Z5467 u91 91),Z1888,Z1888⟩,⟨(R u62 Z2789 62),(R Z6128 u74 74),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3832,Z7364,Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z259,(R Z4328 u91 91),(R (R (R Z7737 u28 28) u44 44) u108 108),Z259⟩,⟨(R u71 Z1158 71),(R (R (R (R Z5094 u20 20) u84 84) u91 91) u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2089 57),(R (R Z5628 u109 109) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3104,Z6500,Z3104,Z3104⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1555,(R (R (R Z5166 u20 20) u84 84) u109 109),Z1555,Z1555⟩,⟨(R u63 Z2417 63),(R Z5740 u120 120),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3415,Z6861,Z3415,Z3415⟩⟩,⟨⟨Z705,(R Z4874 u76 76),Z705,Z705⟩,⟨Z1750,Z5292,Z1750,Z1750⟩,⟨Z2644,Z5878,Z2644,Z2644⟩,⟨Z3666,(R Z7084 u74 74),Z3666,Z3666⟩⟩,⟨⟨(R u90 Z895 90),Z4985,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1936,(R Z5492 u91 91),Z1936,Z1936⟩,⟨Z2837,Z6216,Z2837,Z2837⟩,⟨Z3874,(R Z7444 u28 28),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3879,Z7458,(R u1 Z5 1)⟩,⟨Z909,Z4991,Z909,Z909⟩,⟨Z1951,(R (R Z5500 u91 91) u120 120),Z1951,Z1951⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6236,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z285,(R (R Z4359 u91 91) u120 120),(R (R (R Z7744 u28 28) u44 44) u108 108),Z285⟩,⟨(R u71 Z1169 71),(R (R (R (R Z5099 u20 20) u84 84) u91 91) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2119 121),(R Z5635 u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3120 u108 108) u122 122),Z6524,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R Z461 u26 26),(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1564,(R (R Z5172 u20 20) u84 84),Z1564,Z1564⟩,⟨(R Z2449 u109 109),(R (R Z5747 u117 117) u120 120),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3428,Z6875,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z716 7),(R Z4884 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1756,(R Z5300 u120 120),Z1756,Z1756⟩,⟨(R u99 Z2649 99),Z5910,(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3689,(R (R (R (R Z7133 u28 28) u44 44) u74 74) u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4051 u20 20) u84 84),(R (R Z7518 u44 44) u108 108),(R u65 Z31 65)⟩,⟨Z1046,Z5015,Z1046,Z1046⟩,⟨Z1972,(R Z5523 u93 93),Z1972,Z1972⟩,⟨(R u57 Z2935 57),Z6308,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4459 u120 120),(R (R Z7791 u44 44) u108 108),(R u7 Z315 7)⟩,⟨(R Z1229 u84 84),(R (R Z5117 u20 20) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2210 u35 35) u44 44),Z5670,(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,⟨(R u63 Z3229 63),Z6608,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u91 91),(R (R Z4807 u76 76) u91 91),(R (R (R Z544 u67 67) u76 76) u91 91),(R (R (R Z544 u67 67) u76 76) u91 91)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5209 u91 91),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2500,Z5777,Z2500,Z2500⟩,⟨Z3491,Z6934,Z3491,Z3491⟩⟩,⟨⟨Z754,(R (R Z4912 u20 20) u84 84),Z754,Z754⟩,⟨(R u99 (R Z1813 u67 67) 99),(R (R (R Z5427 u91 91) u93 93) u117 117),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2694,Z6008,Z2694,Z2694⟩,⟨Z3754,(R Z7228 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4153 u20 20) u84 84),(R (R Z7629 u44 44) u108 108),(R u65 Z67 65)⟩,⟨Z1089,(R Z5043 u117 117),Z1089,Z1089⟩,⟨(R u99 (R u71 Z2016 71) 99),(R (R Z5547 u93 93) u117 117),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z2960 121),Z6384,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4663 u120 120),(R (R Z7843 u44 44) u108 108),(R u7 Z336 7)⟩,⟨Z1353,(R (R (R Z5134 u20 20) u84 84) u117 117),Z1353,Z1353⟩,⟨(R Z2319 u61 61),(R Z5695 u120 120),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3325,(R (R Z6700 u44 44) u108 108),Z3325,Z3325⟩⟩,⟨⟨Z623,(R Z4833 u76 76),Z623,Z623⟩,⟨(R Z1658 u94 94),Z5236,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u121 Z2547 121),(R Z5817 u109 109),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3548,(R Z6993 u28 28),Z3548,Z3548⟩⟩,⟨⟨Z799,Z4931,Z799,Z799⟩,⟨(R u99 Z1854 99),(R Z5448 u91 91),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R Z2741 u61 61),Z6084,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3803,(R (R Z7288 u44 44) u108 108),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R Z4199 u93 93),(R (R (R Z7693 u28 28) u44 44) u108 108),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1129,(R (R Z5067 u20 20) u84 84),Z1129,Z1129⟩,⟨Z2061,(R (R Z5578 u93 93) u120 120),Z2061,Z2061⟩,⟨(R u57 Z3032 57),Z6460,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4747 u76 76) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1471 u61 61),(R (R (R Z5153 u20 20) u84 84) u117 117),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u126 Z2391 126),Z5723,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3375,(R (R Z6835 u44 44) u108 108),Z3375,Z3375⟩⟩,⟨⟨Z665,(R Z4857 u76 76),Z665,Z665⟩,⟨Z1724,Z5266,Z1724,Z1724⟩,⟨(R Z2608 u122 122),(R (R Z5847 u117 117) u120 120),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3614,(R Z7050 u74 74),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z840 65),(R Z4968 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1898,(R Z5474 u91 91),Z1898,Z1898⟩,⟨(R u126 Z2818 126),(R Z6160 u74 74),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3854,Z7375,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3883,(R (R Z7479 u44 44) u108 108),(R u1 Z13 1)⟩,⟨(R Z938 u20 20),Z4996,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1955,(R Z5510 u93 93),Z1955,Z1955⟩,⟨(R (R Z2877 u117 117) u127 127),Z6252,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z291,(R Z4376 u93 93),(R Z7761 u28 28),Z291⟩,⟨(R u71 Z1175 71),(R (R (R Z5104 u20 20) u84 84) u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,(R (R Z5647 u117 117) u120 120),Z2136,Z2136⟩,⟨(R u62 Z3191 62),(R Z6548 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z496,(R Z4771 u76 76),Z496,Z496⟩,⟨Z1574,(R (R Z5176 u20 20) u84 84),Z1574,Z1574⟩,⟨(R (R Z2453 u109 109) u127 127),Z5755,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3443,Z6881,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4891 u76 76) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1760,(R (R Z5307 u117 117) u120 120),Z1760,Z1760⟩,⟨Z2661,Z5950,Z2661,Z2661⟩,⟨Z3712,(R (R (R Z7148 u44 44) u74 74) u108 108),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z35,Z4100,(R (R Z7557 u44 44) u108 108),Z35⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5025 u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1976,(R (R Z5528 u93 93) u117 117),Z1976,Z1976⟩,⟨(R u57 Z2940 57),Z6328,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4539 u117 117),(R (R Z7804 u44 44) u108 108),(R u71 Z320 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5121 u20 20) u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u99 Z2230 99),(R Z5677 u120 120),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6664,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z551,(R (R Z4814 u76 76) u93 93),Z551,Z551⟩,⟨Z1639,(R Z5220 u91 91),Z1639,Z1639⟩,⟨Z2504,(R Z5790 u109 109),Z2504,Z2504⟩,⟨Z3503,(R (R Z6955 u44 44) u108 108),Z3503,Z3503⟩⟩,⟨⟨Z774,(R (R Z4916 u20 20) u84 84),Z774,Z774⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z5432 u91 91),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6024,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3760,(R (R Z7244 u44 44) u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4161 u20 20) u84 84),(R (R (R Z7648 u28 28) u44 44) u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1103,(R (R Z5051 u117 117) u120 120),Z1103,Z1103⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5557 u93 93),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6404,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4716 u117 117),(R (R Z7849 u44 44) u108 108),(R u7 Z340 7)⟩,⟨(R Z1364 u28 28),(R (R Z5139 u20 20) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2354 62),Z5700,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3333,(R (R Z6727 u44 44) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R Z647 u109 109),(R Z4839 u76 76),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u1 Z1677 1),(R Z5244 u120 120),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2566,(R Z5821 u109 109),Z2566,Z2566⟩,⟨Z3575,(R Z6998 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4952 u91 91) u93 93),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1863,(R (R Z5456 u91 91) u109 109),Z1863,Z1863⟩,⟨(R u62 Z2774 62),Z6100,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3823,Z7298,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4227,Z7702,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5071 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2078,(R Z5600 u109 109),Z2078,Z2078⟩,⟨(R u121 Z3047 121),(R (R Z6480 u44 44) u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z4753 u20 20) u76 76) u84 84) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u62 Z1509 62),(R (R Z5158 u20 20) u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2401,(R (R Z5729 u109 109) u120 120),Z2401,Z2401⟩,⟨Z3384,(R (R (R Z6844 u28 28) u44 44) u108 108),Z3384,Z3384⟩⟩,⟨⟨Z680,(R (R Z4865 u76 76) u120 120),Z680,Z680⟩,⟨Z1739,Z5279,Z1739,Z1739⟩,⟨Z2613,(R (R Z5857 u117 117) u120 120),Z2613,Z2613⟩,⟨Z3619,(R Z7059 u74 74),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4975 u93 93) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5482 u91 91) u109 109),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u63 Z2827 63),Z6180,(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z3861,(R (R Z7393 u44 44) u108 108),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3976 u76 76),(R (R Z7484 u44 44) u108 108),(R u1 Z18 1)⟩,⟨Z943,Z5002,Z943,Z943⟩,⟨Z1961,(R Z5514 u93 93),Z1961,Z1961⟩,⟨Z2888,Z6272,Z2888,Z2888⟩⟩,⟨⟨Z295,(R (R Z4405 u93 93) u117 117),(R (R (R Z7765 u28 28) u44 44) u108 108),Z295⟩,⟨Z1197,(R (R (R Z5108 u20 20) u84 84) u93 93),Z1197,Z1197⟩,⟨(R Z2162 u44 44),(R Z5659 u117 117),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u126 Z3195 126),Z6572,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z512,(R (R Z4780 u76 76) u117 117),Z512,Z512⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5181 u20 20) u84 84),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2463,(R Z5761 u109 109),Z2463,Z2463⟩,⟨Z3451,Z6901,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4901 u76 76) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u99 Z1793 99),(R (R Z5419 u91 91) u93 93),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2669,Z5968,Z2669,Z2669⟩,⟨Z3719,(R (R (R Z7168 u44 44) u74 74) u108 108),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4123 u20 20) u84 84),Z7572,(R u1 Z39 1)⟩,⟨Z1077,(R (R Z5032 u109 109) u117 117),Z1077,Z1077⟩,⟨(R u7 Z1987 7),(R Z5533 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2947 57),Z6337,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4608 u117 117),Z7810,(R u71 Z325 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5125 u20 20) u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2238 u108 108),(R (R Z5683 u109 109) u117 117),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u126 Z3306 126),(R (R Z6676 u44 44) u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4820 u76 76) u93 93),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1649,(R Z5226 u93 93),Z1649,Z1649⟩,⟨(R u57 Z2509 57),(R Z5798 u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3521,(R (R Z6978 u44 44) u108 108),Z3521,Z3521⟩⟩,⟨⟨Z780,(R Z4922 u91 91),Z780,Z780⟩,⟨Z1834,(R Z5436 u91 91),Z1834,Z1834⟩,⟨Z2722,Z6040,Z2722,Z2722⟩,⟨Z3776,(R Z7256 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z159,(R (R (R Z4177 u20 20) u84 84) u120 120),Z7657,Z159⟩,⟨Z1114,(R (R (R Z5059 u20 20) u84 84) u93 93),Z1114,Z1114⟩,⟨Z2036,(R Z5566 u93 93),Z2036,Z2036⟩,⟨Z3018,Z6428,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4737 u76 76) u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1449,(R (R (R Z5144 u20 20) u84 84) u117 117),Z1449,Z1449⟩,⟨(R u62 Z2362 62),Z5708,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3341,Z6771,Z3341,Z3341⟩⟩,⟨⟨Z652,(R (R Z4845 u76 76) u117 117),Z652,Z652⟩,⟨(R u65 Z1694 65),(R Z5254 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2586,(R Z5826 u109 109),Z2586,Z2586⟩,⟨Z3591,(R (R Z7012 u44 44) u108 108),Z3591,Z3591⟩⟩,⟨⟨Z811,(R Z4956 u91 91),Z811,Z811⟩,⟨Z1876,(R (R Z5461 u91 91) u120 120),Z1876,Z1876⟩,⟨(R u62 Z2783 62),(R Z6116 u74 74),(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3829,(R (R Z7339 u44 44) u108 108),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4316 u91 91) u93 93),(R (R Z7727 u44 44) u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5091 u20 20) u84 84) u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2082 u120 120),(R Z5617 u109 109),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z6493 u28 28),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u62 Z1520 62),(R (R (R Z5162 u20 20) u84 84) u120 120),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u63 Z2407 63),Z5736,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3390,Z6857,Z3390,Z3390⟩⟩,⟨⟨(R Z702 u94 94),(R Z4870 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1744,(R Z5286 u109 109),Z1744,Z1744⟩,⟨(R Z2634 u35 35),(R Z5864 u117 117),(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3660,(R Z7073 u74 74),Z3660,Z3660⟩⟩,⟨⟨(R u65 Z856 65),Z4982,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1927,(R (R Z5486 u91 91) u109 109),Z1927,Z1927⟩,⟨Z2831,(R Z6196 u28 28),Z2831,Z2831⟩,⟨Z3866,Z7441,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3995 u76 76) u93 93),Z7503,(R u65 Z23 65)⟩,⟨(R (R Z969 u67 67) u91 91),(R Z5009 u120 120),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨Z1966,(R (R Z5518 u93 93) u120 120),Z1966,Z1966⟩,⟨(R Z2900 u64 64),Z6292,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4416 u93 93),Z7774,(R u7 Z302 7)⟩,⟨Z1206,(R (R (R (R Z5112 u20 20) u84 84) u93 93) u120 120),Z1206,Z1206⟩,⟨(R (R (R Z2186 u74 74) u108 108) u122 122),Z5665,(R (R (R Z2186 u74 74) u108 108) u122 122),(R (R (R Z2186 u74 74) u108 108) u122 122)⟩,⟨(R u126 Z3202 126),(R (R Z6588 u44 44) u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z519,(R (R Z4800 u76 76) u91 91),Z519,Z519⟩,⟨Z1608,(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120),Z1608,Z1608⟩,⟨(R (R Z2480 u44 44) u64 64),Z5768,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3471,Z6926,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4908 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u99 Z1799 99),(R (R (R Z5423 u91 91) u93 93) u109 109),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2677,Z5984,Z2677,Z2677⟩,⟨Z3737,Z7176,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4135 u20 20) u84 84) u93 93),(R (R Z7619 u44 44) u108 108),(R u1 Z45 1)⟩,⟨Z1081,Z5037,Z1081,Z1081⟩,⟨(R u71 Z2007 71),(R (R Z5539 u93 93) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2956 121),Z6356,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4639 u109 109) u120 120),Z7815,(R u71 Z332 71)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R Z5130 u20 20) u84 84) u109 109),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨Z2310,(R Z5690 u120 120),Z2310,Z2310⟩,⟨Z3321,(R (R Z6692 u44 44) u108 108),Z3321,Z3321⟩⟩,⟨⟨Z615,(R Z4826 u76 76),Z615,Z615⟩,⟨(R Z1653 u94 94),(R (R Z5231 u93 93) u117 117),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u57 Z2518 57),Z5809,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3531,Z6983,Z3531,Z3531⟩⟩,⟨⟨Z787,Z4926,Z787,Z787⟩,⟨(R u99 Z1847 99),(R Z5441 u91 91),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2732,Z6056,Z2732,Z2732⟩,⟨Z3786,Z7270,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4183 u20 20) u84 84),(R (R Z7682 u44 44) u108 108),(R Z166 u20 20)⟩,⟨(R Z1124 u94 94),(R (R Z5063 u20 20) u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2047,(R (R Z5573 u93 93) u117 117),Z2047,Z2047⟩,⟨(R u57 Z3022 57),Z6444,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4741 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1461,(R (R (R Z5149 u20 20) u84 84) u109 109),Z1461,Z1461⟩,⟨(R u62 Z2368 62),(R Z5714 u120 120),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3355,(R (R Z6789 u44 44) u108 108),Z3355,Z3355⟩⟩,⟨⟨Z656,(R Z4852 u76 76),Z656,Z656⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5260 u109 109),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2599,(R (R Z5833 u109 109) u117 117),Z2599,Z2599⟩,⟨Z3596,(R (R Z7033 u44 44) u108 108),Z3596,Z3596⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4963 u91 91) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1893,(R Z5468 u91 91),Z1893,Z1893⟩,⟨(R u62 Z2790 62),(R Z6136 u74 74),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3833,(R (R Z7366 u44 44) u108 108),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z267,(R (R Z4339 u91 91) u109 109),(R Z7738 u28 28),Z267⟩,⟨(R u71 Z1161 71),(R (R (R Z5095 u20 20) u84 84) u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2095 57),(R (R Z5629 u109 109) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3106,Z6504,Z3106,Z3106⟩⟩,⟨⟨(R Z436 u74 74),(R (R (R Z4761 u20 20) u76 76) u84 84),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u63 Z1557 63),(R (R (R Z5167 u20 20) u84 84) u109 109),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u63 Z2418 63),Z5741,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3417,Z6869,Z3417,Z3417⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4876 u76 76) u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1752,(R Z5294 u117 117),Z1752,Z1752⟩,⟨(R u99 Z2645 99),Z5886,(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3670,(R Z7107 u74 74),Z3670,Z3670⟩⟩,⟨⟨Z897,Z4986,Z897,Z897⟩,⟨Z1937,(R (R Z5495 u91 91) u117 117),Z1937,Z1937⟩,⟨(R u63 Z2839 63),(R (R Z6217 u44 44) u108 108),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3875,(R (R (R Z7449 u28 28) u44 44) u108 108),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3880,Z7460,(R u1 Z6 1)⟩,⟨(R u90 Z910 90),Z4992,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1952,(R Z5501 u91 91),Z1952,Z1952⟩,⟨(R (R Z2874 u117 117) u120 120),Z6240,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z287,(R Z4369 u93 93),(R Z7746 u28 28),Z287⟩,⟨(R u71 Z1171 71),(R (R (R Z5100 u20 20) u84 84) u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2123 121),(R Z5639 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3121 u108 108) u122 122),Z6532,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z462,(R (R (R Z4766 u20 20) u76 76) u84 84),Z462,Z462⟩,⟨(R u63 Z1566 63),(R (R Z5173 u20 20) u84 84),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z5748 u117 117),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3437,(R (R Z6878 u44 44) u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4885 u76 76) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1757,Z5301,Z1757,Z1757⟩,⟨(R u99 Z2655 99),Z5918,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3707,(R (R Z7135 u28 28) u74 74),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4052 u20 20) u84 84),Z7520,(R u65 Z32 65)⟩,⟨Z1047,(R Z5017 u117 117),Z1047,Z1047⟩,⟨Z1973,(R (R Z5524 u93 93) u109 109),Z1973,Z1973⟩,⟨(R u57 Z2936 57),(R Z6312 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4523 u109 109),(R (R Z7792 u44 44) u108 108),(R u7 Z316 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5118 u20 20) u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2212 u44 44),(R Z5672 u109 109),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3231 63),Z6628,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R (R Z545 u67 67) u91 91),(R (R (R Z4809 u76 76) u91 91) u117 117),(R (R Z545 u67 67) u91 91),(R (R Z545 u67 67) u91 91)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5210 u91 91),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2501 u108 108),(R Z5780 u120 120),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3498,Z6937,Z3498,Z3498⟩⟩,⟨⟨Z758,(R (R (R Z4913 u20 20) u84 84) u109 109),Z758,Z758⟩,⟨(R u99 (R Z1814 u67 67) 99),(R (R (R Z5428 u91 91) u93 93) u120 120),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2695,Z6012,Z2695,Z2695⟩,⟨Z3756,Z7232,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4157 u20 20) u84 84) u109 109),Z7634,(R u65 Z68 65)⟩,⟨Z1093,(R Z5044 u120 120),Z1093,Z1093⟩,⟨(R u71 Z2018 71),(R (R Z5548 u93 93) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2961 121),(R (R Z6388 u44 44) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4681 u120 120),(R (R Z7844 u44 44) u108 108),(R u7 Z337 7)⟩,⟨Z1358,(R (R (R Z5135 u20 20) u84 84) u120 120),Z1358,Z1358⟩,⟨(R Z2320 u61 61),Z5696,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3326,Z6704,Z3326,Z3326⟩⟩,⟨⟨Z625,(R (R Z4834 u76 76) u117 117),Z625,Z625⟩,⟨Z1659,Z5240,Z1659,Z1659⟩,⟨(R u121 Z2548 121),(R Z5818 u109 109),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3550,(R Z6995 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z800,(R Z4933 u117 117),Z800,Z800⟩,⟨Z1856,(R (R Z5451 u91 91) u120 120),Z1856,Z1856⟩,⟨(R Z2743 u61 61),(R (R Z6088 u44 44) u108 108),(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3805,(R (R Z7289 u44 44) u108 108),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z4203,(R Z7695 u28 28),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1132 7),(R (R Z5068 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2067,(R (R (R Z5581 u93 93) u117 117) u120 120),Z2067,Z2067⟩,⟨(R u57 Z3033 57),Z6464,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4748 u76 76) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1472 u61 61),(R (R (R Z5154 u20 20) u84 84) u120 120),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u126 Z2393 126),(R Z5725 u109 109),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3376,(R Z6839 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z669,(R Z4861 u76 76),Z669,Z669⟩,⟨Z1726,(R Z5273 u117 117),Z1726,Z1726⟩,⟨(R Z2610 u122 122),(R Z5850 u120 120),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3615,(R Z7053 u74 74),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z843 65),(R Z4970 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1919 u109 109),(R (R Z5478 u91 91) u120 120),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6168 u74 74),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3858,(R (R Z7384 u44 44) u108 108),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3884,Z7481,(R u1 Z15 1)⟩,⟨(R Z940 u20 20),(R Z4998 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1956,(R Z5511 u93 93),Z1956,Z1956⟩,⟨Z2879,(R Z6256 u28 28),Z2879,Z2879⟩⟩,⟨⟨Z292,(R Z4377 u93 93),(R Z7762 u28 28),Z292⟩,⟨Z1177,(R (R (R Z5105 u20 20) u84 84) u93 93),Z1177,Z1177⟩,⟨(R Z2157 u44 44),Z5653,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u62 Z3192 62),(R (R (R Z6556 u28 28) u44 44) u108 108),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z499,(R Z4773 u76 76),Z499,Z499⟩,⟨(R (R Z1600 u91 91) u93 93),(R (R Z5178 u20 20) u84 84),(R (R Z1600 u91 91) u93 93),(R (R Z1600 u91 91) u93 93)⟩,⟨Z2454,(R Z5757 u117 117),Z2454,Z2454⟩,⟨Z3445,(R Z6889 u74 74),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z725 7),(R Z4892 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1761,(R Z5308 u117 117),Z1761,Z1761⟩,⟨Z2666,Z5956,Z2666,Z2666⟩,⟨Z3713,(R (R (R Z7159 u44 44) u74 74) u108 108),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4108 u117 117),(R (R Z7561 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5026 u120 120),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1977,(R (R Z5529 u93 93) u120 120),Z1977,Z1977⟩,⟨(R u57 Z2941 57),Z6332,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4540 u117 117),Z7806,(R u71 Z321 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5122 u20 20) u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u99 Z2232 99),Z5678,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6668,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z557,(R (R Z4815 u76 76) u93 93),Z557,Z557⟩,⟨Z1640,(R Z5222 u93 93),Z1640,Z1640⟩,⟨(R Z2505 u108 108),(R (R Z5793 u109 109) u120 120),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3505,Z6957,Z3505,Z3505⟩⟩,⟨⟨Z775,(R (R (R Z4917 u20 20) u84 84) u117 117),Z775,Z775⟩,⟨Z1818,(R Z5433 u91 91),Z1818,Z1818⟩,⟨(R (R Z2715 u84 84) u120 120),Z6028,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3762,(R Z7248 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4168 u20 20) u84 84),(R Z7651 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1105,(R Z5052 u117 117),Z1105,Z1105⟩,⟨(R u71 Z2023 71),(R (R Z5559 u93 93) u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6408,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4733 u20 20) u76 76) u84 84),(R (R Z7850 u44 44) u108 108),(R u7 Z341 7)⟩,⟨(R u90 Z1433 90),(R (R (R Z5140 u20 20) u84 84) u109 109),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u62 Z2356 62),(R (R Z5702 u117 117) u120 120),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3335,(R (R (R Z6744 u44 44) u74 74) u108 108),Z3335,Z3335⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z4840 u76 76),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u1 Z1678 1),Z5245,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2576,(R Z5823 u109 109),Z2576,Z2576⟩,⟨Z3578,Z7003,Z3578,Z3578⟩⟩,⟨⟨(R Z807 u76 76),(R Z4953 u91 91),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1870 u108 108),(R Z5457 u91 91),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u62 Z2777 62),(R Z6104 u74 74),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3826,(R (R Z7303 u44 44) u108 108),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4248,Z7703,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),(R (R (R (R Z5088 u20 20) u84 84) u91 91) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2079 u120 120),Z5601,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z3058 121),Z6484,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u62 Z1510 62),(R (R Z5159 u20 20) u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2402,(R Z5730 u109 109),Z2402,Z2402⟩,⟨Z3385,(R Z6846 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z693,(R Z4866 u76 76),Z693,Z693⟩,⟨Z1740,(R Z5281 u117 117),Z1740,Z1740⟩,⟨Z2620,(R Z5858 u117 117),Z2620,Z2620⟩,⟨Z3620,(R (R (R Z7064 u44 44) u74 74) u108 108),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4976 u93 93) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1924,(R (R Z5483 u91 91) u109 109),Z1924,Z1924⟩,⟨Z2828,Z6184,Z2828,Z2828⟩,⟨Z3862,Z7431,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z3979 u20 20) u76 76) u84 84),Z7486,(R u65 Z20 65)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R Z5004 u109 109),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨Z1962,(R Z5515 u93 93),Z1962,Z1962⟩,⟨Z2891,Z6276,Z2891,Z2891⟩⟩,⟨⟨Z296,(R (R Z4407 u93 93) u117 117),(R Z7767 u28 28),Z296⟩,⟨Z1198,(R (R (R Z5109 u20 20) u84 84) u93 93),Z1198,Z1198⟩,⟨Z2167,(R Z5660 u120 120),Z2167,Z2167⟩,⟨(R u126 Z3197 126),Z6577,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z514,(R (R Z4781 u76 76) u120 120),Z514,Z514⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R (R Z5183 u20 20) u84 84) u117 117),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R (R Z2475 u44 44) u64 64),(R (R Z5764 u109 109) u117 117),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3456,Z6919,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4904 u20 20) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u99 Z1794 99),(R (R Z5420 u91 91) u93 93),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2671,Z5972,Z2671,Z2671⟩,⟨Z3722,(R (R (R Z7169 u44 44) u74 74) u108 108),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4124 u20 20) u84 84),(R (R (R Z7593 u28 28) u44 44) u108 108),(R u1 Z40 1)⟩,⟨Z1078,(R (R Z5033 u109 109) u120 120),Z1078,Z1078⟩,⟨(R u7 Z1992 7),(R (R Z5534 u93 93) u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6340,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4623 u109 109),(R (R Z7812 u44 44) u108 108),(R u71 Z326 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5127 u20 20) u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2299,(R (R Z5684 u109 109) u120 120),Z2299,Z2299⟩,⟨Z3318,Z6680,Z3318,Z3318⟩⟩,⟨⟨Z599,(R (R (R Z4822 u76 76) u93 93) u117 117),Z599,Z599⟩,⟨Z1650,(R (R Z5227 u93 93) u109 109),Z1650,Z1650⟩,⟨(R u57 Z2512 57),(R Z5799 u120 120),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3522,Z6979,Z3522,Z3522⟩⟩,⟨⟨Z782,(R Z4923 u93 93),Z782,Z782⟩,⟨Z1837,(R Z5437 u91 91),Z1837,Z1837⟩,⟨Z2723,Z6044,Z2723,Z2723⟩,⟨Z3778,(R (R Z7261 u44 44) u108 108),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z4179 u20 20) u84 84) u120 120),(R (R Z7663 u44 44) u108 108),(R Z162 u20 20)⟩,⟨Z1118,(R (R Z5060 u20 20) u84 84),Z1118,Z1118⟩,⟨Z2041,(R (R Z5568 u93 93) u117 117),Z2041,Z2041⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6432,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4738 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1450,(R (R (R Z5145 u20 20) u84 84) u120 120),Z1450,Z1450⟩,⟨(R u62 Z2364 62),(R Z5709 u109 109),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3351,Z6774,Z3351,Z3351⟩⟩,⟨⟨Z653,(R (R Z4846 u76 76) u120 120),Z653,Z653⟩,⟨(R u65 Z1695 65),(R Z5255 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2590,(R (R Z5828 u109 109) u117 117),Z2590,Z2590⟩,⟨Z3593,(R (R Z7023 u44 44) u108 108),Z3593,Z3593⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4958 u91 91) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1879,(R Z5462 u91 91),Z1879,Z1879⟩,⟨(R u62 Z2786 62),(R Z6120 u74 74),(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3830,Z7344,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4319 u91 91),(R (R Z7728 u44 44) u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5092 u20 20) u84 84) u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,(R Z5625 u109 109),Z2083,Z2083⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6496 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4758 u20 20) u76 76) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1553,(R (R Z5163 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u63 Z2413 63),Z5738,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3412,(R (R Z6859 u44 44) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R (R Z4872 u76 76) u117 117),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1746,(R (R Z5288 u109 109) u117 117),Z1746,Z1746⟩,⟨Z2635,(R Z5866 u120 120),Z2635,Z2635⟩,⟨Z3661,(R (R (R Z7078 u44 44) u74 74) u108 108),Z3661,Z3661⟩⟩,⟨⟨Z864,(R Z4983 u109 109),Z864,Z864⟩,⟨Z1928,(R Z5488 u91 91),Z1928,Z1928⟩,⟨(R u63 Z2833 63),Z6200,(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨Z3868,Z7442,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4028 u76 76),(R (R Z7508 u44 44) u108 108),(R u65 Z28 65)⟩,⟨Z1023,Z5010,Z1023,Z1023⟩,⟨Z1968,(R Z5519 u93 93),Z1968,Z1968⟩,⟨(R Z2902 u64 64),Z6296,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4439 u109 109),(R (R Z7783 u44 44) u108 108),(R u7 Z304 7)⟩,⟨(R Z1207 u20 20),(R (R (R Z5113 u20 20) u84 84) u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2187 u74 74) u122 122),Z5666,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R u126 Z3207 126),Z6592,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u91 91),(R (R Z4801 u76 76) u91 91),(R (R (R Z540 u67 67) u76 76) u91 91),(R (R (R Z540 u67 67) u76 76) u91 91)⟩,⟨Z1614,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1614,Z1614⟩,⟨Z2484,(R Z5770 u117 117),Z2484,Z2484⟩,⟨Z3472,(R (R Z6928 u44 44) u108 108),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4909 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u99 Z1803 99),(R (R Z5424 u91 91) u93 93),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨Z2678,Z5988,Z2678,Z2678⟩,⟨Z3738,Z7179,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4136 u20 20) u84 84) u93 93),(R (R Z7623 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z1082,(R Z5038 u117 117),Z1082,Z1082⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z5542 u93 93),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u121 Z2957 121),Z6360,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4644 u109 109),Z7835,(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R Z5131 u20 20) u84 84),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨Z2313,Z5691,Z2313,Z2313⟩,⟨Z3322,(R (R Z6693 u44 44) u108 108),Z3322,Z3322⟩⟩,⟨⟨Z618,(R Z4829 u76 76),Z618,Z618⟩,⟨(R Z1654 u94 94),(R (R Z5232 u93 93) u120 120),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u121 Z2535 121),(R (R Z5811 u117 117) u120 120),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3545,Z6987,Z3545,Z3545⟩⟩,⟨⟨Z788,Z4927,Z788,Z788⟩,⟨(R u99 Z1848 99),(R Z5443 u91 91),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2735,Z6060,Z2735,Z2735⟩,⟨Z3787,(R (R Z7279 u44 44) u108 108),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R Z4184 u20 20) u84 84),(R (R Z7683 u44 44) u108 108),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R Z1126 u94 94),(R (R Z5064 u20 20) u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2052,(R (R Z5574 u93 93) u120 120),Z2052,Z2052⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6448,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4742 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1464,(R (R Z5150 u20 20) u84 84),Z1464,Z1464⟩,⟨(R u126 Z2386 126),Z5715,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3357,(R (R Z6802 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z657,(R Z4854 u76 76),Z657,Z657⟩,⟨(R u65 Z1704 65),Z5262,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2602,(R Z5839 u117 117),Z2602,Z2602⟩,⟨Z3609,Z7035,Z3609,Z3609⟩⟩,⟨⟨(R u1 Z827 1),(R Z4964 u91 91),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1894,(R (R Z5469 u91 91) u117 117),Z1894,Z1894⟩,⟨(R u62 Z2792 62),(R Z6148 u74 74),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3835,Z7367,Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z268,(R (R Z4340 u91 91) u109 109),(R Z7739 u28 28),Z268⟩,⟨(R u71 Z1163 71),(R (R (R Z5096 u20 20) u84 84) u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2099 57),Z5632,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3115,Z6512,Z3115,Z3115⟩⟩,⟨⟨Z444,(R (R (R Z4762 u20 20) u76 76) u84 84),Z444,Z444⟩,⟨Z1558,(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),Z1558,Z1558⟩,⟨Z2423,(R Z5743 u117 117),Z2423,Z2423⟩,⟨Z3422,(R (R Z6870 u44 44) u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4880 u76 76) u109 109) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1753,(R Z5295 u120 120),Z1753,Z1753⟩,⟨Z2646,Z5894,Z2646,Z2646⟩,⟨Z3671,(R (R (R Z7114 u44 44) u74 74) u108 108),Z3671,Z3671⟩⟩,⟨⟨(R u90 Z899 90),(R Z4987 u117 117),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1945,(R (R Z5496 u91 91) u120 120),Z1945,Z1945⟩,⟨(R u63 Z2840 63),(R (R Z6220 u44 44) u108 108),(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z3876,(R Z7452 u28 28),Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3881,(R (R Z7464 u44 44) u108 108),(R u1 Z7 1)⟩,⟨(R Z913 u84 84),(R Z4994 u109 109),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1953,(R (R (R Z5503 u91 91) u117 117) u120 120),Z1953,Z1953⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6244,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z288,(R Z4371 u93 93),(R Z7754 u28 28),Z288⟩,⟨(R u71 Z1172 71),(R (R (R Z5102 u20 20) u84 84) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2125 121),(R Z5643 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z6533 u28 28),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R Z466 u26 26),(R (R Z4769 u76 76) u91 91),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R u63 Z1571 63),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z5750 u120 120),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3439,(R (R Z6879 u44 44) u108 108),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4886 u76 76) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1758,(R Z5303 u117 117),Z1758,Z1758⟩,⟨(R u99 Z2658 99),Z5930,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3708,(R Z7139 u74 74),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4069,(R (R Z7535 u44 44) u108 108),(R u65 Z33 65)⟩,⟨Z1049,(R Z5018 u120 120),Z1049,Z1049⟩,⟨Z1974,(R Z5525 u93 93),Z1974,Z1974⟩,⟨(R u57 Z2937 57),Z6316,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4524 u109 109),(R (R Z7793 u44 44) u108 108),(R u7 Z317 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5119 u20 20) u84 84) u109 109),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2213 u35 35) u44 44),Z5673,(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6656,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z547,(R (R Z4811 u76 76) u91 91),Z547,Z547⟩,⟨Z1637,(R Z5212 u91 91),Z1637,Z1637⟩,⟨(R Z2502 u108 108),(R (R Z5783 u117 117) u120 120),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3500,(R (R Z6942 u44 44) u108 108),Z3500,Z3500⟩⟩,⟨⟨Z770,(R (R Z4914 u20 20) u84 84),Z770,Z770⟩,⟨(R u99 (R Z1815 u67 67) 99),(R (R Z5429 u91 91) u93 93),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2700,(R (R Z6016 u44 44) u108 108),Z2700,Z2700⟩,⟨Z3758,(R (R Z7234 u44 44) u108 108),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4159 u20 20) u84 84) u109 109),(R (R Z7639 u44 44) u108 108),(R u65 Z71 65)⟩,⟨Z1100,Z5045,Z1100,Z1100⟩,⟨(R u71 Z2019 71),(R Z5549 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2962 121),Z6392,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4683 u120 120),(R (R Z7845 u44 44) u108 108),(R u7 Z338 7)⟩,⟨Z1360,(R (R Z5136 u20 20) u84 84),Z1360,Z1360⟩,⟨Z2348,(R Z5698 u117 117),Z2348,Z2348⟩,⟨Z3327,Z6708,Z3327,Z3327⟩⟩,⟨⟨Z626,(R (R Z4835 u76 76) u120 120),Z626,Z626⟩,⟨(R u1 Z1666 1),Z5241,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2556 u117 117),(R (R Z5819 u109 109) u117 117),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3572,(R Z6996 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z804,(R Z4934 u120 120),Z804,Z804⟩,⟨Z1857,(R Z5452 u91 91),Z1857,Z1857⟩,⟨(R Z2744 u61 61),Z6089,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3806,Z7294,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4221 u109 109),Z7699,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2074,(R (R Z5584 u93 93) u120 120),Z2074,Z2074⟩,⟨(R u57 Z3034 57),Z6472,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4749 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1473 u61 61),(R (R Z5155 u20 20) u84 84),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u126 Z2394 126),(R Z5727 u109 109),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3378,(R Z6840 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z675,(R Z4862 u76 76),Z675,Z675⟩,⟨Z1729,(R Z5274 u120 120),Z1729,Z1729⟩,⟨(R Z2611 u122 122),(R Z5854 u120 120),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3616,(R Z7055 u74 74),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4971 u93 93) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1920 u117 117),(R Z5479 u91 91),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2825,Z6172,Z2825,Z2825⟩,⟨Z3859,(R (R Z7388 u44 44) u108 108),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3885,Z7482,(R u1 Z16 1)⟩,⟨(R Z941 u20 20),(R Z4999 u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1957,(R Z5512 u93 93),Z1957,Z1957⟩,⟨Z2884,Z6260,Z2884,Z2884⟩⟩,⟨⟨Z293,(R Z4380 u93 93),(R (R (R Z7763 u28 28) u44 44) u108 108),Z293⟩,⟨Z1182,(R (R (R Z5106 u20 20) u84 84) u93 93),Z1182,Z1182⟩,⟨(R Z2159 u44 44),(R Z5655 u109 109),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u62 Z3193 62),(R Z6560 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z503,(R Z4777 u76 76),Z503,Z503⟩,⟨(R (R (R Z1601 u91 91) u93 93) u127 127),(R (R (R Z5179 u20 20) u84 84) u117 117),(R (R (R Z1601 u91 91) u93 93) u127 127),(R (R (R Z1601 u91 91) u93 93) u127 127)⟩,⟨Z2456,(R Z5758 u120 120),Z2456,Z2456⟩,⟨Z3446,(R Z6892 u74 74),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4898 u76 76) u117 117) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1762,(R Z5310 u120 120),Z1762,Z1762⟩,⟨Z2667,(R Z5960 u74 74),Z2667,Z2667⟩,⟨Z3715,(R (R (R Z7163 u44 44) u74 74) u108 108),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4116,(R (R Z7562 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5027,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1981 7),(R Z5530 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2945 57),(R (R Z6333 u44 44) u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4548,(R (R Z7808 u44 44) u108 108),(R u71 Z322 71)⟩,⟨Z1235,(R (R (R Z5123 u20 20) u84 84) u117 117),Z1235,Z1235⟩,⟨(R u99 Z2233 99),(R Z5680 u109 109),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u126 Z3302 126),Z6672,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4817 u76 76) u93 93),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1641,(R Z5223 u93 93),Z1641,Z1641⟩,⟨(R Z2506 u108 108),(R Z5794 u109 109),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3517,Z6973,Z3517,Z3517⟩⟩,⟨⟨Z777,(R (R (R Z4918 u20 20) u84 84) u120 120),Z777,Z777⟩,⟨Z1830,(R Z5434 u91 91),Z1830,Z1830⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6032 u74 74),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3763,(R (R (R Z7253 u28 28) u44 44) u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4175 u20 20) u84 84) u117 117),Z7654,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1108,(R Z5054 u120 120),Z1108,Z1108⟩,⟨Z2030,(R (R (R Z5562 u93 93) u109 109) u117 117),Z2030,Z2030⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6412 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4734 u76 76),(R (R Z7851 u44 44) u108 108),(R u7 Z342 7)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R Z5141 u20 20) u84 84),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R u62 Z2358 62),(R Z5703 u117 117),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3337,(R (R Z6760 u44 44) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4842 u76 76),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5247,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2581,(R (R Z5824 u109 109) u117 117),Z2581,Z2581⟩,⟨Z3579,(R (R Z7005 u44 44) u108 108),Z3579,Z3579⟩⟩,⟨⟨(R Z809 u76 76),(R Z4954 u91 91),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1871,(R Z5458 u91 91),Z1871,Z1871⟩,⟨(R u62 Z2780 62),(R Z6108 u74 74),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3827,Z7320,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4313 u91 91) u93 93),(R (R Z7708 u44 44) u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5089 u20 20) u84 84) u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2080 u120 120),(R Z5605 u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R Z3069 u91 91) u127 127),Z6488,(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4755 u20 20) u76 76) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 Z1515 62),(R (R Z5160 u20 20) u84 84),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2403,(R Z5734 u117 117),Z2403,Z2403⟩,⟨Z3386,Z6848,Z3386,Z3386⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R (R Z4868 u76 76) u109 109),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1741,Z5283,Z1741,Z1741⟩,⟨Z2626,(R Z5860 u120 120),Z2626,Z2626⟩,⟨Z3653,(R Z7065 u74 74),Z3653,Z3653⟩⟩,⟨⟨(R u65 Z853 65),(R Z4977 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1925,(R (R (R Z5484 u91 91) u109 109) u117 117),Z1925,Z1925⟩,⟨Z2829,Z6188,Z2829,Z2829⟩,⟨Z3863,Z7439,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3980 u20 20) u76 76) u84 84),Z7487,(R u65 Z21 65)⟩,⟨(R (R Z966 u67 67) u84 84),Z5005,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1963,(R Z5516 u93 93),Z1963,Z1963⟩,⟨Z2897,(R (R Z6280 u44 44) u108 108),Z2897,Z2897⟩⟩,⟨⟨Z297,(R (R Z4408 u93 93) u117 117),Z7771,Z297⟩,⟨(R Z1203 u20 20),(R (R (R Z5110 u20 20) u84 84) u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2183 u108 108) u122 122),Z5661,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u126 Z3198 126),Z6580,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z515,(R Z4782 u76 76),Z515,Z515⟩,⟨(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R (R Z5184 u20 20) u84 84) u120 120),(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R (R Z1605 u91 91) u93 93) u127 127)⟩,⟨(R (R Z2477 u44 44) u64 64),(R (R Z5765 u109 109) u120 120),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3469,Z6920,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4906 u20 20) u84 84) u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u99 Z1796 99),(R (R Z5421 u91 91) u93 93),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2672,Z5976,Z2672,Z2672⟩,⟨Z3733,(R Z7171 u74 74),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4131 u20 20) u84 84) u91 91),Z7603,(R u1 Z41 1)⟩,⟨Z1079,(R Z5034 u109 109),Z1079,Z1079⟩,⟨(R u7 Z1993 7),(R Z5537 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2954 121),Z6348,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4635 u109 109) u117 117),(R (R Z7813 u44 44) u108 108),(R u71 Z330 71)⟩,⟨(R u90 Z1316 90),(R (R Z5128 u20 20) u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2304,(R Z5685 u109 109),Z2304,Z2304⟩,⟨Z3319,Z6684,Z3319,Z3319⟩⟩,⟨⟨Z606,(R (R (R Z4823 u76 76) u93 93) u120 120),Z606,Z606⟩,⟨Z1651,(R Z5228 u93 93),Z1651,Z1651⟩,⟨(R u57 Z2515 57),Z5800,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3524,Z6980,Z3524,Z3524⟩⟩,⟨⟨Z783,Z4924,Z783,Z783⟩,⟨(R (R Z1839 u35 35) u44 44),(R Z5438 u91 91),(R (R Z1839 u35 35) u44 44),(R (R Z1839 u35 35) u44 44)⟩,⟨Z2729,Z6048,Z2729,Z2729⟩,⟨Z3780,Z7262,Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z163,(R (R (R Z4180 u20 20) u84 84) u120 120),(R (R Z7674 u44 44) u108 108),Z163⟩,⟨Z1121,(R (R Z5061 u20 20) u84 84),Z1121,Z1121⟩,⟨Z2042,(R (R Z5569 u93 93) u120 120),Z2042,Z2042⟩,⟨(R u57 Z3020 57),(R (R Z6436 u44 44) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4739 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1455,(R (R Z5146 u20 20) u84 84),Z1455,Z1455⟩,⟨(R u62 Z2365 62),Z5710,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3352,(R (R Z6775 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z654,(R Z4847 u76 76),Z654,Z654⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5256,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2596,(R (R Z5829 u109 109) u120 120),Z2596,Z2596⟩,⟨Z3594,(R (R Z7031 u44 44) u108 108),Z3594,Z3594⟩⟩,⟨⟨(R u1 Z817 1),(R Z4960 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1885,(R Z5466 u91 91),Z1885,Z1885⟩,⟨(R u62 Z2787 62),(R Z6124 u74 74),(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3831,(R (R (R Z7358 u28 28) u44 44) u108 108),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z247,(R Z4324 u91 91),(R (R Z7729 u44 44) u108 108),Z247⟩,⟨(R u7 Z1149 7),(R (R (R Z5093 u20 20) u84 84) u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2086 57),(R Z5626 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6497,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4759 u20 20) u76 76) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1554,(R (R (R Z5165 u20 20) u84 84) u109 109),Z1554,Z1554⟩,⟨(R u63 Z2415 63),(R Z5739 u117 117),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3413,Z6860,Z3413,Z3413⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R (R Z4873 u76 76) u120 120),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1749,(R (R Z5289 u109 109) u120 120),Z1749,Z1749⟩,⟨(R u99 Z2642 99),(R (R Z5869 u117 117) u120 120),(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3663,(R Z7083 u74 74),Z3663,Z3663⟩⟩,⟨⟨(R (R Z885 u20 20) u26 26),Z4984,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1931,(R (R Z5491 u91 91) u120 120),Z1931,Z1931⟩,⟨(R u63 Z2836 63),Z6212,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3873,Z7443,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4036 u76 76) u117 117),Z7510,(R u65 Z29 65)⟩,⟨Z1032,(R Z5013 u109 109),Z1032,Z1032⟩,⟨Z1969,(R Z5521 u93 93),Z1969,Z1969⟩,⟨(R Z2904 u64 64),Z6300,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u7 Z305 7),Z4443,(R (R Z7787 u44 44) u108 108),(R u7 Z305 7)⟩,⟨Z1210,(R (R Z5115 u20 20) u84 84),Z1210,Z1210⟩,⟨(R (R (R Z2188 u74 74) u108 108) u122 122),(R Z5668 u117 117),(R (R (R Z2188 u74 74) u108 108) u122 122),(R (R (R Z2188 u74 74) u108 108) u122 122)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6596,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R Z4802 u76 76) u91 91),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R (R Z5190 u20 20) u84 84) u120 120),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2489,(R Z5775 u117 117),Z2489,Z2489⟩,⟨Z3488,Z6929,Z3488,Z3488⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4910 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u99 Z1805 99),(R (R Z5425 u91 91) u93 93),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2680,(R Z5992 u28 28),Z2680,Z2680⟩,⟨Z3739,Z7185,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4139 u20 20) u84 84),(R (R Z7627 u44 44) u108 108),(R u65 Z64 65)⟩,⟨Z1087,(R Z5039 u120 120),Z1087,Z1087⟩,⟨(R u71 Z2012 71),(R (R Z5543 u93 93) u109 109),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2958 121),Z6368,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z334,(R Z4659 u117 117),(R (R Z7838 u44 44) u108 108),Z334⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R Z5132 u20 20) u84 84),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨(R Z2316 u61 61),Z5693,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3323,(R (R Z6696 u44 44) u108 108),Z3323,Z3323⟩⟩,⟨⟨Z620,(R (R Z4830 u76 76) u109 109),Z620,Z620⟩,⟨(R Z1655 u94 94),(R Z5233 u93 93),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u121 Z2541 121),(R Z5812 u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3546,(R (R Z6988 u44 44) u108 108),Z3546,Z3546⟩⟩,⟨⟨Z794,(R Z4929 u109 109),Z794,Z794⟩,⟨(R u99 Z1850 99),(R Z5444 u91 91),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2738,Z6068,Z2738,Z2738⟩,⟨Z3789,(R (R Z7283 u44 44) u108 108),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R Z4195 u91 91),(R (R Z7684 u44 44) u108 108),(R (R Z189 u67 67) u76 76)⟩,⟨(R Z1127 u94 94),(R (R (R Z5065 u20 20) u84 84) u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2053,(R Z5575 u93 93),Z2053,Z2053⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6452,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4745 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1469 u61 61),(R (R Z5151 u20 20) u84 84),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u126 Z2388 126),Z5718,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3372,(R (R Z6814 u44 44) u108 108),Z3372,Z3372⟩⟩,⟨⟨Z663,(R (R Z4855 u76 76) u117 117),Z663,Z663⟩,⟨Z1712,(R Z5264 u117 117),Z1712,Z1712⟩,⟨Z2605,(R Z5840 u120 120),Z2605,Z2605⟩,⟨Z3610,(R Z7037 u74 74),Z3610,Z3610⟩⟩,⟨⟨(R u1 Z828 1),(R Z4966 u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1895,(R (R Z5470 u91 91) u120 120),Z1895,Z1895⟩,⟨(R u126 Z2815 126),(R Z6152 u74 74),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3837,Z7372,Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z269,(R Z4343 u91 91),(R Z7742 u28 28),Z269⟩,⟨(R u71 Z1165 71),(R (R (R Z5097 u20 20) u84 84) u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2112 121),Z5633,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3118 u108 108) u122 122),Z6516,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z453,(R (R (R Z4763 u20 20) u76 76) u84 84),Z453,Z453⟩,⟨Z1559,(R (R (R (R Z5169 u20 20) u84 84) u109 109) u120 120),Z1559,Z1559⟩,⟨Z2434,(R Z5744 u120 120),Z2434,Z2434⟩,⟨Z3425,Z6872,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4881 u76 76) u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1754,Z5296,Z1754,Z1754⟩,⟨(R u99 Z2647 99),Z5898,(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3672,(R (R (R Z7124 u44 44) u74 74) u108 108),Z3672,Z3672⟩⟩,⟨⟨(R u90 Z907 90),(R Z4988 u120 120),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1948,(R Z5497 u91 91),Z1948,Z1948⟩,⟨(R u63 Z2842 63),Z6224,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3877,Z7455,Z3877,Z3877⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35316 ok35316)
