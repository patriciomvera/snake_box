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
private def s17108 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1130507971215212582) (lf 155653) (lf 155653)) (lf 1368215) (lf 1941613) (lf 85769020981276)) (node (node (lf 647199) (lf 130851279847436) (lf 647199) (lf 647199)) (lf 57729796874309) (lf 2056413) (lf 13422755912)) (node (node (lf 85232590957989897410068490) (lf 127557308317776) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 1008921229322190992) (lf 3473723) (lf 7114063930)) (node (lf 1876101) (lf 1585320401457348688) (lf 868363) (lf 1130507969201946632))) (node (node (node (lf 873787397950750852) (lf 1130517867491098672) (lf 873787397950750852) (lf 873787397950750852)) (lf 4362575901) (lf 7584211051) (lf 963856088204754972)) (node (node (lf 2214731789) (lf 7010483406417541988374) (lf 2214731789) (lf 2214731789)) (lf 99739700883462732043010058) (lf 3260675) (lf 14362034262)) (node (lf 120957017759884) (lf 14295908548) (lf 3490145) (lf 126451354222656)) (node (lf 95669055742090) (lf 15504007363) (lf 7114063883) (lf 1130514566540247052))) (node (node (node (lf 319495) (lf 1130525566220091472) (lf 319495) (lf 319495)) (lf 13624713411) (lf 13577312605488510992432) (lf 11543642156)) (node (node (lf 11879587985) (lf 122056126218266) (lf 11879587985) (lf 11879587985)) (lf 130306155323533) (lf 3260687) (lf 15301804132)) (node (lf 12819095707) (lf 6510321755) (lf 3252619) (lf 116555749474388)) (node (lf 3154468903) (lf 15638257891) (lf 15435874328) (lf 1130491477466808342))) (node (node (node (lf 1400971) (lf 107761266884616) (lf 1400971) (lf 1400971)) (lf 125908377182341) (lf 958565) (lf 14227767360)) (node (node (lf 10256777031044682629126) (lf 107763951239216) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1695947) (lf 3277089) (lf 94566053576748)) (node (lf 123156108132508) (lf 1826911) (lf 3539325) (lf 126451354255462)) (node (lf 8781505959783715651750) (lf 66527500755017) (lf 10469457948) (lf 1130514567479771162)))) (node (node (node (node (lf 548883) (lf 1130525563401519142) (lf 548883) (lf 548883)) (lf 34638710399003) (lf 7315742765) (lf 85769021030428)) (node (node (lf 1302673) (lf 765699900402040852) (lf 1302673) (lf 1302673)) (lf 14027399365) (lf 140754267504860) (lf 125358016593996)) (node (node (lf 86871821664394) (lf 130857453863016) (lf 86871821664394) (lf 86871821664394)) (lf 5839167571) (lf 3522881) (lf 116555346772026)) (node (lf 10847144907794593103878) (lf 141302345375905) (lf 1138808) (lf 16845438984))) (node (node (node (lf 4630585349) (lf 1130511271360757822) (lf 4630585349) (lf 4630585349)) (lf 4362592287) (lf 7449960551) (lf 1008892085552283676)) (node (node (lf 3288473609) (lf 104463671476246) (lf 3288473609) (lf 3288473609)) (lf 927853687049044106) (lf 3178761) (lf 15301640282)) (node (lf 4228128799) (lf 1540295950055694418) (lf 3424613) (lf 1026930674257133640)) (node (lf 26941055131661) (lf 59930430971973) (lf 125351439925259) (lf 137998775795732))) (node (node (node (lf 9740205138888510980100) (lf 16846274670) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1728707) (lf 974947) (lf 13690830906)) (node (node (lf 1543675923) (lf 104464342564896) (lf 1543675923) (lf 1543675923)) (lf 8707854109071898083468) (lf 3162391) (lf 917610)) (node (lf 14966841503) (lf 6510321749) (lf 3449251) (lf 1008923971389489238)) (node (lf 7449468967) (lf 16040911075) (lf 6040322072) (lf 1130507970141470742))) (node (node (node (lf 80999653353768227677749252) (lf 130851011411976) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 14430052547) (lf 8121147479) (lf 15301640256)) (node (node (lf 18143619768341) (lf 130853695766576) (lf 18143619768341) (lf 18143619768341)) (lf 1958095) (lf 3260711) (lf 954857686116761644)) (node (lf 2886000675) (lf 6376087639) (lf 3539327) (lf 137998776573974)) (node (lf 11215908654132681342992) (lf 66528037642313) (lf 10469720092) (lf 1130534358689366042)))) (node (node (node (node (lf 1335429) (lf 1130514568553513002) (lf 1335429) (lf 1335429)) (lf 32439015923739) (lf 7315693645) (lf 918820091930968092)) (node (node (lf 1433739) (lf 12751192084) (lf 1433739) (lf 1433739)) (lf 15638012041) (lf 210014640652382) (lf 13691191372)) (node (lf 51129505521691) (lf 14295916739) (lf 3391829) (lf 7517061178)) (node (lf 15503515811) (lf 9445746397716005126304) (lf 9328656442) (lf 137998104690700))) (node (node (node (lf 9463472261) (lf 1130525565012131902) (lf 9463472261) (lf 9463472261)) (lf 1441187619047702560) (lf 16040706222) (lf 109962706092076)) (node (node (lf 5436219409) (lf 122055857782806) (lf 5436219409) (lf 5436219409)) (lf 44535388921925) (lf 3178765) (lf 983130)) (node (lf 4228112407) (lf 1108007568553951382) (lf 3441003) (lf 954875277229064268)) (node (lf 11879686285) (lf 13134604257418382426180) (lf 85767946993688) (lf 138000118136852))) (node (node (node (lf 13422895236) (lf 9126969352) (lf 13422895236) (lf 13422895236)) (lf 125907571876035) (lf 13651122103079349665842) (lf 15033172026)) (node (node (lf 14161207443) (lf 122056528871456) (lf 14161207443) (lf 14161207443)) (lf 7449747535) (lf 3293463) (lf 900814488306401324)) (node (lf 53328528777241) (lf 6241820701) (lf 3187075) (lf 126451354222682)) (node (lf 12819243183) (lf 16577781927) (lf 116555346771992) (lf 1130525562327777302))) (node (node (node (lf 6346382602072256233604) (lf 84671790792716) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 15503909059) (lf 2023639) (lf 983104)) (node (node (lf 1269787) (lf 127556100358206) (lf 1269787) (lf 1269787)) (lf 62127843418185) (lf 3260715) (lf 1026915280154820652)) (node (lf 1400995) (lf 123160269340878) (lf 85771235622940) (lf 1130480481410842632)) (node (lf 97318457409680) (lf 15638233288) (lf 10469900316) (lf 1130507970812559392)))) (node (node (node (node (lf 1597579) (lf 1130531061228175402) (lf 1597579) (lf 1597579)) (lf 4362575931) (lf 15906676909) (lf 918820093944234012)) (node (node (lf 1695919) (lf 15570108436) (lf 1695919) (lf 1695919)) (lf 50032947060803) (lf 3187075) (lf 125358553464916)) (node (lf 87971467575436) (lf 963886882651390098) (lf 3391835) (lf 7516930112)) (node (lf 90067113590792198824411146) (lf 7181492323) (lf 9329000506) (lf 1130494775330652172))) (node (node (node (lf 13221601413) (lf 1130517869235929162) (lf 13221601413) (lf 13221601413)) (lf 5033730115) (lf 62129856913457) (lf 123156845821996)) (node (node (lf 14026940557) (lf 7010483408616565243930) (lf 14026940557) (lf 14026940557)) (lf 44535388872717) (lf 3293453) (lf 15033303136)) (node (lf 10805829783) (lf 12765570287955625001034) (lf 3408241) (lf 1026932872340865100)) (node (lf 3288719403) (lf 15906676933) (lf 85769960259608) (lf 2056212))) (node (node (node (lf 352267) (lf 91268592222216) (lf 352267) (lf 352267)) (lf 125908377215173) (lf 2056403) (lf 917562)) (node (node (lf 1237015) (lf 107763280150566) (lf 1237015) (lf 1237015)) (lf 14027448523) (lf 3293467) (lf 94565516656684)) (node (lf 87045020344130017658339344) (lf 15101304989) (lf 3416479) (lf 1035953266137808996)) (node (lf 16040452267) (lf 66527500755045) (lf 123152416636952) (lf 1130494776270176282))) (node (node (node (lf 7527046286980775231620) (lf 104463000387596) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 126458200129730) (lf 761917) (lf 125357748158536)) (node (node (lf 50031738707987) (lf 122058944790596) (lf 50031738707987) (lf 50031738707987)) (lf 123709085556937) (lf 3211569) (lf 94566053969964)) (node (lf 1417379) (lf 122609909481630) (lf 524299) (lf 1130491476527284232)) (node (lf 11879678096) (lf 13355938164705535475786) (lf 7527046286976412385308) (lf 1130525562998865952))))) (node (node (node (node (node (lf 286725) (lf 1130514568285077542) (lf 286725) (lf 286725)) (lf 2023575) (lf 7584194667) (lf 85769960505372)) (node (node (lf 647215) (lf 10066509844) (lf 647215) (lf 647215)) (lf 44535120437257) (lf 2105581) (lf 116561923440716)) (node (node (lf 711654513434574986) (lf 130855843250256) (lf 711654513434574986) (lf 711654513434574986)) (lf 1008921229322158224) (lf 3522875) (lf 7516717114)) (node (lf 125355869618308) (lf 1585320401457348640) (lf 1138794) (lf 1130511267736879112))) (node (node (node (lf 1089541) (lf 16845766704) (lf 1089541) (lf 1089541)) (lf 4094009373) (lf 7584211047) (lf 8265105201110486532124)) (node (node (lf 3288473613) (lf 87970996813846) (lf 3288473613) (lf 3288473613)) (lf 99740291179273090748661770) (lf 3318163) (lf 126458199326806)) (node (lf 1302559) (lf 120960574963908) (lf 3514795) (lf 7517061184)) (node (lf 94569476931722) (lf 15504007331) (lf 9329000512) (lf 1130517865075179532))) (node (node (node (lf 1122313) (lf 1130534362313244752) (lf 1122313) (lf 1122313)) (lf 14161584323) (lf 13577312604388730732592) (lf 11543707692)) (node (node (lf 14027071633) (lf 127553684439066) (lf 14027071633) (lf 14027071633)) (lf 8707854109071898132676) (lf 3293455) (lf 15435907174)) (node (lf 14966579355) (lf 6241869909) (lf 3375481) (lf 116556286525524)) (node (lf 4228243499) (lf 16040927463) (lf 868376) (lf 1130494776001740822))) (node (node (node (lf 1663115) (lf 114358336749576) (lf 1663115) (lf 1663115)) (lf 7822338331541218279556) (lf 958549) (lf 14362001472)) (node (node (lf 14429642899) (lf 114361021104176) (lf 14429642899) (lf 14429642899)) (lf 14966972619) (lf 3162407) (lf 7822338316140471222316)) (node (lf 123156108132496) (lf 53332690034775) (lf 3359103) (lf 126451891175526)) (node (lf 1450033) (lf 66528037642341) (lf 10469507100) (lf 1130517866014703642)))) (node (node (node (node (lf 548899) (lf 1130534359494672422) (lf 548899) (lf 548899)) (lf 33539064422427) (lf 7584194661) (lf 85769960554524)) (node (node (lf 1433745) (lf 10737680404) (lf 1433745) (lf 1433745)) (lf 13490495625) (lf 7986864223) (lf 126457528238156)) (node (lf 1286173) (lf 6107603027) (lf 3547567) (lf 123151745499194)) (node (lf 1324114368157466630) (lf 1153045214564942032) (lf 94567328645164) (lf 1130525561388253192))) (node (node (node (lf 1409392645) (lf 1130514569895690302) (lf 1409392645) (lf 1409392645)) (lf 12819218590) (lf 7449960527) (lf 1008892086491807772)) (node (node (lf 5435957257) (lf 107762206408726) (lf 5435957257) (lf 5435957257)) (lf 113263389532298) (lf 3211529) (lf 15435874394)) (node (lf 2080595991) (lf 14967038163) (lf 3457381) (lf 1035937872975020104)) (node (lf 90673421238059478307651596) (lf 107598678076773038304280644) (lf 7517061131) (lf 137999044263956))) (node (node (node (lf 9664798852) (lf 1130531064717836382) (lf 9664798852) (lf 9664798852)) (lf 1859779) (lf 974899) (lf 14227767354)) (node (node (lf 1812111379) (lf 107762877497376) (lf 1812111379) (lf 1812111379)) (lf 1695823) (lf 3211543) (lf 983146)) (node (lf 1318945) (lf 6510321741) (lf 3473785) (lf 1008923972329013334)) (node (lf 7449600047) (lf 15504007335) (lf 7114063896) (lf 1130514567211335702))) (node (node (node (lf 81000833945388945089052676) (lf 765688905285664780) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 15503794371) (lf 974951) (lf 15435874368)) (node (node (lf 13745439023113) (lf 8560289146082511536176) (lf 13745439023113) (lf 13745439023113)) (lf 16040845519) (lf 3309863) (lf 963864884297777196)) (node (lf 3422904355) (lf 6376087631) (lf 196619) (lf 138000118751274)) (node (lf 11216124826914795126800) (lf 128108608659657) (lf 123155772080156) (lf 1130494776672829472)))) (node (node (node (node (lf 1597573) (lf 1130517867088445482) (lf 1597573) (lf 1597573)) (lf 11584834534455804051498) (lf 7315693613) (lf 8265060165114212745244)) (node (node (lf 1695883) (lf 13556596756) (lf 1695883) (lf 1695883)) (lf 114912455598217) (lf 210014640652350) (lf 117661971955796)) (node (lf 15944730714125) (lf 14295916691) (lf 3490133) (lf 1008918473160097856)) (node (lf 15503581351) (lf 1153045214564843680) (lf 9328869434) (lf 1130485979237498892))) (node (node (node (lf 1122437) (lf 1130534361105285182) (lf 1122437) (lf 1122437)) (lf 1441187619047604256) (lf 131407076245678) (lf 112161729380396)) (node (node (lf 9731940489) (lf 127553416003606) (lf 9731940489) (lf 9731940489)) (lf 51132727140427) (lf 3195149) (lf 125359358771296)) (node (lf 6375596055) (lf 51133398212635) (lf 3457387) (lf 8265096220299510841420)) (node (lf 15906250925) (lf 13134604257418583777348) (lf 1008892084880637976) (lf 138001460477972))) (node (node (node (lf 13422952585) (lf 82472499068936) (lf 13422952585) (lf 13422952585)) (lf 125908377182403) (lf 2056439) (lf 15301640250)) (node (node (lf 14161240211) (lf 127554087092256) (lf 14161240211) (lf 14161240211)) (lf 6375989323) (lf 3195163) (lf 918828887084318764)) (node (lf 53330676293661) (lf 6241755165) (lf 3219847) (lf 7517061210)) (node (lf 16040468655) (lf 9076870068535266394278) (lf 117653784674328) (lf 1130531059885998102))) (node (node (node (lf 7526974222789667537028) (lf 6272613637970259607564) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 15503909071) (lf 1693419988264583272) (lf 116561655005256)) (node (node (lf 50029725442067) (lf 8560289153779092930622) (lf 50029725442067) (lf 50029725442067)) (lf 62128917192781) (lf 3309867) (lf 1026915280557473836)) (node (lf 1859747) (lf 123160269340830) (lf 11543863340) (lf 137997836255240)) (node (lf 11879694508) (lf 61030211084363) (lf 10469965852) (lf 1130514567882424352)))) (node (node (node (node (lf 1335443) (lf 1130534359763107882) (lf 1335443) (lf 1335443)) (lf 4094124077) (lf 15906480301) (lf 954848888949997596)) (node (node (lf 927837191354318986) (lf 15972810772) (lf 927837191354318986) (lf 927837191354318986)) (lf 58829979623499) (lf 3195139) (lf 126458065109076)) (node (lf 120957017759898) (lf 12544308438262509879364) (lf 3440987) (lf 123152416636992)) (node (lf 90068884478223274941366282) (lf 15504023779) (lf 7516667915) (lf 1130496974353940492))) (node (node (node (lf 1613957) (lf 16845979722) (lf 1613957) (lf 1613957)) (lf 5570650179) (lf 62129856716849) (lf 125355869110316)) (node (node (lf 10805715081) (lf 87971265249306) (lf 10805715081) (lf 10805715081)) (lf 114912724082829) (lf 3162383) (lf 126459138850916)) (node (lf 12819112095) (lf 12765561280206010400794) (lf 3457393) (lf 1026932872743518284)) (node (lf 3288719399) (lf 1062977070778040516) (lf 11543085080) (lf 138003608223764))) (node (node (node (lf 614411) (lf 96766150443016) (lf 614411) (lf 614411)) (lf 117111478853765) (lf 1859795) (lf 983098)) (node (node (lf 10256524826167014998022) (lf 114360350015526) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1712335) (lf 3178785) (lf 94566053527596)) (node (lf 87046200935750735069642768) (lf 14832804045) (lf 3441021) (lf 1035953266674679908)) (node (lf 12819226791) (lf 57731273498697) (lf 123152819290136) (lf 1130496975293464602))) (node (node (node (lf 253969) (lf 111060070252556) (lf 253969) (lf 253969)) (lf 126458200178888) (lf 1711431637323710524) (lf 126457259802696)) (node (node (lf 85231410240267290920763402) (lf 127556503011396) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 1008921229322191048) (lf 3309873) (lf 112155286831162)) (node (lf 1876131) (lf 1843297) (lf 1138752) (lf 1130494775062216712)) (node (lf 1564839) (lf 13355938164705535475754) (lf 85766202408988) (lf 1130534359092019232))))) (node (node (node (node (node (lf 548869) (lf 1130517866820010022) (lf 548869) (lf 548869)) (lf 12819161239) (lf 7315742821) (lf 918820090991345692)) (node (node (lf 81605370723245044590002182) (lf 765696601867108372) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 57729259970569) (lf 2105565) (lf 13690945612)) (node (node (lf 86871888846986) (lf 127558247841886) (lf 86871888846986) (lf 86871888846986)) (lf 1008921229187940496) (lf 3408193) (lf 8053588026)) (node (lf 1368103) (lf 123710025113761) (lf 1138800) (lf 1130514566271811592))) (node (node (node (lf 872488965) (lf 1130525564072607792) (lf 872488965) (lf 872488965)) (lf 1564735) (lf 7584211023) (lf 1008892084881145884)) (node (node (lf 5435957261) (lf 93468555034646) (lf 5435957261) (lf 5435957261)) (lf 99740291233317385855918090) (lf 3482023) (lf 14362214486)) (node (lf 2214846491) (lf 14765695172) (lf 3375461) (lf 8486529204579442917448)) (node (lf 95668988559498) (lf 1035953273856082082) (lf 7516717067) (lf 1130525561656688652))) (node (node (node (lf 9739988966106397196292) (lf 16846143582) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 15235326147) (lf 974965) (lf 524346)) (node (node (lf 14027202705) (lf 130852219371546) (lf 14027202705) (lf 14027202705)) (lf 8707854109071898132620) (lf 3195157) (lf 15435956326)) (node (lf 12819095703) (lf 6241869901) (lf 3408249) (lf 117654858448982)) (node (lf 7449468971) (lf 16577798375) (lf 917528) (lf 1130496975025029142))) (node (node (node (lf 1155085) (lf 122054918258696) (lf 1155085) (lf 1155085)) (lf 8412634141899923931268) (lf 991351) (lf 737344)) (node (node (lf 14429708439) (lf 122057602613296) (lf 14429708439) (lf 14429708439)) (lf 16040714443) (lf 3211559) (lf 918828889097732140)) (node (lf 123156108116112) (lf 6510338139) (lf 3383707) (lf 8053981290)) (node (lf 62126769446957) (lf 62129454227529) (lf 112160655638556) (lf 16845586458)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1130500274902138922) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 34638576115739) (lf 7584194637) (lf 7822338307344378200092)) (node (node (lf 1695889) (lf 11408850964) (lf 1695889) (lf 1695889)) (lf 15638077641) (lf 7986864191) (lf 13691076684)) (node (lf 18143888236565) (lf 6107619411) (lf 3195211) (lf 7114276922)) (node (lf 1324114368627269638) (lf 1013431976714698912) (lf 94565113888779) (lf 1130531058946473992))) (node (node (node (lf 4630618117) (lf 1130517868430622782) (lf 4630618117) (lf 4630618117)) (lf 35738356162593) (lf 110620845065368920025317422) (lf 11543199788)) (node (node (lf 3288604689) (lf 111060741341206) (lf 3288604689) (lf 3288604689)) (lf 113263322349706) (lf 3227913) (lf 868442)) (node (lf 4228112411) (lf 14430134423) (lf 3359083) (lf 1035937873511891016)) (node (lf 97318390292621) (lf 13134604257418583777378) (lf 918820090991050776) (lf 137999446966292))) (node (node (node (lf 109960827576452) (lf 1130534363252768862) (lf 109960827576452) (lf 109960827576452)) (lf 1613893) (lf 811091) (lf 14362001466)) (node (node (lf 1812127763) (lf 111061412429856) (lf 1812127763) (lf 1812127763)) (lf 5436465227) (lf 3227927) (lf 983152)) (node (lf 35736342749209) (lf 6510321693) (lf 3506553) (lf 123152416637018)) (node (lf 11879702699) (lf 16577847527) (lf 7516717080) (lf 1130517865746268182))) (node (node (node (lf 81000834017446539126980612) (lf 9395404812) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 15503843529) (lf 16577781975) (lf 868416)) (node (node (lf 18143619768329) (lf 107764890763326) (lf 18143619768329) (lf 18143619768329)) (lf 1712209) (lf 3195179) (lf 8265105209906579554348)) (node (lf 6644129827) (lf 6376087583) (lf 10470121500) (lf 138001460928574)) (node (lf 91882494649641645491191824) (lf 128108541542600) (lf 125354795368476) (lf 1130496975696117792)))) (node (node (node (node (lf 1204363) (lf 16845717546) (lf 1204363) (lf 1204363)) (lf 11584834534455804051482) (lf 7315497005) (lf 8412634117704157593628)) (node (node (lf 1433759) (lf 13959299092) (lf 1433759) (lf 1433759)) (lf 1044949476249731208) (lf 210014640521278) (lf 14227816532)) (node (lf 18143888187405) (lf 14430134467) (lf 3424599) (lf 116555346772032)) (node (lf 126455515504802) (lf 1153045214430625952) (lf 7114014727) (lf 1130488178260787212))) (node (node (node (lf 13221568645) (lf 1130514570298343492) (lf 13221568645) (lf 13221568645)) (lf 1441187618913386528) (lf 131407076245678) (lf 116559775957036)) (node (node (lf 10805715085) (lf 130851950936086) (lf 10805715085) (lf 10805715085)) (lf 59928820162635) (lf 3244301) (lf 126458870415456)) (node (lf 6375858207) (lf 52232909840411) (lf 3285391) (lf 954875278302806092)) (node (lf 1062946280693907596) (lf 15906676963) (lf 85769020735512) (lf 138002265882644))) (node (node (node (lf 106507) (lf 7674566185375712411656) (lf 106507) (lf 106507)) (lf 117111747322053) (lf 2023635) (lf 15435874362)) (node (node (lf 115459056910483) (lf 130852622024736) (lf 115459056910483) (lf 115459056910483)) (lf 7449731147) (lf 3244315) (lf 94564040261676)) (node (lf 35736342700049) (lf 15101305045) (lf 3375485) (lf 8053981274)) (node (lf 11745452199) (lf 1908841) (lf 1008923970718318616) (lf 1130534358420930582))) (node (node (node (lf 7527046280383705464964) (lf 87970325725196) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 117661570236610) (lf 206716307161204) (lf 117661166649416)) (node (node (lf 50031738724379) (lf 111063828348996) (lf 50031738724379) (lf 50031738724379)) (lf 101553310987325458780586000) (lf 3391789) (lf 94565517049900)) (node (lf 11476983971) (lf 123160269275294) (lf 475143) (lf 1130485978969063432)) (node (lf 97318457409680) (lf 61030076801099) (lf 774704901707366428) (lf 1130517866417356832)))) (node (node (node (node (lf 1597587) (lf 1130507971886301232) (lf 1597587) (lf 1597587)) (lf 4094124061) (lf 1957999) (lf 8265096193911231774748)) (node (node (lf 1187857) (lf 5903651740395191353366) (lf 1187857) (lf 1187857)) (lf 58829979639883) (lf 3219847) (lf 14227996756)) (node (lf 990879889489084556) (lf 120960574963908) (lf 3318163) (lf 123153356161088)) (node (lf 90068884532267570048622602) (lf 15369789635) (lf 112159514787904) (lf 1130500272888872972))) (node (node (node (lf 73735) (lf 1130525565817438282) (lf 73735) (lf 73735)) (lf 6644392003) (lf 62129454063665) (lf 126455380754476)) (node (node (lf 11879456905) (lf 104463939911706) (lf 11879456905) (lf 11879456905)) (lf 121510062301381) (lf 3211535) (lf 15301689444)) (node (lf 14966595743) (lf 12765570287405265141786) (lf 3482023) (lf 112157703094348)) (node (lf 4228259887) (lf 1892455) (lf 524312) (lf 138004682096660))) (node (node (node (lf 1155211) (lf 8560081958509419560968) (lf 1155211) (lf 1155211)) (lf 125907571875973) (lf 137455464104146) (lf 13422362688)) (node (node (lf 84023517438318590189256710) (lf 127554489745446) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 14966989007) (lf 3211553) (lf 94565114052652)) (node (lf 87046201075363972919820304) (lf 14832803997) (lf 3473789) (lf 125351842627684)) (node (lf 16040452263) (lf 66528037642343) (lf 123153356161048) (lf 1130500273828397082))) (node (node (node (lf 385041) (lf 122055186694156) (lf 385041) (lf 385041)) (lf 126458200178882) (lf 2105595) (lf 13422641224)) (node (node (lf 85232590831888008332066826) (lf 127556905664586) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 8265082710607389065360) (lf 3359035) (lf 6040322106)) (node (lf 1417349) (lf 53332690051105) (lf 13690830855) (lf 1130496974085505032)) (node (lf 1564823) (lf 13355938164705535279146) (lf 918820090991296540) (lf 1130496976098770982))))) (node (node (node (node (node (lf 286739) (lf 16845684774) (lf 286739) (lf 286739)) (lf 135252682260630) (lf 7315742797) (lf 85767947288604)) (node (node (lf 1187979) (lf 10334978068) (lf 1187979) (lf 1187979)) (lf 57729796874249) (lf 1941725) (lf 123158993305676)) (node (node (lf 85772310036618) (lf 130856782774366) (lf 85772310036618) (lf 85772310036618)) (lf 1728595) (lf 3440961) (lf 112156226453562)) (node (lf 1324083581831888902) (lf 123709890896033) (lf 983051) (lf 1130517864806744072))) (node (node (node (lf 1409359877) (lf 1130534360165761072) (lf 1409359877) (lf 1409359877)) (lf 4362592315) (lf 7584210991) (lf 85769021243420)) (node (node (lf 2214731785) (lf 8560081966206000955414) (lf 2214731785) (lf 2214731785)) (lf 99740291233317385788735498) (lf 3383707) (lf 15033172058)) (node (lf 2214846487) (lf 1761367) (lf 3391845) (lf 1026930673720262728)) (node (lf 1417261) (lf 1876069) (lf 9329000538) (lf 1130534357749841932))) (node (node (node (lf 79791760533807327459983364) (lf 16846225512) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1663171) (lf 958563) (lf 13422362682)) (node (node (lf 1204243) (lf 8191147090228696973344) (lf 1204243) (lf 1204243)) (lf 8707854107422429315212) (lf 3227925) (lf 15436021862)) (node (lf 14966579351) (lf 6241869853) (lf 3424633) (lf 117655797973078)) (node (lf 4228243495) (lf 15638257831) (lf 983064) (lf 1130500273559961622))) (node (node (node (lf 42334217805837) (lf 127552476479496) (lf 42334217805837) (lf 42334217805837)) (lf 8412670170696942895236) (lf 8121147495) (lf 15033172032)) (node (node (lf 117658348609682) (lf 127555160834096) (lf 117658348609682) (lf 117658348609682)) (lf 1827023) (lf 3227943) (lf 918828889500385324)) (node (lf 1335331) (lf 6510338135) (lf 3473791) (lf 137998105485324)) (node (lf 62126769446929) (lf 66527500738633) (lf 116558702215196) (lf 1130525562596212762)))) (node (node (node (node (lf 1204357) (lf 1130507971483648042) (lf 1204357) (lf 1204357)) (lf 34638576050203) (lf 7584194605) (lf 7896125283639350624284)) (node (node (lf 1302667) (lf 1044931877552914452) (lf 1302667) (lf 1302667)) (lf 14027399305) (lf 7449862207) (lf 13691125836)) (node (lf 18143888236557) (lf 14430150867) (lf 3178833) (lf 7516930106)) (node (lf 10847144907794593103878) (lf 1153045214564941984) (lf 4295442439) (lf 1130534357481406472))) (node (node (node (lf 4630683653) (lf 16845881406) (lf 4630683653) (lf 4630683653)) (lf 1441187619047702576) (lf 16040902862) (lf 11543248940)) (node (node (lf 5436088337) (lf 114359276273686) (lf 5436088337) (lf 5436088337)) (lf 1679437) (lf 3293449) (lf 917594)) (node (lf 6375596059) (lf 14967038103) (lf 3391851) (lf 109959216758856)) (node (lf 11611234445) (lf 13134604255219359170628) (lf 954848888546885656) (lf 137999849668628))) (node (node (node (lf 109960827576452) (lf 1130534363923857512) (lf 109960827576452) (lf 109960827576452)) (lf 55531042086981) (lf 679987) (lf 737338)) (node (node (lf 10403111059) (lf 114359947362336) (lf 10403111059) (lf 10403111059)) (lf 6376005711) (lf 3277079) (lf 94562295431212)) (node (lf 35736342732825) (lf 6241820749) (lf 3539321) (lf 123153356161114)) (node (lf 11879702695) (lf 16040911015) (lf 8053587992) (lf 16845553686))) (node (node (node (lf 112711552966797) (lf 6272586616372495335436) (lf 112711552966797) (lf 112711552966797)) (lf 15503909065) (lf 2023655) (lf 917568)) (node (node (lf 18143619751945) (lf 122058542137406) (lf 18143619751945) (lf 18143619751945)) (lf 44535523156041) (lf 3244331) (lf 1008900880974168108)) (node (lf 1368227) (lf 123710025162911) (lf 85766202163207) (lf 138003608412254)) (node (lf 11216124835161333678096) (lf 15638249672) (lf 10469851164) (lf 1130500274231050272)))) (node (node (node (node (lf 1335435) (lf 1130525563669954602) (lf 1335435) (lf 1335435)) (lf 11584834534455803985946) (lf 15906676941) (lf 918820093004709916)) (node (node (lf 1695903) (lf 14898937876) (lf 1695903) (lf 1695903)) (lf 1663051) (lf 2105568) (lf 123159530176596)) (node (lf 88521223397517) (lf 14430134419) (lf 3490135) (lf 123151745499200)) (node (lf 58827831877675) (lf 7181475939) (lf 7114014731) (lf 1130491476795719692))) (node (node (node (lf 1155205) (lf 1130534361507938372) (lf 1155205) (lf 1155205)) (lf 1597507) (lf 62129856913489) (lf 11543461932)) (node (node (lf 11879456909) (lf 6272613645666841002010) (lf 11879456909) (lf 11879456909)) (lf 44535388921869) (lf 3260685) (lf 15033253984)) (node (lf 10805829787) (lf 50033349713947) (lf 3309935) (lf 1008918473160212556)) (node (lf 1433647) (lf 15638241477) (lf 85769423388696) (lf 138002668584980))) (node (node (node (lf 221195) (lf 87970057289736) (lf 221195) (lf 221195)) (lf 125907840344261) (lf 2056419) (lf 868410)) (node (node (lf 10182728842672787832836) (lf 8560289137286418513952) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 7449862223) (lf 3277083) (lf 94565114003500)) (node (lf 53330676293657) (lf 15101305037) (lf 3391869) (lf 123152819372128)) (node (lf 12819226795) (lf 62129454243941) (lf 123151745499160) (lf 1130491477735243802))) (node (node (node (lf 7527046286980976582794) (lf 7453250294686092181516) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 126457663258818) (lf 893021) (lf 13422510152)) (node (node (lf 50031738740763) (lf 114362363281476) (lf 50031738740763) (lf 50031738740763)) (lf 101553901283135817486237712) (lf 3178801) (lf 94566053920812)) (node (lf 15235113123) (lf 1008928926440472734) (lf 1138746) (lf 1130488177992351752)) (node (lf 11879694480) (lf 61030076604459) (lf 774704902110019612) (lf 16845635616)))) (node (node (node (node (lf 1597603) (lf 1130514568956166192) (lf 1597603) (lf 1597603)) (lf 4362575917) (lf 62129856929895) (lf 954848890023739420)) (node (node (lf 1140957193) (lf 7010456384819777716246) (lf 1140957193) (lf 1140957193)) (lf 58829979607107) (lf 3252619) (lf 14228062292)) (node (lf 120956816408716) (lf 14765695186) (lf 3440993) (lf 126450951569472)) (node (lf 90068884532267569981440010) (lf 15369789603) (lf 9328869440) (lf 1130507969470382092))) (node (node (node (lf 188423) (lf 1130534361910591562) (lf 188423) (lf 188423)) (lf 1614019) (lf 13577312605488510992464) (lf 11543593004)) (node (node (lf 14026940553) (lf 111061009776666) (lf 14026940553) (lf 14026940553)) (lf 121510062301325) (lf 3244303) (lf 15301738596)) (node (lf 10671579287) (lf 1810525) (lf 3359091) (lf 1008922871206723668)) (node (lf 7449485359) (lf 61029942616103) (lf 15301640216) (lf 1130488178931875862))) (node (node (node (lf 1269899) (lf 104462731952136) (lf 1269899) (lf 1269899)) (lf 125908377247941) (lf 991349) (lf 13690830912)) (node (node (lf 10256777031044749778950) (lf 127554758180906) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 16040730831) (lf 3244321) (lf 94565516705836)) (node (lf 88521290514576) (lf 14832738461) (lf 3506557) (lf 125352379547748)) (node (lf 16040583343) (lf 62129454243913) (lf 94568469331996) (lf 1130507970409906202))) (node (node (node (lf 253963) (lf 127552744914956) (lf 253963) (lf 253963)) (lf 1646665) (lf 2056429) (lf 13422690376)) (node (node (lf 85232590957989897477251082) (lf 122059750096976) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 941365585509941392) (lf 3391803) (lf 123151745286202)) (node (lf 1876141) (lf 53332689952801) (lf 15301959780) (lf 1130500272620437512)) (node (lf 2023615) (lf 13355929156955920744490) (lf 85767947239452) (lf 1130500274633703462))))))
set_option maxRecDepth 524288 in
private def p17108 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10c24f0c07f030b077c115407f9302048c03f8185129e003c494898100fe0614091894f001e017c0828481131f276c090498d8fe6049c3e54185824626344de81850176057a4c6c929030b07f43b0407f8c7e2604424896700fe06140c647618ec21efc09287c0831b048c3f68125024e1f6c4b187c480ff260403f807b1092259c0fe8185031a264a0c2c1bb030a01041fb898f077a24f621082e1127926060f1849892a702144c084ec8933278424c456b817e0a3c029449f85aa0b4417087a110720a3c01889528933013442487d303fa126424f82d513b9127e42487d303fa013424c80ad093e1df402c84a2893f01840eb81a50036059c4ba898d00ae1dda24cc0ad093201840eb81a1034a261c00d801f12ea127c49380570ad603b43df449f85960b4416a82d7055a20e441e80b90292026a24cc49f09320b5417087cb01da10ac2e149e385c2204224fc0590ad603b43e24499815a01040df8085097612fc24c849f0952139c25187c501da01142e1800308520622251c041037e128a4cbc49f09ce2592026c7d31092278402684f9132e26a617087f2932f01040df805b05aa021425f849f09ce27ac3f6892780c2075c0d28167131901364f081fd037e04ec4bc808b012202640eb815f021626a4026898700de045c15589ed13c602a44cb877d0eee249c4ce49ed8f0a02a44f149a985a20b5416b82e110720e1441e404d85c225e40eb8041037e01343c2881101520164251c0850946259224ec54109cd0136085897903ae026409d81fd008206fc4f68117009a0fdc4f180a9132e1ddc49386ac809b1f144d4804d093927b602d8041037e279404284bf093e133427389eb0f8a26a44f449eb808206fc4b249e98f8a1ec43be89e781d6036a4f2c0a901461dc24f1c9990082021425f849f09ce25943e289a9093a20424f0c0330096277e044808b045512b626f854109592776170878492c301044b049db8166012a4ecc2d513af0b8440147d383f6201a390c03f010a13ec070471f8162021227ec56509f913e605680a90ef1138e38f84230e41127602d89930fb6021425e84bf093a127c26984cd01fa038419a832706f2205a026c967013a02b405880a901461fb4409877d0f3604ec018804d00ba01d417c8162831b259c0a087b112f6042c02081bf022e1e6c0158069096212cc24c849d09c613e40c681eb884607aa3b0c12702561f5a1dfc45708a60f4c3e98439077e1d824b0c027008924662a984b28a7f25840f5445188a211ec48c853e8ac711ec48c856293ab271442049d3938a1e92493c9270ef1274605c89cf806e01c24e4c05b139201040a289c5102e04bc4e5c9cb0109272604e80b10152028c409877d13921e6a4e6c28f137d272e25f849f09ce0632272c19b09ca154c27649c98062271e147804c8947128c27349c585ce26ba49ec8030f0a26dc054893c938712ec2a884b0938301740188070937f01344dec4810062047a15dc2d9057526ee25f80849373059c0d249b782d2062215dc05d057526d600d81a49367075c0d249b1822e1fba4d7c32f06f126b616a82e1103d26ae26680da9353031c06689750fb5269e36481970cb12696022800101b507b60f682d10f0d268e019804a9343150426647218e4610a439044fb899a128e2a084be83db06fc4cb8787010a10ec26181ed094613ea4cfc2db102526761fb86ac93370fdc3e5499980ae01643ed4997816202a43c349958fba04ac3e349938fb604ac3e24977807e25da4c8c53509ad263e31f84290c7926360dd80411317021425f849f09ce061a4c4c12b01b5045e08b897a930f11fc0da898580c2075c4c1c171034926062a984bc92ff04ec4bec1d10455257e042895f09b525ee02f810492f304ec1154977819a021425d84bd097e126424e849f09b6134c266815b01fa0d8c06e49758282253a4b9c53509d125c606d804509921544254496f855e0a824b3c06112cd0aee15d82aa925f018c497496d894613aa4b5c031009514be2ac852e92d313ac04284a30985259e0eb81a092c7017c4b1496582d2061a4b1c0cf021107a60f48961810a13dc4afc5510975257605881e909ee126425d8085059a255a4adc10d0f792566169895785c220fa29dc16f03291296252853a92ab00d414949538166013a4a8c2ed0585253e02f8108929b0b9c1bc494b85ce0e2a4a4c0970455251e2a184a7894e158c2328494928b0c3c18f4943861e147e1ae831e83cf117c23a415583ce055411a438187020c162a385490a3d0bee17d808d06090c2623183090635250605e804a927f091c15442e180c60b8412382ac927b07ac271855109ed24ee29a84ce927309dc49bc3c1078a117249ac093004124ce23d85290a92156a0b9c17308b924c61708274925f0b8c156492d817604e40af492b85d6026a494c0bb0095249e1c2892082cb0d5c164416182ca02240b04925818207da154c06305c20aa2491c47d09020e521c4c389070e1222490c785066a1e2a48fc2db05120dce11f827686e30dcc04b8370870b04f41c282dd06e90a4e05f8293009924760c0817b0041246e1af8488923315942aa491788be11cc1d685450a4f1564293433d86d60cf416a8490922b124c489c543122315942b1490f88be11a423a410381a6040a486c31106260082485c4090d91110e20781e50885) (ReplayFast.packedGroup 6 0x44407e4a1d828e0524503c453040d27b604a808f02ce05a40d287c493530b544d444e387ee203a257c1c9007a02a404284bb097e15442a084f709ce07bc0c4841f077a138a011c02301be02544f684af0fbe25e43eb49ef827a05243f844af93da12bc41744eb84ee09fc02444af895e008c04b809512f213ac0e48a3089d700f406c8123008613aa4b9c97312c927b606c8453044a081a275c4751426133c29a84e909d512be04a8097146e008c3f5813d101202544bc818b891e2002011c02303161f4a011c82f0046048c07680a7038e12ba011c0df004603b43ec80cd12be1ebe08687ae8f73025c04a8430889f033402b844f01f5137604a808f02ce05a4503444f89aa134c2a08553099a137406e81af82b60c9c1bd8370804703b405380df024600f4227818b0fb2015c50984c9099e154429a84a9098227b404280a70112023c01e8045004600943cc87b900e21ffc0d789ee8fef00943fb49ed93da20240a48801045a28743ff418b81be048c0448095134a062c0fb87dc8317048c4d2818b01da029c01e8a13099215442548a2f0f3a009402249a581da029c0dd84ae8fef043c03447ad939e206a227c44f0902052c06f811d031700f407681230f5a284c26485510952133c29a84e901da029c0918097012a00f42578045037607040e480031446062c0d683bd086a206a3d6c0ed014e037c0918095095e06ec0e087dd035a1f6a227c0df021603b406c8123007a1f6402b80cd142613342a084d501fa275c22983351012052410340df88a604fc0a08207012e025450b8a3f089e28d406f444f80b2016c4f140df942e04dc0a08123007a1eb440787ed014e113c06f8084889f285c04b8095039610c440d40df889e04dc50b87ed01da029c51f8123011e00f425f8541099a036c06381070216037a3d6c44f026e04fc3fb89a5089e05040918095011e00f43d681070036031c06d84cf0a6a130404281c3038a06541e78832934b027c4d24a41838606e440e47ad821628fc0a08123012e025401e8a41134a037c04281c3038a10c441940df889e04dc091803d097612fc2a8854109b6133406d80df01921eb41b3815a934b03c40268137012e025405380ab0fea1e5c15d89a50fe5290609b848100ca048251fca17089e04dc0a18141024600f441887f9102e029c0768059038628fc04284bf0a82133406d80c90f7528fe0a18a3b947628f6170883c9477025c04a82d512e2213251cc3f7107928de218880a946b0b5c21889589373072c40d49a587ee28c24b8c3cf08691fde3fb80ed0f5913ae04a808f12ca061c4dc87ec895f00f4257851d09d6061c003800312e112be01e84af09a22692519c2d712b128c621887fa945f022404a81f6889f04fc0a087c9012a113a516c1ad0f2528ae16982e10f9528a61698084944f0b4c4fe4a2593421352279c51d09e5288e4068a2180c2260a50fca1f0fd1273e0b889ce943f083c40d41ad80ba06b40d04a1d859627644058a1b83a610c24e1c9c301092866013803d014e043402384c5898a035a50bc0610b01273e03089ce8fef03ac3fb44ad895a056250ac0a7013e1fbc3dc87969427033406d4a11841e0662506c0c11419283e0a0897c941b04fc229897f0f9e081a505c0590331125624a8084842b117c10a410580be12040e781f1011202dc090810494130864113822e939f07340d244ff8ab213fa4afc03d014e049c0ac80db1342137a278c53509e11fde07787c0897313cc28e84b88f9f073c0fb41b1816e06c40f847b980ba02dc0d889ce8f5725fc3ee45078986141a2c0c17503aa0692227c13f089d11ce239847b0a8a15642ab4547801e00c428cc121020d13964af815c892b14d426044758f9e1fdc0768788889f025c0a187d1091e0cf621887d4860b0c141c1421588ca11ca0f1c5590a3101363d586570cda0864113814b009a1db411885050a0e15642a484ff0a8e085422584750d9501362c187ab09ca04dc08480c7001e045c32b866d0432089c0f1814b0d5a16044bf822b011606dc0ef82310a0a14242ac850b09fe14642b482150096113c225833d092a04cc1b4804d0e421e7404f877e89cb195c33682270f561f7c4bf813b04561f740db81d703b61f6427281e50d91130e2a48546877f130c04241e38f56195c35687b9131e25fc4bc81fd03f61f1c0ef87690f86212436583bf08ca0f540f1498f8fbe04fc3e447ab8cae1eac3dcc2270cd91eae2c1848114121eac3eb813f028225d408287c10f5a003c09085c313b603ac3bc47ab8b861ee4504858309021eac07781fd0f7e1dd40a08975020a003c4c747ab8f5204fc3d547b98b8603a43dc45118ab21442504c7f10fbe04fc3e487b301d2170a503c1a5101d281621d871089cb01043ed899902d213944b24a03891e1f9a500c19f09de150427389b713ff0ef421749fd85c220aa4fdc82b05aa20ca4fcc05f0346068400d8095129d258e0b381a2894f04dc08b413f827e258a24cc0270f650db616f843083c7078c11284730932150c1b684a6898b13142a984aa93ef1f6c1fb87e0924324843bb49f581ee0db43f349f385d610c24f8c2df013527be0dc81bb0ff927b616989d680ff01fc3e949eb83be10c23c8c9eb13da1e44086879493db045408787aa93d71eb43eb81130f2d2786165843080ff01fc0ef89e1012e)) (q (ReplayFast.packedGroup 6 0x1eee170818b0f7628ac0668101043a083c108876d106220ac1fb82a7054a002c11d823d06a6122c518819a8f771f5441980cd041e0402227c0f901be008c50b89990246025c04a803d13de05240a381af0f72256c17087bb1356134c2a984bd010a25dc4fd820f0e1a113c21587fa935703f407f80cd041e1f223ddc095012e1eec011495b8f7227bc0a3814901f2037c0118a171332048c01e8a2312b60b844bb89fb019a083c3868101085613544d587fa92b7288c3dc8095012e008c4f78149035e051c07c80df142e2664091803d010a12f42a984d309da14344ad82e1145603340808a35841e20ba515c7c90f960a7c1534a238f72025404b802313de1eee0a481af142e1ea43dd49ef804627bc04a809703f606ba4f7c7b9004628ec07c80df142e2664091803d010a07ec25e85530a1a134c4cc812313de03fc07e80090316083c41982e1054e20aa4f7c18b12b627bc3f8810d0f6527be107870d13370b844b4c48f1471256e4ad87fa8317287440740f981be008c50b89990246025c04a803d01f204e409d813d149206bc5238a3b041e021425e855309a613b428687b905c205140c58969019a03ea4b4c1eb05af123c41e41eb868e083c1fb8335066e0a7c0ce819f05461dbc24682231469062e3e883350f9505160c5884c81f3008c0918097012a05140a4814703d606bc07c896905c225c44fd820f12ee113c16b49778faa0b543e5444f807a113a4b4ca1712e21ea20d7c1af038607144b88832835f285c4078971137103e60f58145028e037c0118a171332048c04b8095007a021425e855309a613b4170897112d203e407d8007019a067c4cd87d481f305140f58969097e150426684bb0aa2136c0a48361024603e410781af0fe125a625f8541099a008c50b8a230fd907ae0f587b912d20b5e16b87fa92d304344ad82d505c21ed23d4c9e305aa206a0f5c1450292008c50b81eb0f5225664dc89588f5305140a481eb01ea042c06f8023142e26640918089011e00f404284bd097e154c2a084d309da143426687bb05c21ea43fd89ef0fe60a7c1fb82a3033a0abc03381a700ee1e5a3d4c147024600f408689690f511eee06f8023142e2664091803d010a12fc2a084cd101e28ac40d414581be008c50b8999024600f45238a3b028a07ac42481c5010a12fc2a084cd0f761f444b487f88f771eec0118a17148e037c0a281eb1092071451d899902460cd417087f30f9603b44bb47bb8f760cd417087f3021a1ed20f5c023012e02544b84145804628ec50b8a4701be2664091803d028a292410781c3010a293425e855309a613b43dc80fb000e067c52581eb109928ee04b8095086228cc51d4a4d828a1ee452687bb8ff204343dd4a4d9492292e19a848f12ad292641882e1066a20aa523c9e3066a205a522c3f71055290e210870e947f03343e24959901e071441941af92b203b40d78a36943b287440d4a37807a03b406e4a3582da05ac518c41508a128be0118a1701be28b602689f70fd10a9e1fb82a69447037c0118a170fb6048c01e8a229457008c50b87ed01be1f6c091803d091e205c511c14712d21f124dcc1c31371113e076844e853f070c10780090016040414f819e9427123c41242d785aa26a416b8a12943b123c40b4a13827a28f24f6c3c7032926ae07680cd130715044d5495f81da257a4b4c0ed1425256641881470f911fde25d808489d708b410786ce895f29040de880e8047025c04a843100450446107870a8047008c0a2811108b311640e481cb1001116640581c71065044622c80230272051450e8095011e04443fd8833109a12bc4c1881a895f037c3f48057024600f44ac8085097a154c269820f12b603fc0c5c33512ad044622c8023028a287406f8111101220c43f3818b102e083c25784dd85aa28f2257c18b102e05a406f87e700ae048c01e8085097a154c276819f03d70fdc51e418b812a023c4c1411188b2008c0a284eb022212bc0c581eb028a123c26e41eb85ae048c01e8057010a12ec2a884f7028a06242478095011e203c40e81a1034e07aa257c023028a037c24787de8223008c0a2813909d60b5c06f812300b204443ec87df0fae1f740b4822d095d13ae16b845901be1fdc02687d909d60b844fb44eb81be048c04b8095011e00f40d281ad003e059c3ca8055004a02140c484bb077a154425484ea8fef008c09c81450fee123c3f847f785ae1164091803d00ae021408884bb0aa212c40118145091e015c04a808f101e06840d681a70fee1e7a19ec48f101d044616b8459024600f402b8085097a154c28684ed09a6008c09c814505c2015c16b8123067a123c40084dd0eda20ac19a83f70e1a066c15282a7041608442458110867b0cf43f8476987ee1c3222cc0230272051450e80df012a029c054809f01561f5c3f887f90ff61fbc3cb87f5035a0aec3f6833d8fe6083c1fb83350e19008e50e802301be048c04a808f007a1efc3e187d100ae27b4515833d0f8a069400f87b90faa072422c81890152027c51687c688b3025c2298459077a0cc413e418992d2062219ec023012e025419e80230f86070450e87d1145627b406f87bf00ae1da40918095007a0b843e5833507ee1c34245848f041608443e489790f82029c04284bd0aa6134c276850d03360a941538111882a002411d823d08a2) (ReplayFast.packedGroup 6 0x12a40b5c03d14ad0446176847d09020e44012884d0ff61eb41bf811080fb1e7c0d6880e804b008c012816b00fa027405380a9013e02ac52a8a4b149a07444bf805d0fea03de16e809a80fb03dc03e8025004629441bc832706c203c40218a59083a297452d81bf14be0e1417089c50ec211d43e98a65135226b44d2897694cb015c01e8085097612fc2a885410952133453081d714ca128c02287c500020372532ca4b0f8e298e0668a3694c3008c1154a5f80ae008c40288210f9a0b84095883905aa128c493881294b70a6452e4a5994a22964424497993d6212203ec07d01ef07ec52e407d85da00940118a5106ea0de4193848108fa296c42482d114ba297c0df89c5072a25e40eb807d0876298407b865894c30b4402b88070946205203ec05701e2265403e87c694bf0dd4240847d12fe0e5252ec16b105d296e5288a5982d627ac4174a57800a012252ac82d070a1fc2102c0f1024a1d8410287f094a7018c1564a5185ce00920e4c6c508521b220dfc1bf03921ffa0b5c0250046114c112816b013a029c054809f0156292c526805d05ce293c49249d593aa081a527c1cf013529363d183850f2d292e3f783851041291e52283850fda06b43cb4a458f4606b44094a3f903606b43d34a3b841e0fdc32b407989a613b4286807882d70b840b54a3985a228c6388895693eb018c1568241055611fc0e782d9013602dc0b2416b907600940b582cb05aa27d43888848940308b4380416b9402070c0968057007a021425e855309a613b4286816b004a0b9c4248711146128d60e784309463009401182e706f20c9c50081c300ae04b4403816902da1eec0ce47cd93aa1f323b3c03d01f106764e287d482db04b402b807c82d720ec03cc20f038604b402b833706660a7c1fb82a3033e16640ce82af082a001c0b6816b034e123407d810b0446019c2288767006e01e2517c2eb0e21288e16e82eb108528065008a15942e2052500c02513eb08944f7c02308a624964e282069097120423e82e706ea026c06280c107291c860e58057025a008c4e282e70f8a0de406683270e411c460ee843089df0bac06f8814838b06f40e387fe82730bac50d407d819a1c82012c2e1027207144268057107a009405380a9013e1fe441287a512fe20c40d6881707ee083c03e81eb839e249203ec0a9104a027c3d281ad102e01f4426880902d2067c277854109ce07ac211871083d701f401e89b6835b07340d6402582720714426883d05aa009441881eb102e0fdc42581fb1011212e09c81c5109a07ac40b805701e20a6441284a313ea195a14cc02312f907ae01180f383ae08aa012c139038a213416a8057007a04b40e58085097a154c26984ed0a1a009450b881707ee083c0f5819f000e03ea012c139038a213416a8057025a00f40e58085097a154c2768809004a205c1fb820f02d2067a012c1c5101204e442682d500ae04b401e81cb010a009441280f3087610e4420884b1442022c04c828d05fe0abc14c496587ea114214cc2d5010a12f42a9850d0842108c151800b031103ce03081cb0a7e069c0b881a2804b018425e8553093612ec2a884b1038a015c01e81cd035a06840d287a5034e059c012896500d20a64079800c935702340fb42d980c60b624b8c241016e0b2216cc2d9018a026a0e2c2e103892596012806c838b0cd409c8a33025e015c41f81c512ca20444b8882b03b607443ca89ee92e30cd409c883292cb071409c833513551e5605380a90f2a1fca0e2c139066a20fc5108811038a28cc0978057007a259404280a701521fcc40f897f12e1259609c8335107e288440881c5097e15042738833105625940fd880293df200c251881e935720fc0eb8971891e20aa4b2c03d12c920ce247883e82730b84419813900ae00f441e897105be26ac0db81d303ba077c0ec8825101220c440b80a902d204b44f7829d140127be16f87bb807a1eea4d5c36d12e320cc41e8057007a210405582cd086a02640db81dd03be07644048831102e05a409687ba906710d419a812f00ae0b84419495b8152027c3ce483383b207740e981b7013200f4408881f100602a40b4842f077a0dac0c442f78a1e0bda3ddc9ff03111e564bf881e89d71e840da844f835213aa21ac2e9086104e607b8139089e077c21a8830889f008c21a822b106104e609c844f03be2922227c2e502720cd40118185105510d602b820f102e01842c081d9089e0694404883d02ce071c21a836d108110d601e80ab059a06241de82e908690b96172843082730cd407b8057041e291c030858103b206940b3844f06da04e2227c06103b2069400f82e5055904e601e883910060ba405582cf038e10d407cc3bd0311037e0ec84308047025404b80df01f2027c05580230f2a1f8c15d8431145d008e04b8095027204ec09e82e1089e10c401187bb106220f4426820f0ed11eee011844f05c204e409d87bb0e1a20cc2478a449067025404b843110911eee0118139027628d2011c095012e008c2188139027a04ec50b818a889f025c1708139027a04ec04a8a490862051416b8139027a0cd4422413981f202a406f84810236285207cc023012e025407c82e112e228ba07cc0df0046285c4cc8123012e025401e80f9089e04e409d813d035e28ec04284bd0aa6134c276850d12e21eec07e89ab147d))) (q (q (ReplayFast.packedGroup 6 0x2014409882d038e01840ec81a5025a059c178412f930a267440640498046114c02482cb05a20b341678957147227ac4924049804a0cf4424804908761aba024c005067a01240fd8849037e015c0788023007a1ffc0c48085025e26544e28824831300f425f854109ce0624406806103ae06940b3818683130b8440f80251339012619e802509c6062450b820b009210ec387820f1029012619e8189142e256402b803d004a138c105812d010a12f42a9850d09da134c25d8551095203c40244189853e008c158833d08b2138c0128057007a0a844248801041610ec1028061077a14fc0c481a712c50a8619e845900ae00f404284bb0aa213dc2718025054210ec38781ef844e07ba150c33d10910a7e271833d004a0a8450b8959041604b414f420b9092203c21d82e104150a7e02b803d010a12f42a9850d09da134c25d85510952285c19e802501e20b9c14f42a185ce03e4012833d09c60b8422c80990126015c01e82a1109220ac21d87530a7e0fdc0d381a1101d0a8619e82e70132024c15081a502ce1d84178c057007a262a150c057007a021425e85530a1a13b426984bb0aa212a419e802501e20a7e0d7848f0093255c40d8a1f053e012438782f10541138e0028822867b0cf4245c2e913d50cf619e841d85d21c4219ec02305d20cf4158c12d02560ac219ec33d05d2015c20e880101be06ec15a880e883b015c01e833d037a021425e85530a1a134c25d855109520ba4012842f083a083c02481010e1e002400382f10ece0a844eb441d85d210bc21881d9035a0f0c1438818867b001402b881d025a0ba406f8711101a1ffc0e282b582d21eea102c43b04090ace40e823d9426209a0d6c0570ffa27fc0d6420b90560fdc3a94049804a015c01e810100020122102c75308521d420dfc1bf10910446107864e800b00940118005039e04441658205086228cc42482d50416031404d842b0b4d082e420883913ea0dd2102c2cb05a20b345184111800a073c011822b022200140e78a17004a008c1598431047a082c10282b4847b20b442480c505b208f404d42b5867a206a159c2e705d2084420e848f035d084617482db108508161078593091e026c0628842822300140118211022204b4095820512fe0ac607c89af0f91044608881fb000904461088005039e009401181110e22082c424883105c2212c11ec4dd1055082e0e78a17004a008c0d78815041e164c42541af902e2134170820f0ed220f2088c057007a084400281cf035e021425e85530a1a285c012823d02221db4407884905c2082c4154111842200140e78a17004a03c401181110182026c2c9848f143d04461b0848f022108f61088a350009084600281fb042108ee3a683670e89084610882e701f108460028a1705d225640128057007a021425e85530a1a0ac43b6880f10920b84173882b1062082e1fb89770e1a0a9411d823d0422082c24582b3056a1142158c005142e0ba44ac8057007a021401282b1091e138c1078a430e19138e173881681f304b40978830800b008c4be80f9000a0b2c50d84b185c227ea002c00501f220b402b8023007a12c44188a5505ba049450d837908b20c9c04284bf138a15043e484cd14c512c600280f9105a03143b68801004a015c011803d025e12c450d84591092021425e855309a613b428682e11056137404d81cd101e05a41fb82a70e1a066c1528009047608f4108820b0916105407e835308a1137603084e30b4d12c600280f9083b0b6c41640f98046114c07c8925083a28cc26e884c883b0b2c50d40f993de03e450d8761000a03e450d8459004a0b8420e84b1041e25a438644b180460b5e2478841102e031416b441d825a015c01e8085097a154c28684ed09a6009442187ad12ae03141078169053e0a842c980ff03320abc033810b034e01dc3d340f9800a0ba416d8841091e210a002c82f000a0b2c16882cd1436255a002c12d000a0bb40128057004600f4240847d01f20de41ba83271436116404284bd0aa6134c276850d10920b844e2816d14560e5439080c105af01840e6809a82d7018c15540f985ce00160128057007a001416782d71062200409782e11056286c22c8849010a12ec25e85510aa612a42868977046e002c0b5827f01f209da167c2cf059a28f216bc005143611643b082e100ae04b401e8085097a154c2868025083a12c43e982d7109112c613f8057025a00f404284bf0a82139c11b800b106e09da20ec2e1097a154c28684d3025a009402b841d108a083c07f810b05ae008c2588110908b0b843e9c4bd0aa614340128057108a1eb2258c0c102bd06b601e808509761544254804900060622002c02500ae00f4049809905961f4c418876d025e0b84174882b08b2212404284bb097a15442a984b109a613b42868977000a0024005823b047a040407e821d035a203c10883f703360a942458415056611420d6c1ad03421e7c0d382b700d925de15382a1101e0adc0d6879e85af0a9c16b4845891e20f440b82a1035a0adc3d247d3807a0ba41658057025a116404287d3056120de1de818e8fa7123c42242b1897a154c27684d3025a015c4ab87ad053e0ac23b0c809091e202a158c4bd0aa61434269812d05960234049802500ae255c3d682a1041e0abc15882b701fe20dc3d3810b007201ca20ec4bb0aa2) (ReplayFast.packedGroup 6 0x12644b084ab0aa612cc0418133024e20c43f88a55022e1e7c15b806a81070094021881d000a263c3ef805f004604243d980eb013e25842548551099212ec0dd805b018e00f404280dd05960b4c19383791061010e1708005009a020c09a8a17008e04fc0808083026a285c023805f004604240638025013e04fc002804d137200f402189570f961ed440880eb00b2059c215808482cf00f406fc983097d010e0418135142e011c02f80230212031c012809f027e0014026812f137200f402d80df0086021416982d5053a0b343de884d108603ac1c287fb045a1722021c005009a285c06f803d008612fc2a084cd02ce0fdc4f4416789761544254803d0f7a009c0b341358106116401280ab0269059e0758044826b001401187e9008e1f743f087d900b60b5409a8131001227143df413581520184002804d007a021425f854109ce272c0c3841f02ce062206fc0df0fa904be40f880d07ee209a041c2e90e22020a06dc62f044e18b2041c083015704fc503409f8046029c05489b112b500a609f87b10f8a00a43fe4083800a1f92040ca41095e2032014c0eb12c10096002804d013a00a4424802507ee27f2012c029004a07344074029813a008c240847f0052027c50b81cf0102020c02382ed00c60aac1568971149d027e170809d08b200a4002804d004602ac02f813f0212020406381cd01b6027c1fb883a813f04fc40887c50262027a06dc03d0faa206c4058131026a25cc267409f80be008c08480c7027e0014026803d00b60b541fb87b10f8a03ac06d84cf0a6a130404280a7013e1fb408b879a8157001401187e9008e01840e6884b140502062408080808f00145164029800a01340238029142e08444cf83f705c20b6c41c4083800a013401187e30fd20b644fb4029800a011c05580090132024c04e802308b204bc09f81090036031c0d282e100520b6c041412f85b61f8a055c09901260014026802305ba288c17187e3107204241fb801b034a204a023c0990126027401182e7035e04bc09f81090036065450b89b9000a002405582cb009a00f41e38a1d00b2021425d85510952266c02341c7891e28f2023c0ab007a1f543de884f004e03ac1438046835f00141738009013a116405580990126008c097813f0212006c06381a505c200a61658005009a00f40148059010a12fc2a084cd026a0fdc3e589e70f6904d601e87d513ce1ef2014c2cb0132024c01e80430052016c04284fb13d104be002804d0fd20b844e789f6820304c43ea87cb01bf0fdc3e240b7838e1ff2040c05f12f6020404d409d83a610d2041c0050046029c04f80ab0fea1e8c08b87e2810302dc060812080fb0b7c50d4025800a008c3ef880f00be0092014c00500461f844088025936a0422004c131026a1f4409f87e6800b008c0128005013a02a405580090052256c410805d05761e5403e812f109101f60ef89f080530a64004c07d004a0014054809f0156002401480810f3e212415d899d10550206012811100fb001405480ab0012029c03e8a4b056501f6002809f00fa001404f80a70156291c0048a3f00460b5c01280050152027c055800905b600a6410882d10862914107870d07ee0762004c00905be286c00280a9004a0404088881c80130014055809f01520094410882d02222912002c025000a00240418029010221240fd81bf130a06bc3d440818052002416589ea80530024002802501be00a451981bf03de0204107870d085621341c287fb035b08b437e4081801212c4014c009005201260ee89e08053081406f80090102020c1658049004600f4021829f144e2004418837914aa0e1419783270f9211d40668a370992133c2a88535095213a402289b700520ef40d6429f81be083c012864e841706a436a420580120b2c024802308a61c44170883905a6275206fc0090046114c06f8a3310920b543d480610b02249451e41ef8012012442182d503b30b8441c41bf935a209a06fc00901be278c16984ef102d037e16580de8203203407fc1d914410026002802509c6002407f884903f606fc08081af807a010c32786ad0852065c1fb893c8203001400480ff03f606fc42484e3004a015c078803d130a1ff4356842913c627244c989ca81ff002403bc1df14c100262718049000a009402b8023007a082c07f8a17095e021425e855309a613b428681ef040a0404416884905c220ac26e83f7054e0a94004800b055e03f40cd810b034e06a43cf80b900ed04061058057041e040406580cd05c21ef4515848f138a06ba102ca1501fd07be024820b00ae00f4271800501fe285c2578085097a154c2698205053e07bc416429f83ba01240128057041e0404065836d0f6d081650b881303df0b7c38841ad923e20a207fc82f100e01241058057007a03fc22c80850976154427b84e3004a272c4248429084607bc38641898346069c29f40ff8092082c002805705d2062452081ad01fe0ad440040ff80ae00f404284bd0aa613b426982e909c600941078593020203fc003810b0332069c0d487bb040906b6024820b00ae00140c48a4105d20ad4402418985d2062406f880e83130624024820b05d2138c0de80df13c61ff40d6827f00ae00f404284bd0aa614341748025086210bc045876705fe002c4b7420b825a049452a80f8840b27443cc41898092)) (q (ReplayFast.packedGroup 6 0x1fe20b3c22d02ce123c3b787a50317043c30385fb005218220b3c84d0f4e0cd40878606826b07143f781bf104e123c41281ad0f3a0284510809906f20c9c0b689c50f8d044600480b703c2059c09a81990222017405982e70135044600480b702ce120423f81b5023a06340888135001207140e682dd06ea0dec0c541cd88fa120409a82e701ed063623f81b5038a206c3b587fd0fda1e6c020822d021e063430385f70bf618241a083370812086c106848d12c90666002878f0efa1de41fb820f1401059e2298827091e249441240b781fe1ee405b41118fd6113c3cc40b7801207140968057000a02dc3c28803102201040b4820f0222059c408881f000a1e14240847f036a1e840d480a30daa06642768553097a02141b5883d070a20e416286d305de0ae4368828b10690446408820f000a1e1440f848108fa1fcc1168111016600c40e382eb06ea271c1ca41c78dfa120423e883d06ca0e3c37f41119022207c23f84ea816f002405b81c7070a205441181cd02ce0e14002892102210736107800908fe06d40a280051242082c3b841c7816e0b7c00481c5025a015c0e387fd0ffe1fac107822d015a163c38086fd053a0cd4042880909760dd42a8837b09b61ebc0ae41c7801202dc16f81c5026a0dd41bd818b004a06ba0dbc2f9009d06be0028788835b0014012877e831701040968057090211fc0da811d031a083c0b481ad031606bc3cb81a901461b5c0cc829d12a506be0d7820f0316120423f822d0e020a6c01986fb05260b1a0d7c0050ef2113c3b841ad800a15ac3bf418d825a015c406879b0fda043c051822d03130574304860709c20a7424a4135801204bc012848108fe06d408e8135041e06240c583350ff2113c3d2418b8dfa1b5411681a90f2d06263f7879d104a043c19a85fe826b20343cd87ed102e043c11683350c0d04be002877d0efe1de4490820f035902de0048135016e1ff4107812f02ce1ffc3fe8805090211fc0da82c50f320adc0d486d2825f02dc3fe820f00121ffc240847d0fd608b437e8335025e202205bc009026a051405b4187859a1c7a0b3c031125105160198928816f002409a81c5090211f405b812f008204b402b8139041e05a40b384bd0aa613b40cc81a70289059e0b388210fea21040568a2882cf0b3404280b1015e1fba0a2c03101660174240847f138201d44df828b058504e623e8481072220343f68817102608b419a837f0e2d02de23e8009090211fc162811d025e11fc0da848108fa0e4409c820f016e0cd42ff87070e161bf436a806702a61e5a09cc47d09020e44406879b0fda205c40982b7045a0dfc3894135838a04b402b80050ef61e1c3be877f008202c4166820f02d2021425e855309a613b40cc81a703521dc402e8037026a02d43b980710196042c07d4135841e120423e809f025f0bac07bc39506e9002600480f7025d04ce416882b090211fc3cf82c5023a0adc0878616825f00143c0808913450406019894081ef114c07b820681f30fdc0a240f78012051c07b80f90105013619a848f009903e604b808901ca115c229804b00a6004c14883d304f903de3dc8008816f1e943fc8841021e0adc2fe409f88fa12041c8800512421e2c3c3877906fe1c2a004c9cf0011027606280f6810700143c7807b891e1e2a011c9c300d900260118009145a04b409580f9138a1f22004c07b0fbe04e4004407b827203e203cc033009d01de0028781149201ec147804f006226f43c88626809301dc0af40438062013a014c20d04120cdc199848d07ea0fcc228402388a6081c240847d005202745168049017a27140118163125a27341c540238052027451689c5009202f4011807910561fc4524884907ee01ec14789bf0086189c087879e80f720c43f8848108fa0e44416837f0e9901e64e28a2d133201ec0e3820f138a036416a83f70b2a1c3419a80790ff2154c25e8085014202bc3d287cd051e010a03dc20f138a02f43fd8145009a0a3c4df80430bfe043c3d3404d909a120423e804c80ef26f4025404d8722210c107848f0e160dfc3fd4049800a1e043c2878f041e0fdc38689c51241011e0028779015e1e1a014c09d0051010e01880bd009d00a64e2818a804b00c44ed40238046070c0e08800804702dc4074005804a07ec17080250046011c02f8109003626cc0238023027e010c0128005009a01dc424812f0106045c4c3807f00520fdc0d487a08053017c0118109018e25ec085813f009201ec3d880290f8a009c07584c481070124002804d031a0fdc4c6407780ee0092023c025004603cc012848b008d01261708025004601240ed822a809300940248083141e027a041c0a9014e009400287ab0fad01260128023009206dc115404980920014026808308562122041c049059627ac0124049804a020c0eb804900b2016c4084049800a013402180250092020c0eb81df025e212401e808509761544254802907ee128c4014083804608ac01240498086009400287dd0fc21f6402482cb05aa25e2024c0050fc2016c012803d010a249c25f89970fb5010e14c8025808627f40028043131e1f7c02f802302121ecc07580c7004a027c026805b0106200450b880f01020fdc4248049020204cc5178830820300f40b380848107016c0028043131e1f7c01187b301d625ec0858025013e) (ReplayFast.packedGroup 6 0x9f602e811e84c7009408c42458496092422e41d183a20832121c1c704c508f616d827684230c3c18e415b86c6056a106c0c503ed08261ad848882930524104420b838e099a104c1df12550816173827483df0d6c18f41ed85b609d20f5c173030507a60c482f683b7224c07588ac83b30ba41b941cd8276057a0c5c40b022d035e03484b50316035a0e3c24504861172023c113008d071606182fc808f032c023402380aa008a0e1c0411395011e0e18046837f016450841b7819628620d8c127134906b623083ae834b11841d840fb80ae03ea036c05500d903f602b80fc80d30154034418f8082063a070c03f01c1037601f80dc80d7015403541a388c60c6a0d0c4610765067e23083aa833b11841d6419b8a9214520ccc5490a51045e2ac8116831b156427a418b8a82131a0c4c5510fed061e285850882db142c28141678a4614820aec5230a2d05662918512828f14f4299413d8a7a14aa09cc5650a5904d628e8536826714d427040458aa60112097c56108f504762af847a822f155c23d41118aaa11ea084c55d08f5029e2ad847a801b128400640458936003201ec0a7007a0112083c0cd007e262203ac05d00e9041603081a4820701840d1407380ba01ca038c05d00e103e602f810281ef017c08340df852e002a002c00513b902ee1238930816f00143c540ab800a1e0a04fc0050efd0276002877c810b00143bd4083800a1de2040c0050ee901f6002877280f700143b84079800a1dda03bc0050f190116256804480cb125c244404985820e22023c059025a083c07d819f09e2135a021c3670dd5002e00481d1045602240fb40098016002402f8005008604dc084800f12521e143c0805b026e25ec0858117027e00143bf877513ca1dc43b981bd007e04c4015804700d212cc2a984bd030e02143c382d3070a1e2a023c005034e06a44fc877c80870024002804900120014023800b00f2285c04080090086016c09f80050efe13e43ba8779007e04c41168773019203a403281430f160b4c06f808480cb001409f8775007e016c4bd810b02b2137c27085410a6a133426080dd010a0c9c16582d306f21e2a024c0430f01011e3c2804380ee120402589db01120192005c009141a0024024800b017a010c004400b80f2073c00480050f0a10743c7800b00f6017c0a1809c8017001450b877d07ee0b540e1813f0eea00fc3bc812900b6073c3c38047010a12f42a984ed0a1a04140d3819b00160a8c15b81b10ee101e6055800880930014024878080ef017c240854680cb04844bd4049817a010e02f8481009625ac0078518805300fc02087c28013002450b8029083a28b2014c043005200140a28780808700a40a28049041e010c0148009142e01943278005145e2482032c0050efe1e143c78065070a0442024c0290012285c00281450ef9010e01481eb001100a600280290f02010c05f8079000a0a3c3c04043805220ac0048a17101e107442483f70fe200143c08025026500a60248009142e00a440f87f3102208b41078701038e28bc09a883e80530024024807700fa00a4021820f013e020a026c16f0305010e05f8a17101a206c3f6822d051e010c3f6876b090204740c5879a805300240248077142e01f4014820f013e0134025848108fa022404680f68053203440d876b0fda204c116843b0e461c640148702809b04e4026820f104a1fe411680f8813f120423f8031137a00d43c882c70bfe180414d85fc810702fc025407d883a002203bca17000a1dfc0978a2f03310126024800502021e02024c049000a04043c240498012012408080050f1e001450b8a3b0ef901260248009039e27ca024c009142e001402487811056203c05e841d10920fdc03b40498092040404140498012285c03e8101000a1df4107809e80131f944178009016e04f40d780bb00910446002877d0f0e083c1fb8a04816f002405b80050222123c0a2878a822300140a2878e80cb001403d4009816e114c03280091066044441e400980ca114c0048111828e081a004c009016e059c11e40f98dfa03e4380406588fa002405b81c5025a015c002848102221e14401881f107e1fcc020822d015a05b40308833107a0624032818d06ea0e540ae84e10a6a130424f8084831b0b2c0ce4189903e1fcc056805709021e8408e8a21021e0264304837508560dec272416d903e1fcc116883f1022083c380813588421c0a088c009016e044409a8167031205b400280250ef105b603081c5025a015c002848108fa08b4056816d10161dec4ec82e706ea0e540ae84e10a6a1304042803f138a1f0a0b6c0ad045a01840968057090211f4020818d05aa021425d855109b605b40ce837502ba0e520cec04100c202640d081a703d105b60968057015a010416a822d000a06741bc832702da27143ba419d80c2001404c82dd0342069c0f6418d808202b41168061025a015c002848108fa1e3c0c6837506f20c9c1ca815d09be1504266819d019a03820aec37b016600c40ae810b036e01ca0c6c04100c2026451181a1034e25720c4c361038a120408e8a2101320dd41bc837b064e06243fd89a90f2e028c0b689c50f8106260968057045a02b40c68799021e15bc0c4418d825a015c0208189021e1e9c16a816d13a61e4a0b3c0b702ce00940414167890204740b387fb091e)))) (q (q (q (ReplayFast.packedGroup 6 0xa7a267c2e1001111ee230847a84a70d140534069844e01a2059c0b300e9028e1ce82530775000605180008793022c1e444a3826e253a245c48b099e1d3a101c471094501fe101845c80f7027c03f807a88db094c1888322885f11b421744df8276277c0b140ef80c603ba26ec649069e192a0d4c087012207c2060c0c102c500d601a805080ff259c03f81a9013909060b8810283af03b425c40ef84820082076c0ef111603b442840ef83ae214c07788a283af03a40758856820b075c08244db94a60022256c3a5099a12b2173c2e704ed0e4622f839089b308641138230845b2344477822d11c9135e068845c89a72424478848f120907760ee8194895f1194257420f91be23c410788c285c7119417144cf86ce1d1a266c471085d132647588f3045a235a263c90d063d0e4e0378392897312e42eb83690ba90a761af829c87ff0ffc33f42b5844e0ad21cfc45f073d131611f827887b70f6c3b144c187ce0f8c33f443188de0f4a1e1c52708610e86236845d07420f0a25fc48d004112f61b486ec866b119419a44bb86921a520f5c03b03d51246248840308121014379404386ca010a25cc36506ce174a25bc39707f512ce1a483410e8112c644988ad01d22332257c91503cd05660ac854d056112b618a891c89570a5c4a844a983ca1992251c31508b90bbe21082ee894302d401c811e8883079422044758c720794333441588ea12821c0c38103cd101e2518415080e1ba2251c73508121b8a05ac11b023e02d403a44a189420d2c1a0873089431ccc1a2873e893f0e6c16b41a5853606921c4c45f0711126e1ae832484fb017c13e43298652101c20484030dcd125624a840908061be2034c06909250bbe1778214889f0f4c174c2e904e90cee20b844e81e303c419d449988420fe42248492892b1d9420786f686530ca439e84150de90ca6206840f0dc9066e194819b0a351246248840f08161bc2248c75d08261bd2246c46f07461172245c36906ca1d2a244c3410bd10e1622f8384890b0d4c2f5447d80760c8a23dc413022d0b2e12782ca88eb0d0c1a783490e6d0476231811c88e711cc23a860d0696187223ac34d06a61cca239c34f06920d44309446b9266067222cc3690e91114e0a985b488a311a41c442a580360074082809914a500f6233803d0731069623282a50349113e12b8338886b14bc218c539087d069618581a4885f0c5c22e442b816207a21e4c09502c50cd64a381e6856b108c19a41d588ca245a0dec2a7056904e60ea8104800306f40004045880a04e2020c04100890c6e1ec831a853f00ac14f41b781de06da0dcc35f03710e66201839881ef03dc00e897b012e294c0a080088287050c1e4403d854e079a013c0ef004e00f20c7c169031d0cf61a1833c885310a4215840d08161ce2215c4290eba104439e44298806101c202873a867b0d441a78610846b08d419e88ba87eb0d5418f43e587ca0fd220ec47108de09e21efc3e507be0fa43ad43ff8d020f7433d43fd8cf20fd61f486c087e70f5c1f283e30e590bf639482fd0e490f36195894c80e702cc03943c387460082003c3c3000d0f26069894e8767014c028808d002609d21d8c3430616068a171c4911226079a159c511034508d608a810d10e107060f2821f04690576234832902ba0aca022c05902d201120dfc397080a0672076c0ed110506e620d806f059101a611781870ad1001e17482768007025c04681628003083c0d4800301f6000400381b8800713644c884f3096e06fc0018068837306e417140e182560334070418f8382063a1d7c13101c10aae1558214874b11c422e419f872e067a19cc39b074906662058421072e06641fc41a586820d9419c4139884206941cb852502720fe21ccc41f07320fe21d6c41b00de06d21d5c25104ba00821d2c3eb07750e7e1a7838887270d7c1624391822e151410a438f890e06d21c6c05d00be0d7408f438b86aa25121c4c2a3014d0dce0cb806106e60e24087811311110e261b9805d00c221ac0868872870b029c26182b086ff0a6c19c4375828e14021b9c05d00c2017c43788b7022a22121b6c1b50122021c0fb4111843604421b5c3e30b09047608e81a286c3117c239433d822621d20bac1d502ea065219bc2e7127104462048197022213f4109417782ee117219ac46b09250cce09d809a865f0b6c17f431b87ce0f8c39542fd87ba0f841ec872685ef09a401042f186b225120d2c3970349082e01d820a85df1104252854a83b7076c17780eb116a0fdc45242ef911a0fdc44d406b856e01aa171c1a905c50bae14188aa85c701a425c8a0a85bf04ac06680fa85bb00ec01042d987420b5e237845c83f3026404681950022013a0f9c1f9011607ca16ac35506390b4e2108492859f0c7422d83ba842f086410b4199833e0664298411d82b20472150c40505410b2e2888527033e11340d142b588060ad210bc227042d0b1e12c82c1861e0c8215dc25906490ad621083fc856715340f342b188ca079a156c39f073a0082155c507046106ae0f281aa8543016c02c82a0854f130c29842a58a360a8e26181e685430e5c1ff416b82d6294c1208164853f04540344073806201ca14ec41b058d0a66046808b086101b61c98485071900f61168129007900b6052802d057201b2149c3c9079a1172147c3a508b9) (ReplayFast.packedGroup 6 0x12fa016c3d702ee09bc01641958b8a13dc32c417782ee0f8c352802d0cde065434e8659121e130c22f82190d5e0954036868e832b05dc1f1866f0d4a119432c83e3121e151428886af04320d0c1d483b082ef1afc334815f0ca505be16986bc82bf086411382b10a9e061c2578439045d050e11083d8827b0c541d04139832e0a7a09ac4971235035e1af80d6820705dc0814131869a0d82084c08d012e057a050c0a1023d041e0bc890c820301cc10340f186c60c1206cc4690545035e037829d023e0a5c07840c9881604f205ec1e50c610286251812081170644218407389ae039a036c41104a5013e201841f087d013620b825f06b60b3a01fc62506d2188a018c437087a23a2016c02d09820ff435f402d8d9a0f943404023804611ea012c4210211008e0b781950066022c06c81fb02de0a2c025808d0112009408080230406051401f827f096e09bc05e806d02620de424582b88047008c0198031009a106c1a54023806600c4026833503f6022c0b780bd00460324066888680470a2c0278203006605bc0a281fb127e02f425b81a7077a022c13f826301b204c401f8073004604e401688bd10f22324448802b01d2035a016c139021e00b409a83df11aa226c44088c5020e028209ac437026900b606c84b1117e23d443d8107005904e605280af10e904d602d81cb05a200fc1df89bb091e07a409a89a10646119421683af033617fa011c87f121223c444c88fd014a072c01140bd84da017c1e640318516051419c833b02fe100423f848700620484192806d04de09ac1e884730632034c08784f1070901b610182ed02de0a2c0a2803300da248c1e88143072a121c1ac8357067201cc02680bd02710e56145820305da05bc0a28033072a046c05e84830672013409c807305c213d209cc13903690e3e1aa8324866b07ec0a28033142e040402580250112023419a8121071e09ac26d438f87a203e408785e2866b0a2c243838f0672118a101c26f0066012c05f808d0112021c0b7804f004a04040fd8145011612dc1e6811906f201b44808895119e13ec0748334815b080c05643df91aa03a444d42b991de230448388e511f221f402b81cb0571022e100808a879b09ac26d837784d612d4010408b8066012c045853b079e00cc025808b0a7605140fd846f017e023404483cb04d609bc1ef8377079a01b21bbc377116a22c424788a882cb106c0b240238056008a1cfc60d0c32183c19e8450832b00cc0ca43738d9a190c0f2867080d700ac089806a832b13b40ca434b8202009450b81b485230d2c2424131852204ac093813111710a461488125025a2282148c4ef1139013e1488373078e007c027808b03290ae615c82d1073d13ee481843911c5035e065811301ad13a64ba8118859b104c2088632856f118420584e88557089c15540d581c60352144c28d05110006089800080470adc166802288a7114c38d8629029e176219ac5db0b9a054c2db4323844e0cd20cdc30d03360c8a220c40f08810b2e20882ca89ef055c24c4323868a0c8a000c12d0001118e019804c80f7261c03d445188c6114227ac357072a120c16144d986ae105c17c82570585114e229815102ae1822229c4530b95126626c850705610c16182890e8787053c26c42cb869e0b2a171c36905c50df620182ee833f102c21083c3033d0bde113838505620cd42a7837d093104ce09980e305ed13c627885f7043217d2278c21f043617ea25fc24504e90a7e210829e87f700dc08f437587f60dd410943e785b212fa1efc4db08b907e60fc83db87be0f6c1f383e10eb10f6e1ef875f074e0f7c1ed447b806601421f9c21d071102ce0f280b282cb0be40b242ff88360bfa12ac25509e10e4e126829705390cce12681a08637087c23d42fd801e02d20f8c41b0725077e0ef8332839f073c0f841f985fa0c6c1f9872e81fb08fc13a404f809e07e407e4493818a124a25ac0d307a30f2c1e8845c80ff034403f449383a627c2215c0bf00a50e7e21d842a86e70a441e381f904ed0b760e382dc85bf038451282de82b7089c325413388e20cc207ec01304ed0376095893b132204cc06e815b01f907161c381c486d706541034107896a2684083428985120eea033c0670b1508d6234839e81eb15dc249836b02fe017402f81190ada15cc1b9858280cf15c42d1859f0b3a16440cb806300ba018402f806710ee21bc14d80f50b31043e11a810e85770d5415d43a987520e22249c08f010e058c249815e8933061c26c436b8afe0dac2c4449386b209f2223c091011e08aa219c091012610ca164c4170775066616482c5049a0a5c0cc43f984460d3408b437f88de081a059c21f045d02c614188e0815b133401040a9815202b40588854806300c40594323861a0dfa0a3c35d064504262018109028e0fe424c84470ac504262b38109088a124a279c2db04f513c61ad832487b3118c1a88116821f21b4443810f11150f5e1ec86c10d9a0f5c36343d987b21afc1ee86ba87b30f641f186c489df04a444f44ed8116012a05ec0bd0f9d11ae2308361089211aa275c90d063913a610e8116827b0e5c09e819c886b10d41fc40ef807603ba271c4e30561139e12c8419067113961a5811689c71514288830889c3096419c44b7879e077214ec06f05390a7e20284b6833f10140cf40a18142)) (q (ReplayFast.packedGroup 6 0x18fa128c461059d067e0cf869706861a9a0cfc3410975051e0cf8393028d093e20584130c8107be0f782650641035618b80d48487018402e81b484831ee424982e503e1057e0af834d091108d61b386208467086417b422f849e0682116c099129106460c8820683eb0ca41c841c7838e05ca0a6c1f5029905ce0b9828e816b0fec05a417186aa11b2050c171068e0d4434a4039814200e4250407580ea182c10e870482af03a4469407584420864301404f882617e201ec04f095600f201cc03900e905460a8822d02ae18aa116c5cf02a2182a0a9c1530b71089646588cf0506215a101c225040501d605080750112253a112c21b043e1c12104c74306861d52101c6db04321b820a8c151029e1c7206cc90d01b1054e2ee81530b9d04fe476885f050a23c2093c0f509a502c6058885a824b04940938079027e0202078c89901e2219a0d2c8fd034a237a000c8e71186237c4788899000221fa09ec42f027a00820fac40508061afa0eec01d04cd076e45782eb10a507260e481db05020a0c43341db90c60a1448041d7881e0fca0e4c8fb11ee0a1c43040b18162238a0dcc85911b20a0c46d41a587ee24220bac245126a12fa018c0311212239c21d890082bb09640c084e1090e05720b8c5e90686179a0afc5eb068e1a9a077c3ad037207c40b882a501dd05760bd84ea82b3018402e836c81af035c1d840a388ee028a0a6c6bd08161b220a5c14d0465029620483f880d702940354073871a01ca026c38d0099037606680dc828f100c21a413382661b7410d87008267087c10c86d681f303e437d821d0c09043e0878701043a1822087c2210432180207cc221043217f206cc0d905a903c607588b281b7079450440d984b624341fa4031806213ea06bc24d01ad01ce039814681a7034c124891c817f0b8416140a3867a028c1a983470e61029e05385e5068a17a2053c353068e1a12051c479067a0ae41cf408b85221a1c1a685e480cb1a341a985ee809b0d742368065063d00ce20d8208805b00b410c821f0db100b636f821b0e05008e1a186ae800700b40018023009a0aec019404d805a000c011838b01ea013423f849f00e70c44032c31312390136016839b08de03d41ea84e101460eec227825f0322043c0454023809a0194232802d0046106420b840108be01cc06c83dd0c7a1a2c1a782a3014e086c32a4065805a008c07a847f076a12b2011c04d0046052c03283dd0d560b8c35140658d4a0b8c3574023809a00cc01680f5034a05ec0c0831901b6007418b80e302ea0774011813301f2052c434892f03b50136078802d000611fc2418487017e09bc07a83d500ca06440bf8417045e06041bb82fd03d2100406c804d08ca0e240af84dc81b3117c320869d0d4a1a3c1a780d9014e086c32c40bf873603d425680bf05b6252a078c0f104de0564349869506d20c340ae4159805a03c41ea826f06760e6c1dd824d02b20ec43508685069e0c22078c02d07aa03d41cd83bb049a05fc23d80f1095a075c1f486730cee072433a41d78d5e1a7435281c98686138a078c241013a03c41f486310cfa065c32340f1934e1902039c69b07ba1a72032c39b08de0f4c1368064809b197c33082350cc5000e0018033005a03d41ea807304b205fc0bd8181121a01342758147067e03c20d2c5c107ba171206dc033005a075c0fa4073800601cc00180f9005a05fc0d280db081207220fac18102f603d4238820701c60c5423f831881f303e436441d7844a06920e4c385036f087c10d8644834b12bc0a5c1c9084203e61ee86c281e30ca4063c1e9070901ce03983dd0d6a0d2434d407389661ae2025c90b0c8100ce1ff83e907c21b12001c02d000600cc270847f07aa0e6c137846f04da01cc001802d00660e6c270847f01ea06440c082628067000c019828b005a000c137839b08de0f540d7826d009601ce1e9806588de1ee44f5807306fd012e016817f005a0e6c001803304ba03d4128819104de0cec0d782d7004203440638377060e09340f981fb0096052c20a80f10566126410d862e80970dc40eb822d01f100ce016806500060e6c23783d5052a00cc025802305320f4a087c2a9040503e61b881d711a2230444b88b110ca04344af4003805a05fc01680f5000611ec0bd8181035e243424f4003834a0194016846f01ea11ec0bd8181035e127c1b8800307720b7412180d101a6125c48d816103ae2304468889710ca23fc14381b680070694237802d07360f540c0837108f606bc24f83bb0592121c05f8099011a025c0fa807500e6000c09080ed01f212e4087822b045a178a0d2c02d073603d423d8304817f11bc25f408b87360984131406587aa00b416d839b01ea019419d828908fe121c1808299018602fc05c808b04d624740c0812104c60692144c06507360a22032c39b07aa0bec20b82c9057a25540d78064853b0a74004431981ea0f541d582ad077506960b081af093e034406980ed021e16b42da85af0b6606942d842b385620e142a282b3080d06160a08184862b24741ce84ac860b06bc25642cf882213920f4c4f103d2087411186ce85730d1430d410782fa041a14fc45d09020c7a14ec00b00f503c6327864d01e2194211dc4590475098e48682d6845f09ac18c83d0840707ec00441e9844213c20cdc46506820d941c0417785b6) (ReplayFast.packedGroup 6 0x4411f827707361074009839b08ae116c01981ea8027115c105401188ae08fc20e809305b9002e003823f0022005c00d800b07460ab4173827703b208b41f783db09a5002e00d8035047e1074005800d065a010c22e400d81fa025c073400b847e016c005800d06ba250c18f80fd098a08b40c8400d821205841c582748017006c00b8011047e24741334007800e007c00e80190492004c123800b00120f9c12580ad04f6023402984f30392001c123800b00120164122400b800e004c0288055048e08dc00e8019003e07fc0fd81fd048a00a40558081010a25d400589df045a041403c809f013a04ac0668169130201f40ef8149005e020c27c80b7001a03a408680dc800f018400389df00a606ba003c055004e00dc003806103fa07ec03180950112025c091813b00a609dc11281b9077a076c0fb80b1037602a40d880710385018e013803700c207f420e806300e60cdc198407380c6009c01b8061088e0c5c48e83f080e3218c168886880c7018413a80990455018620e8061017609d413c83b30012025c0bb83c707820402030c027006e00ac13983ee805709dc26d802a806f11ec0e44027883a0b6c0f6823d0856001401b80610056009c048819306fe0cb4071848d052600840f0817d020500ae49b83c7065a0dfa013c02705b60c0c0f6823d004e0b6c21580370056026c072836f06fe0f3c031402b81ea00aa030c06101220832030c06103e5018e09f807309a5018601b82db047a10ac0f68005004e01841d2832d06fe064c0fb4061847a07b41d183cb06fe038c0be8020806f009c16d8447047a10ac0f68005006e018c030814100e2012400d897480e30bfc0794061804e00dc0f6806101aa13a408f838709bd0186013806080c7009c16d803700c601c4030c1cd00c101c61fd811906be0712031c00f12e900de01b84a700c307f40304049827a0e6c0c1403783da012422380d5006e0082024c2db08560014008832f057e018c02484de80c705e408d8070800b294c00284db01be0a740fe809f0102018c03c812b13d62602031c4a7030a04944c0402788560b6c05c80c5004e01ec26d402780c6031406180b9085608f40f689df06fe0cb40cc8027027e01ce001826c80c7080406180618856016e07680c880b30f141f74057895218da020c2c704b205fc12d838f09160dc4020816106e607cc463405580aa161c03985870af2015c02c82b10a8a13fc03040558b0e016c2d482b10a8a063402a817f0b19016e02d85870562151427f806280b7161c02d8059037a0ac2039c2b1054e0a82035c14f0191018e02b80590b36085c2d24061842e165a02ac05500b216ac03985a080bf0864325404780be104c02380030562151429380ea808f011c2f18047082617ac11985e080bf06dc001819f00bb104c1c840478006088c209846b069a08542a28527037e1ada019c30f08e200cc22b829e806705fc019804708e20c3c13781c6808f11c41878211090209bc134817280670c3c238817f0066011c0e382c0808f07e41f6847b00ed00ce0be804700be0174019405f808e0c3c16c817f04ca0b0202ec38b092d011e240830f04e209cc18e84db061e120423e847f02fe0994023825d03a2090a023c30f090211f40bf826505c2115c0bc8035053a01bc07b404385c207f4004404182a2054a01fc15f0006117c10a8545008200fc02182230722102411d4043897a1bba020c13706ce0d9402180a50e8900ae193805f00c2017403188c311be21fc01588b3040207f446e88f1041e05a409688990196044c02380fb034a135424e8433077a063a015c89900be230c07084d112da132c48c80cd00c623f402e887f00c2237c089802b00d60b7c480820f03f62374020818f04720ef448f88fa8003017c030805d088e06a4000417188c2062a0b6c1fb099d032606485bf0b860e5c011840b03aa171a08ac40b004503ae199849a819f0f8c01140c98b86171c011828102fe08d2011c6cd0cde008c0ca86b880e7087c20781aa8047008c06485c48047033c039869d0d9a008c001866f0c82087c0258390819f05fc35f86cd00060ac42a28527037e1b22039c07306b216140be8179098d01ce1ac866f0b0a19040f982f10d9a17143528003121e1514293819704b606040bd807302e211ec010816d076e1284067811501d5065e35f824f034209341c740c98d9a17c4001866f029e08841558658817b1a0405e817f0cf2000c158854b0cfe032433e40bd8c621a0405e80030cfe103c177867c81af14440f180d682db097c1ad84ea822b069c1b982150986079410f845f06521a3c12986ae81d7229c42e80eb111d009e44c88e710ce21fc47888d3022a009a05ec67f017a19720a3c42106be106c0a34111832e05b408840d78616035a0e9c75306ca1d5a0ccc2db051a24e20a3c39700de0664176814682db108423b847904260dd40b684490ad20b4a07fc0ff03a6090207fc0ff075904960928082804b0a6c01241d580060752140c40300060bba0c8c455032109b633882270cb50986145833880730d7428f849b062600e212ec05d00c60b1212dc25900e506ce0d981f282ef05dc0e441dd813226aa060c1210182047a0dac00f03b903ce079897d036908d62e285bb03ca16f207bc021015a03dc06a413786ca08d2060c1370181012e025840f0806))) (q (q (ReplayFast.packedGroup 5 0x59c2a2810f08a605c43ab81d30705006e158854f030e15142888527000609340d681a1089a11dc0d1861f0ba21c241e18714801b0034037835f024203041e48a21075900261a080d6800f007401480cf0562152c25280070882008a003c2b10a9e061c2a584a5003a011c1bd8009055e001413f80cf0052009c01980c90046110c0f28427084a055417a801b0a1e15d40034029803a0ac42a2852f0cda008c09c8644803b009c1d3845f000a00741bd82b10a8a09443198255033e00ba00ec009004e001412a8635022a00a400c400980120044158854f030e152c2528545019e007433082cb0cbd00760678023000a09fc00e86330882110c05981c105a202bc17a81cb0252143c2be8006803b0b2c31a815b016500461c6801c8013009c002802d04aa004416682b10a8a117c0048018802300140168255074e00ac20880108057117c01382b1098600b4002825500561792016c02d0bc600b42ef80330bc100b61588545005a00c418d83510c9600ce158854f030e089c0598022806300c41a8863480630ac42a28027074e117c017c491022d00b615885450cc20d4401686cf056e1b7a016c003004e0172015c253003100a61a18384804f0ac42a280030a4e06fc0994021882208ba00fc17f0c79007628f81070071006600c817f0d521ac415885450a4e000c0df86ac80331ac4011800300320df4356401b8452052a00cc0570d5d005e050801584aa0012009c1bf00c900460278614801f0104002400d80de106c17c81f102d60774077400b83ca01a2004c347022d00060018001000a139c19d83eb09c201340ae81b3010e023c0498067088e0aec01f816306f21322000c0090736000c002817f02f606041f588990002211c13583710042241403f84b901e222cc0a281568013000c00283eb001211fc1308076801305fc00580050676002405180c68017001419d83288013127c002833b06b202d413e80d2800f01540c44005817a00240058007006a08fc20e8005001a003c22382dc801f001c11f841d00160024007801104ee003401a8005040e00ac25b83d10656049c16e400f801a08fc01a8005083a00ec0ba400d847e00d4002841d049a0054007800d01fa1314174820503da0264046822d040e0f2c4f683d104c60c1c133817f039e134c0188003092a0824016811d0e85003611f841d001a004604c822d04e60daa006c23f006a0014266800f002a09dc1cd81b500660122002c41d02da081c11680048013001c11f841d0022003407180d101fa02ec22e822d00110036006832d00860e92008c45b000e08fc00884c5001a0e6c00781ef03690046003800b01c6) (ReplayFast.packedGroup 4 0x8c01e863e803f11940bf800106f6067c001804b06c100760bf800106f6067c0f485df003a0e12009c0070216004c0f4821d02fe194a009c00106f6067c00380130ca605fc1c2862d003b103c0114013804600041bd819f0026006e0a683848027000400d837b033e0e1420680130676001200dc00106f6067c003801b0d76007c23281d68037000423383dd002204c2009c0070d1205fc1944011829a05fc0254001800e0004359817f004611d414086b680030014006802302f606040bf845f0562151429780010af618bc32280d9081e086c3308117069e197c26c833b0cda0a5c1cc866a80030ac42a78187000a008c0bf8011002609bc0004013803e036c32a40118562150c488854b094a000c15a8423088218b2006c2b10046001c23286690a862444329822702dd001e00182b10a8a149c00681bf09860064003845f021e01b2003c01b08160f8c003800d01f20ac42a2846b0a4e004a006c0070022003200dc0cf042a15142938007037e1cf2006c00700060e9c21482b10a8a149c006819d0036001c1cb868c80370ac42a2852700060082006c00d000e1a0a006c00d00be1982006c2b10986117c0368018800f0ac42a28527000606fc002801d05f20d5c0038255001a106c00d80be803b001c002800d000a09540cf82b10a9a)) (q (ReplayFast.packedGroup 3 0x5c053400180021b02007c001001d009e000826c8043000403a401f8002080a00ec0010be5006e000865a80270004348400d8002190a004c0010ce1001e000869e80071b2c000c00d000e05fc02681e9000a0954000837b009a022c001817f03e9001e0008007002600742f686530d3211940f38545003e006c10d863b0012006200dc00106f6067c00d401f800e00a4344401d803e0ac42a584a5002600740028021082e0d7c19d82570caa000c011803d0cad00860008649004e008a00fc013003a05fc00f821b004218cc014c0230002009e179819b00310086158854b094a05fc002841706be0cec12b863d0006) (q (ReplayFast.packedGroup 2 0x8c2001c0090006086400d4003800a008c00980270032009400140058036008c0018005001605fc00083d7028d0016001800506760004006841b00de10840ac80ff109204d417c816503e2093414b8044801b000c005c01f00120034210800a80530f0c0644025868a0092005c00b044e11142258110802f) (ReplayFast.packedGroup 1 0x2800f000e000c0004007802a0012000c009003a006c01084290002118400b812f030e00a2002c00700060074004801102861414013822100d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17108 : (runProg 6 (evenMask 217) (s17108,get4 s17108 0) p17108).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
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
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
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
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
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
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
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
  have u27 := (R u91 Z1341 91)
  have u35 := (R u99 Z1765 99)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u92 := (R (R (R u90 (R (R Z1337 u74 74) u89 89) 90) u94 94) u122 122)
  have u82 := (R (R (R u90 (R (R Z1339 u74 74) u89 89) 90) u94 94) u122 122)
  have u96 := (R u92 (R u91 (R u90 Z1421 90) 91) 92)
  have u124 := (R u92 (R u91 (R u90 Z1424 90) 91) 92)
  have u18 := (R u82 Z864 82)
  have good : Claims4 f s17108 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6416,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u92 (R u91 Z1375 91) 92),Z2772,(R (R Z4975 u93 93) u117 117)⟩,⟨⟨(R u7 Z315 7),(R (R Z7033 u44 44) u108 108),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1830,(R u126 Z3198 126),(R (R (R Z5136 u20 20) u84 84) u124 124)⟩,⟨⟨Z625,(R (R Z7844 u44 44) u108 108),Z625,Z625⟩,(R Z2080 u120 120),Z3594,(R (R (R Z5517 u93 93) u96 96) u117 117)⟩,⟨(R u90 (R u82 Z910 82) 90),(R (R Z2475 u44 44) u64 64),(R (R (R Z4175 u20 20) u84 84) u117 117),Z5996⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z6516,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,(R u62 Z1516 62),(R u63 Z2827 63),(R Z5021 u109 109)⟩,⟨⟨(R u7 Z336 7),Z7193,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1893,Z3323,(R (R (R Z5157 u20 20) u84 84) u109 109)⟩,⟨(R (R Z704 u74 74) u94 94),(R (R (R Z2186 u74 74) u108 108) u122 122),Z3762,(R (R Z5644 u96 96) u120 120)⟩,⟨(R (R Z1073 u93 93) u117 117),(R u121 Z2547 121),(R (R Z4455 u96 96) u117 117),Z6080⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6680,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u65 Z1692 65),(R Z2900 u64 64),(R (R (R Z5070 u20 20) u84 84) u120 120)⟩,⟨⟨(R u71 Z368 71),(R (R Z7392 u44 44) u108 108),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1966,Z3386,(R (R (R Z5181 u20 20) u84 84) u124 124)⟩,⟨(R u71 Z745 71),(R u62 Z2351 62),Z3854,(R (R Z5765 u109 109) u120 120)⟩,⟨(R u7 Z1141 7),(R u99 Z2642 99),(R (R (R Z4763 u20 20) u76 76) u84 84),Z6176⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z6859 u44 44) u108 108),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1758,(R u62 (R u57 Z2970 57) 62),(R (R (R Z5117 u20 20) u84 84) u96 96)⟩,⟨⟨(R Z519 u27 27),(R (R Z7708 u44 44) u108 108),(R Z519 u27 27),(R Z519 u27 27)⟩,(R u99 (R u71 Z2016 71) 99),Z3472,(R (R Z5245 u96 96) u124 124)⟩,⟨(R (R Z807 u76 76) u96 96),Z2401,Z3879,(R (R Z5863 u117 117) u120 120)⟩,⟨Z1177,Z2674,(R (R (R Z4907 u20 20) u84 84) u93 93),Z6272⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6440,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1450,(R u62 Z2781 62),(R (R Z4987 u96 96) u117 117)⟩,⟨⟨(R u71 Z320 71),(R Z7070 u74 74),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u99 Z1845 99),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R Z5142 u20 20) u84 84)⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z7851 u44 44) u108 108),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,(R u57 Z2086 57),Z3619,(R (R Z5547 u93 93) u117 117)⟩,⟨(R Z940 u20 20),Z2500,(R (R (R Z4184 u20 20) u84 84) u124 124),(R (R Z6016 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6572,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u63 Z1563 63),(R u63 Z2836 63),(R Z5038 u117 117)⟩,⟨⟨(R u7 Z340 7),(R (R Z7261 u44 44) u108 108),(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1919 u109 109),Z3351,(R (R (R Z5166 u20 20) u84 84) u109 109)⟩,⟨(R u7 Z713 7),(R (R Z2210 u35 35) u44 44),Z3778,(R Z5696 u124 124)⟩,⟨Z1079,Z2572,(R Z4679 u117 117),(R Z6104 u74 74)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z6700 u44 44) u108 108),(R Z164 u20 20),(R Z164 u20 20)⟩,(R u99 (R u65 Z1700 65) 99),(R u57 Z2939 57),(R (R (R Z5104 u20 20) u84 84) u93 93)⟩,⟨⟨(R u1 Z389 1),(R (R Z7457 u44 44) u108 108),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1976,Z3422,(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120)⟩,⟨(R u71 Z751 71),(R u62 Z2360 62),Z3861,(R Z5798 u117 117)⟩,⟨(R u7 Z1148 7),(R u99 Z2651 99),(R (R (R Z4830 u76 76) u96 96) u109 109),Z6200⟩⟩,⟨⟨⟨Z268,(R (R Z6880 u44 44) u108 108),Z268,Z268⟩,(R u99 Z1793 99),(R u57 Z3021 57),(R (R (R Z5121 u20 20) u84 84) u96 96)⟩,⟨⟨Z547,(R (R Z7729 u44 44) u108 108),Z547,Z547⟩,(R u99 (R u71 Z2022 71) 99),Z3503,(R Z5273 u117 117)⟩,⟨(R u1 Z823 1),(R u63 Z2413 63),Z3886,Z5886⟩,⟨(R Z1203 u20 20),Z2683,(R (R (R Z4913 u20 20) u84 84) u109 109),Z6292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6472,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1464,(R u62 Z2789 62),(R Z5004 u109 109)⟩,⟨⟨(R u71 Z325 71),(R (R (R Z7141 u44 44) u74 74) u108 108),(R u71 Z325 71),(R u71 Z325 71)⟩,(R u99 Z1854 99),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R Z5146 u20 20) u84 84) u124 124)⟩,⟨Z656,(R u121 Z2117 121),Z3708,(R (R (R Z5581 u93 93) u117 117) u120 120)⟩,⟨(R u91 Z958 91),Z2504,(R (R Z4372 u93 93) u96 96),(R Z6032 u74 74)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6592,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1629 u28 28) u64 64),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z5061 u20 20) u84 84)⟩,⟨⟨(R u7 Z344 7),(R (R Z7287 u44 44) u108 108),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1925,Z3372,(R (R (R (R Z5170 u20 20) u84 84) u109 109) u124 124)⟩,⟨(R u7 Z722 7),(R Z2238 u108 108),Z3805,(R Z5709 u109 109)⟩,⟨(R u82 Z1114 82),(R Z2585 u18 18),(R (R Z4743 u76 76) u109 109),(R Z6124 u74 74)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z6744 u44 44) u74 74) u108 108),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,Z1741,(R (R u57 Z2948 57) u61 61),(R (R (R Z5108 u20 20) u84 84) u93 93)⟩,⟨⟨(R u65 Z428 65),(R (R Z7483 u44 44) u108 108),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u7 Z1987 7),Z3428,(R Z5223 u93 93)⟩,⟨Z771,(R u62 Z2367 62),Z3866,(R (R Z5829 u109 109) u120 120)⟩,⟨(R u71 Z1163 71),(R u99 Z2659 99),(R (R Z4864 u76 76) u117 117),Z6224⟩⟩,⟨⟨⟨Z294,(R (R Z6928 u44 44) u108 108),Z294,Z294⟩,(R u99 Z1805 99),(R u121 (R u91 Z3060 91) 121),(R (R (R (R Z5125 u20 20) u84 84) u96 96) u124 124)⟩,⟨⟨Z599,(R (R Z7792 u44 44) u108 108),Z599,Z599⟩,Z2042,Z3522,(R Z5299 u117 117)⟩,⟨(R u82 (R u65 Z843 65) 82),(R (R Z2448 u109 109) u127 127),(R Z4072 u96 96),Z5956⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R (R Z2718 u84 84) u120 120) u124 124),(R (R (R Z4918 u20 20) u84 84) u120 120),Z6316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6488,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u62 Z1504 62),(R u126 Z2816 126),(R Z5010 u124 124)⟩,⟨⟨(R u71 Z332 71),(R (R (R Z7168 u44 44) u74 74) u108 108),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1876,Z3318,(R (R Z5151 u20 20) u84 84)⟩,⟨(R (R Z699 u74 74) u94 94),(R Z2131 u109 109),Z3735,(R (R (R Z5629 u96 96) u109 109) u120 120)⟩,⟨Z1044,(R u57 Z2518 57),(R (R Z4408 u93 93) u117 117),Z6052⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6656,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u1 Z1666 1),Z2885,(R (R Z5066 u20 20) u84 84)⟩,⟨⟨(R u71 Z364 71),Z7298,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1937,Z3378,(R (R (R Z5175 u20 20) u84 84) u120 120)⟩,⟨(R u71 Z736 71),(R Z2316 u61 61),Z3827,(R Z5739 u117 117)⟩,⟨(R u7 Z1132 7),(R u82 Z2605 82),(R (R Z4749 u76 76) u124 124),(R (R (R Z6156 u44 44) u74 74) u108 108)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z6814 u44 44) u108 108),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1752,(R u121 Z2959 121),(R (R (R (R Z5112 u20 20) u84 84) u93 93) u120 120)⟩,⟨⟨Z493,(R (R Z7608 u44 44) u108 108),Z493,Z493⟩,(R u71 Z2007 71),Z3447,(R (R Z5232 u93 93) u120 120)⟩,⟨Z779,(R u126 Z2390 126),Z3875,(R Z5854 u120 120)⟩,⟨(R u71 Z1171 71),Z2668,(R (R Z4885 u76 76) u117 117),Z6244⟩⟩,⟨⟨⟨Z298,(R (R Z7005 u44 44) u108 108),Z298,Z298⟩,(R u99 (R Z1815 u67 67) 99),(R u62 Z3193 62),(R (R Z5132 u20 20) u84 84)⟩,⟨⟨Z618,(R (R Z7812 u44 44) u108 108),Z618,Z618⟩,Z2067,Z3546,(R (R Z5310 u120 120) u124 124)⟩,⟨(R u90 (R u82 Z895 82) 90),(R (R Z2453 u109 109) u127 127),(R (R (R Z4139 u20 20) u84 84) u96 96),Z5972⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R Z2740 u61 61),Z4926,Z6340⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6428,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u92 (R u91 Z1377 91) 92),(R u62 Z2774 62),(R (R Z4977 u93 93) u124 124)⟩,⟨⟨(R u7 Z316 7),(R (R (R Z7049 u44 44) u74 74) u108 108),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1831,(R u126 Z3201 126),(R (R Z5138 u20 20) u84 84)⟩,⟨⟨(R Z647 u109 109),(R (R Z7845 u44 44) u108 108),(R Z647 u109 109),(R Z647 u109 109)⟩,(R Z2081 u120 120),Z3596,(R (R (R Z5518 u93 93) u96 96) u120 120)⟩,⟨(R (R u82 Z913 82) u84 84),(R (R Z2477 u44 44) u64 64),(R (R (R Z4176 u20 20) u84 84) u117 117),Z6000⟩⟩,⟨⟨⟨Z35,(R (R Z6520 u44 44) u108 108),Z35,Z35⟩,(R u62 Z1520 62),(R u63 Z2830 63),Z5022⟩,⟨⟨(R u7 Z337 7),(R (R Z7198 u44 44) u108 108),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1894,Z3326,(R (R Z5160 u20 20) u84 84)⟩,⟨Z705,(R (R Z2187 u74 74) u122 122),Z3763,(R (R (R Z5647 u96 96) u117 117) u120 120)⟩,⟨(R (R Z1074 u93 93) u117 117),(R u121 Z2548 121),(R (R Z4456 u96 96) u117 117),Z6084⟩⟩,⟨⟨⟨Z141,Z6688,Z141,Z141⟩,(R u65 Z1694 65),(R Z2904 u64 64),(R (R (R Z5071 u20 20) u84 84) u124 124)⟩,⟨⟨(R u71 Z369 71),(R (R Z7393 u44 44) u108 108),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1971,Z3388,(R (R (R Z5183 u20 20) u84 84) u117 117)⟩,⟨(R u71 Z746 71),(R u62 Z2354 62),Z3858,(R (R Z5786 u120 120) u124 124)⟩,⟨(R u7 Z1143 7),(R u99 Z2645 99),(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),Z6184⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z6874 u44 44) u108 108),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1760,(R u62 (R u57 Z2971 57) 62),(R (R (R Z5118 u20 20) u84 84) u96 96)⟩,⟨⟨(R u91 Z535 91),(R (R Z7723 u44 44) u108 108),(R u91 Z535 91),(R u91 Z535 91)⟩,(R u71 Z2018 71),Z3498,Z5258⟩,⟨(R (R Z809 u76 76) u96 96),Z2402,Z3880,(R (R Z5866 u120 120) u124 124)⟩,⟨Z1182,Z2677,(R (R (R Z4908 u20 20) u84 84) u96 96),Z6276⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6448,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1455,(R u62 Z2783 62),(R (R Z4989 u96 96) u124 124)⟩,⟨⟨(R u71 Z321 71),(R (R (R Z7078 u44 44) u74 74) u108 108),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u99 Z1848 99),(R u63 Z3228 63),(R (R Z5143 u20 20) u84 84)⟩,⟨Z652,(R u57 Z2089 57),Z3620,(R (R Z5559 u93 93) u109 109)⟩,⟨(R (R Z941 u20 20) u27 27),(R Z2501 u108 108),(R Z4204 u96 96),Z6020⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6580,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R (R Z1603 u93 93) u96 96) u127 127),(R u63 Z2839 63),(R Z5040 u124 124)⟩,⟨⟨(R u7 Z341 7),(R (R Z7268 u44 44) u108 108),(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1921 u109 109) u117 117),Z3352,(R (R (R Z5167 u20 20) u84 84) u109 109)⟩,⟨(R u7 Z716 7),(R u99 Z2226 99),Z3780,(R Z5699 u120 120)⟩,⟨Z1100,Z2581,(R (R Z4711 u117 117) u120 120),(R Z6108 u74 74)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z6704,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,(R u99 (R u65 Z1701 65) 99),(R u57 Z2941 57),(R (R (R Z5105 u20 20) u84 84) u93 93)⟩,⟨⟨(R u1 Z392 1),(R (R Z7464 u44 44) u108 108),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1977,Z3424,(R (R (R (R Z5188 u20 20) u84 84) u117 117) u124 124)⟩,⟨Z758,(R u62 Z2362 62),Z3862,(R Z5800 u124 124)⟩,⟨(R u7 Z1149 7),(R u99 Z2655 99),(R (R (R Z4834 u76 76) u96 96) u117 117),Z6212⟩⟩,⟨⟨⟨Z269,(R Z6889 u74 74),Z269,Z269⟩,(R u99 Z1794 99),(R u63 (R u57 Z3029 57) 63),(R (R (R Z5122 u20 20) u84 84) u96 96)⟩,⟨⟨Z548,Z7730,Z548,Z548⟩,(R u71 Z2023 71),Z3505,(R Z5277 u109 109)⟩,⟨(R u1 Z828 1),(R u63 Z2415 63),(R (R (R Z3979 u20 20) u76 76) u84 84),Z5906⟩,⟨(R Z1205 u20 20),Z2695,(R (R Z4914 u20 20) u84 84),Z6300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6476,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1469 u61 61),(R u62 Z2790 62),Z5005⟩,⟨⟨(R u71 Z326 71),(R (R (R Z7159 u44 44) u74 74) u108 108),(R u71 Z326 71),(R u71 Z326 71)⟩,Z1857,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z5148 u20 20) u84 84)⟩,⟨Z657,(R u121 Z2119 121),Z3713,(R Z5601 u96 96)⟩,⟨(R u91 Z961 91),(R Z2505 u108 108),(R (R Z4392 u93 93) u109 109),Z6036⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z6600,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,(R (R Z1631 u28 28) u64 64),(R (R Z2876 u120 120) u127 127),(R (R Z5062 u20 20) u84 84)⟩,⟨⟨(R u71 Z361 71),(R (R Z7288 u44 44) u108 108),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1926,Z3373,(R (R Z5172 u20 20) u84 84)⟩,⟨(R u7 Z723 7),Z2304,Z3806,Z5710⟩,⟨(R u82 Z1115 82),(R Z2586 u18 18),(R Z4744 u76 76),(R Z6136 u74 74)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R (R Z6760 u44 44) u108 108),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,Z1746,(R u121 Z2954 121),(R (R (R Z5109 u20 20) u84 84) u93 93)⟩,⟨⟨(R u65 Z431 65),(R (R Z7484 u44 44) u108 108),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u7 Z1992 7),Z3443,(R Z5224 u93 93)⟩,⟨Z774,(R u62 Z2368 62),Z3868,(R (R (R Z5832 u109 109) u117 117) u120 120)⟩,⟨(R u71 Z1165 71),Z2661,(R (R Z4868 u76 76) u109 109),Z6228⟩⟩,⟨⟨⟨Z295,Z6934,Z295,Z295⟩,(R u99 Z1808 99),(R (R Z3093 u28 28) u64 64),(R (R Z5128 u20 20) u84 84)⟩,⟨⟨Z606,Z7794,Z606,Z606⟩,Z2044,Z3524,(R Z5300 u120 120)⟩,⟨(R u82 (R u65 Z847 65) 82),(R (R Z2450 u109 109) u127 127),(R (R Z4124 u20 20) u84 84),(R Z5960 u74 74)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),Z2722,(R (R (R Z4919 u20 20) u84 84) u124 124),Z6328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6492,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u62 Z1509 62),(R u126 Z2818 126),(R Z5013 u109 109)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R (R Z7169 u44 44) u74 74) u108 108),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,Z1879,Z3319,(R (R Z5152 u20 20) u84 84)⟩,⟨(R (R Z701 u74 74) u94 94),(R Z2157 u44 44),Z3737,(R (R Z5634 u96 96) u117 117)⟩,⟨Z1046,(R u121 Z2535 121),(R (R Z4411 u93 93) u120 120),Z6056⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z6660 u44 44) u108 108),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,(R u1 Z1677 1),Z2888,(R (R Z5067 u20 20) u84 84)⟩,⟨⟨(R u71 Z365 71),(R (R Z7303 u44 44) u108 108),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1954,Z3382,(R (R Z5178 u20 20) u84 84)⟩,⟨(R u71 Z739 71),(R Z2320 u61 61),Z3829,(R Z5740 u120 120)⟩,⟨(R u7 Z1135 7),(R Z2607 u122 122),(R (R (R Z4751 u20 20) u76 76) u84 84),(R Z6160 u74 74)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z6835 u44 44) u108 108),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1753,(R u121 Z2961 121),(R (R (R (R Z5113 u20 20) u84 84) u93 93) u124 124)⟩,⟨⟨(R Z514 u27 27),(R (R Z7623 u44 44) u108 108),(R Z514 u27 27),(R Z514 u27 27)⟩,(R u99 (R u71 Z2010 71) 99),Z3469,(R (R Z5233 u93 93) u124 124)⟩,⟨Z780,(R u126 Z2391 126),Z3876,(R Z5855 u124 124)⟩,⟨(R u71 Z1172 71),Z2669,(R (R Z4886 u76 76) u120 120),Z6248⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z7023 u44 44) u108 108),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u99 (R Z1816 u67 67) 99),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z5133 u20 20) u84 84)⟩,⟨⟨Z620,(R (R Z7813 u44 44) u108 108),Z620,Z620⟩,(R Z2077 u120 120),Z3550,(R (R Z5510 u93 93) u96 96)⟩,⟨(R u90 (R u82 Z899 82) 90),Z2454,(R (R (R Z4140 u20 20) u84 84) u96 96),Z5980⟩,⟨(R u92 (R u91 Z1372 91) 92),(R Z2741 u61 61),(R (R Z4966 u93 93) u96 96),Z6348⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6432,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u91 Z1384 91),(R u62 Z2777 62),(R Z4980 u96 96)⟩,⟨⟨(R u7 Z317 7),(R Z7056 u74 74),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1834,(R u126 Z3202 126),(R (R (R Z5140 u20 20) u84 84) u109 109)⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z7849 u44 44) u108 108),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,(R Z2082 u120 120),Z3615,(R (R (R Z5519 u93 93) u96 96) u124 124)⟩,⟨Z917,Z2489,(R (R (R Z4180 u20 20) u84 84) u120 120),Z6008⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6524,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1553,(R u63 Z2833 63),(R Z5029 u109 109)⟩,⟨⟨(R u7 Z338 7),(R (R Z7234 u44 44) u108 108),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1895,Z3335,(R (R (R Z5162 u20 20) u84 84) u120 120)⟩,⟨(R u7 Z707 7),(R (R (R Z2188 u74 74) u108 108) u122 122),Z3775,Z5693⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z2556 u117 117),(R (R Z4459 u96 96) u120 120),Z6092⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z6692 u44 44) u108 108),(R Z162 u20 20),(R Z162 u20 20)⟩,(R u65 Z1695 65),(R u57 Z2933 57),(R (R (R (R Z5102 u20 20) u84 84) u93 93) u96 96)⟩,⟨⟨(R u71 Z370 71),(R (R Z7394 u44 44) u108 108),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1974,Z3413,(R (R (R Z5184 u20 20) u84 84) u120 120)⟩,⟨(R u71 Z748 71),(R u62 Z2356 62),Z3859,(R (R Z5792 u109 109) u117 117)⟩,⟨(R u7 Z1145 7),(R u99 Z2647 99),(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),Z6188⟩⟩,⟨⟨⟨Z247,(R (R Z6878 u44 44) u108 108),Z247,Z247⟩,Z1761,(R u63 (R u57 Z3019 57) 63),(R (R (R (R Z5119 u20 20) u84 84) u96 96) u109 109)⟩,⟨⟨(R u91 Z538 91),(R (R Z7727 u44 44) u108 108),(R u91 Z538 91),(R u91 Z538 91)⟩,(R u71 Z2019 71),Z3500,(R Z5264 u117 117)⟩,⟨(R (R Z810 u76 76) u96 96),(R u63 Z2404 63),Z3881,(R (R (R Z5869 u117 117) u120 120) u124 124)⟩,⟨Z1197,Z2678,(R (R Z4910 u20 20) u84 84),(R (R Z6280 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6452,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1459,(R u62 Z2786 62),Z5002⟩,⟨⟨(R u71 Z322 71),(R (R (R Z7114 u44 44) u74 74) u108 108),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u99 Z1850 99),(R u63 Z3229 63),(R (R (R Z5144 u20 20) u84 84) u117 117)⟩,⟨Z653,(R u57 Z2095 57),Z3663,(R (R (R Z5562 u93 93) u109 109) u117 117)⟩,⟨(R (R Z942 u20 20) u27 27),(R Z2502 u108 108),(R Z4239 u117 117),Z6024⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6584,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1614,Z2848,(R (R (R Z5059 u20 20) u84 84) u93 93)⟩,⟨⟨(R u7 Z342 7),(R (R Z7279 u44 44) u108 108),(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1923 u109 109) u117 117),Z3353,(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117)⟩,⟨(R u7 Z719 7),(R u99 Z2230 99),Z3801,(R Z5700 u124 124)⟩,⟨Z1105,(R Z2582 u18 18),(R Z4740 u76 76),(R Z6112 u74 74)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z6708,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,Z1712,(R u57 Z2945 57),(R (R (R Z5106 u20 20) u84 84) u93 93)⟩,⟨⟨(R u1 Z398 1),(R (R Z7475 u44 44) u108 108),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1981 7),Z3425,(R (R (R (R Z5190 u20 20) u84 84) u120 120) u124 124)⟩,⟨Z764,(R u62 Z2364 62),Z3863,(R (R Z5819 u109 109) u117 117)⟩,⟨(R u71 Z1158 71),(R u99 Z2656 99),(R (R (R Z4835 u76 76) u96 96) u120 120),Z6216⟩⟩,⟨⟨⟨Z270,(R (R (R Z6897 u44 44) u74 74) u108 108),Z270,Z270⟩,(R u99 Z1797 99),(R u121 Z3058 121),(R (R (R (R Z5123 u20 20) u84 84) u96 96) u117 117)⟩,⟨⟨Z551,(R (R Z7772 u44 44) u108 108),Z551,Z551⟩,Z2030,Z3519,Z5278⟩,⟨(R u1 Z830 1),(R u63 Z2417 63),(R (R Z4052 u20 20) u84 84),Z5918⟩,⟨Z1206,(R (R Z2716 u84 84) u124 124),(R (R Z4915 u20 20) u84 84),Z6304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z6480 u44 44) u108 108),(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1470 u61 61),(R u62 Z2792 62),Z5006⟩,⟨⟨(R u71 Z330 71),(R (R (R Z7163 u44 44) u74 74) u108 108),(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1870 u108 108),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R (R Z5149 u20 20) u84 84) u109 109)⟩,⟨Z663,(R u121 Z2123 121),Z3719,(R (R Z5613 u96 96) u117 117)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z2506 u108 108),(R (R Z4405 u93 93) u117 117),Z6040⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6608,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1632 u28 28) u64 64),(R (R Z2877 u117 117) u127 127),(R (R Z5063 u20 20) u84 84)⟩,⟨⟨(R u71 Z362 71),(R (R Z7289 u44 44) u108 108),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1927,Z3375,(R (R Z5173 u20 20) u84 84)⟩,⟨(R u7 Z725 7),Z2310,Z3823,(R Z5713 u117 117)⟩,⟨(R Z1126 u94 94),(R u82 Z2593 82),(R (R Z4747 u76 76) u117 117),(R Z6148 u74 74)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6788,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1749,(R u121 Z2956 121),(R (R (R Z5110 u20 20) u84 84) u93 93)⟩,⟨⟨(R (R Z436 u74 74) u89 89),(R (R Z7485 u44 44) u108 108),(R (R Z436 u74 74) u89 89),(R (R Z436 u74 74) u89 89)⟩,(R u7 Z1993 7),Z3445,(R (R Z5227 u93 93) u109 109)⟩,⟨Z775,(R u126 Z2386 126),Z3873,(R (R (R Z5835 u109 109) u120 120) u124 124)⟩,⟨(R u71 Z1167 71),Z2666,(R Z4869 u76 76),Z6232⟩⟩,⟨⟨⟨Z296,(R (R Z6942 u44 44) u108 108),Z296,Z296⟩,(R u99 (R Z1813 u67 67) 99),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z5129 u20 20) u84 84)⟩,⟨⟨Z609,(R (R Z7804 u44 44) u108 108),Z609,Z609⟩,Z2052,Z3528,(R (R Z5307 u117 117) u120 120)⟩,⟨(R u65 Z849 65),(R (R Z2451 u109 109) u127 127),(R (R (R Z4133 u20 20) u84 84) u93 93),Z5964⟩,⟨(R (R Z1231 u84 84) u120 120),Z2731,(R Z4923 u93 93),Z6332⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6500,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u62 Z1510 62),Z2825,Z5014⟩,⟨⟨Z334,Z7173,Z334,Z334⟩,Z1885,Z3320,(R (R (R Z5154 u20 20) u84 84) u120 120)⟩,⟨(R Z702 u94 94),(R (R Z2183 u108 108) u122 122),Z3756,(R (R Z5636 u96 96) u124 124)⟩,⟨Z1047,(R u121 Z2541 121),(R Z4428 u96 96),Z6060⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6664,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u1 Z1678 1),Z2897,(R (R Z5068 u20 20) u84 84)⟩,⟨⟨(R u71 Z366 71),(R (R Z7366 u44 44) u108 108),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1961,Z3384,(R (R (R Z5179 u20 20) u84 84) u117 117)⟩,⟨(R u71 Z740 71),(R Z2321 u61 61),Z3830,(R (R Z5747 u117 117) u120 120)⟩,⟨(R u7 Z1137 7),Z2613,(R (R (R (R Z4755 u20 20) u76 76) u84 84) u96 96),(R Z6168 u74 74)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z6837,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1754,(R (R u121 (R Z2964 u89 89) 121) u122 122),(R (R (R Z5115 u20 20) u84 84) u96 96)⟩,⟨⟨Z515,(R (R Z7628 u44 44) u108 108),Z515,Z515⟩,(R u71 Z2012 71),Z3470,(R (R Z5243 u96 96) u117 117)⟩,⟨Z782,(R u126 Z2393 126),Z3877,(R (R Z5857 u117 117) u120 120)⟩,⟨(R u71 Z1174 71),Z2671,(R (R Z4887 u76 76) u124 124),Z6252⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z7031 u44 44) u108 108),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u99 (R Z1817 u67 67) 99),(R u126 Z3195 126),(R (R (R Z5134 u20 20) u84 84) u117 117)⟩,⟨⟨Z621,(R (R Z7838 u44 44) u108 108),Z621,Z621⟩,Z2078,Z3589,(R (R (R Z5513 u93 93) u96 96) u109 109)⟩,⟨(R u90 (R u82 Z907 82) 90),Z2458,(R (R Z4145 u20 20) u84 84),Z5984⟩,⟨(R u92 (R u91 Z1373 91) 92),(R Z2743 u61 61),(R Z4968 u93 93),Z6404⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z6436 u44 44) u108 108),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u91 (R Z1393 u89 89) 91),(R u62 Z2780 62),(R (R Z4983 u96 96) u109 109)⟩,⟨⟨(R u71 Z318 71),(R (R (R Z7064 u44 44) u74 74) u108 108),(R u71 Z318 71),(R u71 Z318 71)⟩,Z1837,(R u126 Z3207 126),(R (R Z5141 u20 20) u84 84)⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z7850 u44 44) u108 108),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,Z2083,Z3616,(R (R Z5534 u93 93) u109 109)⟩,⟨(R (R Z938 u20 20) u27 27),Z2495,(R (R (R Z4183 u20 20) u84 84) u124 124),Z6012⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6532,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u63 Z1557 63),(R u63 Z2834 63),(R (R Z5032 u109 109) u117 117)⟩,⟨⟨(R u7 Z339 7),Z7246,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1897,Z3341,(R (R (R Z5165 u20 20) u84 84) u109 109)⟩,⟨(R u7 Z710 7),Z2189,Z3776,(R Z5695 u120 120)⟩,⟨Z1076,Z2560,(R (R Z4636 u109 109) u117 117),Z6100⟩⟩,⟨⟨⟨Z163,(R (R Z6696 u44 44) u108 108),Z163,Z163⟩,(R u99 (R u65 Z1698 65) 99),(R u57 Z2935 57),(R (R (R Z5103 u20 20) u84 84) u93 93)⟩,⟨⟨Z387,Z7441,Z387,Z387⟩,Z1975,Z3415,(R (R (R Z5185 u20 20) u84 84) u124 124)⟩,⟨(R u71 Z749 71),(R u62 Z2358 62),Z3860,(R (R Z5794 u109 109) u124 124)⟩,⟨(R u7 Z1146 7),(R u99 Z2649 99),(R (R (R (R Z4766 u20 20) u76 76) u84 84) u124 124),Z6192⟩⟩,⟨⟨⟨Z267,(R (R Z6879 u44 44) u108 108),Z267,Z267⟩,Z1762,(R u57 Z3020 57),(R (R (R Z5120 u20 20) u84 84) u96 96)⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R Z7728 u44 44) u108 108),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,(R u99 (R u71 Z2021 71) 99),Z3501,(R Z5265 u120 120)⟩,⟨Z811,(R u63 Z2407 63),Z3884,Z5878⟩,⟨Z1202,Z2680,(R (R Z4911 u20 20) u84 84),Z6284⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6460,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1461,(R u62 Z2787 62),Z5003⟩,⟨⟨(R u71 Z324 71),(R Z7126 u74 74),(R u71 Z324 71),(R u71 Z324 71)⟩,(R u99 Z1851 99),(R u63 Z3231 63),(R (R (R Z5145 u20 20) u84 84) u120 120)⟩,⟨Z654,(R u121 Z2112 121),Z3689,(R (R (R Z5563 u93 93) u109 109) u120 120)⟩,⟨(R Z943 u27 27),(R Z2503 u108 108),(R (R Z4369 u93 93) u96 96),Z6028⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z6588 u44 44) u108 108),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1628 u28 28) u64 64),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z5060 u20 20) u84 84) u96 96)⟩,⟨⟨(R u7 Z343 7),(R (R Z7283 u44 44) u108 108),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1924,Z3357,(R (R (R (R Z5169 u20 20) u84 84) u109 109) u120 120)⟩,⟨(R u7 Z720 7),(R u99 Z2233 99),Z3803,(R (R Z5705 u120 120) u124 124)⟩,⟨(R u82 Z1108 82),(R Z2584 u18 18),(R Z4741 u76 76),(R Z6120 u74 74)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z6712,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,Z1729,(R u57 Z2947 57),(R (R (R (R Z5107 u20 20) u84 84) u93 93) u109 109)⟩,⟨⟨(R u65 Z424 65),(R (R Z7479 u44 44) u108 108),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1986 7),Z3427,(R (R Z5222 u93 93) u96 96)⟩,⟨Z770,(R u62 Z2365 62),Z3864,(R (R Z5821 u109 109) u124 124)⟩,⟨(R u71 Z1161 71),(R u99 Z2658 99),(R (R (R Z4836 u76 76) u96 96) u124 124),(R (R Z6220 u44 44) u108 108)⟩⟩,⟨⟨⟨Z293,Z6920,Z293,Z293⟩,(R u99 Z1799 99),(R u121 (R u91 Z3059 91) 121),(R (R (R (R Z5124 u20 20) u84 84) u96 96) u120 120)⟩,⟨⟨Z557,(R (R Z7791 u44 44) u108 108),Z557,Z557⟩,Z2031,Z3521,(R Z5285 u109 109)⟩,⟨(R u82 (R u65 Z840 65) 82),Z2434,(R Z4069 u96 96),Z5942⟩,⟨(R Z1207 u20 20),(R (R (R Z2717 u84 84) u120 120) u124 124),(R (R (R Z4917 u20 20) u84 84) u117 117),Z6308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6484,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1471 u61 61),(R u126 Z2815 126),(R Z5008 u117 117)⟩,⟨⟨(R u71 Z331 71),(R (R (R Z7167 u44 44) u74 74) u108 108),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1871,(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127),(R (R Z5150 u20 20) u84 84)⟩,⟨Z680,(R u121 Z2125 121),Z3722,(R (R Z5625 u96 96) u109 109)⟩,⟨Z1032,(R u57 Z2512 57),(R (R Z4407 u93 93) u117 117),Z6044⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z6628,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,Z1659,Z2884,(R (R (R Z5065 u20 20) u84 84) u109 109)⟩,⟨⟨(R u71 Z363 71),Z7295,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1928,Z3376,(R (R (R Z5174 u20 20) u84 84) u117 117)⟩,⟨(R u71 Z733 71),Z2313,Z3824,(R Z5725 u109 109)⟩,⟨Z1129,(R u82 Z2602 82),(R (R Z4748 u76 76) u120 120),(R Z6152 u74 74)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z6789 u44 44) u108 108),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1750,(R u121 Z2958 121),(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117)⟩,⟨⟨(R Z461 u26 26),Z7486,(R Z461 u26 26),(R Z461 u26 26)⟩,(R u7 Z1997 7),Z3446,(R (R Z5231 u93 93) u117 117)⟩,⟨Z777,(R u126 Z2388 126),Z3874,(R (R Z5847 u117 117) u120 120)⟩,⟨(R u71 Z1169 71),Z2667,(R (R Z4876 u76 76) u109 109),Z6236⟩⟩,⟨⟨⟨Z297,Z6976,Z297,Z297⟩,(R u99 (R Z1814 u67 67) 99),(R u62 Z3191 62),(R (R (R Z5130 u20 20) u84 84) u109 109)⟩,⟨⟨Z615,(R (R Z7808 u44 44) u108 108),Z615,Z615⟩,Z2053,Z3545,(R (R Z5308 u117 117) u124 124)⟩,⟨(R u65 Z856 65),(R Z2452 u127 127),(R (R (R Z4136 u20 20) u84 84) u93 93),Z5968⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),Z2735,(R Z4924 u96 96),(R (R Z6336 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6512,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u62 Z1515 62),Z2826,(R Z5017 u117 117)⟩,⟨⟨(R u7 Z335 7),Z7179,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1888,Z3322,(R (R (R Z5155 u20 20) u84 84) u124 124)⟩,⟨(R (R Z703 u74 74) u94 94),(R (R (R Z2185 u74 74) u108 108) u122 122),Z3760,(R (R Z5643 u96 96) u117 117)⟩,⟨Z1049,(R u121 Z2542 121),(R (R Z4440 u96 96) u109 109),Z6068⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6672,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u99 (R u65 Z1689 65) 99),(R Z2899 u64 64),(R (R (R Z5069 u20 20) u84 84) u117 117)⟩,⟨⟨(R u71 Z367 71),(R (R Z7384 u44 44) u108 108),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1965,Z3385,(R (R (R Z5180 u20 20) u84 84) u120 120)⟩,⟨(R u71 Z742 71),Z2348,Z3833,(R Z5761 u109 109)⟩,⟨(R u7 Z1139 7),Z2620,(R (R (R Z4762 u20 20) u76 76) u84 84),Z6172⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z6852 u44 44) u108 108),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1755,(R u62 (R u57 Z2966 57) 62),(R (R (R Z5116 u20 20) u84 84) u96 96)⟩,⟨⟨(R Z518 u27 27),(R (R Z7683 u44 44) u108 108),(R Z518 u27 27),(R Z518 u27 27)⟩,(R u71 Z2013 71),Z3471,(R (R Z5244 u96 96) u120 120)⟩,⟨(R (R Z805 u76 76) u96 96),(R u126 Z2394 126),Z3878,(R (R Z5860 u120 120) u124 124)⟩,⟨(R u71 Z1175 71),Z2672,(R (R Z4904 u20 20) u84 84),Z6260⟩⟩,⟨⟨⟨(R u7 Z308 7),(R (R Z7032 u44 44) u108 108),(R u7 Z308 7),(R u7 Z308 7)⟩,Z1818,(R u126 Z3197 126),(R (R (R Z5135 u20 20) u84 84) u120 120)⟩,⟨⟨Z623,(R (R Z7843 u44 44) u108 108),Z623,Z623⟩,(R Z2079 u120 120),Z3591,(R (R Z5514 u93 93) u96 96)⟩,⟨(R u90 (R u82 Z908 82) 90),Z2463,(R (R Z4168 u20 20) u84 84),Z5988⟩,⟨(R u92 (R u91 Z1374 91) 92),(R Z2744 u61 61),(R (R Z4971 u93 93) u109 109),Z6408⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17108 ok17108)
