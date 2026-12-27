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
private def s33465 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94560952975371) (lf 114362363281476) (lf 90117)) (node (lf 126456052375714) (lf 8486367050803601473564) (lf 126456052375714) (lf 126456052375714)) (node (lf 51132727140427) (lf 1116992771199991862) (lf 51132727140427) (lf 51132727140427)) (node (lf 62129856913457) (lf 1130511269347491872) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 80999653353768227677749252) (lf 100064886997046) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62126769446957) (lf 123157516910646) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728595) (lf 1008911877164236864) (lf 1728595) (lf 1728595)) (node (lf 1711431637323710524) (lf 1130525565817438282) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 14295474323) (lf 85769423388696) (lf 14295474323) (lf 14295474323)) (node (lf 4094124077) (lf 15033204832) (lf 4094124077) (lf 4094124077)) (node (lf 6510338139) (lf 116555749556308) (lf 6510338139) (lf 6510338139)) (node (lf 3440925) (lf 5903651740395191353366) (lf 3440925) (lf 3440925))) (node (node (lf 10805829783) (lf 123152819290136) (lf 10805829783) (lf 10805829783)) (node (lf 46734412161093) (lf 1035922479812231212) (lf 46734412161093) (lf 46734412161093)) (node (lf 1908841) (lf 1130480481410842632) (lf 1908841) (lf 1908841)) (node (lf 3440987) (lf 8781650066171335786528) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1204363) (lf 85768618082315) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 954848889621086236) (lf 1417261) (lf 1417261)) (node (lf 121510062301325) (lf 1008916274136809530) (lf 121510062301325) (lf 121510062301325)) (node (lf 13651122103079349665842) (lf 1130500274633703462) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 253963) (lf 954868679756480523) (lf 253963) (lf 253963)) (node (lf 1499315) (lf 109964048269376) (lf 1499315) (lf 1499315)) (node (lf 1531287651155091538) (lf 1008916274136957000) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 17249018081) (lf 96766150443016) (lf 17249018081) (lf 17249018081))) (node (node (lf 118209782210711) (lf 16643981336) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228309039) (lf 7084369473998944649260) (lf 4228309039) (lf 4228309039)) (node (lf 1843297) (lf 117655261184086) (lf 1843297) (lf 1843297)) (node (lf 3195179) (lf 8191291199919214952470) (lf 3195179) (lf 3195179))) (node (node (lf 53330676293657) (lf 116558702215196) (lf 53330676293657) (lf 53330676293657)) (node (lf 14430052547) (lf 7527136373262611120182) (lf 14430052547) (lf 14430052547)) (node (lf 136355080093896) (lf 1130485979237498892) (lf 136355080093896) (lf 136355080093896)) (node (lf 3457381) (lf 114360350015526) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13221568645) (lf 13422911560) (lf 13221568645) (lf 13221568645)) (node (lf 130303739125901) (lf 1008892085552283676) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449862223) (lf 1117010363385823290) (lf 7449862223) (lf 7449862223)) (node (lf 991351) (lf 1130531061228175402) (lf 991351) (lf 991351))) (node (node (lf 1187857) (lf 116555346771979) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503578646) (lf 13422592072) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52233044189211) (lf 8265105227498765598796) (lf 52233044189211) (lf 52233044189211)) (node (lf 3482023) (lf 6051225687487578062860) (lf 3482023) (lf 3482023))) (node (node (lf 85232590831888008332066826) (lf 136347495383064) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1441187619047702560) (lf 7527136367765052981292) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 6913040483) (lf 1117019159478976602) (lf 6913040483) (lf 6913040483)) (node (lf 3391803) (lf 12349292570) (lf 3391803) (lf 3391803))) (node (node (lf 1008911880453062800) (lf 774704904928591900) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 57729259970569) (lf 918834385582129206) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742797) (lf 1130493676490096662) (lf 7315742797) (lf 7315742797)) (node (lf 3482023) (lf 8191210149419573297200) (lf 3482023) (lf 3482023)))) (node (node (node (lf 109960827576452) (lf 16643981319) (lf 109960827576452) (lf 109960827576452)) (node (lf 7449468971) (lf 112161729380396) (lf 7449468971) (lf 7449468971)) (node (lf 62127843418185) (lf 7896161332227578953792) (lf 62127843418185) (lf 62127843418185)) (node (lf 2039929) (lf 122058139672670) (lf 2039929) (lf 2039929))) (node (node (lf 11879456905) (lf 7517011979) (lf 11879456905) (lf 11879456905)) (node (lf 136902151184567) (lf 14227947604) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510321749) (lf 112157703094348) (lf 6510321749) (lf 6510321749)) (node (lf 3260687) (lf 7453250294686092181516) (lf 3260687) (lf 3260687))) (node (node (lf 10537361549) (lf 116554944118808) (lf 10537361549) (lf 10537361549)) (node (lf 1153027619828400288) (lf 954857686519414828) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 61029942616103) (lf 136347495825508) (lf 61029942616103) (lf 61029942616103)) (node (lf 3195211) (lf 1044936279357980704) (lf 3195211) (lf 3195211))) (node (node (lf 8338730055520019054755) (lf 954848888547131420) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829174317131) (lf 100062269751350) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129856897103) (lf 1130500273828397082) (lf 62129856897103) (lf 62129856897103)) (node (lf 3391869) (lf 1044946176573243466) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 286727) (lf 9328951320) (lf 8781695125257353756746) (lf 286727)) (node (lf 58827026571307) (lf 900805694092541980) (lf 58827026571307) (lf 58827026571307)) (node (lf 59928820162629) (lf 963875879145439290) (lf 59928820162629) (lf 59928820162629)) (node (lf 13577312605488510992464) (lf 999887086058979360) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 95118293082253) (lf 1116992772475125814) (lf 95118293082253) (lf 95118293082253)) (node (lf 91882494649641645491191824) (lf 12214730806) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 5839151171) (lf 1035933474525855808) (lf 5839151171) (lf 5839151171)) (node (lf 2105581) (lf 1130525566220091472) (lf 2105581) (lf 2105581))) (node (node (lf 1745053) (lf 475160) (lf 1745053) (lf 1745053)) (node (lf 4094009373) (lf 136354475212896) (lf 4094009373) (lf 4094009373)) (node (lf 6376087631) (lf 116555749605460) (lf 6376087631) (lf 6376087631)) (node (lf 3211553) (lf 7010483406417541988374) (lf 3211553) (lf 3211553))) (node (node (lf 12819095707) (lf 7517011992) (lf 12819095707) (lf 12819095707)) (node (lf 112713432342723) (lf 900819985864540214) (lf 112713432342723) (lf 112713432342723)) (node (lf 66528037642343) (lf 1130493675550572552) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178845) (lf 8560054952304818077732) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1597587) (lf 1116978478823964700) (lf 1597587) (lf 1597587)) (node (lf 59926672416811) (lf 963856088204754972) (lf 59926672416811) (lf 59926672416811)) (node (lf 8707854109071898132676) (lf 1117002666804314170) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023603) (lf 1130517866820010022) (lf 2023603) (lf 2023603))) (node (node (lf 81605370723245044590002182) (lf 1008911876090232843) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388627) (lf 12885639232) (lf 12282388627) (lf 12282388627)) (node (lf 14295916741) (lf 9150593976835685220424) (lf 14295916741) (lf 14295916741)) (node (lf 3187075) (lf 12349145096) (lf 3187075) (lf 3187075))) (node (node (lf 117659959279767) (lf 94564711235608) (lf 117659959279767) (lf 117659959279767)) (node (lf 106115691372703) (lf 864785690750566444) (lf 106115691372703) (lf 106115691372703)) (node (lf 1585320401457348640) (lf 1117010363385987158) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3375405) (lf 7010483408616565243930) (lf 3375405) (lf 3375405))) (node (node (lf 87046201075363972919787536) (lf 126454307012636) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15503909065) (lf 8265006136212335362102) (lf 15503909065) (lf 15503909065)) (node (lf 59930564976683) (lf 1130494775330652172) (lf 59930564976683) (lf 59930564976683)) (node (lf 3457383) (lf 8560081977201117233194) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1351813) (lf 14228217940) (lf 1351813) (lf 1351813)) (node (lf 792728653582860428) (lf 85769021325340) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040730831) (lf 7516930106) (lf 16040730831) (lf 16040730831)) (node (lf 974951) (lf 855780694075883568) (lf 974951) (lf 974951))) (node (node (lf 5435957261) (lf 117657073172566) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091735) (lf 136352864600136) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909840411) (lf 1035940071327088716) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178761) (lf 7010456379322219577356) (lf 3178761) (lf 3178761))) (node (node (lf 86871888846986) (lf 105559827677208) (lf 86871888846986) (lf 86871888846986)) (node (lf 106115691389089) (lf 8265006130714777223212) (lf 106115691389089) (lf 106115691389089)) (node (lf 15504007363) (lf 123152819322976) (lf 15504007363) (lf 15504007363)) (node (lf 3244351) (lf 8191210137324945391642) (lf 3244351) (lf 3244351))) (node (node (lf 2886000675) (lf 7084369465202851627036) (lf 2886000675) (lf 2886000675)) (node (lf 15638012101) (lf 9150503894947532996662) (lf 15638012101) (lf 15638012101)) (node (lf 7584194605) (lf 138001058545686) (lf 7584194605) (lf 7584194605)) (node (lf 3424627) (lf 8191291214212866113584) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1138699) (lf 94561892663303) (lf 1138699) (lf 1138699)) (node (lf 11879702699) (lf 123156845821996) (lf 11879702699) (lf 11879702699)) (node (lf 101553901283135817486237712) (lf 954868681635692608) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 141303956300009) (lf 1130511271360757822) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14027202705) (lf 136348770959472) (lf 14027202705) (lf 14027202705)) (node (lf 34638710399019) (lf 123159664394326) (lf 34638710399019) (lf 34638710399019)) (node (lf 6241820701) (lf 963886875604074580) (lf 6241820701) (lf 6241820701)) (node (lf 3211543) (lf 7010555458514021908492) (lf 3211543) (lf 3211543))) (node (node (lf 1302559) (lf 1117009263874179096) (lf 1302559) (lf 1302559)) (node (lf 5570650179) (lf 9150548925446248644652) (lf 5570650179) (lf 5570650179)) (node (lf 108203214782563847118798886) (lf 136347495825514) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391821) (lf 8560145022098342395936) (lf 3391821) (lf 3391821))) (node (node (lf 11611185285) (lf 85768618328092) (lf 11611185285) (lf 11611185285)) (node (lf 58829979607107) (lf 1116992771199811638) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030076833871) (lf 1130514567479771162) (lf 61030076833871) (lf 61030076833871)) (node (lf 3506557) (lf 15973417070) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 286739) (lf 10470121500) (lf 127558247841886) (lf 286739)) (node (lf 90068884478223274941366282) (lf 7896125283639350624284) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939109294114897932) (lf 1035933474257109050) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 958563) (lf 1130496975964553252) (lf 958563) (lf 958563))) (node (node (lf 112711552835717) (lf 112159514787898) (lf 112711552835717) (lf 112711552835717)) (node (lf 864788446912544912) (lf 13690830906) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295916739) (lf 7896125307828606435400) (lf 14295916739) (lf 14295916739)) (node (lf 7986864223) (lf 16846274670) (lf 7986864223) (lf 7986864223))) (node (node (lf 47832447000599) (lf 14227767320) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362592315) (lf 16643981412) (lf 4362592315) (lf 4362592315)) (node (lf 123710025162959) (lf 117654858448982) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195173) (lf 12349259798) (lf 3195173) (lf 3195173))) (node (node (lf 14966841503) (lf 7517061144) (lf 14966841503) (lf 14966841503)) (node (lf 117111478853765) (lf 100061598400566) (lf 117111478853765) (lf 117111478853765)) (node (lf 62129454227529) (lf 138001058430984) (lf 62129454227529) (lf 62129454227529)) (node (lf 3408225) (lf 104464611000356) (lf 3408225) (lf 3408225)))) (node (node (node (lf 872488965) (lf 12214255627) (lf 872488965) (lf 872488965)) (node (lf 26941055082509) (lf 9150548916650155622428) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854107422429315212) (lf 112157702848570) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859795) (lf 1130534359494672422) (lf 1859795) (lf 1859795))) (node (node (lf 1695889) (lf 105560632983563) (lf 1695889) (lf 1695889)) (node (lf 1515685) (lf 12885770304) (lf 1515685) (lf 1515685)) (node (lf 1540295950055694418) (lf 109958679838792) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 3252619) (lf 107761266884616) (lf 3252619) (lf 3252619))) (node (node (lf 1261025489527685128) (lf 864791188308672536) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 105565935485086) (lf 963864884029112364) (lf 105565935485086) (lf 105565935485086)) (node (lf 123710025113761) (lf 123152416637018) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244337) (lf 6272640667264605274138) (lf 3244337) (lf 3244337))) (node (node (lf 123705863938193) (lf 6715389547731715719196) (lf 123705863938193) (lf 123705863938193)) (node (lf 117661570236610) (lf 864791191529979958) (lf 117661570236610) (lf 117661570236610)) (node (lf 58830516477995) (lf 1130507969470382092) (lf 58830516477995) (lf 58830516477995)) (node (lf 3457387) (lf 7453340383171314171946) (lf 3457387) (lf 3457387)))) (node (node (node (lf 188423) (lf 1138778) (lf 188423) (lf 188423)) (node (lf 1062946280693858444) (lf 1035913683719208988) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1827023) (lf 7114358842) (lf 1827023) (lf 1827023)) (node (lf 7986798647) (lf 1130517867491098672) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288604689) (lf 9329000538) (lf 3288604689) (lf 3288604689)) (node (lf 7010591510958326464662) (lf 13691027532) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765570287955624935450) (lf 1008918474234003532) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3178765) (lf 8781343810401557757964) (lf 3178765) (lf 3178765))) (node (node (lf 18143888236557) (lf 1116998268757737496) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115288670369) (lf 864785693971841068) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731139018789) (lf 9150621011627589025888) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408193) (lf 7010555469509138186272) (lf 3408193) (lf 3408193))) (node (node (lf 11476967587) (lf 819740900799725596) (lf 11476967587) (lf 11476967587)) (node (lf 15638012041) (lf 954863184077553718) (lf 15638012041) (lf 15638012041)) (node (lf 15906480301) (lf 16845553686) (lf 15906480301) (lf 15906480301)) (node (lf 3424633) (lf 8560289146082511536176) (lf 3424633) (lf 3424633)))) (node (node (node (lf 614411) (lf 94564040146955) (lf 614411) (lf 614411)) (node (lf 11745452199) (lf 11543642156) (lf 11745452199) (lf 11745452199)) (node (lf 114912724066449) (lf 105559827890240) (lf 114912724066449) (lf 114912724066449)) (node (lf 1153058410315186360) (lf 1130525565012131902) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1237139) (lf 864776894657298456) (lf 1237139) (lf 1237139)) (node (lf 34638576115739) (lf 14362214486) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101305037) (lf 116554944168020) (lf 15101305037) (lf 15101305037)) (node (lf 3424537) (lf 909828289194442764) (lf 3424537) (lf 3424537))) (node (node (lf 6375612447) (lf 123151745499160) (lf 6375612447) (lf 6375612447)) (node (lf 14161584323) (lf 94565516918828) (lf 14161584323) (lf 14161584323)) (node (lf 16577798375) (lf 137999447662624) (lf 16577798375) (lf 16577798375)) (node (lf 3391829) (lf 8560172043696106668064) (lf 3391829) (lf 3391829))) (node (node (lf 10847144907794593103878) (lf 1116978477548388380) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291233317385788735498) (lf 1035927976699265078) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040902830) (lf 1130525562596212762) (lf 16040902830) (lf 16040902830)) (node (lf 3408255) (lf 8191237178713918963774) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1138821) (lf 963856087935844363) (lf 1138821) (lf 1138821)) (node (lf 783720904639398026) (lf 918820093004709916) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130305886871749) (lf 918844280247222330) (lf 130305886871749) (lf 130305886871749)) (node (lf 974931) (lf 1130517866685792292) (lf 974931) (lf 974931))) (node (node (lf 7527046280383705464964) (lf 7114014731) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105564995960976) (lf 819258) (lf 105564995960976) (lf 105564995960976)) (node (lf 963886882651390098) (lf 954873079682203720) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 210014640652382) (lf 84671522357256) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 84023517546408279848181766) (lf 819224) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4362592287) (lf 917610) (lf 4362592287) (lf 4362592287)) (node (lf 123160269340830) (lf 8486511197877514797142) (lf 123160269340830) (lf 123160269340830)) (node (lf 3227943) (lf 8560145016600784257046) (lf 3227943) (lf 3227943))) (node (node (lf 35736342732825) (lf 10469457948) (lf 35736342732825) (lf 35736342732825)) (node (lf 918844288368394372) (lf 100062672142390) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 136355080093896) (lf 16845438984) (lf 136355080093896) (lf 136355080093896)) (node (lf 3539297) (lf 12349390886) (lf 3539297) (lf 3539297)))) (node (node (node (lf 4630814725) (lf 1138746) (lf 4630814725) (lf 4630814725)) (node (lf 97318390292645) (lf 85769423896604) (lf 97318390292645) (lf 97318390292645)) (node (lf 6376005711) (lf 116555749425210) (lf 6376005711) (lf 6376005711)) (node (lf 991349) (lf 1130514568553513002) (lf 991349) (lf 991349))) (node (node (lf 1433759) (lf 1008918476045942860) (lf 1433759) (lf 1433759)) (node (lf 34638307680279) (lf 116561655005256) (lf 34638307680279) (lf 34638307680279)) (node (lf 14430134423) (lf 8265096220299510841420) (lf 14430134423) (lf 14430134423)) (node (lf 3318163) (lf 127552476479496) (lf 3318163) (lf 3318163))) (node (node (lf 50031738724379) (lf 109955995090968) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356260913) (lf 1035922479140782124) (lf 35738356260913) (lf 35738356260913)) (node (lf 9445746397716005126304) (lf 7114358874) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3408183) (lf 93468823470106) (lf 3408183) (lf 3408183))) (node (node (lf 1008894837821505680) (lf 774704903854850076) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 126458200178882) (lf 900819987072614454) (lf 126458200178882) (lf 126458200178882)) (node (lf 13355929156955920744490) (lf 1130525561656688652) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3375473) (lf 127554758180906) (lf 3375473) (lf 3375473)))) (node (node (node (lf 79791760533807327459983364) (lf 868359) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4228259887) (lf 100067101294636) (lf 4228259887) (lf 4228259887)) (node (lf 44535523156041) (lf 7517061178) (lf 44535523156041) (lf 44535523156041)) (node (lf 16712130743) (lf 104465953628222) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805715085) (lf 123152819290123) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651826838) (lf 14227816532) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321755) (lf 112157703045196) (lf 6510321755) (lf 6510321755)) (node (lf 3293453) (lf 8560027917512914272268) (lf 3293453) (lf 3293453))) (node (node (lf 85837127663781805736280076) (lf 112156226453528) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 869299194036617376) (lf 918828889097732140) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 107598678058756990325784612) (lf 126451354222692) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3522881) (lf 8560081971703559094304) (lf 3522881) (lf 3522881))) (node (node (lf 12013854883) (lf 9150404801462079504412) (lf 12013854883) (lf 12013854883)) (node (lf 128107132035209) (lf 8486466144289054965814) (lf 128107132035209) (lf 128107132035209)) (node (lf 7584211051) (lf 1130491477735243802) (lf 7584211051) (lf 7584211051)) (node (lf 3539321) (lf 909834889216999492) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1663115) (lf 100059450884107) (lf 1663115) (lf 1663115)) (node (lf 16040452263) (lf 109963377180726) (lf 16040452263) (lf 16040452263)) (node (lf 941365585509941392) (lf 1116998268757950528) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 958525) (lf 1130525565414785092) (lf 958525) (lf 958525))) (node (node (lf 10403111059) (lf 1008892084880637976) (lf 10403111059) (lf 10403111059)) (node (lf 11584834534455804051482) (lf 15435874394) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14832738461) (lf 1008922871475208276) (lf 14832738461) (lf 14832738461)) (node (lf 3244315) (lf 104463000387596) (lf 3244315) (lf 3244315))) (node (node (lf 4228112407) (lf 136347495645208) (lf 4228112407) (lf 4228112407)) (node (lf 1859779) (lf 9150593961442522431532) (lf 1859779) (lf 1859779)) (node (lf 16577847527) (lf 138001460928574) (lf 16577847527) (lf 16577847527)) (node (lf 3424599) (lf 122056528871456) (lf 3424599) (lf 3424599))) (node (node (lf 127005875298467) (lf 7896071240443822080028) (lf 127005875298467) (lf 127005875298467)) (node (lf 113263389532298) (lf 1035927976967716918) (lf 113263389532298) (lf 113263389532298)) (node (lf 131407076245678) (lf 1130496975696117792) (lf 131407076245678) (lf 131407076245678)) (node (lf 3539327) (lf 127556100358206) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 155653) (lf 9328607256) (lf 127556503011396) (lf 155653)) (node (lf 126456052433063) (lf 864776897476165660) (lf 126456052433063) (lf 126456052433063)) (node (lf 59928820162635) (lf 900825483422728250) (lf 59928820162635) (lf 59928820162635)) (node (lf 62129856716849) (lf 1130514567882424352) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 81000833945388945089052676) (lf 1008906378532012043) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 62126769446929) (lf 12214632502) (lf 62126769446929) (lf 62126769446929)) (node (lf 5839167571) (lf 9150593972437638709312) (lf 5839167571) (lf 5839167571)) (node (lf 2105595) (lf 1130531063375659082) (lf 2105595) (lf 2105595))) (node (node (lf 1745043) (lf 1116978477548142616) (lf 1745043) (lf 1745043)) (node (lf 4094124061) (lf 126458870415456) (lf 4094124061) (lf 4094124061)) (node (lf 53332690034719) (lf 1117009263874310228) (lf 53332690034719) (lf 53332690034719)) (node (lf 3490077) (lf 6272586621870053474326) (lf 3490077) (lf 3490077))) (node (node (lf 12819112095) (lf 1117015860944044056) (lf 12819112095) (lf 12819112095)) (node (lf 55530505183301) (lf 94565517049900) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129454243941) (lf 1130485978969063432) (lf 62129454243941) (lf 62129454243941)) (node (lf 3473755) (lf 8781695102167609573408) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1335435) (lf 85769020735499) (lf 1335435) (lf 1335435)) (node (lf 26941055131685) (lf 954848890023739420) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323533) (lf 109957874253882) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056439) (lf 138001058676774) (lf 2056439) (lf 2056439))) (node (node (lf 385035) (lf 963875879145439243) (lf 385035) (lf 385035)) (node (lf 1466531) (lf 112163071557696) (lf 1466531) (lf 1466531)) (node (lf 1531287650685304900) (lf 109958277054536) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 17249018049) (lf 855785093397463048) (lf 17249018049) (lf 17249018049))) (node (node (lf 100066162565266) (lf 864785690750451736) (lf 100066162565266) (lf 100066162565266)) (node (lf 4228309023) (lf 8264961094718503436332) (lf 4228309023) (lf 4228309023)) (node (lf 53332690051105) (lf 1117010363385938006) (lf 53332690051105) (lf 53332690051105)) (node (lf 3244331) (lf 122055857782806) (lf 3244331) (lf 3244331))) (node (node (lf 87045020344130017658339344) (lf 10469720092) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15503794371) (lf 7822284278442500816950) (lf 15503794371) (lf 15503794371)) (node (lf 16644907208) (lf 1130488178260787212) (lf 16644907208) (lf 16644907208)) (node (lf 3506533) (lf 127554489745446) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1155205) (lf 13690830855) (lf 1155205) (lf 1155205)) (node (lf 97318390243469) (lf 1008892085954936860) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448523) (lf 123151745499194) (lf 14027448523) (lf 14027448523)) (node (lf 8121147495) (lf 1130534359763107882) (lf 8121147495) (lf 8121147495))) (node (node (lf 1140957193) (lf 116557561544788) (lf 1140957193) (lf 1140957193)) (node (lf 11437512780695877238806) (lf 126457259802696) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 51133398278171) (lf 963882477960216652) (lf 51133398278171) (lf 51133398278171)) (node (lf 3514795) (lf 6272586616372495335436) (lf 3514795) (lf 3514795))) (node (node (lf 85232590957989897477251082) (lf 900825483422728216) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1441187619047604256) (lf 7822284272944942678060) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7181475939) (lf 7517061210) (lf 7181475939) (lf 7181475939)) (node (lf 3473723) (lf 999900282681540634) (lf 3473723) (lf 3473723))) (node (node (lf 1335331) (lf 774704905331245084) (lf 1335331) (lf 1335331)) (node (lf 57729796874249) (lf 918834386253217846) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742765) (lf 1130494776001740822) (lf 7315742765) (lf 7315742765)) (node (lf 3539313) (lf 8560145030894435418160) (lf 3539313) (lf 3539313)))) (node (node (node (lf 109960827576452) (lf 16643981323) (lf 109960827576452) (lf 109960827576452)) (node (lf 4228243495) (lf 116559775957036) (lf 4228243495) (lf 4228243495)) (node (lf 62128917192781) (lf 954868680159297600) (lf 62128917192781) (lf 62128917192781)) (node (lf 1693419988264583272) (lf 138003608961118) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14026940553) (lf 9329049700) (lf 14026940553) (lf 14026940553)) (node (lf 16711688377) (lf 14227996756) (lf 16711688377) (lf 16711688377)) (node (lf 6510321741) (lf 1117004865827848268) (lf 6510321741) (lf 6510321741)) (node (lf 3293455) (lf 93467883945996) (lf 3293455) (lf 3293455))) (node (node (lf 10805813389) (lf 1035944469373550616) (lf 10805813389) (lf 10805813389)) (node (lf 1597507) (lf 963864884297777196) (lf 1597507) (lf 1597507)) (node (lf 61029808365607) (lf 126451354255462) (lf 61029808365607) (lf 61029808365607)) (node (lf 3260747) (lf 7674701306558673305632) (lf 3260747) (lf 3260747))) (node (node (lf 1351717) (lf 963856087936090140) (lf 1351717) (lf 1351717)) (node (lf 50032947060803) (lf 1035927976699183158) (lf 50032947060803) (lf 50032947060803)) (node (lf 7584211023) (lf 138001058578458) (lf 7584211023) (lf 7584211023)) (node (lf 3416479) (lf 1044949475108126800) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548871) (lf 9329000472) (lf 127557308317776) (lf 548871)) (node (lf 58827831877675) (lf 900805694495195164) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388872717) (lf 105559156588602) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577312605488510992432) (lf 1130525562998865952) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 112710479126669) (lf 105557411708935) (lf 112710479126669) (lf 112710479126669)) (node (lf 11216124835161333678096) (lf 136351656640566) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5839151123) (lf 1035933474928508992) (lf 5839151123) (lf 5839151123)) (node (lf 2105565) (lf 1130534362313244752) (lf 2105565) (lf 2105565))) (node (node (lf 1745029) (lf 12885426200) (lf 1745029) (lf 1745029)) (node (lf 1564735) (lf 15435874404) (lf 1564735) (lf 1564735)) (node (lf 6376087583) (lf 1117009263874408532) (lf 6376087583) (lf 6376087583)) (node (lf 3244321) (lf 8191075027137100775446) (lf 3244321) (lf 3244321))) (node (node (lf 14966579355) (lf 136347495727128) (lf 14966579355) (lf 14966579355)) (node (lf 117111478853827) (lf 918834384642457654) (lf 117111478853827) (lf 117111478853827)) (node (lf 62129454243913) (lf 1130494775062216712) (lf 62129454243913) (lf 62129454243913)) (node (lf 3277151) (lf 7010555471708161441828) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597603) (lf 11543085063) (lf 1597603) (lf 1597603)) (node (lf 33538124898341) (lf 8265105201110486532124) (lf 33538124898341) (lf 33538124898341)) (node (lf 8117504253868195217548) (lf 112156226453562) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056419) (lf 16845684774) (lf 2056419) (lf 2056419))) (node (node (lf 1187979) (lf 105559827677195) (lf 1187979) (lf 1187979)) (node (lf 12416606373) (lf 123158187999296) (lf 12416606373) (lf 12416606373)) (node (lf 14832804037) (lf 109958277136456) (lf 14832804037) (lf 14832804037)) (node (lf 3195139) (lf 1044936277747367944) (lf 3195139) (lf 3195139))) (node (node (lf 963870386419851410) (lf 94565516541976) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 864796144030826654) (lf 900814488306401324) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 12986944728738600452128) (lf 1117010363386036310) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3457325) (lf 8191075029336124031002) (lf 3457325) (lf 3457325))) (node (node (lf 123705863954589) (lf 10469851164) (lf 123705863954589) (lf 123705863954589)) (node (lf 15503843523) (lf 864791190724673590) (lf 15503843523) (lf 15503843523)) (node (lf 61030076801099) (lf 1130496974353940492) (lf 61030076801099) (lf 61030076801099)) (node (lf 3359083) (lf 12349423658) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1613957) (lf 14362435670) (lf 1613957) (lf 1613957)) (node (lf 1062946280693907620) (lf 85769423978524) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1695947) (lf 123152416636986) (lf 1695947) (lf 1695947)) (node (lf 974935) (lf 1130507971886301232) (lf 974935) (lf 974935))) (node (node (lf 2214731785) (lf 123151745499147) (lf 2214731785) (lf 2214731785)) (node (lf 135802505339063) (lf 116561923440716) (lf 135802505339063) (lf 135802505339063)) (node (lf 50033349713947) (lf 112157702963276) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211529) (lf 7453178237092054122508) (lf 3211529) (lf 3211529))) (node (node (lf 85772310036618) (lf 1035933474257109016) (lf 85772310036618) (lf 85772310036618)) (node (lf 141300197744825) (lf 864785693166534700) (lf 141300197744825) (lf 141300197744825)) (node (lf 15504007331) (lf 1117015860944076896) (lf 15504007331) (lf 15504007331)) (node (lf 3277119) (lf 127553684439066) (lf 3277119) (lf 3277119))) (node (node (lf 3422904355) (lf 7379517370382741323804) (lf 3422904355) (lf 3422904355)) (node (lf 13490495625) (lf 954863183272247350) (lf 13490495625) (lf 13490495625)) (node (lf 7315693645) (lf 1130507970141470742) (lf 7315693645) (lf 7315693645)) (node (lf 3252619) (lf 122057602613296) (lf 3252619) (lf 3252619)))) (node (node (node (lf 106507) (lf 94561892663307) (lf 106507) (lf 106507)) (node (lf 11879702695) (lf 11543543852) (lf 11879702695) (lf 11879702695)) (node (lf 114912858317001) (lf 963875879414054976) (lf 114912858317001) (lf 114912858317001)) (node (lf 136905775456441) (lf 1130514569895690302) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1204243) (lf 10469212184) (lf 1204243) (lf 1204243)) (node (lf 34638710399003) (lf 14362116182) (lf 34638710399003) (lf 34638710399003)) (node (lf 6241755165) (lf 963886876006727764) (lf 6241755165) (lf 6241755165)) (node (lf 3227927) (lf 96766418878476) (lf 3227927) (lf 3227927))) (node (node (lf 2214846491) (lf 117653784674328) (lf 2214846491) (lf 2214846491)) (node (lf 6644392003) (lf 1008900880974168108) (lf 6644392003) (lf 6644392003)) (node (lf 15638257891) (lf 137997837049864) (lf 15638257891) (lf 15638257891)) (node (lf 3178833) (lf 8781505950983259668512) (lf 3178833) (lf 3178833))) (node (node (lf 94569074278532) (lf 1035913683047759900) (lf 94569074278532) (lf 94569074278532)) (node (lf 99739700883462732043010058) (lf 1008906378800791606) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449960527) (lf 1130517866014703642) (lf 7449960527) (lf 7449960527)) (node (lf 3539325) (lf 1044957171689521246) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 548883) (lf 864776894657298439) (lf 130857453863016) (lf 548883)) (node (lf 90068884532267570048622602) (lf 918820091930968092) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 130306155323595) (lf 105560230330426) (lf 130306155323595) (lf 130306155323595)) (node (lf 958547) (lf 1130500274499485732) (lf 958547) (lf 958547))) (node (node (lf 112711552966797) (lf 6040272907) (lf 112711552966797) (lf 112711552966797)) (node (lf 105564995961004) (lf 14227767354) (lf 105564995961004) (lf 105564995961004)) (node (lf 14295916691) (lf 918844281186779208) (lf 14295916691) (lf 14295916691)) (node (lf 7986864191) (lf 1130531064717836382) (lf 7986864191) (lf 7986864191))) (node (node (lf 47832447049751) (lf 14362001432) (lf 47832447049751) (lf 47832447049751)) (node (lf 35738356211759) (lf 15435907174) (lf 35738356211759) (lf 35738356211759)) (node (lf 123710025162911) (lf 117655261102166) (lf 123710025162911) (lf 123710025162911)) (node (lf 3227941) (lf 999900282413105174) (lf 3227941) (lf 3227941))) (node (node (lf 8191210140627843104918) (lf 136347495825432) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111747289221) (lf 1008906378532044854) (lf 117111747289221) (lf 117111747289221)) (node (lf 66527500738633) (lf 1130507969201946632) (lf 66527500738633) (lf 66527500738633)) (node (lf 3440993) (lf 8191210142822503530532) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2483101701) (lf 12214951990) (lf 2483101701) (lf 2483101701)) (node (lf 59926672416805) (lf 1008892084881145884) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854109071898083468) (lf 1117004865827602490) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1859763) (lf 1130500274902138922) (lf 1859763) (lf 1859763))) (node (node (lf 1302667) (lf 954875280517398604) (lf 1302667) (lf 1302667)) (node (lf 12349489316) (lf 12885819456) (lf 12349489316) (lf 12349489316)) (node (lf 12618104422856248672278) (lf 1117002666804592712) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3260675) (lf 8560172030501967134728) (lf 3260675) (lf 3260675))) (node (node (lf 153933775577096) (lf 900819985864507416) (lf 153933775577096) (lf 153933775577096)) (node (lf 864796144030826654) (lf 94564040261676) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1153045214564942032) (lf 123152819290202) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3260721) (lf 6494019610548032061466) (lf 3260721) (lf 3260721))) (node (node (lf 123708011454621) (lf 774704901707366428) (lf 123708011454621) (lf 123708011454621)) (node (lf 126457663258818) (lf 9150449851752004452406) (lf 126457663258818) (lf 126457663258818)) (node (lf 13355938164705535475786) (lf 1130514566540247052) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3506539) (lf 8781505956480817807402) (lf 3506539) (lf 3506539)))) (node (node (node (lf 319495) (lf 15033171975) (lf 319495) (lf 319495)) (node (lf 1433647) (lf 85769424027676) (lf 1433647) (lf 1433647)) (node (lf 1958095) (lf 7517012026) (lf 1958095) (lf 1958095)) (node (lf 7986667575) (lf 16845766704) (lf 7986667575) (lf 7986667575))) (node (node (lf 5436088337) (lf 7516930059) (lf 5436088337) (lf 5436088337)) (node (lf 9076653869361651925158) (lf 13691076684) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765561280206010400794) (lf 9150593979034708475980) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3195149) (lf 87970325725196) (lf 3195149) (lf 3195149))) (node (node (lf 33537319477275) (lf 954873077803057176) (lf 33537319477275) (lf 33537319477275)) (node (lf 141300197695665) (lf 9150449846254446313516) (lf 141300197695665) (lf 141300197695665)) (node (lf 59930162274341) (lf 123152819372128) (lf 59930162274341) (lf 59930162274341)) (node (lf 3440961) (lf 7674638256163890004000) (lf 3440961) (lf 3440961))) (node (node (lf 12013838499) (lf 8486322014807327686684) (lf 12013838499) (lf 12013838499)) (node (lf 128107132035269) (lf 9150539923744552026166) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906472108) (lf 1130525562327777302) (lf 15906472108) (lf 15906472108)) (node (lf 3449251) (lf 12752191550) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1155211) (lf 1008900880973791243) (lf 1155211) (lf 1155211)) (node (lf 12819226795) (lf 136350985551916) (lf 12819226795) (lf 12819226795)) (node (lf 123709085524113) (lf 1035933474257322048) (lf 123709085524113) (lf 123709085524113)) (node (lf 140754200477880) (lf 1130531062570352702) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1269907) (lf 900805692213133336) (lf 1269907) (lf 1269907)) (node (lf 34638576050203) (lf 136353804124246) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101304989) (lf 116555346821204) (lf 15101304989) (lf 15101304989)) (node (lf 3490073) (lf 936849886958714892) (lf 3490073) (lf 3490073))) (node (node (lf 2080595991) (lf 6711623704) (lf 2080595991) (lf 2080595991)) (node (lf 15235326147) (lf 1116987273641672748) (lf 15235326147) (lf 15235326147)) (node (lf 15638257831) (lf 137999716098084) (lf 15638257831) (lf 15638257831)) (node (lf 3424597) (lf 8781532972581023940640) (lf 3424597) (lf 3424597))) (node (node (lf 10847144912192639614982) (lf 7379562406379015110684) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 113813212455107) (lf 100062672486454) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407076245678) (lf 1130534358689366042) (lf 131407076245678) (lf 131407076245678)) (node (lf 3441023) (lf 8781532989073698357310) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1204357) (lf 85767946993675) (lf 1204357) (lf 1204357)) (node (lf 95669055742090) (lf 918820093407363100) (lf 95669055742090) (lf 95669055742090)) (node (lf 121510062301381) (lf 954873077803057210) (lf 121510062301381) (lf 121510062301381)) (node (lf 974899) (lf 1130525563267301412) (lf 974899) (lf 974899))) (node (node (lf 7527046286980976582794) (lf 9329000506) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 105564995944592) (lf 868410) (lf 105564995944592) (lf 105564995944592)) (node (lf 1744981) (lf 9150539933640156676168) (lf 1744981) (lf 1744981)) (node (lf 210014640652350) (lf 7674566185375712411656) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 84023517546408279781031942) (lf 15435874328) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638576148527) (lf 16643981418) (lf 34638576148527) (lf 34638576148527)) (node (lf 123160269275294) (lf 1008923971389489238) (lf 123160269275294) (lf 123160269275294)) (node (lf 3260711) (lf 107762206408726) (lf 3260711) (lf 3260711))) (node (node (lf 53328528777241) (lf 105563585773596) (lf 53328528777241) (lf 53328528777241)) (node (lf 954873085387358340) (lf 100063074795574) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16644907238) (lf 1130525561388253192) (lf 16644907238) (lf 16644907238)) (node (lf 3375461) (lf 999900283486847014) (lf 3375461) (lf 3375461)))) (node (node (node (lf 9463472261) (lf 12885426183) (lf 9463472261) (lf 9463472261)) (node (lf 97318390292621) (lf 1116978477548650524) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449747535) (lf 1117009263874179130) (lf 7449747535) (lf 7449747535)) (node (lf 958565) (lf 1130517867088445482) (lf 958565) (lf 958565))) (node (node (lf 1695903) (lf 112157300195339) (lf 1695903) (lf 1695903)) (node (lf 34638307581975) (lf 117661166649416) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967038103) (lf 954875278302806092) (lf 14967038103) (lf 14967038103)) (node (lf 3326211) (lf 130851011411976) (lf 3326211) (lf 3326211))) (node (node (lf 50031738740763) (lf 6711361560) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356162593) (lf 94565114003500) (lf 35738356162593) (lf 35738356162593)) (node (lf 1153045214564843680) (lf 7517012058) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3424567) (lf 828759098794573850) (lf 3424567) (lf 3424567))) (node (node (lf 1008911880453079196) (lf 8264916049926136627228) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1646665) (lf 900819987743703094) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 1130534357749841932) (lf 1941613) (lf 1941613)) (node (lf 3408241) (lf 12349472816) (lf 3408241) (lf 3408241)))) (node (node (node (lf 9740205138888510980100) (lf 868363) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449485359) (lf 11543199788) (lf 7449485359) (lf 7449485359)) (node (lf 53331750412361) (lf 136347495776314) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577781975) (lf 138002266783818) (lf 16577781975) (lf 16577781975))) (node (node (lf 11879456909) (lf 7114358795) (lf 11879456909) (lf 11879456909)) (node (lf 9076653868811560468630) (lf 123159530176596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869909) (lf 1117004865827799116) (lf 6241869909) (lf 6241869909)) (node (lf 3162383) (lf 828753600296828940) (lf 3162383) (lf 3162383))) (node (node (lf 10478164998020239958028) (lf 1035940071326973976) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1153027620231119024) (lf 918828889500385324) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 107598678076771388835266596) (lf 1117019159478976612) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3547567) (lf 8781442900588476366880) (lf 3547567) (lf 3547567))) (node (node (lf 15235080355) (lf 864776894657544220) (lf 15235080355) (lf 15235080355)) (node (lf 1044949476249731208) (lf 963870383332311094) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 62129856929871) (lf 1130493676758532122) (lf 62129856929871) (lf 62129856929871)) (node (lf 3187075) (lf 936856486981271620) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1155085) (lf 100064886734902) (lf 1155085) (lf 1155085)) (node (lf 16040583343) (lf 112162400469046) (lf 16040583343) (lf 16040583343)) (node (lf 1008921229322190992) (lf 1008911876358930496) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 893021) (lf 1130534361507938372) (lf 893021) (lf 893021))) (node (node (lf 12013723795) (lf 85768618082328) (lf 12013723795) (lf 12013723795)) (node (lf 11584834534455803985946) (lf 868442) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1826911) (lf 1008922871877861460) (lf 1826911) (lf 1826911)) (node (lf 3277083) (lf 107761535320076) (lf 3277083) (lf 3277083))) (node (node (lf 6375596055) (lf 123152013983768) (lf 6375596055) (lf 6375596055)) (node (lf 14161633475) (lf 1035922479141126188) (lf 14161633475) (lf 14161633475)) (node (lf 16040911015) (lf 138002266234954) (lf 16040911015) (lf 16040911015)) (node (lf 3490135) (lf 127554087092256) (lf 3490135) (lf 3490135))) (node (node (lf 127005875364007) (lf 864776896402423836) (lf 127005875364007) (lf 127005875364007)) (node (lf 113263322349706) (lf 1035927977370370102) (lf 113263322349706) (lf 113263322349706)) (node (lf 62129856946281) (lf 1130500274231050272) (lf 62129856946281) (lf 62129856946281)) (node (lf 85771235328024) (lf 130854635290686) (lf 85771235328024) (lf 85771235328024)))))) (node (node (node (node (node (lf 286725) (lf 105557411430411) (lf 130855037943876) (lf 286725)) (node (lf 1035927981531652258) (lf 864776897878818844) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535388921869) (lf 918839882200645690) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129722695761) (lf 1130517866417356832) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 81000834017446539126980612) (lf 100064887128118) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11215908654132681342992) (lf 126456051843126) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6107603027) (lf 105560230625344) (lf 6107603027) (lf 6107603027)) (node (lf 2056429) (lf 1130534361910591562) (lf 2056429) (lf 2056429))) (node (node (lf 1286277) (lf 11543085080) (lf 1286277) (lf 1286277)) (node (lf 4362575917) (lf 15033253984) (lf 4362575917) (lf 4362575917)) (node (lf 6510338135) (lf 1035944469642133588) (lf 6510338135) (lf 6510338135)) (node (lf 3522845) (lf 7010456384819777716246) (lf 3522845) (lf 3522845))) (node (node (lf 14966595743) (lf 126450683117592) (lf 14966595743) (lf 14966595743)) (node (lf 55531042054213) (lf 1116987273641803820) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500755045) (lf 1130488177992351752) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490139) (lf 7010528450110397169700) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597579) (lf 85771235967004) (lf 1597579) (lf 1597579)) (node (lf 33538393350187) (lf 954848890426392604) (lf 33538393350187) (lf 33538393350187)) (node (lf 121509793800333) (lf 109958276907066) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023651) (lf 1130507971215212582) (lf 2023651) (lf 2023651))) (node (node (lf 647199) (lf 105559156588555) (lf 647199) (lf 647199)) (node (lf 1466515) (lf 116561118134336) (lf 1466515) (lf 1466515)) (node (lf 1531287651155091524) (lf 109958679707720) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 17248821441) (lf 882806691161735176) (lf 17248821441) (lf 17248821441))) (node (node (lf 117658348609682) (lf 954857684640038936) (lf 117658348609682) (lf 117658348609682)) (node (lf 96111964126363120197550110) (lf 819749696892747820) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332689952801) (lf 1035945569153761366) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260715) (lf 127553416003606) (lf 3260715) (lf 3260715))) (node (node (lf 87046200935750735069642768) (lf 123155772080156) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14430101705) (lf 7896071254737473241142) (lf 14430101705) (lf 14430101705)) (node (lf 61030211084363) (lf 1130491476795719692) (lf 61030211084363) (lf 61030211084363)) (node (lf 3359079) (lf 7010555475006696325162) (lf 3359079) (lf 3359079)))) (node (node (node (lf 11074117765) (lf 13690830859) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577765) (lf 9150593952646429409308) (lf 130304007577765) (lf 130304007577765)) (node (lf 1712335) (lf 6711623738) (lf 1712335) (lf 1712335)) (node (lf 8121147479) (lf 101166881873968) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214731789) (lf 1008923970718318603) (lf 2214731789) (lf 2214731789)) (node (lf 101717107957911) (lf 13422641224) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398212635) (lf 9150548943038434689100) (lf 51133398212635) (lf 51133398212635)) (node (lf 3547567) (lf 6493947545257412608012) (lf 3547567) (lf 3547567))) (node (node (lf 85232590957989897410068490) (lf 963875879145439256) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1441187618913386528) (lf 7896071249239915102252) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 7181492323) (lf 136347495825498) (lf 7181492323) (lf 7181492323)) (node (lf 3506491) (lf 1044936278955327514) (lf 3506491) (lf 3506491))) (node (node (lf 2617548835) (lf 9150359765465805717532) (lf 2617548835) (lf 2617548835)) (node (lf 1477237857751474244) (lf 8486421108292781178934) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 7584194661) (lf 1130496975025029142) (lf 7584194661) (lf 7584194661)) (node (lf 3359091) (lf 107763951239216) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13422895236) (lf 16644137080) (lf 13422895236) (lf 13422895236)) (node (lf 7449468967) (lf 117659287601196) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192777) (lf 8265096213702441074752) (lf 62128917192777) (lf 62128917192777)) (node (lf 1693419988264583272) (lf 138004280049768) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 11879587985) (lf 7517061131) (lf 11879587985) (lf 11879587985)) (node (lf 136352328261814) (lf 136353669906516) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510321693) (lf 1117004865827897420) (lf 6510321693) (lf 6510321693)) (node (lf 3326223) (lf 8191120057635816423436) (lf 3326223) (lf 3326223))) (node (node (lf 14832345229) (lf 116555346771992) (lf 14832345229) (lf 14832345229)) (node (lf 5033730115) (lf 8265105209906579554348) (lf 5033730115) (lf 5033730115)) (node (lf 65428391780391) (lf 1117019159479009382) (lf 65428391780391) (lf 65428391780391)) (node (lf 3342667) (lf 104464342564896) (lf 3342667) (lf 3342667))) (node (node (lf 1315075282931302404) (lf 85767947239452) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 58829979623499) (lf 100062672404534) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584210991) (lf 1130507970409906202) (lf 7584210991) (lf 7584210991)) (node (lf 3441021) (lf 14899675230) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 155659) (lf 136348770959384) (lf 130855843250256) (lf 155659)) (node (lf 58827831861283) (lf 900805694897848348) (lf 58827831861283) (lf 58827831861283)) (node (lf 51132727140365) (lf 1008911876090232890) (lf 51132727140365) (lf 51132727140365)) (node (lf 13577312604388730732592) (lf 1130534359092019232) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 112711552868493) (lf 105557411708939) (lf 112711552868493) (lf 112711552868493)) (node (lf 106114751783085) (lf 12885426234) (lf 106114751783085) (lf 106114751783085)) (node (lf 102157552558725185994768402) (lf 105560633327680) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1941725) (lf 16846143582) (lf 1941725) (lf 1941725))) (node (node (lf 116558702723204) (lf 13422362648) (lf 116558702723204) (lf 116558702723204)) (node (lf 35738356244535) (lf 868452) (lf 35738356244535) (lf 35738356244535)) (node (lf 6376054863) (lf 117654455795798) (lf 6376054863) (lf 6376054863)) (node (lf 3277089) (lf 96767089967126) (lf 3277089) (lf 3277089))) (node (node (lf 12819095703) (lf 126450951569432) (lf 12819095703) (lf 12819095703)) (node (lf 117111747289283) (lf 954863182198292534) (lf 117111747289283) (lf 117111747289283)) (node (lf 66527500755017) (lf 1130496974085505032) (lf 66527500755017) (lf 66527500755017)) (node (lf 3318163) (lf 96768029491236) (lf 3318163) (lf 3318163)))) (node (node (node (lf 873787397950750852) (lf 11543085067) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 24741897609229) (lf 8486466129995403804700) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707800064226900869260) (lf 1035940071326974010) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056403) (lf 1130525563401519142) (lf 2056403) (lf 2056403))) (node (node (lf 1302673) (lf 105560230330379) (lf 1302673) (lf 1302673)) (node (lf 1515699) (lf 12885721152) (lf 1515699) (lf 1515699)) (node (lf 120960574963908) (lf 109958679789640) (lf 120960574963908) (lf 120960574963908)) (node (lf 3219847) (lf 104462731952136) (lf 3219847) (lf 3219847))) (node (node (lf 18143619768329) (lf 1116987273641295896) (lf 18143619768329) (lf 18143619768329)) (node (lf 105565935550638) (lf 918828887084318764) (lf 105565935550638) (lf 105565935550638)) (node (lf 1585320401323032608) (lf 123152013983834) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3178801) (lf 6272631660065350516762) (lf 3178801) (lf 3178801))) (node (node (lf 123708011454623) (lf 10469900316) (lf 123708011454623) (lf 123708011454623)) (node (lf 15503909059) (lf 8486367065097252634678) (lf 15503909059) (lf 15503909059)) (node (lf 61030076801067) (lf 1130500272888872972) (lf 61030076801067) (lf 61030076801067)) (node (lf 3391851) (lf 1044936280029069354) (lf 3391851) (lf 3391851)))) (node (node (node (lf 13221798021) (lf 737287) (lf 13221798021) (lf 13221798021)) (node (lf 1062946280693907596) (lf 1116978477548732444) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14966972619) (lf 123152819290170) (lf 14966972619) (lf 14966972619)) (node (lf 974903) (lf 1130511270421233712) (lf 974903) (lf 974903))) (node (node (lf 3288473609) (lf 6711623691) (lf 3288473609) (lf 3288473609)) (node (lf 101717107859607) (lf 13690945612) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765570287955625001034) (lf 1117004865827717196) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3227913) (lf 84671790792716) (lf 3227913) (lf 3227913))) (node (node (lf 86871821664394) (lf 105560230330392) (lf 86871821664394) (lf 86871821664394)) (node (lf 106115691323553) (lf 8486367059599694495788) (lf 106115691323553) (lf 106115691323553)) (node (lf 126459072495778) (lf 1035951066711900256) (lf 126459072495778) (lf 126459072495778)) (node (lf 3350935) (lf 90170691190816) (lf 3350935) (lf 3350935))) (node (node (lf 6644129827) (lf 7527091322972686172188) (lf 6644129827) (lf 6644129827)) (node (lf 15638077641) (lf 8486457137089800208438) (lf 15638077641) (lf 15638077641)) (node (lf 7315693613) (lf 1130514567211335702) (lf 7315693613) (lf 7315693613)) (node (lf 3375481) (lf 127555160834096) (lf 3375481) (lf 3375481)))) (node (node (node (lf 221195) (lf 864785690750451723) (lf 221195) (lf 221195)) (node (lf 12819243183) (lf 126455380754476) (lf 12819243183) (lf 12819243183)) (node (lf 123709085573321) (lf 9150548936441364922432) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303956185273) (lf 1130517868430622782) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1812127763) (lf 774704900767711256) (lf 1812127763) (lf 1812127763)) (node (lf 33539064422427) (lf 126458199326806) (lf 33539064422427) (lf 33539064422427)) (node (lf 105180088500219139439820828) (lf 9150548947436481200212) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3277079) (lf 8560081960708442816524) (lf 3277079) (lf 3277079))) (node (node (lf 2214846487) (lf 1008923970718318616) (lf 2214846487) (lf 2214846487)) (node (lf 1614019) (lf 94564711612460) (lf 1614019) (lf 1614019)) (node (lf 128108608643239) (lf 137998105485324) (lf 128108608643239) (lf 128108608643239)) (node (lf 3342675) (lf 107762877497376) (lf 3342675) (lf 3342675))) (node (node (lf 1368103) (lf 85769020981276) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 1008906379606097974) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449960495) (lf 16845586458) (lf 7449960495) (lf 7449960495)) (node (lf 3359103) (lf 1071984267011932264) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 548899) (lf 918820095219302428) (lf 548899) (lf 548899)) (node (lf 90068884532267569981440010) (lf 918820092602056732) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724082829) (lf 105560632983610) (lf 114912724082829) (lf 114912724082829)) (node (lf 958515) (lf 138001058660388) (lf 958515) (lf 958515))) (node (node (lf 6346382602072256233604) (lf 9328869434) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318457409680) (lf 737338) (lf 97318457409680) (lf 97318457409680)) (node (lf 14430134467) (lf 9150503904843137646664) (lf 14430134467) (lf 14430134467)) (node (lf 7986733119) (lf 1130534363252768862) (lf 7986733119) (lf 7986733119))) (node (node (lf 84022336846697872777953286) (lf 737304) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35738356211743) (lf 15435956326) (lf 35738356211743) (lf 35738356211743)) (node (lf 123160269340878) (lf 1117010363385856086) (lf 123160269340878) (lf 123160269340878)) (node (lf 3162407) (lf 1044936278686892054) (lf 3162407) (lf 3162407))) (node (node (lf 1318945) (lf 94568469331996) (lf 1318945) (lf 1318945)) (node (lf 954875284611965122) (lf 100062269489206) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 66528037642313) (lf 1130514566271811592) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490145) (lf 107763145932836) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630585349) (lf 475143) (lf 4630585349) (lf 4630585349)) (node (lf 33538124849165) (lf 85768618590236) (lf 33538124849165) (lf 33538124849165)) (node (lf 1695823) (lf 1035944469373550650) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 138001058709546) (lf 1728691) (lf 1728691))) (node (node (lf 1433739) (lf 112156226453515) (lf 1433739) (lf 1433739)) (node (lf 1499191) (lf 136352327729216) (lf 1499191) (lf 1499191)) (node (lf 1540295949585891350) (lf 1117002666804641864) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3285391) (lf 8781532959386884407304) (lf 3285391) (lf 3285391))) (node (node (lf 1269787) (lf 1035927976698888216) (lf 1269787) (lf 1269787)) (node (lf 105015575691422) (lf 1008900880973905964) (lf 105015575691422) (lf 105015575691422)) (node (lf 1013431976714698912) (lf 1117015860944044122) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3309873) (lf 828755800259641370) (lf 3309873) (lf 3309873))) (node (node (lf 123708011454609) (lf 7084324429206577840156) (lf 123708011454609) (lf 123708011454609)) (node (lf 126458200129730) (lf 7527172402059630149686) (lf 126458200129730) (lf 126458200129730)) (node (lf 13355938164705535475754) (lf 1130517865075179532) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3539307) (lf 107763548586026) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1122313) (lf 15033524320) (lf 1122313) (lf 1122313)) (node (lf 3288719403) (lf 1116978477548781596) (lf 3288719403) (lf 3288719403)) (node (lf 16040845519) (lf 136347495727162) (lf 16040845519) (lf 16040845519)) (node (lf 16712130791) (lf 1130525564072607792) (lf 16712130791) (lf 16712130791))) (node (node (lf 5436219409) (lf 123152416636939) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651925142) (lf 13691125836) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765570287405265141786) (lf 1035940071327170636) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3244301) (lf 7010501415318493364236) (lf 3244301) (lf 3244301))) (node (node (lf 51129505521691) (lf 963880277192015896) (lf 51129505521691) (lf 51129505521691)) (node (lf 141300197695649) (lf 918828888023990316) (lf 141300197695649) (lf 141300197695649)) (node (lf 107598678076773038304280644) (lf 1117015860944126048) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3473729) (lf 96767761055776) (lf 3473729) (lf 3473729))) (node (node (lf 15235063971) (lf 819740901202378780) (lf 15235063971) (lf 15235063971)) (node (lf 114912455598217) (lf 8265105215404137693238) (lf 114912455598217) (lf 114912455598217)) (node (lf 1957999) (lf 1130531059885998102) (lf 1957999) (lf 1957999)) (node (lf 3473785) (lf 999903583229689918) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1269899) (lf 94567328989228) (lf 1269899) (lf 1269899)) (node (lf 16040452267) (lf 12214288438) (lf 16040452267) (lf 16040452267)) (node (lf 1008921229322191048) (lf 105560230543424) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 136905708339384) (lf 1130534361105285182) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1466515) (lf 963856087935844376) (lf 1466515) (lf 1466515)) (node (lf 32439015923739) (lf 15033172058) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832804045) (lf 116555749474388) (lf 14832804045) (lf 14832804045)) (node (lf 3162395) (lf 12349177868) (lf 3162395) (lf 3162395))) (node (node (lf 4228112411) (lf 126450683035672) (lf 4228112411) (lf 4228112411)) (node (lf 1663171) (lf 1008900881242652716) (lf 1663171) (lf 1663171)) (node (lf 16040911075) (lf 138000118751274) (lf 16040911075) (lf 16040911075)) (node (lf 3490133) (lf 8560226086891635212320) (lf 3490133) (lf 3490133))) (node (node (lf 10847144912193109417990) (lf 7527136358968959959068) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 927853687049044106) (lf 100063075139638) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16040706222) (lf 1130493677161185312) (lf 16040706222) (lf 16040706222)) (node (lf 3473791) (lf 114361960628286) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1335429) (lf 85771235835932) (lf 1335429) (lf 1335429)) (node (lf 94569476931722) (lf 9150503880653881835548) (lf 94569476931722) (lf 94569476931722)) (node (lf 130306155323589) (lf 963880277192015930) (lf 130306155323589) (lf 130306155323589)) (node (lf 811091) (lf 1130534359360454692) (lf 811091) (lf 811091))) (node (node (lf 7527046286980775231620) (lf 7516667915) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1466419) (lf 917562) (lf 1466419) (lf 1466419)) (node (lf 51132995625029) (lf 963880277460566088) (lf 51132995625029) (lf 51132995625029)) (node (lf 210014640521278) (lf 8191075019440519381000) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 118208171532435) (lf 868376) (lf 118208171532435) (lf 118208171532435)) (node (lf 34638576148511) (lf 16643981424) (lf 34638576148511) (lf 34638576148511)) (node (lf 1008928926440472734) (lf 1008923971792142422) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3309863) (lf 8560172038198548529174) (lf 3309863) (lf 3309863))) (node (node (lf 53330676293661) (lf 109961632350236) (lf 53330676293661) (lf 53330676293661)) (node (lf 954875284410613892) (lf 1116992771199549494) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15638249672) (lf 1130531058946473992) (lf 15638249672) (lf 15638249672)) (node (lf 3391845) (lf 104464745218086) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1122437) (lf 12885426187) (lf 1122437) (lf 1122437)) (node (lf 130304007577771) (lf 1008892085149630492) (lf 130304007577771) (lf 130304007577771)) (node (lf 6375989323) (lf 117654455763002) (lf 6375989323) (lf 6375989323)) (node (lf 958549) (lf 16845717546) (lf 958549) (lf 958549))) (node (node (lf 1695919) (lf 112159515033676) (lf 1695919) (lf 1695919)) (node (lf 65425170161687) (lf 13422510152) (lf 65425170161687) (lf 65425170161687)) (node (lf 1108007568553951382) (lf 954875278705459276) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3416479) (lf 828744804203675660) (lf 3416479) (lf 3416479))) (node (node (lf 50031738707987) (lf 7114014744) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738221944865) (lf 94565516656684) (lf 35738221944865) (lf 35738221944865)) (node (lf 1153045214430625952) (lf 136347495727194) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3522871) (lf 7010555466210603302938) (lf 3522871) (lf 3522871))) (node (node (lf 8265006124671624773776) (lf 774704904525938716) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 57729796874309) (lf 900819988549009462) (lf 57729796874309) (lf 57729796874309)) (node (lf 7584194667) (lf 1130488178931875862) (lf 7584194667) (lf 7584194667)) (node (lf 3441009) (lf 7453340386469849055280) (lf 3441009) (lf 3441009)))) (node (node (node (lf 9740205143287027277830) (lf 1138794) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3154468903) (lf 105564659515436) (lf 3154468903) (lf 3154468903)) (node (lf 62127843434569) (lf 136347495825466) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577781943) (lf 138002669437008) (lf 16577781943) (lf 16577781943))) (node (node (lf 14026940557) (lf 9329000548) (lf 14026940557) (lf 14026940557)) (node (lf 12953526455) (lf 14227898452) (lf 12953526455) (lf 12953526455)) (node (lf 6241869901) (lf 1035940071998275660) (lf 6241869901) (lf 6241869901)) (node (lf 3211535) (lf 828755799320117260) (lf 3211535) (lf 3211535))) (node (node (lf 10805813403) (lf 112157702848536) (lf 10805813403) (lf 10805813403)) (node (lf 1153027620231119008) (lf 9150503889449974857772) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 107598678076773038304034852) (lf 7517061220) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3408201) (lf 855785095008075808) (lf 3408201) (lf 3408201))) (node (node (lf 12013887651) (lf 900805692213379100) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 9150548930943806783542) (lf 1663051) (lf 1663051)) (node (lf 62129856929839) (lf 1130494776270176282) (lf 62129856929839) (lf 62129856929839)) (node (lf 3219847) (lf 1044942878038360132) (lf 3219847) (lf 3219847)))) (node (node (node (lf 24740152582149) (lf 864791188308672523) (lf 24740152582149) (lf 24740152582149)) (node (lf 8781505959783715651750) (lf 116560447045686) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1008921229322158224) (lf 8486511185782886891584) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 892989) (lf 1130517869235929162) (lf 892989) (lf 892989))) (node (node (lf 14161207443) (lf 1035913683047514136) (lf 14161207443) (lf 14161207443)) (node (lf 11584825526706189451290) (lf 917594) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 53332690034775) (lf 1035944469373681748) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375389) (lf 111060070252556) (lf 3375389) (lf 3375389))) (node (node (lf 6375858207) (lf 1035951066443415576) (lf 6375858207) (lf 6375858207)) (node (lf 15235375299) (lf 94565114347564) (lf 15235375299) (lf 15235375299)) (node (lf 16577781927) (lf 138003608412254) (lf 16577781927) (lf 16577781927)) (node (lf 3359067) (lf 130852622024736) (lf 3359067) (lf 3359067))) (node (node (lf 100067236438178) (lf 8265006121918684200988) (lf 100067236438178) (lf 100067236438178)) (node (lf 1679437) (lf 100063075188790) (lf 1679437) (lf 1679437)) (node (lf 62129856946225) (lf 138001058627616) (lf 62129856946225) (lf 62129856946225)) (node (lf 196619) (lf 8560289153779092930622) (lf 196619) (lf 196619)))))) (node (node (node (node (node (lf 548869) (lf 123151744958475) (lf 127556905664586) (lf 548869)) (node (lf 1400875) (lf 9150449837458353291292) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 954868679756480570) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454063665) (lf 16845635616) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 81000834017453136398098442) (lf 100063074762763) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11216124826914795126800) (lf 12214681654) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6107619411) (lf 1116998268758032448) (lf 6107619411) (lf 6107619411)) (node (lf 2056413) (lf 16846028880) (lf 2056413) (lf 2056413))) (node (node (lf 14295474309) (lf 12214255640) (lf 14295474309) (lf 14295474309)) (node (lf 4362575901) (lf 15033303136) (lf 4362575901) (lf 4362575901)) (node (lf 6376087639) (lf 1035944470044786772) (lf 6376087639) (lf 6376087639)) (node (lf 3178785) (lf 84672461881366) (lf 3178785) (lf 3178785))) (node (node (lf 10671579287) (lf 7114358808) (lf 10671579287) (lf 10671579287)) (node (lf 55531042086981) (lf 864791188308705334) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273498697) (lf 1130491476527284232) (lf 57731273498697) (lf 57731273498697)) (node (lf 3539291) (lf 93469494558756) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1335443) (lf 85769423388683) (lf 1335443) (lf 1335443)) (node (lf 26941055131661) (lf 9150539909450900865052) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886822541) (lf 109958679560250) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023635) (lf 1130514568285077542) (lf 2023635) (lf 2023635))) (node (node (lf 647215) (lf 105562445135936) (lf 647215) (lf 647215)) (node (lf 12282388643) (lf 117660629778496) (lf 12282388643) (lf 12282388643)) (node (lf 14832804051) (lf 1117002666804461640) (lf 14832804051) (lf 14832804051)) (node (lf 141303889002688) (lf 936849886690279432) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 117659959222418) (lf 1008900880973791256) (lf 117659959222418) (lf 117659959222418)) (node (lf 106115691372719) (lf 9150404810258172526636) (lf 106115691372719) (lf 106115691372719)) (node (lf 1585320401457348688) (lf 117655261233238) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3309867) (lf 130851950936086) (lf 3309867) (lf 3309867))) (node (node (lf 87046201075363972919820304) (lf 10469802012) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15503843529) (lf 864791190053584950) (lf 15503843529) (lf 15503843529)) (node (lf 61030211084331) (lf 1130493675819008012) (lf 61030211084331) (lf 61030211084331)) (node (lf 3424615) (lf 96768432144426) (lf 3424615) (lf 3424615)))) (node (node (node (lf 13221601413) (lf 14227767307) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577741) (lf 1035913683048103964) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966989007) (lf 7114276922) (lf 14966989007) (lf 14966989007)) (node (lf 8121147447) (lf 138001058758704) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288473613) (lf 117654858416139) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091751) (lf 13422690376) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909905995) (lf 1008918473160212556) (lf 52232909905995) (lf 52232909905995)) (node (lf 3383707) (lf 828747003226963980) (lf 3383707) (lf 3383707))) (node (node (lf 711654513434574986) (lf 105559156588568) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115691389105) (lf 864785692495446060) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181459523) (lf 123152416669792) (lf 7181459523) (lf 7181459523)) (node (lf 3522875) (lf 7453340374375221149722) (lf 3522875) (lf 3522875))) (node (node (lf 2885984291) (lf 819740897981153308) (lf 2885984291) (lf 2885984291)) (node (lf 14027399365) (lf 918834387058524214) (lf 14027399365) (lf 14027399365)) (node (lf 7584194637) (lf 1130500273559961622) (lf 7584194637) (lf 7584194637)) (node (lf 3391859) (lf 114361021104176) (lf 3391859) (lf 3391859)))) (node (node (node (lf 13422952585) (lf 819749693805658123) (lf 13422952585) (lf 13422952585)) (node (lf 7449600047) (lf 11543461932) (lf 7449600047) (lf 7449600047)) (node (lf 101553310987325458780586000) (lf 954868681233039424) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 206716307161204) (lf 138004682702958) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14027071633) (lf 9329049706) (lf 14027071633) (lf 14027071633)) (node (lf 34638710399027) (lf 14362034262) (lf 34638710399027) (lf 34638710399027)) (node (lf 6241820749) (lf 963886875201421396) (lf 6241820749) (lf 6241820749)) (node (lf 3162391) (lf 8560054939110678544396) (lf 3162391) (lf 3162391))) (node (node (lf 990879889489084556) (lf 116555749425176) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5570601027) (lf 963864884968865836) (lf 5570601027) (lf 5570601027)) (node (lf 13208400242012188368994) (lf 1117019159479058534) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3375437) (lf 8191210140623480274976) (lf 3375437) (lf 3375437))) (node (node (lf 11611185315) (lf 1008892084880883740) (lf 11611185315) (lf 11611185315)) (node (lf 58829979639883) (lf 100063075057718) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449960551) (lf 1130511268944838682) (lf 7449960551) (lf 7449960551)) (node (lf 3473789) (lf 15570763880) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 286731) (lf 10469212171) (lf 8560289163674697580624) (lf 286731)) (node (lf 90067113590792198824411146) (lf 7822338307344378200092) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100344827939109294114947084) (lf 105559827677242) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 974965) (lf 1130494776941264932) (lf 974965) (lf 974965))) (node (node (lf 95118293049477) (lf 105562444922938) (lf 95118293049477) (lf 95118293049477)) (node (lf 106114751766673) (lf 13422362682) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430150867) (lf 1116998268758130752) (lf 14430150867) (lf 14430150867)) (node (lf 140754267504860) (lf 16846225512) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 1237015) (lf 13690830872) (lf 1237015) (lf 1237015)) (node (lf 35738356244527) (lf 917604) (lf 35738356244527) (lf 35738356244527)) (node (lf 105784551419033653416149022) (lf 1035945568885227606) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178789) (lf 855785094336987158) (lf 3178789) (lf 3178789))) (node (node (lf 14966579351) (lf 126451354222616) (lf 14966579351) (lf 14966579351)) (node (lf 117111747322053) (lf 963870381587251254) (lf 117111747322053) (lf 117111747322053)) (node (lf 66528037642341) (lf 1130500272620437512) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375457) (lf 8560081973902582349860) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1089541) (lf 11543863340) (lf 1089541) (lf 1089541)) (node (lf 33538393350181) (lf 963856089681149980) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854109071898132620) (lf 112157300195386) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056371) (lf 1130531060959739942) (lf 2056371) (lf 2056371))) (node (node (lf 1433745) (lf 105562445267008) (lf 1433745) (lf 1433745)) (node (lf 1466533) (lf 126456722931776) (lf 1466533) (lf 1466533)) (node (lf 1761367) (lf 1117002666804543560) (lf 1761367) (lf 1761367)) (node (lf 3227907) (lf 8560145008904202862600) (lf 3227907) (lf 3227907))) (node (node (lf 153933775577110) (lf 100059450884120) (lf 153933775577110) (lf 153933775577110)) (node (lf 105565935550622) (lf 954857684640153644) (lf 105565935550622) (lf 105565935550622)) (node (lf 123710025212065) (lf 1035951066443415642) (lf 123710025212065) (lf 123710025212065)) (node (lf 3211569) (lf 6493992588950267789338) (lf 3211569) (lf 3211569))) (node (node (lf 106113677893777) (lf 136349911810076) (lf 106113677893777) (lf 106113677893777)) (node (lf 15503909071) (lf 864791191127326774) (lf 15503909071) (lf 15503909071)) (node (lf 61030076604459) (lf 138001058463756) (lf 61030076604459) (lf 61030076604459)) (node (lf 3441003) (lf 1071957877793341482) (lf 3441003) (lf 3441003)))) (node (node (node (lf 73735) (lf 737291) (lf 73735) (lf 73735)) (node (lf 1062944631225090188) (lf 1035913683316555804) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040714443) (lf 1117015860944044090) (lf 16040714443) (lf 16040714443)) (node (lf 7986798679) (lf 1130514568956166192) (lf 7986798679) (lf 7986798679))) (node (node (lf 5435957257) (lf 7114276875) (lf 5435957257) (lf 5435957257)) (node (lf 105015642742935) (lf 123158993305676) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765570287955625000986) (lf 1008918473831350348) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3293449) (lf 8191048000041778364428) (lf 3293449) (lf 3293449))) (node (node (lf 1286173) (lf 105560632983576) (lf 1286173) (lf 1286173)) (node (lf 141300197744801) (lf 864785693569187884) (lf 141300197744801) (lf 141300197744801)) (node (lf 59930430971973) (lf 1035951067114553440) (lf 59930430971973) (lf 59930430971973)) (node (lf 3375425) (lf 8191093047033168429088) (lf 3375425) (lf 3375425))) (node (node (lf 11208532131) (lf 819740900128636956) (lf 11208532131) (lf 11208532131)) (node (lf 14027399305) (lf 954863183674900534) (lf 14027399305) (lf 14027399305)) (node (lf 7315497005) (lf 1130517865746268182) (lf 7315497005) (lf 7315497005)) (node (lf 3408249) (lf 130853695766576) (lf 3408249) (lf 3408249)))) (node (node (node (lf 352267) (lf 94564040146951) (lf 352267) (lf 352267)) (node (lf 16040468655) (lf 11543593004) (lf 16040468655) (lf 16040468655)) (node (lf 123709085556937) (lf 1008911876090445888) (lf 123709085556937) (lf 123709085556937)) (node (lf 140754200477928) (lf 16845881406) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 5570256915) (lf 85765799510040) (lf 5570256915) (lf 5570256915)) (node (lf 34638576115755) (lf 14362165334) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101305045) (lf 1008922871206723668) (lf 15101305045) (lf 15101305045)) (node (lf 3293463) (lf 882806691430170636) (lf 3293463) (lf 3293463))) (node (node (lf 4228128799) (lf 1117010363385823256) (lf 4228128799) (lf 4228128799)) (node (lf 13624713411) (lf 94565114265644) (lf 13624713411) (lf 13624713411)) (node (lf 16040927463) (lf 137998776573974) (lf 16040927463) (lf 16040927463)) (node (lf 3375445) (lf 8191237162221244547104) (lf 3375445) (lf 3375445))) (node (node (lf 10846928735012479320070) (lf 85769423634460) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291233317385855918090) (lf 9150593966940080570422) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16040902862) (lf 999883787524096026) (lf 16040902862) (lf 16040902862)) (node (lf 3383707) (lf 107764890763326) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 77978150488493595035746308) (lf 954848888546885643) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 96218878664867) (lf 8486421093999130017820) (lf 96218878664867) (lf 96218878664867)) (node (lf 121509793849541) (lf 1116998268757737530) (lf 121509793849541) (lf 121509793849541)) (node (lf 974947) (lf 1130514568150859812) (lf 974947) (lf 974947))) (node (node (lf 7526974222789667537028) (lf 7114014727) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 864788446912544912) (lf 15033172026) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430134419) (lf 954873079279550536) (lf 14430134419) (lf 14430134419)) (node (lf 7449862207) (lf 1130534363923857512) (lf 7449862207) (lf 7449862207))) (node (node (lf 84023517438318590189256710) (lf 15033171992) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4362592311) (lf 136354877866086) (lf 4362592311) (lf 4362592311)) (node (lf 1008928926440472734) (lf 1008923970986836054) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3211559) (lf 104463671476246) (lf 3211559) (lf 3211559))) (node (node (lf 35736342749209) (lf 100066027552796) (lf 35736342749209) (lf 35736342749209)) (node (lf 7822338331541218279556) (lf 1035927976698921014) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136904835915977) (lf 1130517864806744072) (lf 136904835915977) (lf 136904835915977)) (node (lf 3514795) (lf 127554355527716) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483134469) (lf 475147) (lf 2483134469) (lf 2483134469)) (node (lf 90673421238059478307651596) (lf 85769021243420) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436465227) (lf 116555346772026) (lf 5436465227) (lf 5436465227)) (node (lf 1126035161941164210) (lf 1130507971483648042) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1695883) (lf 112159514902604) (lf 1695883) (lf 1695883)) (node (lf 34638307680295) (lf 112163608428616) (lf 34638307680295) (lf 34638307680295)) (node (lf 14967038163) (lf 954875277229064268) (lf 14967038163) (lf 14967038163)) (node (lf 3293443) (lf 114358336749576) (lf 3293443) (lf 3293443))) (node (node (lf 50029725442067) (lf 105557411708952) (lf 50029725442067) (lf 50029725442067)) (node (lf 1581121) (lf 94564711350316) (lf 1581121) (lf 1581121)) (node (lf 1153045214564941984) (lf 126450683117658) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3359031) (lf 7010528444612839030810) (lf 3359031) (lf 3359031))) (node (node (lf 864779649745649808) (lf 7527046286976412385308) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 126458200178888) (lf 7822320307239519846454) (lf 126458200178888) (lf 126458200178888)) (node (lf 13355938164705535279146) (lf 16845471756) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3285391) (lf 111062083518506) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9739988966106397196292) (lf 1138788) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3288719399) (lf 1116978477548830748) (lf 3288719399) (lf 3288719399)) (node (lf 1712209) (lf 126450951569466) (lf 1712209) (lf 1712209)) (node (lf 16712130775) (lf 1130534360165761072) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731940489) (lf 123154631311456) (lf 9731940489) (lf 9731940489)) (node (lf 9076626847213796245654) (lf 136353133035596) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810525) (lf 112157300392012) (lf 1810525) (lf 1810525)) (node (lf 3260685) (lf 90169349013516) (lf 3260685) (lf 3260685))) (node (node (lf 10478164998020239958042) (lf 1008916274136809496) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 141300197630113) (lf 918828888695078956) (lf 141300197630113) (lf 141300197630113)) (node (lf 107598678076773038304280612) (lf 1117015860944175200) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3506497) (lf 8191147090228696973344) (lf 3506497) (lf 3506497))) (node (node (lf 11476983971) (lf 819740901605031964) (lf 11476983971) (lf 11476983971)) (node (lf 128106595131529) (lf 963870382527004726) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129856929895) (lf 1130534358420930582) (lf 62129856929895) (lf 62129856929895)) (node (lf 3506553) (lf 1044939579503476798) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1400971) (lf 100059450884103) (lf 1400971) (lf 1400971)) (node (lf 12819226791) (lf 105565330604086) (lf 12819226791) (lf 12819226791)) (node (lf 8265082710607389065360) (lf 105560633196608) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 140754200363192) (lf 1130514570298343492) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 1728659) (lf 85767946993688) (lf 1728659) (lf 1728659)) (node (lf 11584834534455804051498) (lf 819290) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 14832803997) (lf 1117009263874228308) (lf 14832803997) (lf 14832803997)) (node (lf 3195163) (lf 7453340366678639755276) (lf 3195163) (lf 3195163))) (node (node (lf 6375596059) (lf 7516930072) (lf 6375596059) (lf 6375596059)) (node (lf 1728707) (lf 1008900882047959084) (lf 1728707) (lf 1728707)) (node (lf 15504007335) (lf 138000521404464) (lf 15504007335) (lf 15504007335)) (node (lf 3359063) (lf 8781587015776552484896) (lf 3359063) (lf 3359063))) (node (node (lf 88859811120685952352403462) (lf 7822284264148849655836) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 927853687049044106) (lf 1116992771199893558) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131407076245678) (lf 1130494776672829472) (lf 131407076245678) (lf 131407076245678)) (node (lf 3506559) (lf 122058542137406) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1597573) (lf 1008892084880637963) (lf 1597573) (lf 1597573)) (node (lf 95668988559498) (lf 954848888949997596) (lf 95668988559498) (lf 95668988559498)) (node (lf 114912724033677) (lf 109957203165242) (lf 114912724033677) (lf 114912724033677)) (node (lf 679987) (lf 1130496976098770982) (lf 679987) (lf 679987))) (node (node (lf 385041) (lf 136348770959418) (lf 385041) (lf 385041)) (node (lf 3959873587) (lf 16643981370) (lf 3959873587) (lf 3959873587)) (node (lf 12544308438262509879364) (lf 8265105225299742343240) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 210014103650366) (lf 91268592222216) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 118209782145171) (lf 917528) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228341815) (lf 819749694074175532) (lf 4228341815) (lf 4228341815)) (node (lf 122609909481630) (lf 9150593984532266614870) (lf 122609909481630) (lf 122609909481630)) (node (lf 3162411) (lf 8781532967083465801750) (lf 3162411) (lf 3162411))) (node (node (lf 35736342700049) (lf 112160655638556) (lf 35736342700049) (lf 35736342700049)) (node (lf 954875284611965060) (lf 7379562420672666271798) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 136355080093896) (lf 1130534357481406472) (lf 136355080093896) (lf 136355080093896)) (node (lf 3424613) (lf 107763280150566) (lf 3424613) (lf 3424613)))) (node (node (node (lf 11074084997) (lf 12886040640) (lf 11074084997) (lf 11074084997)) (node (lf 95119232770189) (lf 8486511165991677591580) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731147) (lf 117655261069370) (lf 7449731147) (lf 7449731147)) (node (lf 2023543) (lf 1130525563669954602) (lf 2023543) (lf 2023543))) (node (node (lf 927837191354318986) (lf 1008922874092453972) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 11437512784544503578662) (lf 123158724870216) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52233044189259) (lf 9150539935839179931724) (lf 52233044189259) (lf 52233044189259)) (node (lf 3449251) (lf 8559964867118130970636) (lf 3449251) (lf 3449251))) (node (node (lf 85231410240267290920763402) (lf 7516667928) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1441187619047702576) (lf 1116987273641410604) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1859683) (lf 126451354222682) (lf 1859683) (lf 1859683)) (node (lf 3359035) (lf 909828290133966874) (lf 3359035) (lf 3359035))) (node (node (lf 1008911880453079184) (lf 8486276978811053899804) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 44535120437257) (lf 9150485880549023481910) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742821) (lf 1130491477466808342) (lf 7315742821) (lf 7315742821)) (node (lf 3457393) (lf 104465416306736) (lf 3457393) (lf 3457393)))) (node (node (node (lf 9664798852) (lf 1138800) (lf 9664798852) (lf 9664798852)) (node (lf 4228243499) (lf 109962706092076) (lf 4228243499) (lf 4228243499)) (node (lf 53331750395977) (lf 8265060184905422045248) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577650871) (lf 2056376) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805715081) (lf 7517011975) (lf 10805715081) (lf 10805715081)) (node (lf 16711622839) (lf 126458065109076) (lf 16711622839) (lf 16711622839)) (node (lf 6241869853) (lf 9150621000632472748108) (lf 6241869853) (lf 6241869853)) (node (lf 3244303) (lf 7010528436916257636364) (lf 3244303) (lf 3244303))) (node (node (lf 88521223397517) (lf 1117004865827602456) (lf 88521223397517) (lf 88521223397517)) (node (lf 1153027620231053472) (lf 7896161321232462676012) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1892455) (lf 136347495776356) (lf 1892455) (lf 1892455)) (node (lf 3162443) (lf 12349341728) (lf 3162443) (lf 3162443))) (node (node (lf 15235113123) (lf 918820090991296540) (lf 15235113123) (lf 15235113123)) (node (lf 50033081294923) (lf 1008906378532306998) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584211047) (lf 1130496975293464602) (lf 7584211047) (lf 7584211047)) (node (lf 3375485) (lf 936859785516154954) (lf 3375485) (lf 3375485)))) (node (node (node (lf 42334217805837) (lf 918834388870463542) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450033) (lf 12214550582) (lf 1450033) (lf 1450033)) (node (lf 1008921229187940496) (lf 1008911876761583680) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 761917) (lf 16845979722) (lf 761917) (lf 761917))) (node (node (lf 1286291) (lf 85769020735512) (lf 1286291) (lf 1286291)) (node (lf 4362575931) (lf 16643981402) (lf 4362575931) (lf 4362575931)) (node (lf 53332690034767) (lf 116555346903124) (lf 53332690034767) (lf 53332690034767)) (node (lf 3391773) (lf 127552744914956) (lf 3391773) (lf 3391773))) (node (node (lf 10805829787) (lf 123152416636952) (lf 10805829787) (lf 10805829787)) (node (lf 1613893) (lf 94565517000748) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394278) (lf 138004682154094) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391835) (lf 8560289137286418513952) (lf 3391835) (lf 3391835))) (node (node (lf 126455515504802) (lf 864776897073512476) (lf 126455515504802) (lf 126455515504802)) (node (lf 44535388921925) (lf 1116992771199942710) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856913489) (lf 1130507970812559392) (lf 62129856913489) (lf 62129856913489)) (node (lf 1138712) (lf 111063828348996) (lf 1138712) (lf 1138712)))))))
set_option maxRecDepth 524288 in
private def p33465 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2406a916922d7111471d5169819a017c6c29163088641846ca871f8b5e2bea004c25b050a4434396800900a21aa46e2871f211e08448b3c5af1b994596036806f1bbd458e06a80cd1b2d45866f081731b8d457e6ef81731b8943b603981632205002e00582770c5e43b40fe513580a244d2884c0510066032c096805701524424364515d9b92398c02884410151456e13b9159858e07f25b7c26100de10fc2d78b6f04221c8435686dd015203446ec84c91c15455e0139133005602ec0c8818d07f6371c6e08dbd1b9a374c11185af09922dba005ce910c5e002c876c2c7056521be34180ad01b243b235eca6f0bce29b2005c027226600ac00e868504ee01cc8a9824b03da0c2c19690fb066a0cdc04c8095017605a40c8818d03060ff40a783fb0016371c6e28dbf1ba637046de8dcd04b601bc06884410992088c437910c80171a141258051001645542d786bd150d4556130806f1c9e385c7018e8104460344220910c8d7b16bc5378a9b15f60c0414f864d057e1ce435e874105f2132470d82231ca9002e6fc8e331bbe38fc71c80d104b601b407684410992002a8a9c1d7043d45461e38398882b071c037841f082a39ec742803906ca005a8a7c337034545361a3914b858e0cb28a4c25700a602a488686df066e1ac41968719228f0ad40f75145866e0ad41965119a20e443474591012231450e0af9138a10f0a1484381eea2831a14126825100ee09cc37d476384a21bee0e8821e8d6b1f7436e400b82821bdc37d86ad0d6a1b743b180a900160faa89fc18304da0d34198513d8e0e0692877c68321dd44ee05491090e0d44e603a8148a20b44140a880731b7544de0c18349066144d607680a90db61b7436f86a90d5a1ac438386f70dd606940a084fd022d44ce0c490e6a22703c4091445d81a2444c02981a30e0e1c2c38686a90d621ad436d87150d9a1ccc05481f100ba015c145855f08ba00d4745904b1cf544c637687b70e3544be08a80570dce1f6c364512d87fa0faa895c7ef0f89446e03b911aa25310541fc507380f241ca893c6b90e39449617f8680a24700ec02f51218fc61eb288fc2c90245447638e80a90d721b8a88dc273043544662988e94a22f0b2488ac3490659444e0b4816b02da37cc6eb910f80ea443a888c1c903dd443e07c814ca21b0a14885c0a90e5a44263ed86daa20f0354142872d0d521b6c054843721fd44160a781511b76440e0218094a20310f487fd08f1d0943f687a8e1ca1f702b487cc0af066943de13b90f5839e07f2879c27721e3073c0ff47bf8c161b0636087bea1df02bc07090ed86c20cc2875c6410d3640ac33150e981ae018a873c07502994396228851ea05f1904817432f8c5a188c1d983b508a212f2196c32f01720cb2871c0bb066143861c7873d89ea12b2362c6c50e7907660ec81db0c6d06be27c81aea1bf165c33750dd89421dd433386c38d861f5a86dc4e5033614a286cc74f0681435e0458432a1ab04e40ab50d38f9a1b1e36387ed21a3190434e50aba1561cfa85bc6810a5642dc3f050cf8cb20b7c33950cd8cb21a8c1708672a197186434e50c98f2a1b0c3ab8340a18f074c01650c58e9e1b1c3f690c0a187074402281eaa183193434e50bf86820b0485ec74f0e6f1fbc39b50bb8a4e42e63b890b78fc61e4285ac6390ccd42ce08882c08ee71f4c3b9477d8efa1fbc37e46f38d861bca858c04903d542be3c287970e8942b63f7877ca1571fbc3e646bf8d7e1cec16047c9899e18843c087d30f911dde3f78776a15318dc853c027005215320d7c1af0116059a852c6532147044425942838506067c1a250a18d4219ba84fc6990c121fb43f787b8a13b198c84dc52708ff1f443e9879288eb11d4058847ea133193418b82be872f006c0148396a12f3bec1188fc4a12b09cc10c509381c2017a848c37507e9423e03c844b06ea0fea846c56b0c6d337e846908f0b06163c66f508f99ca161466e508d99b633642c48cd4a1171a8433b5089850e421e38a87db0e59421605880bb0371420e3db86eca1030ecc83fc56b0ae218da83ec0b7005941ee2e290798c76157483bc6810f3e1f4c3f241d383a6075431b507588960ec2839c44d07f541c622a80be893303dc24c506f89e210ba836c6250c6212f2835c1850a2d41a63518676a0cf195433a50658a0214aa831c0df00bd4186298904ea0bf03c408641c189e210ca0ddc1c1015a06ea82ec3d900c5416e2e8868ea0b30a6405c81bca0af168c2ce86550ce61a0c31b505581ca0d4414c43f580f2112c1fa50538d061a1c29e505188fa02b428d504f9b2a13246cd452f830a06dc0dc86a50a5e1a3a826c4bd0cb6412e22283c70a330db41d945158a3202ec28a4531830a14c4223851aa09311141e783b287ab038c1ea8060a08f1a0419f87e10fc61d42822c4f90d1d410e26686810efa41063f787dea07f18e43328557207b1f3c3cec7e30f3940ee31690398ba240de278868ea06b142426a843f0d3140ce26c84cea06311b423980bea05f1994816c69b20571f34814c7ef0fd9409e31c86450ccd409631c90238c8e199a810d02105fe0c1c4f75021940a0c0c60a501f860e0c245a8501d940a0c144e144938922124c01645dd8bb61774054501b8b920a043065019853e0c3417f82f6a02f136427e9015890e1332331c6390cc5) (ReplayFast.packedGroup 6 0x475c748911b23b21af48ed5163a2c60cd26eacdd51b7a05ac6df51db82d237e40b5816d1bbe443c6e251d9a3ae3a4488d91170d7a46cc8af46bd84ae07b402985af0d7a157c844c5d9211e42228ebc27f23a1475610886b581521ad439051d1a3aa1aa26d3d1d11b4e36aa8eac03d00be02b405790fb22c70b74198514981c64662874c43f0876423c6d98e7d079e1ac601d90e88d531ab474891bf239a1aa4358843f22f91ac674891bf239a1ab435480d10d62363403790608d6301dc139821b043e088401381c3226645240368d848d530344354807704e6086c10f9141004e00ac89986b1236a01b43fe812d1b791ac621a843b087e11041fd8e7d1d0203740c880be8d531ac4354843f211e373409685eb123945668478e388d6301bc3fe812d1b891aa6068805304b602a436d86df0d521ac4364871920c237140968057123a00142f381f0a0c3014c12d80a90dbe1ac438c86db0d521cb483046ada37e3a448ac86ad1916458c8e9d08f1c05458e029825b00e210fc05486db0dbe1aa4358872d0e32458c6fc91b580ee09cc10d821f0442070c8a4516380a6096c830d11123020ad42ef832d066e0a2a356d159239a096c0c19137069202bc05a80bd04e60cb40db82b5029e46d435691410126450c1fc91d523a603348b18d8d1b0a418438f51d59b2a03348e951b5887610fc220908f1cfa14c474046ada11e0d2419682b5226e09cc029825b0d5a365471c80cd00de02a48b7911093731f2c38c46ad829e0d2419682b5226e09cc05e8183239a014c12d91d522861ab42d791d3019a458c6c2906115f51ab66e289b9236a1ab28eac071029e060c029825b23aa02a436f86b10e32475c6e289b902ba1ab28ebc05304b644428eac0cd018e36028e9d16500a602a436f86b10e3244446e289b90d5a38e28e8c231044e38428acd159239f037c437515980a6096c01e805f015a02bc06b80e3066245046d28e05066e446c0359159044e37e28e6c18d0592444a8e5c70b23931f2c366517da11e3652034c06900da01bc6ee8e1f031245f28e3c5af1c4d471606b805ea38710fc8e0d08f1c4d46fe0048e2aa2e301440549171023546e607580ed237146f63f7873ea37703340639163225236028dcd1331bb946de05d8334991703440668d86991332242ef8c8a8d5b01c48af8ddf01521b7436f86ad0d621bdc375814102361324257851f1c7d46d688d80c101a2035406680c71bf238ec6c68dab03060d2401d806100e6026423781bea36706248d8c0f321cd46be2ef82869bab05b40b98dd89ac718ac311857f1baa18042b08d629b4f088c6d351ad97fa177c5fc51ab8c5e188c0c1913705ae0cd2885d10b050d4106310868120821f128d4c69d0fdb1a0482087eca34f40a43cd51a5a3123a228d1d1891b7141868308d86a343155c895c62122561e6a8cfc0dd233b011404a519b80e2466c029818d231238fc0bb919d0152443436f83370d620cb438c82b503e946760c691891c7e13240bb807100a6465c054919b818203540668e3b1b1a46661e79184a32f088403880530dba1b7c35686b10dee1d8438c81f503e20ad4008801521f60cd40a083eb016a053c1fe807f013636aa8cac06f00a607248c091938422464638b918f8fba1c828c6c3cf00c145be8b78718a31706cc1b0518988a245b2844ce271b2a46040669088810705ac0a880a90106461e36d87db0da1461601e8060a253110c89451838386087a8c0c1c903e144a60399128a2ff1a0c317862305ae0d84196517da1ce09cc013821e85130ad4144832ca2db12ec28f42898692391a005c43f211e393a004c0092282446c748800b051238d2841c6eb022926e607580ed2266377a144ce910012002c13b868300de26e41448361065a0cc415a82cf015a05a40c881891b9221bc841428993723a44004800b228209dc0c18331066a0b3c1448daea2d32c641058a9ca2bb015c0018114a2b3035421d91688d731ae405442899b9245640b9828890eb45b421d8d96851301440638227066e0984037887522ba02fc21a80a90db61aa439682890c0645ee2228e5ca2bb02c407381b51cba146c3018e6316e214045bb487580f221d42d78e5aa2b3378c8abc15d2271455604082850da62dbe3ee872e93733a44004800b1c8d21be01e805e8017450488d82770d0e0b1c89b832d066a07f419b80b3017605a40c881890056070c0e7816707f6002c4378dfb1bc236b47098e331caa393c0a884c9045a26e2437c05110de45545b78223044e369a8aac05122a921be34381671b5638446ef8df91c7238fc1188151099226e2005c18d0166446c8ab8dc4801309dc00581cf22b2002c13b8e910d0621bc0048169032206340c4818306c20cb415a915ca2f345c405451738f961baa645cc8d0bce322a8aec07322a6391c8b9915ca2ef2ac42ec8ab2a2eb176448f5173808a017a8b8c6eb22df1f2c36f515da2ca3724841cd9100a2096c0668dfd1bc6457409680ed0dc2420c08a400984ee21bc005804500e6454c748868306620cd405f833706c20b3c8a190ed044200228b6c25b22c6365c8b4c0a90c061ae637182890d721cd2004c00922be45848b48531089a45b40b98dcf1b9a180c2d78c590276350a8b6cdeb1bd2180c2d78b18a2d345a46f8817b1b7945a60b981771ba500267239165086a)) (q (ReplayFast.packedGroup 6 0x2cc027925704c649849298e0b025a1b3c3c6871d222207bc8c18e3e8d9f013c36786ef22b949860bf80cb0186497e8f88da4a4a7495c13186cb02d202ec05c804f24a61edc370871b03de07d4007855f015217e492ec4412201494e92b86cb24ba4964929516fa2de07d2929c17f017602e4929525d8d96443c0c4862f0c4607b416d8a7ea4af1b2c0c4817f031605a4059804f23e637fc73880cb025a015c36486cd0fb61f2c373870b022a0464075850524ad496e1888b90a4b31c3437681690166013c0968115023203ac27e92578296053c0d252558d2e390a929c69724a317d4706524782d202cc027812d022a068c07592468d971b2c42e524f815a02e414c524d863e223242ed10f0312372c05c885ca49708ec6d05249887a49168478dcc8d9705fc0c480b90166013c15d91f31bfe032c09680570d921b2c3ed87dd0db61b4c92280a304ae09747258e3723f608ec10f82211b62009c0409247829e052a922c18902fe37fc065818b1ce205a4027908f1cd601c4921c43d0151490621e9200a47f392c15d8dc6a29f05a405680b90d0a093c6fa914f052148f65d78c12a4771b8c10787278f1a1c9a37dce131c6601dc37d5239a47237ca11cc1d1047148e61798e42847701cc11d821aa46f10d48e18e31246b09bc2fa5187a30e02a2919c7dd24631b74054522f8196030c6fb91f71b5148b671982f31c9548ae03b913aa453036c148423980ee08e410e51cba396068a8adc1cf22b5489e02780c3010201648e486d4a44b03b408a522389b2121c27e84cea33b0394887862f0c4644fc8ce82daa44301bc1074e079c0e02a2333c6390ccd487e1358291015a46c290ec2ff06220cfa90dc269043d486620f8e88a42f1fc43a0c7e30e8145ce02780cb02da068c08a91730e1548560728298a4231e3436c519d84d60a628c9c0db04860a428a9c07301b6090c8ce5143a22e1d4a89dc1d704e2087a35bc727002e1e3435b485da21e217286ec26b03f9199633286810f9e1f8c3f050d9a276069a703c7b70dc137466e88e07025a3662865c0ad10dd40d634b85f51be5217605d818b1ba61a5c3e8c5f51bad1dfe31c848509b64372361c6c30ee91cfe13590f48d8f11fc29446ad868e0cb2333c6410cc90cf63f8817b8fc61dfa0a4c3cd08f1021e54d8087032a0524558831105fe05ec54391ef0e7e1fbc86c417b810e2a6c0a48ab105fe0c44363810f032a18bc311817b1af20b541a087510ea61f8c3e987410fa20be430d866722a505ee15a885d010e0cf40bf814d01d6006c8a18a9b02922ac417f83110d8e043c0ca8afb10b618bc311913f066202bc129827704f60b5c1a087510eb21f8c3ad87410efe1fe417c805f0c3e186c81a869d02f6141c35691711b5a030c6c7433d953605245588311010e379489f8183065a0cc46f082b504a609cc13b8ddd23260a0458c4149810e0cf40a48de50692378a0a4c33d010e065457d885d02fe05240d98b050a02136429485010f221e543f187970efe1fdc8659032867b1b1c0878a9b0c5e188c185831f150e0cf416a51178fa61f42363c6c72421358e37180a88d8f021c54d8afb067a485489f91370692445c19682c71b8e09ec6b782df1b863a4458d8d630c82160436352159bca443c6e5433d86220c7c19e8ab0a42744fc8a0408795361a0c043830b06220c7c5588a8705ba0d72908cdc9221e378a892c77b0f2e1fda043d125010d454e16f8b1aa24b46cc6f647718fc61dc2043cde51bfe443c6e58087123a04b442ccd930bfb0384437433d85ba2a1a043cdff1bca1a0c1af8e4b1562021c11091fb1c6e089c8f88db0810f392c19e80d11bca443c6e5816d0d0a29bc04391f10499021e6f2910f153621743178623040e0bec3a3875b0ff2021c73a869b04ea19348a982db150d021e3a3875b0ff21e1c39f87ef0fbe2bec0438441087e1a7430c84d4810f096c5378d7915362bec42d88590152442c36d85fd0fb6449436884df09ba26ac5698087012636c2905c21f1c6d2ebe19b8baf2415483e3018c58969f2cec1888b4ea327014c6ef91650392464c888520d98262ebe18f8311175d482e18b8b98a41306cc1af5207842a1c8c3e58719230248162af85eea407192c282869ca403423c73551ff9cd610fc73a51fb80ea47ea8fec189066947ee10e821b004e02e487351f9838608728fbc17f228547d62c2903ea21f061c88751f180ea47c28f9c075006236c48f8c0f302c2052a8f7c29f063e0be2876c0d921d947ae13d91d1889217d2363c27f061619948e887cd0a161b1a35ec6bd1d2229bc2ec8a70a3cf377c2d78de8a1df02b406f90eea09f413c6c246bda236479c311862f04f60cd435e91eb05ae443c8b291e306620cdc52d8a67105617d421a844f089211548f6910d01aa3a2473e84c91bd547b609d850b1be147ae13d857b0be147a622a85f4a3cf09ec35e827f017606340c185f90af645fa8f2c449017d478e12a82571c3d47868ec8334a3bf10f48e051dd831a0b2419a46bd8d7a09fc8df91dd14ce09ec89b86870d0602ec2248455066a14e41638a690a0238b28eec6bd04fe46fc8edc27b0be9440e05680b32205447e0c6911ea2c710d42fa46bd8d7a09ec8b191d9817617d28b1c6bd04f6458a35ed1d70d7a47640b491b0a3b300f48318dd5059243ec02f46bd94de) (ReplayFast.packedGroup 6 0x7cc15a86ad1cbd07ce08a81690da608246f08de3068e07ca104c1690da604b4065804f00da03b491291730dce1bb40a781510fb61edc0f986c90dc21c6c6d78209068e1b3a6d7c04f22b91b3e6d791531c290c6e737914f02d204b418d80cb04c61b3a2edcbe50bb62f9a8a7c31b032a043c08a8193040a04b406581690172013c6ee8e2501da48948f991730dd636a40a787cb0e92440c9058e1f04be217617983248637065408781150326081409680cb0172013c8a78ddd1c4a47cc6d4831b029e440c905885d1c461a14158824aa45f02ec05c85f4a4170884027823b047e3884707825900660a1402b91c9a3921cc218dd1f31b5204546ee8205025a032c0b480b90166013c0d187090e1a0c6c17987b71c3e1ccc10d823b04420a1471051f3822a37740368205025a032c0b480b90166013c0a881a30e121c3417987b71c3e1b5c10d82210062020242ec06d02d202ec05c823b22a6387c707825f05e6071c8818221041e17d43908e310fba470c918470981da01b4384813e840b0cdc10282b5065a453c42e51e3817202cc0e181c9241545e620f8096a29f0aec73747098df21bdc3e587dd0dd61c2408b81a5834a12bc290851490bb0cdc10282b5065a0c5c7124205866e04b4065811502d2013c10281f31bba01b491286e70dda1f6c3db86c90dc22174054914f1c1e45760198056a29f032c05680b3009e015c01780311b52454c04a8e21047e478a365c0310d9521768ef8e2d0322389419d92371c4107ce08a8169015a02e436981f3053237820f9c1690da607cc09680cb009e489437387db0d92493c6d6803100ad1b4e09680cb04ae1b3a365c15101010c3e72182391c3908260b480bb01721bec0e4825d015207dc005855f0bf2395a102c2050d0e065408a816703e7013c09681690412489437387db0d921bb43db871b025a032c0b480bb0172013c367805704ae0974132800500661bec0f9823b0abe17e47214209825a032c08a816901721b3c12b825d1bc208ec6ef4205822a053c09680cb021e05a40278ddd00da03b491286ed0dd61edc3e586e10df204fc0a091c100da05a43178623099238b40c882db1c4a2ebc18783e7015104560b480bb017202cc3178623221e06240c5817f0d962174102811505b648bc7128e2d1bee49a49368e1f23f6087c11080270056052c1fd814f1c4e01c4104833b24b6388492c823b0f6e36a436b8080841304b4934922f03461c343db86d723e202046d44115817602e491592730232499c08a411980de01c48ac4115a456081442e817f031205a402781191c6e37e4065812d041202a436f81150f96000c8414209a45602ec05c82670bea390a08ac85d02fe48ac6fc812d0196062471b9273040a05a405680b90166013c36d86df0fb61f2c36887070dd6045492380eb066e0cec0a58e33029e0a4493a82210101046642e817f031205a4059804f041204640968dfd1bfe497c12f803101e602a40a586db029e1f6c3688081045a0ac46fa41198412081442e818902d2013c08c800323e6045412f917882330824102885d031205a405c80b3009e04640a5802701d6045437687b70dc202a412f826103fe15ec73a42098186453a08cc17f00aa08248ae8189041249dc0a79273040a21740bf8169009e02a436d86df24ea1f6c3e586d30e0e1bac113811924c637ea93bc25f04aa392a104c14f24e606240b480bb0172013c104914f24ea02a412f82610bea39d293ac20510ba05fc0b4804f0db61b7c3ed87cb0e0e1bac08c925f24c714140d2514f826a021c0bf80bb0172032c0678e051b4a44a49318e028413053c9158135010e05fc0c48169009e1a0c03d80c30da60884104822d01521b6c3ed8707243e453c158835c8da7030c102885d031205a405d804f0102489c36a86d307761f2c3ee86eb0dba046405484af04be098473a857b076d49ce915820510ba05fc0c5818902d202b405c80b3009e39c47058e3f019604b4037825f24e602a436d86df0fb61f2c36887070dd6491c08a8337067603ac0018e5502960a440a791f1044202046dc5273831649ba102c85d0d9605fc0c5818902d20ad41028e2d1ce2382c9158e3f00de097c9298e1b221249be9379271a11e3a02937c0bb017210fc92b8e94862716bc740420590ba1b2c0bf818902d202ec05c80b3009e08149178e251bee04b48ef926924da387c8fd821f0442009c015814b07f6053c713807106261f7436980811b5208ec710833b04b24432189c6dd0e1202a418981a2a4db1b2c09a8087017602e48478e270b5e49ae2fa8e30a4d300c48f88da8840b02ec05c820524cf11042fa9100a4cb099c72152638b5e4942930d08f1c2d0816102922b056a21740bf818902d202ec05c80b3009e07f4013802b02960fec0a78e031cd638e4065812d00de097c05486db0fb61c1c18b81a2840b48ac15a885d026a021c0bf818902d201c410285af1c6e37e413392531c2344247085253817243d2102c2b524a608142bd90fd856a02e487e4205817602e410285f9039e3872929c071245621740bf818902d202ec05c925324af15ec2fc52539cea3834721825f2211460e05c80b3222207bc8c18dc48d971b2c42e515d8196322c6fd512f817202cc88881ef230637e2367c04f0d9e1e3438e81ef0022001489746cb8d9605fc0c581690172))) (q (q (ReplayFast.packedGroup 6 0x6342ee8697017202cc71b8e4b043608848d747338002063408a86971bc907d63418001031a0604365835f088204540b4806f03ea37746f28dd91bc2072419d87348d97110422e81150d96021c6ee8733211e479a399c11502d202ec05c80b3009e087c11d802b0386368c03580310e6302a437dc5dd0db6157c3ed86c91bc51b2e0008181031a1b2c34b8dfe8d97110422e8169009e01b405481f50db61f6c3688001031a1a5c03680b9016638dc10d823b04421b2c6d846d98d2e38da0fac44108ba05a4027806d01521b743ee87610e421bdc0008181031a423c036844102d20c6c34b8e2523c635e473584c90b5e311c10883ef07e20bb417a869103e90c6e18d8dfe8d5b16bc623445d800206040c68069022a02e406580cd0186033c6ec8dff1c1638346fd8da51c0a08ec8948df90637380c17985af0992311a000c069000204540b480b90166013c6de8dc31ba601b418d924908ba371410f802b245e375c13286ad0bba0334061924b1b8d1ab605d86230c5a157c25e83b88bbb44740f8445d800202ec05c87d10002370c12e80691ba6492418d81151b7a01b46b781690172013c8478dcd099216bc62386910d2e0bb417a8dcb235636fc06580a90dba1f7437b87210ec208441f783f103eb173c009836906d641040aa814080d300040c78dc30322372c0c28dbf0c5e188c16d8069175e081418d81151b7a01b413180cb02d2013c0fa871d0f1a1b8c05483e7248907d6131831703dd01a6000818f1b860c6c08a8dbd00da06446e58263030a36fc065862f0c460b6c0b480bb0172013c03481f10abe11742fc8dc71bae423c6e6843f01521b6c36e87db0fba1b4439081f51b8a0bcc2d7821488bb0c6c08a8dbd00da372c0b4868304fe0d7c906922f1bae17a439a431b817202cc0e181c9043e3712034c04f0002063c0c88dcb022a36f46e181851b7e032c034806d04c618bc31182db02d202ec05c86830e3a1c543c687db0dc61cb418d923f06be0a2c90685dd0fa10c6e0c78001030a36fc06581151b7a01b46e181911b96098c0b4804f0e3a1e3437180a90e321f2c39186d9017602e40fa8dc503920bcc10a85eb0fa107d608a818f1b7a01b40c28dbf019602e4059821b047608843658da080d301b41318169017602e405991830e3a1c643c687cb0dc61d24054832505e6371410f802b07f6373421f87d0800318bc311810f000201a4398873306160b6c70a845d0d5a0aec185810f022a064c37d80ed0576098c05d80b90166013c18d82f3206a07d40f7855f038617e410f9254a06b05a438e878d0dde046c282850703e606b45ef4e79887e474a37dc30b022a064c7318e5506a207cc37d8b8688bb000403487310e660aec087862f0c460c2c16d8e15009e0334917845d0d5a39e474a46ad8d5a385273cc06d04c639e471f82f314e939e60b480bb017202cc10f821b005608841fd910d087e3a0222ec04f04c60aec066922f1c2a01b408a8169017202cc22e831b0d2e446491c8e5f8442086a70ac115017602e481a845a86370c6c5c847338e6639ba644c5af1c6d1cd6132804f019a02a436d86df0fb61f2c3968719051607c42eb855f19111cce05c810f000239343998069022a46ac6ec8735022a37640368169017602e46fe83471bf603349288dfb088246d48308df88e630004087811501721cc470a8de523563762726c185032237fa70ac731066e1cd47374de387660eec02d47c78fc61f1c310473580d2000408780bb017246ac19682b508ba0994928445d809e043c0b4805508b91cce73891ab1c151cc6034810f0c5e188c18582bb05b61b3a37dc06d04c602e4059804f05e604e471f821f043608ec0e182211b7207bc06180310102484438e46cf862229d2356c2bb04c6043c0b4804f00aa061422ecdd108ba48922f0c221041d117637687b70e3644ba22dcdf1030a376218dc4fb021e188c3168507097a2e3a104c317171d081618b925a80d302e405d806924d507ce5d3831f181501a60008df7030a38b405c810f2356017634b8e248003081418d800100ba01a415a86ad1c4501a602e8205063600040c88e2d23be46e403481151bba04b40658169017602e4027922522e61bb40a887b71b521b8411d80a91c3e0984935405d8636081400080bb017217d48df4001825a032c02782091bc607cc385870d0f961edc36686eb0e321b843998057025a05a40278003022e12bc09680cb017602e4027805d0776000437d825d2302157c1db400180620014000802f019605a405d80b9009e095c367828b015207c40a785e10bea11720f9c209032204b40658169009e06a40d1814f03e61b9c37687db0f6e1b2439686e10e36015c0178001000a00c401a86cf1caa149422d46cf82d202ec05680b90166095c142828b015207c411085e1012a17d46dd445b815a02cc6d68e4d22f239420f9c169019604b40d1814f0352378c34181f3056a0cb40ca820906c2064408a80ad0166013c70a806d01da054436781170e621cd428287cb0f1a39546dc8e1b0d9a1b8c12b8045012e015c02e80a9006a116c90c8e789c2b0ac46ed4de3841204b4065811502d202e4059804f1b5e1b2436687db0f961b9c38587310352068c3678de104ae0a1411082230436377a367c14f032205a40768151022e141472a8db904ae0a1411091028413) (ReplayFast.packedGroup 6 0x1bac365908f02a638347268e030e9216bc1f6821307fa01fc110809b1b49054e09b84df0272053c0c7819104520454000922b22ca05a4027815302a21784096912f244a12bc24382b50a2a14840d48d7f1bc6169c2d685af1cd635ec15c4de3975e39ba6bfc2b51afe39d487f8baf0b6216a415c45e19b42454c2f046cb822a0004915916502d2013c05486df0f961bac36d87db0e0e08a471b8df91b8a390c6f191531c21068e08a8001245645940b4804f2306478c365819323723a4413080a90db61b7c3ed87cb0e0e1bac8b491351ba6068c7055135a2d200049159183022a1b2c8dc8e9104c2478c8b281690992423c7018dcd025a44d28b4c115000248ac8b291e302d2013c8c191b91d22098405486dd0fba1c840a7813923be04e40a78115000248ac8b2822923c605a4027918323723a4413080a90dba1f7439084c9211e380c0a88db322a6440c1109168a373000405d80b924ad1b2e00091e32456460c08a916502d2013c0c691af05e6097c05491d30dba1f7437b8721245e04fc008821523721b2c74a51e3817602e42fa925d24dd474e0a780012456460c0c691af04be0bcc08a916502d2013c05486dd0fba1c8491791d31d2a477e705908f02a23a046dc85af2206088410951d3a35e46e6264869721fd46be738908f099239aa8c1d159099238fa8bcc5af1cd545de2ec8c48a28b03b46e247359c6e098473a41a58e6a04b40d2912e834704b40d19145244945a608a8001245645941078213038e38742d79260a2bb40d4721514f8e7e0ac416a45e19b8a36846e09103038e1782897c04f025a045a88ec0ad01720a5288cc1cd039644062e79040a107000491581151ce7021c8f38df287e316bc1f84ddf85e20bac8204709822a00049158ddf02d2013c3844de3800248ac6fc81151bbe05a40278dab02a21a5c71f8709831e371409692250e120c340d14de184be49926ecc12d0e1135be8a68e628453000405d80b9045235bc7259257001135be11480bb017235bc00585f51cad35be000922b045238cc12f81151bc20bcc6bb916502d202ec05c804f01521b743ee86f70e421d848478e4f0e92495c72b85af188e085410983ed0d2613142658011039a072c2e7813f061241023a4c25f05e6004c00a814507d20852192c6971ca908a605d80b90bea1d2408a8001245645940b4804f001211741928e4d1bfe37946bc8e751c6e39c40c082bd1b9602a407686dd24021f742d784c90dee1c843b0814502820fbc1f882f505da13ac348801506d60da41148210864b35bc000922b001211743a481150d06420c15e83251bb237e41af82f31bc6304a15ec43f05790c960c2874900020024915845d1ade420c08a916502d2013c05486db0dc21f6c3db872d0e961a5c22d8e3f05e60c9415a92531ce6386a841c115000248ac8b28169009e38347219239030a3a5488080a90db61b843ed87b70e5a1d2c19290fd1ce7088c1424d6f800248ac004845d0e9204548b28169009e35bc7398df31c1a48e40c081851bae3a54076910101521b743ee86f703ea0512739c04f022a00043a48009245611746b78e732106378e2d7869724e206148e942bd9cf211046f142b9857a0ae48204e73810e39cc841cdf9030a40d634b8e3e9ce70bcc54d4de3830a49c26b7d22b22ca05a47268dff1bca35e473a8e371ce206049208dcb015203b436e87dd0dee1c843b092010b5e13241f8836902820fbc00a814506d60c1c275869104220bd4114c22920811d26000922b017602e405986830d0a06542fa800906be35bc6f18749067639d471b86011ce640d401581cf07f6092c73585af14dd40d600080b90ae607fa3a4c001017602e42fa80090d0606541af8d6f1bc648ac22e81150d0a446481a8df31c861c3c12581cf000248ac08a92391be605a405c804f03fa399c15a82cd064a375c3a4812d01da1f2c8415035822a0004915916502d2013c81a5119822a0004915916502d2013c73a90358bc644326f1c0bb017217d41408de322ee39d26f1c281151a0a0405d80b90bea0454000922b22ee48e26b7c683032a000405d80b90bea00241af922b022a35bc6f18c77182a32341058e431bbe38dc34b813d02720c7c71f818f1b8a385609691729bc748ac19d91691c6d35be000922b017602e42fa800908ba1a0c0ca835f022a05a40278d6f22ca1ae460a8c8d0bd648e473a4d6f867639d46b7843f240135be08a8001245645940b4804f22151f4609692248e6b39c40c78dca8e631b6c054470f86760bcc594445da4ee096471b4001817602e42fa800080bb0bcc62140018002063402e806980d209941338e2480d338c41318e7480bb11740008181031a01a408a8169017202cc027805d1c6237cc7068e751d2a440403680a90db61f6c38787311c86087c10d81c303a2088470e803303c91cc608a8df300da05a4027910101521b743ee87210dee02b417981c9041e0884882814303eb132487f405d88ba00040c68069022a01747168e711be207d471f82f30e621cce21f92708e6307d471f81c9022a37c40368169009e02a436e87dd0e420854365c5af24e107d608a8df100da05a405d80b90166013c10f802b038607441fd8e1b1d0200cc21f873080bb1174000818d0d9607d4399805d0e6a063434b91e28e6b11040b4804f00da02a436d87db0e5a)) (q (ReplayFast.packedGroup 6 0x389c01381c304ca02a436f87cb0e3207bc15a8123066a069415d8e6a827b423c6ec813d00da013c7408df508923804129826f04f209ec13a8e551c5a39c471f80cd039205d470883e7240d38462248d7f809e35fa700d1d11beb3764740806d009e3a24067843702a602f4129827904f609d47168e711c7e07240ba8d7e9bc70d1c7314dd982a613240bb806d211e37626f0c0cd018636b26ecc27504f209bc12980bd009e38e47278e27019a07242f7855f0a121772234c76b08d135fe90285dc8e6b44fc72746cd9b660934357c2270e1d0f8634280770436087c05f81d107c1054e22985f4827b04ec09c813d0d5e054c39a827b0d9a39c239acdd300021b34738833506620ad419b8e151c1644dc731415382a61cd413d91ae8e6b113c39a4d7b84461af239ac15309921abc09e813900020694735827b066a0cc415a83371c2a380c89b8e5a8d5f04ec35786cd1ce209ec8ee8e628d9b01b41798e3f00ee44ec13a83df043e38b474081c304c61b348e88e888d9b013c06784370bba1ade2af84530bf11abe0a991af04f61324357844f889e17d2357ce6b04f6477472d4153899204ec03682f3230601dc89d8275043e070c1ef91d102a50f8606e825087bf01dc13a821f0056113c1fd4153809e39f47138453019e10e413185f9022b157c2ee405984ea17d2000c0b90176045402c80c3019e00046d18deb225217d48414001817602e40a98183030a423c1ef85f500020f847388e811d2a0bcc35643e180020f7c847815303060f8462386af0d2e45e2357c0b9017610562fa8e9087c300040a981831af5000605c80bb000217d40a98185030648ac37243df8176423c0a98185030602e48d785f503460af40a9818509923a3218dc2bd1d09054e02c80cd019600046fd8153229a37f20a9c0590196030c6d280cf1c0a44a47018001245637e49178e0d0b5e37fc0a982f306ca311c70083e3083e30ba0a9c0590196030c6d280cf1c0a44a47018001245637e49178e0d0b5e03346fd809f022a459431786231bfe0c6c1798e0b031e36fc0768153229e37d20a9c04f0066071c35b821480b3000405d80b900b2423c92b908280b30454000922b22ca05a405d80b9009e054c02c8181030606142d691e301521b743ee86f70e421d8492b83df02820f848a243dfa11e1b9411486cb01da051418182f305ea35e47388e6b0b5e0fc41f7801506d20dac275869122020842114cdd71cea03b4179814480b3054c08a8001245645940b480bb0172013c02c8191031e16b49178229211e0f7c1f086f70fba1b74054870923fe0bcc62386cd0bd638321f0c141028603b41798dca87bf02e405d8001032216b408a922b22ca05a402785a707be02a2114d22f00b2063c0c88153022a0004915916502d2013c0a782290e6a423c38491ff01da0bcc62381450bd61be470690ff0f960544096843707c21abc3758dbb244a3a2c615841521f91cd60a78229245e02e405d800100b206442d6818f02a60454915916502d202b402780a90dba1f7437b87210ec21cd484786cb01da05146bdc2f31cdd1b2e6e58dcd0e920fc2114d22f017202ec0008059032216b40c7922b0b4e1b2a02cc0012456016491780b9017616b474882610452453471a4059a45e000411491e302a60454915916502d2013c0548d7b229a06347488115000248ac8b28169009e02a436e87dd0ec2054c6bf908f00b2004c07683f11b9901666bf8dfd211e0454000922b22ca05a402780a90dbe1f2c37586dd0fba1d8436d87db0d92054c6e4912f025a12bc02c83f11cb5016605d804f06c6001c1d883bb00b135fe000922b1c6935ee36e87dd0ec21c8437b916502d235ec0a1814100261b941798e75211e0fc47354d7b82d202b4059814f0dca1cd46bd8dff211e05447358db10b5e010c1f783fd012d35ee1798c47211e0c4e34b83128e6b383473a910505e608840a28011041d1b968ae8e368bc31b940544153822a0004915916502d202ec05c804f02a606040c18185235e16b48c191e305e602a436e87dd0dee1c843b0922f211e068c0d285e101da04fa2f0c1f5057b1a5c74041f589be0bcc2d784c909961d24109821507da35f43498309223106966e984c91b99068e0fa8e9482a700040b480bb0172068c0c8818f02a616b40d285e1211e495c8ff82f30e121b3415e47099bae10fc6e646cd809e37622f0d22b24ae169a2d6c5ad04be098492b8e748b5b48ac71b92571bc106960a981a3031e0454000922b22ca05a405d80b9009e02a436e87dd0dee1c84847925707be069409f801101da08548b38dd6834b068c0a983df0dbe1f2c37586db0fb61c1c0c884fb02d204f417981a51bfd0f7e36f87cb0dd61b6c3ed8707032200049158e370e1237e20a9c1a3031e054c91783df057b0af470643df800248ac2d380a7026e04e40a78229022a45940b480bb015a013c0a883df087e423c6e68db3025a454c8818e17044200cc0e3820f0e461f2c35786cd0dd6005c02c912f06c60eec25783b087bf05440538137027243fc8828dbb086e0f9c1ef822104863a2c61782131c3a105439187cb0d5d169e8ac843f1c85054e0d18191000248ac8dc81530573378439a4153834606440c791b90272053c08a8001245645940b480ad0166013c05486db0dba1b7c3ed87dd0f961c1c37b87210ec2) (q (ReplayFast.packedGroup 6 0x200c0b381390ff5045e09d809f0002440428d85210a3e12bc27d813500aa0a242ea914f226e096c8a28531211e46246ea917f1ba246fc08b8e7900161c2407686d3225e0ad4373832d0fb60cdc38381a8822f1754036804f01521b6c36f87db0f961b2438386eb0d5209cc8b8906100ae37140018116a2e3398c6e3916781da44ba354c00100aa0cc419b86a90352398a8a2c06d000238a47288d6d211e05cc73e843f20c246d471d5137a29e027c00091010a3e18bc311826d06620cd41a384bb05ad0a2688091371d2104ee880813b056e0a24004914e8513440404f80010a36115c343868322ce453a09dc457013e0004880851b0a3e12bc3438683228a3a4421d914f22d2096c8c4853d235609cc144860322e204ec54e5171887601b471590611c790a26036813522c2371c076828922e145a628d86870d06459e89f853ca29f07347375145a20244de0e691db1cdd44d6003805aa23339b42988dfea20b04d40b58dd51bfe0b3c19a51038a6244fc73643fb80f20fea880c451013d43f658a85e71631096e12d82651c413a1e343868500f610142178c2f0bce30b20e6c09f000218bc311830b039a030406580cd0186033c7318e4d05e639d403984511cfe423c74385311c0637dc8c4923505b636fc706908385763a4e2d78b989d0f114418584fb0c5e188c73e91a51ada38a416d82bb246a2e642d78e8a9cff09ac05f4e759b6a14c46d24e639bf614c47284e4d9c3614c46fc81f51b49386e6da81f51c75385e72181f51b75385617985af1535011637b87210ec201120e6d08f0399378e21d8dc1856e43fa143c07907f60dbc1fc868504d6380405f80db0381073673f809f050e073421a82f3087e10dc1f38dc1056e3a426e0c001086a0c2c31786231b8248d41098e3123120aec16d8b989b830c2c000862f0c461a0c8c482db175e304c1af85311d0d35be19d8c12839b0a1c12f817500da013c05486dd0fba1bdc3908761039a027c2288e91056e35ba6b9c26b0be935be04f800108a2147c257828704be01b40ba8e2b039204dc6bf82129adb46946e74215809e0452109d1891bad04de0ba806d026d07360228e7e839702c405e8294808b0bcc12f817500da132c26287490b5e0fb410a889b04260ff42e78011038e07340e582210d2604fc0a7830900fe41046b68d73008a02723d6c455056d1cd63d687e30e2b1fc434c4563888e11547454287a11e05d404f800104a6158c143843b087e169c8c48e7d00ee44ec384853123860aec70186d30e2a393a143c287065f48ac71e42878ac6027c19c8735013e05d40368e2b00ee099c02780a90db61f6c396830b000218bc311918905b6394c197821d04420a1414385d9175d0cbe36f87cb0e321b6c3ed86c9009e00ac0e181d103e207bc2af82bb065e37041dd8e148e6b01dc04f80010e2b09a42b2c6870d06114428d80bf01d2039429e433984ce01b40ba80011c3e462422883391b89158e04f82531d210ce628f80ed057612bc8b8430f8dbe1f2c38c8e4300ee44ec718830b00d20004027830f04d2071410f81ef004e0ad415d81231bad0ade13c85f484a7115402c8e3c847709641318e20827b115491a413781da0aec8b8409fa11e04f41298e9500da3a0409b80cb019a030c7058e551b7244fc73881f51c7e16bc179809f04d64154731409f819a39540618db903ea38fc04f8e951c5a072410a87230f961c6411d85df18b108ee04f804f230107d6134823a826f04f41298e951d0210fc09b8e7103ea38fc2d782b71c5a35bc00442b7827a094c74a81f51c7e01b409a82331caa41848f68a9a846700041368de3066107d60368001009e01dc89d8273223638b410f83350662088413281c3056a0cdc0f7871d0e2a1e343ed86e30e5a02a4142816b1caa44fc7054137827a094c74a843f00da013c0ba826701521b743ee86f70e421d8409b922b1c7e16bc17981f5042a004409f4137827a094c74a843f00da05d4027826701521b743ee87211c5a04dc71f85af05e6072410a413784a638b409e8e95087e01b40ba804f04ce02a426284cb026e395411986030c023a2474982b7015e02f41e6847907fa0ce21f1c5ab20810ce621f80a90dba1f743b085d90bbe0fb400a85dc856f000422283e0846701dc13380a90dbe1f2c38c86db0fb61cb46be828b22160ce4110821d038607442ee81ef1c3615942b182b70466410209bc0770dba1f7435586db0fb61b44129806d009e09a411d821b043e36e411081c300621cd404083e3026e005a70ac03300b5384605882989c0301e422180e9017d094e84782528e6b00c40424253899204f492e817700da3a1412987351c723804735827704da1bec70b4e01899204f46ec473584a604f42648e148df7032c06687351c05094e09e84c91d0a094c71c826124ba05dc036804f0df602a406580cd1c06393c89f8e109beb0d4472d46fb827a132474282531c7209840bb8001009e1b7c3e586eb0e3237647358335056a37d47138e010011094e09e84c91d0a49740bb806d1c9a094c37d4e4d819a030c727823b1b65385e71390611c9d385674282731c231a5c7354e01859e44fc0d287d11c051bee02780772276087c713802b038607441328e17015200cc37d4df5809e44426ecc6971d09094e05b813d09923a1492e817700da0004027913b043e) (ReplayFast.packedGroup 6 0x5d4882913f220608ca130c05d000e09ac915809f00da04d4000804f0d0e105489f8331066a0cdc15a82cf0bb617d4748869104c202a436f87cb0dd616b40748e01017e01cc46881670b5e207470181511b651a460008e3b1bf23714074812d01da02fc8b9807302a236aa2edc06d009e45ac348826101521b7c3e586eb088a16b60278e050fa2373a20ac05d000e09ac915809f000206a42fa85db0b5a105436c45db9cda3a440748e010bb602fa36cc6d91c8506a622884530d2206a4356c69705d91a4622984451d15105617988950d2e02fc0748e8a85eb11542248e8880bb001c135800105ea01740ba8173220a44fc1b5c23322da372a02ec05d000e00041358335059e0ad48a6913f05ea48ac1b5841480bb0bd4003826b013e000402e82b70b5a3a44738908f0aca176e1898e6a8b5b09ac915809f00020bb471e82f3112a1592176ce3f1d2a423c17986ad1d010176036804f05ea001c13585ad01521b743ee87612456027c2ed805d1af238dc748908f05da39aa02ec2f5000e09ac915809f026a000402e80e5017e225434b923880bb13ec34b805c8bb70bd46b980068803101445b42f5800e09ac915800105ea0c2c89f8335229a441415a82cf08a63a441b5c06d009e38d413080a90dbe1f2c3758dc9244a04b46fe43699a62141468842f585ea114411942f5800e48ac22982b9013e01b402780a90dba1f743b085db1af238dc748908f08a239ac73882ed8b5e414c62383ef06d20dac17a82ed0d22100420190408bb7001c9158453057201b402780a9013e200c34b85db05e645dc62345db88a238fa119c17502ee39c2003c0010c5e188c003826d06620cd41a382d7046610d42ed923504da3a4492e843f234a38048c48e808bb710d422b91690da108ce003809f0ff608cc91a8e9104da000419883471cba423c0748e5b017e01dc46885af1c6908ce3fd800704da000489f809f0d0e1a0c22b91690a7208cc6fb8e2d0a4a34c42fa8d330bb23a42119d13f0bb609b411984148ff71fec003826d00020cc41a3917a8ff702dc003826d000244fc3fd85650bb51fee00384531d2202dc136800106620d1c711826d00021594119cc8908ae00041368335056a44fc34386830a721fec1194c89800209b41988347227e37f23fdc06d009e099404f85251a62179c399d16f0151176e0bb816b1c15045612e9110800f04540038435246a0c3e84791fe800f001c08a8e6d00da0004027830f1ce24464223816b246a147c03484af01521b7c8c487cb1b961bac8b3430f800e045473680e91af2389404f806d0002013c0bb830f246a01a474880a90dba1f7437b87210ec2423c7358313017e09a471b81c90b5e0fc4623821107de004c1b4836b05ea0bb434885cf028213ac820431380ee3224468430f800e04540d4c4451cd9045604f80010c5e188c08a8435035248d4847918905b61c2474891c30576176a0d4c1a924ba1ccc74a41a9886a48d208ace2b022a001c228817500da013c000809f246a01a405486db0fb61c1c28d85210a3e12bc27d80550c5e188c09b8d6d0a62462416d8dbf1ba208140d44115822a48d46ea8007022a48d4034809f211e0c3c3fd82f30626311a3fdc0010d531a5c7448e3f01d20fe2187c17500da013c05486dd0fba1d8439086f7013e3a2c18790ff01d20bcc0e4874907d622540a1820f07fa01fc0a78221013636ea08ac00708a6111474486971d15001e7378007086a10ec21b923521fd001e0ba800708ae027c0368001009e1a1c34181150a3e146c257923500d202a436e87dd0dee1c843b08e911c56423c8c481370d9614f419c80e507f301dc13480be851301e41fc411588a2001e04f806d009e001c36886a91ce238940bb908f1cd648d40348e9101521b6c36e87db0fba1b243b0905306c6005414483bb022a0eca368c439086e49c2354c007246a01a46ea908f00da05d402780a90dba1f743b0809f0d521fec3688e8d1d211fee1dd806d02ea013c05486df0f961c6436e87dd0dee027c1b18013002a0ecc73d81448d53423c36e87dd0ec21bdc0ba809f00da1fec73a82f30286053c746800100ba1aa47334e75a11e1b4636e87dd0ec2027c0368e7f061d1aa607286a8800b013c05486db0fb61b2402d80050bb9001e04f806d009e02dc05e84351cea39c46bc8177211e114c73580691d2202a436d86dd0fb61f7436886f70e421d848298007002600541b4836b028a050418190611c6e0bd42d7821107de1a442e78401208141860fa821b1b6208842028084a0a70fc41f58e37080a07d46d84e8d87e20af273fc6971d0238fc1f581f5080a36e273ac04f08a610d4036817500d202a473a88029cf7157c18f81f69ceb1a5c74648038dba1f7439086f702ea01b487f830f0e92200a6eace2d0d2e38c2401c6dd0fba1d8437b8175086a02c405b809f00da43fc18783eb05e60ff41ff8405028639ec6dd814f008e025a3fdc6db0fb61b2414446a986a206da144c04f2269073670f81f51b51017622b86830d0e14e404f8e951c1a0c3c292805c822f36c40fa8e36813f000404f81cd022e030406580cd0186033c88c8e631cea09b489f80731c0a04ee22380be822f027c08b813b229e09dc8f480088277045c09d809f0002440428d81cd026a0154343826b2206453c19a82cf20a603a46e88e7f00e6))))) (q (q (q (ReplayFast.packedGroup 6 0x48d400180cd0002027c067801100ba392a002c003019e030c066809f1ca239b402e8e1a8007027c0008007000a10d4053800300aa3a44004800b028a0ae407585a680ab000c002843523b5000e0028007013e1a0c02c800324ba002c0a2805505e6311c2f58e950a620d7c70680a58676302a02ac005061e000e002800304f2458a001c1ef00b2001405280a7086a000c000804f00aa08149208e251ce2147c88c8531097612bc6e58dd101da44bc37386ed0fb61edc364871b00ae460401a855f0429081602c82f3013e2a520f9c227166507be02c8005086a000c04f80010c5e188c73682b705e638a48478e7d087a35b48d282bb05b62e420bbc20503e501660028007013e000431786230d06016492e800b028a3a4421f85a700ee44ec938853106be39e4847918905b639ac19d81f2828b00140018e8b087e050e8478e7c8017002c72b4059800a004c8ac843d04a638fa009c43500b100467288e3304ea0f82002c007013e1b6400280131d22002412d801101d7013c02a8a9515f6179c10585af2111004600380050026002412d8e910db2000c04f806d026a0004027801101d60ae470f8afb0bce17648ac919b22be02a48cb910a81d7001400186d9088a004671d82730021004e002827b0006004c8e885db1c51004e36c801304aa0004002827b066a0ad4001806d009e444438e878d0dc602a40bb82f50be9004e36c8003000a09ec8f5801180020cd415a8331066e013c71d80772276446c10f8e290442070c12b9086800b1b640018007013e01b4000804f0b5a0014915845d01521b743ee86f70e421d8407581ef002239b4748908f1cd60c4c2d783f107de004c00a83fd028208440a78221044e36c406e809a802311742d6806d05e622540a2814304520044076814f041e08841138223211e0a2c365869723120bb2145cdbb233e3872114cc4722ee3a2a0f7c32f000903ae00185ad00da013c36c8007000a48ac22e80a90dba1f7439086f703de08a40758e6c845309e4001809f00da0bcc44a8145028600440a7820f0442089c11191d11b6a386415b8049016202520f7d22b1c7603ae22482b6800b000c2d686d9013e01b4027800500d202a436d86dd0dbe1f6c3ee87cb0e5a1bdc3b0871903de03ac7368e251d22423c735918107e2157c1b28215a09639a2075c09f00d20bcc623908f01d6471c71840eb800616b4036809f05e605140758001009e44448c082b50516048c11441ef9cde38ac00185ad00da013c002806901521b6c3ed872d0db2027c10a81ef1d220a2e2f385df0516311a10ac005013e390c19c86ac83df01dc05486db0fb61cb439985dd056a070c102821d04420a12002c0030b5a001c0368453000a49dc0f78215082a389210ac06d009e02a436e87dd0e421bdc22986d9013e0bcc44a8145028600440a7820f0442089c1118d7f06d507be00185ad00da001c002927708a61054714400588a6001402c8e36800b07bc00185ad08a61b6412c805922b2387c00283bb00da013c05486dd0fba1d84229809f0bea17bc057821508f2005489645ad82ea05ac88c823286d736a48cf8e0e83df1b640018e291c7639b4131807704ea087c10d8175038608840f74325888a0ae438f8e32857309cc1f04003813e00043178623000610d421d84370da243fc6f191db211e46247358e2704a60b6c6e6805b85e60aec5c84003813e16b474880030c062bf2001c0070b5a000c0048e9104b601b409a8001009e388402d80a902ee45848c48e5480b7000402786df0f961c6402d8e3300ee09cc10f83350386451a02dd08f1c9e027c38f40038b5a027c36c83252456016c001860318920bcc71e40038b5a0c9491582b900da013c04f86d900b605d405486dd0fba1d8439086f70db61f6c364813500050c963a4800106d616b403486d9013e01b402787d11d22389402d8603064a01dc2af910b0bba08848fc47d18b5a01a4036804f01521b6c3ed872d0db2027c3e8860318920a2e188828a8fa316b474847498db216b404f87d124560ae402d81750e91016e7488e370c06423c02d474980da013c05486dd0fba1d8439086f70db61f6c364922b0b5a027c09a84510e911f462288233013e16b436c908f00d202f405b806d009e1f447488e6b0c06350c88585af0442086c71b47d18b5a114405e80b70fa2087c10d81c3044237540f7c06d009e02a436f87cb0e32027c88681ef056a08123e8c06d009e02a436e87dd0ec21c8437b86db0fb61b242d6809f026a1d261768697000743fc72192390e92000c624846107d51b660038e528b5b16b4348c45323b516b62d685db88a60ada2d6c00108a616b41b5c17502e60daa2d6c5ad08a601b42ed8e2500b2095c20a8e368bb701b402785ad04b202a436e87dd0ec21bdc36d87db0d92114c04f85ef0bb60bcc00181451892004c0088461042a0fac8e045db88a617bc2fa8275000a15bc1e18e408b5b001c0368e4b02ea114c02c82b71c66388411d8415839235fa192c60304c10b3e7258287864a395a002c06d1c3e4814002405b9cd616bc6a14003813e01b402781450006016a130cd430bce34fa12dc25b1d2101761798a94800f027c000800704d6017421a82610bea4974748843f050e03a405f85eb11a10a1e7448e7d050e146a130c435087610dc6e0405d800e09ac000805d04c2) (ReplayFast.packedGroup 6 0x21411c81f5043e059c015802f034601b40008d8b1b06367c6c38d891b02014c15d843f006e054406289d501060f944e7402f800a02e40598085043e086c110868700fa06140fa81670472081c3178623008a0b6c15c806d02d218ac3418685005e10bc167857f0cde04fc0f7831f04f20aec7148e87039904fe7458dbb1d2e101466f4085800a011415c862f0c460b6c865808480fb18bc311804505b60ae40028169017202cc3158193027e081c11c81f50436087c110802b00fa06940d1c2cf0afe412203ec06d0c56188c01782cf0afe01f209fd15d05e604fc0d1404585720014056818f008a46640d241a397322e4402dc5af03450116002818f03020ae40348169017202cc0d282bd00b601b415b82f304b63a541768e0b1d1210fc2d7804501a61f7436e88970151096e264869704b50af605d80ad024218ac311805f00ce007c1e8857f07710ae6917800484f336fc6e782791b410ade34186870a7238ec6fc91831c7e14945ef831f18850a2e6dc8e0b1d1209e60a8840513bd098634186870a7200048278d9b1b2e361c2928c428453063c15e40eb85e63a4a042c0011b1a0bcc1144005800a000413c8d84800b001400082791b25001603680eb000a01dc134821b044207d411c8175051609e415b407d8d0a1a1c2178085057207bc03e82bb04c238a42ff8e2e83df07bc2f391ac857338c415d82b8859f038400e83d100c50ae67458e17034610145e042b7800200bc6ca428b81d2111405f4279800a01dc134805b80b6087a017c0011b3e10fc6c58053005d07be5f18bf907ca2f120d4c2f105d61a4c820413b81d204ea02dc0e100b506960008d9f027b1a5c6cd40eb800a114c13485f4810b1a14343842f034a373c6d0840518560c7c5e0405b803a017a017c0011b16365c6c48d8104c600dc20280c90023461c042400580220014739817502e608cc8c48dca800b00bc6f2813d000900be09e823280234594000801100b639cc075802f10b1027e0008d93235e07ba017c62f0c460b6c04f82f3005e389c6e68e8500a6072407682bb17321a5c2f38e8103ee114428f871d095e1e34377811a805f0bcc317862305b6027c11480e1005e06a413c8c47018216bc15d8e3084f30bcc11480e1005e01f428d8e2b01c20bcc343868300a60aec6eb80c10e1237240228baf0fba304c36e8351015214f46df83cf018a018c01d8da0835318bc31182db08a206a409fc07d05da05dc34b83511ccd01f626481a5057638b2017c2f310ee21ec5c88b9907ce132406085af07d203b47188e9508a2072428f84af026e046c37686eb0f6e1f2c35987250df2005c107813f005e01f4110814f012a36ea129c9c7062e276a114c0011b16360c8418d9e81d7016c7398011013e00046c68e371c72387c6e28e4301c210fc81a84510a3e12bc09b80eb0a620f3c6fc80c51b56054e01d806281d7114428d80011b1a038434386830d0a38ec29e80c91b5600ec07584290796018a075c03b00e603840b18096814f0bc417584cb098a1a4c2d585a52081016e317862300220b6c00086870d0a09bc003805b010e37946f48d851bba36f46f580e10576114c05f807301d6029a02ac69505d20bbc02a405b800e09bc317862300220b6c34386830d0a054c229805b0aca146c039842f0a7a39bc179887b112a226c448831707ca37d4447405b800e09bc317862305b61a1c342805b01c202fc039842f045239ac8d78e6d080236c2114c2f310f6225444d8891034a0f9415d8e2680b718bc31182db0002362c6c18d93209e016a0a9c00704de18bc31182db00021a1c3428d8d1c6e38e470f8dc501c20aec22980bf00e6221444080eb885e0f9443f40118d0e1a0c0a980111ce6094c070918901d608a40df91990a6503ae0a980111ce6462412980e1013e03ac73591af1d2216bc0f7d1991ce237fc34386830a7239b42928d3081d74624739916504f203ac1799189021e10fc2d78897188e13240228e0b0fba1b7405480c501a636e46b683cf03dd09e68c480e10346466412dce950d0e1a0c12d42298c5e188c114425b8a7209e474541a9888a096c34186870a7210d404f81a91ce238b474a8e0b1d120bb402980d3246601120d4c4c9035209e46ff8e910a4a16bc698427985e61a5c62185251c19096e18d8e6a84a700046c98d951b3e0bcc2d78c472312413a114c35105a6048c00d9062842b00046c380d31b2d08162ff8bfa82a700440a941ef807603840314153a3121b920a2c03b2389027e04f825f04ba389204fc09f1c6d03060608dd68007393c71985af1cad00060008002828729741888a5a822f0aec08d4055898e12fc820400180ea000402a4003800637b2075c69724e103062d78dc4814f1a1c342807500e601e46d1842f080237a204fc2631c3d0156079814c802309bc0a94007889248d2002c17902fa374c8878df08007000404f8003018203340678005000e3784728807322521bec00883251d21004613d91e4800f001400180cb19110016008809f0006033406180cf000a001c02a8db11d2244a438f8e6a80b31f0c3ad87590689015604f805d0023000c06680cf000a032c0088e63059d004600180c3022e000c06180cb019e39340028e1700021aa404f8003019a030c0678005088a001e7288e6d1d16386c1798c470b5e050a002c0050892)) (q (ReplayFast.packedGroup 6 0x1a0c0298117087e02a436d87db0e0e04fc0e6851b034614f20e6c05300ee02f410d8221221904fe0ba806d01a2014c21f833b000204fc28f84af026e46246c1413f80ee000405e84470436088443a411780a6034419d807702ea01b400086870d06367c09f851b0a3e12bc29e81a30e161f2c375821301da045a0d1c52101ae00ec0d3814f04f2025a09fc05300ee02f42b1821b0442441a062c4fb04761a1c0b38085017a146c28f8521095e03146fb8e0d1cf236940638137231236fa062c17500da0cec06880c51b52054440981cc818b05d40368053039a05446dd843f026e468c6d040a7800a017405381450349029e341835f0d0e059c0538e0d0d2e382a053c33b018a1a5c6be8db902a227ec4ed80a71405031674a8dbb099205444fd400b847638846fd800b1cae1a5c72a82051b5a031404280bd0a3e12bc09b91891b8d021603b86850ec6086a030c683000a0d7c02e827d034602140f7806100e6035c22880be80c3001402e868306be068c3438685049a059c0f98061010a1a0c002835f047607d4223851b0a4204fa0fac6830d0e0214228802e83e71a14126823b1c8635d470f8df91b56014c19d815103ea27ec4da89db1406136426585c306020bc434983e283df00046cf8d8d1b0e16bc1798d6e834718bc3118003245a395c6098697175e39548c482da80bb068c02e827523b1068e342800500ba01dc13a821b043e074412881a301b2114c05f41a380ba09d403b821b0442001411d817500da068c7138e4f1c06014c19d80d1002644320d1c00500ba09d48ec868500ee09d410d821f03a2094400e8221047605d403680010026068c22a80bf01ae07bc6c741a38d060d7c11d817500da068c8e281ef8002362c6c38c8b00a60cec88641a380021a1c3418d8f1bf6395406b84c9017e112429c8e510a4a31bc1888c4280bb48bc02e40619bee1abc6d4405d800a08ec0ba806d000201746ca8e271c72014c0e482f300c207bc71c8e4f000236543438685049a36cc11380c71666083c39087dd0dba02a42848e810a6239f42178b2d08b2102c59583cb1ced018671c82f30002365472786870d060d7c701833b00c2035c01d815308aa146c8c6853c82a7302c34386831d02140429b8c0c80c338e472786850d990176002806102a614c471e8e53034607bc2988001209e01720d1c2f3000a08ec0ba806d0d0a09340f981a3044e031c5998869167613241f38e2d0152072491d41f38002413c0f98d8082a701842248005047605d403680010d060d7c1458d8b1c3e38846fb80e305e60cec068888b1826302c1f283e7099230140548e2d0db6146c3ed852108de1c1c0d3815102a636a2145c683000a0d7c03084490476021428d8521027e0514114427988de018a114c0011b31081600081451b1d04fe029817500da1a1c342824d02ce07d417981c9040a04fc1148da5044e031c59d820f07ce1ad2114c22905e604fc343868506761c3c6098da707ca00fc60283d5086108a60008d870d5e3602102c0012292363a0fac17500da38cc6d58df902a2031c19d81cd834e280c4fd870d07ce381a052c6e101510216341800506be01f40a286870d0a09340b3808505e6029409f84c91c161abc6dc413f98162ccc19d82271b4902966fd8dad1caa054426489e4810b38cc6d58df91c7e054419d84c913f501f60008d8d1b1e361c82782f301490186002808500c2387c179807d03de388470f8e290d0e1a14126842f1b5210141138b2c80fb018470f82f3000a3884343868306be37dc19d8c0b099201f47164061800a021409f81cd03de115428d852104761a1c342824d085e38f417980611ca236d41138b3b16660f9459640619b6e10dc17980df00a605d403680c9080a02a459686db044e08b43ed8e130ed600fc23383bb00c107360e681ef8076418a0e6c6870d0a093421781cd05e6068c0f78e511d12089c2648b3283471a141268dad1b7213240d18b3283df10145968c2b044e132472a41cd8d0a09347198dab1c7e38ec264840516aa068e6d38193807e418a09fc005010a08ec343868306be04fc03e805302ea01b40b482f30392068c36e87dd0e42083c11081928347068c7288e051d12034492141a3886e02a406a80d31bf5064e01d80d700e61a1c3428099230a0f2c21441698d061a1c29c8e331bf238fc71d833b09921494637413f8d0600141af86870d0a10bc0b3807d0d0a093434386830a7204fc179828b099227946158c4318162ccc03f819d1b4904fe34186870a7238cc6d58df91c7e38ec202833b0a4a317a042c23b02ea01b40008d8b1b2e36346c7805301aa10dc17981c901521b743ee8721041e08841138d8121da0bcc343868304c201f622a802f8a7a146a002c005016602e40b4802f1bca37a46ee807100a6098c9178e731be608e40fa821b043e10fc6ed8da30442007401b807d0022031434b845a80fb00046c28407080a379c1ea8dea805f0014017807c810739b473586870d0a36c42178167080a054450c407d8002432c6c94045807e424a017c005017202cc000862f0c56188c15c802f1b2a389c742804505b6373415d807d1c72087c01582cf0afe3a0c8248561040a39f203ece8505e62e64034c5d91735011615c802f1d0a08a4002402f857201a400280b901661a1c317862b0c46011416d807d030a) (q (ReplayFast.packedGroup 6 0xada1f6c7e30ed10fa63f186fe87cf1f2c38943e38fb61cc21f0c7db0ebd0f563ad8758879f1d6c3a3436b8eb61c1219dc7970f290ce63cb8784865f1e5c3bd43258f2e1dd218dc7970e050c4e3e087b0861f1f043d442f58f821e82130c7ef04c10bc63f787aa85df1fbc3d2423b8e9a08ea176c7b70f150bae3db870c843f1f7410f42cf8fba1c4215ec7eb0d010ae63f48680856f1f84340428b8fbe1a02143c7e70d0109e63f2868084c31f14310425b8f1213b211dc76d0919005e35d8016843f1aac00b40578196013c02b411580a6045210ec65521bd086e32b8672843301dc84a409d80e6027204cc0730131085603c83f6842701dc10f420f80ee0862102c077043507d603b821c812f01cc04b409580e6025204dc0730135051e03a8146829701d40a5405d87ba01720f9c077243507be000917c839b0dd483a41a98002363a0d2c0011b19068e0008d8a82ef00046c441698002361a0a9c0011b0505360008d80827f00046c2413d8002364a09bc0011b39015e8e58056826b060488941178f821caa075c0d900e6025c04a81b9013e06da062c6a5206d03062e8824a8153195c33740a796de1c8204fc6a52071021605785f681071744214407d830a147a03dc68b06b501862828b6280bb17f401740558e9a1d92017c00b000609b41a38331015a0a62003c7db0de9001603580c7046200dc0404003800600bc001800100c2000c000805d000a001c915868306be000c00a80011b1e361c19d80011b1a363c6b5868523e203cc6c0824d21ce089c5a78b4703162ca42d485b100aa366a003c0030002001c030c0151b25017600a8d94800f000c887862f0c460b6c341800506be001c00ac0f32196439a003d10f0002362c6c78d831b0e0aec19d8a76800b0014001910f00ea18bc311800702fe053401390dd05aa0d448ce4007800e00149158003221e04d431786230d061a1400a835d05aa487c043873f21ba093c02e8060802b00140018135002a021c86e801d004e439c056805f00c3001491580011b2a36342ed85af1b3d00562fe800504d6000c0008d950bb6367c00a813d00ea062c09d4015800248ac6c685af087e097c8878d8300a2361c0b7807104d6365c10a80a90dba1f74390876105ba487c1108211002a071c1f68d89080a464c6c0400580060014017c17f22ad002e0008d90800b0014003c00110b1001600185fd026a021c88780750002362c6ca8d871b06098c0b782bb000a367c2d78d8d04d2087c01390e7031604f2002c07100a6000413780071b2e085421b80a90dbe1f2c38c800503ee070c0e4821f1b19001613786b68007000c91580050bb639ca002c005005e00048e78d92800b00bc8e7807b05e6018401780032456001454a80010f5a413a002c0011b1e36546cf80050a62002a03dc02f000648ac00091cf1b190186017800324561a14072806103260214072826b05290186072826b053200041a88d90805f00040178d9300c2038c8c28001079e364a030c02f1cd6000c9158e370bb63a442d78dff0002364c0a28082805f1a0c03d835f000648ac0178e4f1c0638e419d82f31826054c3d680611d0900be001807b0d060d7c03e9149005d016e0e781ea805f000c03d868306be01f4915809f007a016c02f86870d0602b4058802e80b705a412d82f31caa382c19d805a813f176c001407da45600046c7807d0f5a07ba03dc07b000600040538d9280f701ec0008d95014e000a03dc00300f6029c0008d9f000248ac70a8d8c80f701ec001826b23d101ee001922b000201ec6c98e6b1c6e03842ed8e910b5e027a03dc00300f6029c0d2407b800648ac003807b014f0114070826b24561a1414a8085a246093a03dc0011b1a0bcc13040039bda000c737406984ea17e202ec01d2389000e00191cf0451002e0008d8d1b2e0bcc2d7920e800b000409e400380ba001411d817500da18bc311868306be002c05980b90006389c7278e851c06014c19d80d11bb23a040c782db1b9a483415d8b8705e617ac2ec8e391cbe1ae2001c00b017202cc341800506be0174317862300f6063c16d8003043602146fb8d711c1a36fc15d8068810b0884317862305b605dc11d817500da021419d80d1241a0f9c05380c51b86014406040c5a41a014c060c5d90d71029e718805322190216317862305b638846bb8e57247e01a60428baf062201a2042c177098a132c09f920c800718bc31182db0d060d7c11d8003010a37dc6fc8e0d1b7e0aec075408582ee1314265817500da0cec068920d07ce030402880a90dc21edc3a580850b5e16ac2d28d751c3e0aec09b8b870c96377a042c1751c62390c15d885c8007000c916923c80f7001402e80a7050d016e605805b1825002e341800506be017411d817500da0004343800b1b2a389c7278e851c06014c19d80d1018a01dc6ec8e81010a01ec08b851b0a7a068c38687b70dc243a40544117886a0732042ce4f1c06034403686871b66059c0428151017a280c28d85eb0a424362062ce4f1c060cec742868306be38e41798c1300c3176460a400b8d0600141af805d00c2002c05380c5022e00040a28d86827f16ac2d281a9170d045e03b823b02ea01b400086870d060cec06881171c62362c8e184510a3614f40d1870d0f6e1b8405480512312370a08bc0d1067601dc0ba806d0d0e) (ReplayFast.packedGroup 6 0x13a43c64bdf91ae1404468415182d605425d7c31f1fa91eb63d6852890bb06bc42e80b501660cd25cdc46f0a792d3e814869a968f0c9422e48bf89f210ba45cc2b70e4b1f3c33341af85c621940d788390e4a20ba408c2bd079e47ba392c83310be22e43238639117e16ec2e8881106062d1c15b88570f9e1c925a3c4eb09be22da45fc07300ee0ac412748b985622d1a0d7c1af10711c3e03980750e1d1b2e05586ca916718e418f902e8e071c0c13c481d845a088c77441af85c621940d7881d102204e4428481d9172207445982b1169d22e605a8221015601cc03b80751d860ac47968231052a3cca459c07300ea08b41118ec490ab3b541138f8a9093150c21e481d844220720d7c07300ea06bc387c4f30366059a0d7c0b5060202dc059807900ea22e445984f9035e0d241aa810900061a3c2dd884910aa138438748b9860218e42e788b9117b09e488b87128e1f18e415c8279064a1c3a45cc4e709c6042445f48b3860218e443f88b92046445c45e827909c2042445948bd8b8622f25ccc3e509992e46242848c96df13f47914b638ca642ca5aac021003204325a7c07300ee01d47608f2d044e3cba5a3c07300ee01d4124824f06a22cce3468166965b0fdc595c10f0581278614386c10c11275618987428f7f1efc14349b9850e0bd421f48e7862616d2471c24d11bb02d4055829890ef0b0443b8662912f1fb434d47fb86021fea447c58f10bd222e44585c50b7e239a445c8dd0b7a238a440c64711011afe35f87f291030b0485a88778d8a1f6243ac47d085d217603b80751e823eac1798fd28d871b0c2464859804202cc091481d816a02ac14a47198e3209e23afc75f08b9199631c866490270f042a88ac090072b74565838315711fee2e1820b051646f417b41dd83ba077c31b47ef82f61e4429447eb80de09546b147e981d211ea368c36d0da11f9e0e281e48fcb06240a347e38c921a6a3f0c0e50fbf060c05f47dd86a20a4a3edc44508f11f4e7da82691f891f4601487a7092604323e5c5c50f291f1681e86628f870c141a047c1874200b2251c54309451ede1828281208d1c2638485b48f63182c3d7c6c10fa90cf619e84ce8f5b0cec15c439d84ee07f2023c36d008e109c1ce47ab809a00b23d4c1c7045a48823d3c5490cba18da046c28f0ba2023412640a784aa0a14053922085370ce43fb8783062617642d986170d310a4e14d80af052517ae10585d91f65142628485eb0d311e9618f902520561a7209dc13b06c11e8633f878d0a0a1dbc3cfd0290d311c161858704827704ec29e479793c20c1c60347958a8210f23c6c48309190bbe2b482ef0f351dee241877a8cf319f433c854123411e2e28292030f1314a43c2c33b0fed1dee901848d0ee61fca3bcc6a30d1d1dd627786fa8edb13bc25647698c821dfa3b2c5d90d351d1e17f87468ec710fc3b0c3ef0f5d0e7e3af849e872b0e5400f839e8133037404c475f864a0ae23adc6a10d1d1d66280874d89b214a2385c5bf0e151d2e3b8879d087e1d2630e845c89ab141c26a45b78b7a16da3a3c31105f51cee32f82d48e671a942994731862e0b02396c287062616e2395c4fb21a11c962c786628b6f17642db47238d4a06cc1ae472186360ae238fc2f10ecd1c7628084d08e371f5c85a47198ee61232389c64121691c4613983308e1f445c24686192169103e23185c7081d1c1e27287068df3136c37c41b1a2860d020d5c1b1035602fa11bc281046d1c368de86fc8e1701c403786fe8e13445c3d7470780da01ac183819d02b11c160ca835c8e07445c85a46ff8a8616e237dc6a50d1d1be624284d28def09cc8fe46f580e6036405f41af89f206bc05f807302cd1bc602380968be70a241fd836f038100ee01d8096830f11242f940f9830e03e40a346ed8ba210c229dc0b1015e17d229ac53b0d1614d2375c183037d15e60c8851c8aeb15d42bc86368dcf153431b46e586f20ddc31b46e384da0d1c36946e186ae1a3a36fc44507651b7624784ac8db70d4c34746d985420aca369c0e905311b461e483b28d9b036c14c46cb8032017a364c0b9036d1aee27a868e8d7309b414c413b84da064409d46b7821a03d415946b5891e4382095c0f102551ace1b8839a82a300c40a880568bf311542fc46af8322147a356c0e320b91aae22283b08d5302bc05683308d2b03740b28421012d1a4e01583988d03074c0f5462187c644f2234c3e308d117e613d85f68bbb0db41dc45db897242022d8c4530a3116b601f805e8b5711141dc45a9831a444a2d3c3d5057916962a0903e8acb171415b456384f60cc22b0c76b08cd15761b683988ab70db41cd4559857a0f541a0437186e60dc431b403784ae031c01b82310a61155e073847685b30b6409245558e4626e408a40eb8086058c07542d98cbe0b4a168c2d10c520b62298c06b22a90046035801089db014c2ee44cb82da4422263c06b244d13160729058897f05b436944bb84ba4652000c001209d129631d8558894718ec2ad421180de08420a0c06d02810206035808083ef014c0fb41f180a607c208dc05102350fae03883ea894318f4251449f8c7a1292246c63d0941117631e849e88b7407c80e44598c76157221fc63b0aa910f631d8556882b1f4c3d344018fa61de21fbc7d30e750fc63e986f087df1f4c3cf42b78fc6)))) (q (q (ReplayFast.packedGroup 6 0x198a81bc135209921d60398079015602dc43a5035a0163dec29290108e0718e4381502f9eca3fd42928ff699c7191c3228ba4970b06fc0b34b598bb236925abcb5716b12d765c285c10b862d725c2cb850b9e338a6cdcd9b0d35408e24084aca03f1ec4333501d8afe114e22983b09f6b38c418b8d9a9e43118c7904fb38bb216cc30b869a9f570adc3a883449f17138426c8cf29e83141486d4f3389ca138c50c47818f0210048524f2f86de0fd2796c4010f012df679685c90b8a2df2796cd5d0b9a2e0a774c043012928de27284d9146d392e2808e4a9dab19742a586369d8b141c2808d1e9d833b0469a84df14893b0626c84e514753a5622f85269d2713644d14e8d93f613644fe4e8b8a0e345a744c04b073122f631c88bc9d0f196c31b4cd399a628742718a4499a713ac2728cd29d0b43141a04e8389d62692740c317208d1f162df87c51ac539fe2e682b69cfb0e146b18b47968e1e8a73dc4f921ad39e626d84e11a6139de1c3874a998f136c27384e1198d399e73387a29ceb141434c4e738a82190c8fa4e719b3638c2731c65d05ad381e2828e068ebf18f43af4cd78c86398a1bec37b06f92d5e2df8b5696b3335c2e685cb16b1335e5be85cf19ad2d5e2e185c116ad39be240848c997f289c2758cbe9cdb06742ac4e6b862e0d02734c0dd012d399e192849e9cc716143314d9f8a0a367c6ed47ad8a0a1eb272fc5430b7e397683b843c9afb150c2df8d7c9cb70d4402f800a9caf02c41fd497b833a06644bd4e558c96141c8d44e518b1e164c5064de99bd227fa727c0bb0665346e2838d1a91ff067447f4e4d80520fea725c5051a1939060cc8e409c870c346ff4e41862e37fa71fd0af05f938f632287029c77009c0148213017a0fea717c0b9017638ba71bc6c30ccd38d624a802c8dff16fc37f4e3388ae368a718c64d062e1a6a6e9c6170cc535e619287a28e5b1cb430886130b7235e4269472d85161cb48568dd29c5f084c716c02b07f538ae073847c9c5315042c185c51371389e8908e258f761822711c6490bbe1a62710cd090bbe341270fc5d90bce341a70ec4970c6d386e81492029a33141c68c45539e9e154c7b74e198a0e3f5270bc267002138562df8c7a9c270a3c1284e0f817206fa23fc47f0ccd383686990b48f3f17642c7879e9c170c4462a4e07a4061e141704e0588de14ca701c5d921d5380618987f50d3537fe0d890249bfb177c3f14dfb8b8a0af26fcc5431be537de3b0843c9beb16f46b04df38c8240fa6f5c7cf0cc537a60cd89489bc718ec6f14de78b2235b2459c5d9116537962de85bf1a01378e2df85430e5935fe6b485c51abd1e962798d7e8a6319343d240c7818e14c2177c58305dd1f9e2c287e69b6319246d840df81be019a69fc68501d521562df8d3e903b207442a47a18c961e82251c5bf094536e61818db88537176414d4d6d8b7e35b23f0c0e90fb509b613687e089ab121c26a471d89b21c72263c031098d378626c906486cb10dc1b245f1831617c26d1c4f91b45377e0c081248f97160c3e54ddd862e43026edc4e10f1937660368071211e37a26ebc14b005244e405d83fb0312000a6eac6a104351a5602186949ba718742694dcf84fe0d7a6e6c06d00e2120426988ca9b9706cc29c4dc9839e08026e3c5c5087d361e06e809a93ef07246c347978f2e0bfc18189f69b8b0bfc18189f89427136c50944a3870e128a66cccd91b8a171c2e28cd69b8b33646ae85cb19c133662de85c10b7e3362509c4e909ce284a4aec98912ba0e1c4b34dbd8b2236f26e1c65f0cba0ed26adc5910b1616546ad4dc1959216245614dbf958236f62ca8b10896f0e1c1c28ab681af12dc872403b81ae00ea6ddc1d103d536e626f90d49b6f152c016479f8c821e7a1f5c36d0d550d961b283ff07d517c6226851a8bdf17bc05e85f085df15043e585df05dd35de03380650162007c1d847eb8b9610fa3f3c6430a8235dc33147278b9640fa0afc15f012d1c6e26d848508b91b5634c902b21690f9e91087270fd5020611880810daa0f9c3f3408184620202258c281060a0d12197c64509620cbc38d4db5841640626d8c5df0acd36b62ef83170fc5132e13284ca9b530724276472fa1a6199a167c2cf0e5d35ee6bd81a49723136c5c8479f8cc61e7c3e64da78a8616fc21e44cb80e2132a6d2c6410d31368e2e880930865368618890d09b3f1dc43c882e189c214a20fbc65905c2302a08dc1f72262046a3c7c79f0f1d367618b90c11b370cfc6ccc3d50ff1365e85287770f1d36560b98175217d364e85e83409b2318c431a81e09b1f13dc2564d8da0fa0eca6c5c0bb016206fa042c0b1010936260b980ed02350df61be86369b0f09740fb4d858342360e0d886669b031dcc3a94d7fa362059a0d5c1ab0a7135f614383130b6535e618987829aef1f3c3ce843e8f93137c14f81390f9135d63be81589ae7123c6b8c65f0c6d1cd62e587348b5716ac1ed4d6f807a01926b6c3851ac7150c21f453989e614e239ac3830b2610fa14dc5bd0a020a6c30e86190e6a16ca14dc5010b7a0a6c6b14d6b870a1d2a3bdc4e10ef51d8e2e285d90a861d8c2d94d6389b214042664d3f8bb2128c2a1879b05e216ca66fc5d101260932644c3170f85317e1ad827f0c151ef61f787bc98871954605c6a30ce1217642e883897c7) (ReplayFast.packedGroup 6 0x1e7418587bb18bd457e3b2830b22bd47ae24984ac9ce310e40be8e70a3cf0c2c0f682d2864305f419091d8a3c737f48d387caa3bf0c0c15b48b98c720c0c27588b8a3bb0b7436c51d981aa10e488651ab8a860bd418991ab0879474e31c84eb060e22e2713ce270b65472e0268ee28d331e443f885270bfe1a628e3d0af099d239e31d88e6a38b2b0c56285d7158d1afe32686bf218105fe0bf8146a387174414951c180ee01cc124882e869f0d3c34751bf9f320aec7e951b98c961afc90151b589c60ada3d7c7af0cc546be319862505ad1b0e3618662a35b0a7c18682bea357377c0f182070495457e13f835a9c0b13c470242ef8c920bba8a2c09322bd44262789108a1b316fc8a24ddf8b7e43626e5c6a51b95358e2df8d629b2b03c46ef47d1a11e000a061c02b0fa102060618080885b05ac6ca442b885a1a342154e7f8c7639fa8d2c5270f0a1a728d1c28f051a02fa8d0c4dd04f10e5e02583970219467e3228662836306c4331519d84a2093c14682129c27140486040898112384a5c2c07500e62e128cbc3111b3544fe03980790861446e8c384bc9f4f047c16b4e1da2da38727d2c30d067d3e3689f80029f0f18cc31282d4925f0c444974f8583220cc276fc711030606240b34dff815e383a69acec51bfe34d224ac65f092934a63fd8d28834b0a843d3414d835206940a6481d903a3e9476f82311f092e1605580b317093bae87381669dc701e48cb4ed79f223efc1188ef89af735ec7d38eeb045a3e326bdcd7b044608c47714d7b9dae089c7c347e9862e0c4458f41778352000c6bd8176852302ac05a8290837f03940df40418082019235ec0ad0fd1069688d86bd044e06928cdd0ad0e3946660b38075226603cc8d9804b0006465e1b7802ca32b09cc1094d7ba23635ea899c02b004e439c89980bb23270fec001518d85ae0b4c0c68124a20f02b4883518984ee07fa8c3c451076512fe7bd8eb91f9a3c9425f8fa2a30b18e445c518385fe0c441a0518185fe47ba6b8c2a11ae10b6616c82d0a2ff3f9434b8fe8a2cf19748b686369767459c5d9517d86222e228bdc36d22e51b3e8b586cf14ed45e616b80fd0c6d387632f8e1ca2ef03fc016517385460a94016516d854e45b28b8c0bb076545be8098ff90d2e40428b6c2a9005945ae18b831f151940b6320902ca2d33ee47fc82f31e951b5632086d49767305c18f8bb29bff141468a4d5186220bfc34e921705f5350618682ff1bfd1f8e32f8497055218da34fc69f0fc635042808d50917f024c45f496d8c6a0b4a104c311041125ae4b589710a0e25b2573c5050a022b9a5d1cc07063e2e8a8b3c31706222e728b2c4f30eb5458e07a80f70c6d44663209118a2c3060c198515f89f21bb26e0cdc1158d395626e8e54a2bb19043e243f387e641ba839c6a1219d0fce2f983f320e5456624284db20c1455632d857ea29f13cc1c7846f21c212448a78689086610a40b19154a2af168c7f35155a0e614d28a7c4f30a7a14cc0b190730855453610383dd0b71451e1b683b4a28b150c2d9513d8b0e359a89dc5930b1e2b1a851c5072145373e701901f0616373a89bc1111e2144d632e857e98d712142418c6aa147121c8515103870e440a897c6a5225d38963ce8e24a2631a940d984f30a79425e84b8f94a22b13cc6ea91150a6d44be2e9868ea0c34184145512d89f614da892c64b09661a62891c2e505654466325864d17b94446171835ca217366434d50df8caa1a8486f433d8c96141c243833d0d3144263508b9aa20f02c428f5105862e1fb46fe5103870a3252880c5830bae089287fc65b0c6e36de2a48db6a1d73b540164b658a0e2d92811c37f204540f60268399005607aa259d125096508ae2ec822a9c1b19047064e7184b203548864e5f89c22b62673c5bf19cd1ee624387b89093013434044a3870e399c251422b8b1e08962e6863b044a0adc1458e5f0f760bc4305822321b1089611287bb0f3a4484424822b21b10f9e12a83e699cf198c81e88488f73194c08887b88b4f0c142d387c28f7313f43dc4b4f9af2128a3dccce7099d143e5a787b885db0c5c2ec8e70814b0294176850ea1d30b7c2cb90669cfb16fc2c88e7ca083192c2438507067a1a7280bc3ef0f9537de35182e304351e263c4869c8fdf13643f7901699130c142d38c88845f078c15942258a86182c112822f1bee43625bfc2b70ea241025becb7d0b7a170c2df8b7e8f1f192c2ec878f0a51439628085051a250186280806092d71404282896a9c03380486cc5430b69435e83b8d6280b30164306509b8502406c84d833e9e5b1ef430648e7850e150c4734ce79e5a12ca4b0cbcb12c204446734781890e13f43c09222a1ab1b941dc50d38c76397a868cd7908b1431625e90bf88a2146a859cd81093d4296058851ca05b40b485a509b8d821d523f4c0bb08ed0a5e3f480e9017a0a5a6cbcd970a4d42561408aa4a1133cb480b508785022aa2841c65720eb0b7c33a5065889a0a2224ac4950c6d110e2218288a03f176480f506387ba0dfc21447bf85021efa830d0ad099d0b860d082e0a0bb1a8c1718676a0b3121c27e90a4a0a71764718504f8502182a824ca6905022aaa663c5d90c9a1a6238ac2b70e2932e66638cb8a0830a041a24cefa13642d265cccb909c6136465b4cb99972137467747098e12)) (q (ReplayFast.packedGroup 6 0x138c74a49db85620b5a02bc12d02da015a498c6a322211f06498811f0f8126ce4ed89b505fe26ca4edc3050602276a401c30906062cfa1cfc63d073d12de25b880315a14a5637283b0a5270074013810c8d9302bc3644803900612dc1c08ac0a523041407f8db68d67012c35944b7896e200a04dc0d901354a3e1fd842aa51b17646ef528b89be17143904e3581ee38d24eac5b513aa0bda875c1a521d51c8618187211b7139a60218e68a5130364943c043012d4a1637283b4a50706ec7af5281a2e6464c31b4ba584122e9293fd27f0b06162c560527f95861644585513d8b0e2c3a6adcdc11ab644f42c6c5930b1a356289ecd5b1ac2356c89e527d805607d200dc027003607aa93dc03f00c949e618187029e9b3d342a88f6ca4ef118c30448e78b7e239a93acafb0a862bda0d8c30d033206c2807c3870fd53f4634584329e8b01248ee4eed85420acc39d81e9023e00b2379c1991b0504be333812f0de61f5a179cfd71f5a0bcc7a24ee7a3ba1aa276cc30705fe279238cc4e90e3138761408e1c8fdf13f43f74227844e3bb476c82231dcd3f26344835a838311bc0e04d2f9a5e403c3008fc89a5f17fc3018fd09a1f343c2828d2ea4e7439469952718316439a937d0850a3907fe05c81fea4db174423c526b88aa3a423dec5c50b06150430487bd087d36a612e8da8a4d348447af52679f460aec792526586fe0f748a25263863e0a7c0888880a2b3082c14f831f06020bda7d4c4831f1f0e1c273845c9f130c1473f492f81ba025245fc63d22b105962e888be81eb0acc07a804302ca025c27a810c8fbf09ec3ef422d925e0c5c18f8936844f089c7d4822d1f1d089e11882271f1149861b683b0a3cb11e48f2847d0ba21bea92fc1d70e7e093a0ecc1d903fd49761ec800ea3cb11e4278847c823703a408d457d8aee15f431b411b84de4792007c0e300cd0036006800f02351eae1b887aa831f063c0925231889a48c26d4c06f1b51496e15992598092043234fc69b0c821a7a705c31115252eb67058c86972b2e545d5831f181d2e5618b831117292e5e5d6831706222e5a92bc7e916420c7c5944c0d97520c7c6064417882e1b6a928c1211263197c25e446984be11a2497c92f126142ae8be90aa97270c4418b8b92a2fb45f40d0819b133545f65558199134942ae48b890b033a23aa7aec1ff05b5386618b917c9bc30c1c17f89dc9afb123c74347858f0a37825efc2b90636055a44ad02521564062447c89511220f9444d454f8a9e1c0a43dc3d523050cce42b888f0665212e31d8d7c9073174482247b78b921eda419cf5d025a3c3a063c031018d20be188887a86670ccc43245eb8cb202d4055807300ee0b7c14c92510ce10cce92b925524ae0ccc32c858105be17ac338433390720ccc15880b524ae02cc195883f10660c34055829917be4702199c0b3016a495c2c083330bd619c432b80b3016e147c05a8333107e20cc41c885110960c3470c45eb816e02d405980ab00e601dc34486a10bea146c14c824d015602d414c883f107220bc2f5885ea4af16040fb885ca4ab02d40598330a4a7121c2674bdf80e601dc40e45eb862201dc14085eb17be3f0243dc31710f54946344824ca49718a415952498b8213ac15b524789ca13845104763886610bc1bf83dd0ec53a3674684e509be31ba922c24f1a63036c04b4a37946e290426f8d30a48716f4381510b8622442c8c152418612139415b523f870e358a91ec04506c148de2ec9236847706cc29b40178476005a895d12b087d107e20f86f0a47715044dc50d78b7e435a0d8c647036148e632e82daa2ab45541d485a2a46f193418f8303112d469e3b291a71b4d1c262a285d70b121c2291ac30d24670bfc82351ab84fe46aa918c37b07f547268b1802c9e5b1d2c6f54693803a1a4a74dc04301393876182833e8a4b0a8c15942cf877e3f12142ce1d00590956796845883cb03340f241778d0a092c0bb41e581a2035474d4033819a09540e3803304460a1416781e4834f14940d34dafa39236ba6d2c5011b49427632284fd213912ce32584b30d3908f611e829286df464c1b78002a45b13bc913c04b0959489618f829f05ed2e662438b98a44717642da445588aa476a608c5830bbe192484f496d8c4e25b25d6cc11063e2eb2910c27504251fb62de9221062616cc7d986110fd948863fa82870c1e1a6a90fc445076d0e0e1c187eaa43714cc0738536a43318f427482b68f5f16145888b1d0b062c5a306c7af0c1916162c28b0f0b122c2a2c2c5850b1e2c52908cea9025a3c42907cf0d025a3a82906c0250731482e0ee8212a40f1a942778536a39347241424f078cc2168a19ac335015e11e274cce99025a3c1a782c16f1e094816074847887d70f1c1f55203815a02ec23c52018d4a47fe277853ca3fb0a7c17c4ec3831e04a2662c06f00da3b0a053c1c70446029a4afc95f198a04445e448fd80de0954111910c84e328fc47e81a11401075e0eb827103f943d607890cb024527e687a803f015e017a225c44b06ea0ee24a2c04900b523d64a281a1033a23d24a2c945033627e28fcc05100a60b0a1b2c60906ca43628fac0f1024d169632185a48e9b13f43a651f38d4202a28f8c6570ce938de2418e36a3db18ec33286171cb939ae1838e6a998f17646d28cc717dd317e2ef879523c6) (q (ReplayFast.packedGroup 6 0x17443bc47eb89ce0e1c3c986170c322d1c3f552d788c640026f5ce771bd538ce1bf8e330a594b5614e82b2a5a7308c2c78c26a5a31744049824ea3571b042e291ab0c154b3e5de858f177d4b1e3238664a50306842ac476187ca1d82392ce770e4918160cc8604a207115c27d8dca995f326c8818caea4d70a0452f50c9a19214b2911c38d0e7945de0829176a26b07e489a51c981e2049262fc58318bd46fe2e591a0a3171a948c5516d89f608ea266c3ff0999456e2418130a2770c0c83040518606014286bc34b0d1d39f632591a68f630c0c90c415b8f4601fc18d815a8dab120c73e45898b121ec2261c4fb0da9005e26180168f63190c2de85d70f6142be049906d8ba209423c9c5cb0f2541068df8f10a06719543394e07833a381a815c4570c193f3e27785329e4716f42eb86089da7137c8ef4ecb8a82160c21f4e298c7638a2726c3010606271271ec2732445102620486088ec3358c3b090d89b7f48ac1244a2b9466141c51545ff8bfe181c7e74d039a0644ec6df8b0e9a072c746de8ac88013002493d4c7980d601c47654c63827241023f6c5d90fd90026158800881af441c29a400981ae043c00449f998da141c63c46f18c7618f4681449580de01ac0388ee0819303240698ed2850b1254142451d9a9635846af829b1a790dee2438c6281af035c01f805f015e43c41d486f0834b0dec0d240d7807e017c05790f10af600fc02f80ab015e43c44fc80090326456c32e80e3016202b42bb83a307524a0428e80d70a69147628e8f271e461a5c78b4009807e017c05790f10af627e401f805f015e43c432e80ab008a073c2bb83a322da0b540048e4c942317440e04a0f941e28745088a131c793c2618b83070ab1335e58e8a7305022ad2378c0f1219604922dac53d030a14ca2d2d26b0005088e33187cf22421ec411185b4814f190c2eb8cd70e1216943d887d5014e1b0406a8608884b109437847098c861c22782c19b13e13a0e2718e829e0335242828d208423072412e821082eb05d40b9816d02f23ca20bacf0102d605d47844f019e0a3c02668d2c71436139466845b3815a02ec23e440988120ffc2d9500da04a40ac7184ebfa30e41b2726c03d239116666ad85991fcd32fe65f84e909ce28725efc07f1d7d1e6680686011f8d1c86074847c8c67139c1c38e67201d18161838bde889b062c2268e4d21cd15fe31486330afd140e2e684ff8b962982234c6490a021a72201c63b0b8a477a1f8c63b21ad0be63a0817b05f2187c81942fda15e1c72099d2cb0f9d01460cd8639027236e439087010dfa0dac88b83f1215a46f43cc90b50cce014409990db0a5a186430d86050786033c28184ff09a60be417e8071080611a2906c0192419360e1888d82a4a3144c92851c7a38e47f2742c3171d09094e1298311063e2722008c405002110de247876c802310dc00852cda43606dc29b46d18ad61b42896c19522594b2e3b88b909cdb139473652c989ca1c0a963c4e309d6290a962c29904914b0e0ce8e6aa53b0c348fe52898342460a7bbc19d23053d4e9448f530c023dda944c6070bfe3d6a70acad10b8a2b5263fce1518fd48b60d0819913cd26065fa85bf17f925fe4bf89890b7e26424bfc5c50b7a261a47fc8ff18fe29040cc897e929f26044a7819d1201488e314862f0c6a482a8bcc31f2181413e2e4904e9cef172c73b444981ce112289ec1a12285162e2c5913c9ceb192c73a51418b7a488a5ccc4dd173130462e28c10a18703a4954423b8d4a08ea11fc23f218505368a0814c9c0b1a84702515182c64a22662c06b19894456247922c883f037420f40c3804a030a71ec63d1c79431e15491789c0316fc700509b860a426a7d9c5bd1f65428e35091149dab192c85144a389ce128a5cdc4f11735103e271840e99430a9c76a4c9d993a141465040d981b21bc20afc0d902bd3cb602490c69d2b13c429e86890851374e27781078d4214ca080c107020236da1ecc6a325390f5e1ec83d71b4525361b6915091ff23fc0cd81a1140523fe47f894c8f27138c1c38f2c88ff11fc86d47359d2a1e443c9879d222e374c39a5143a306450c3894d798a823ea42c18d79201d4b0628291a4a57f0c3439152bd8a0a3662097c111025d106e20d86daa37304448dc46c78d8e409a910c1d124414aee28091a4a57313dc36e52b78c8a138485a87cf256b1dc43c652b38bba0f6a958c597188549be0c2926ea3730c7c14f91b89b3306746cc52778b8e49da957c1f903c11c8e14f8b6282771a94279813b0e45418626f813920c11ec63d88662a55b06648c14e7789ce39da38cc63d0e3108ee279823a8fbf0c242e48278889311243ef5077860e09e281bd0370ed90e0e31d85870a82172c83b8382a55706648139143230536666ee8d991cd53a8e0888ebc9ad3486c23c85329acf16f480f4d659aca359c2f38d689acb17642ef8d64906720cc75152a9889211f2953c2d902454a962a582129c4b17142ec8e251ac54a8e28786088f7b177c3de51d580de475281bc533206e14da0ecc2d505ae09dc0ec52a182223c5a94fc2df0db14a76171929a8e1b04e41818199061a36e438691fca5370acc3148672a53318b4253868ea52f15048075111891e12b4706c04b0ab904c614f87c680a30144027813090f70c4445e87131c1a1f64291887a9d2b) (ReplayFast.packedGroup 6 0xe7a59cc31f152927ae68785011a3126fe4f589bf06062ce24f5c309060227aa500cb4d137e0c145004b4d860e0c245a65143932e0c2452c4e838052007c0864b21856604148b94b1f96420c1417f8b1e96432e1c1808b209b533a0c56784e5133d33e6159801b24b129067998a409993284c6d44c03a48e300c67c4bd995a613ac4d549a9999226a21cfc6450c8e2f621c0c381073d44b63308132a14b174435d4ccb9996286c26e8a38999713ac26f8ccaa13b13ac45e50378a261afa5e0c4eb09be2f0260ac2b102752cf660a82ff060a2cf260acb5106023052816c4db15f93f7e4d6830914e13f6627484e7143538fe14f8e3e9f1b2c1454d89ab05f22bea78bc30306022652779c6611a053a2e17f8305166d3a1e10588949ca303c40c74e43a2c6043270ac30505fe296a6f6d1cf0a7a11cc4374dc180063e340a64da9959613ac4d04da1860a0c0454640e581ca0a522cac0af017a11ea2c6c58d0cc237022c6c5950b1914ee29d92a89993137c2758cc89a37123c9284c27984e000a65ac4bd032243124bec44b0855158e1388199033a25f20c4c1890ac506f605880bb037932ce09282d496972d2c1808c0e995b0c1c96447e3a14e1f8a4d9c5cb236912ce4d984b306060c245944cab8056007c0f544c38986372a653ce8b1a5932966ca82d0994742440014c9f85420b748ee894505a532768e482d6943f137450f4c9b815a42924f1c30713c5309e017814c86d3346c1b44719872200f41ed427384e64a92061c01f0185153e0858c2689670c1c4d9442da22a0e6421b4243888a4a52028c6610f5e014433083a91a05014633087af00a2163c54e80510b1e10b42a7871915c613bc57886a50cba18e4150824305ba47744d68c9706062bf42438507096604e483089451bda172c82d8e148e3301442c78a9d00a2163c5788483085a153c12189ad06061c6464cc5bf1631153e028858f15e22acc48f854f15c62a7408492ab1359153e028858f15662bc43208a9d0b1e409c3e7877115fa0bfc26d854f0e35325e079814a9853141c6d0442d80a2163c6148b0715e2247c0cd84e5085a2bf2614c0510b1e2c1c4d68af1256e1d360848ae2899f1d3457e433d953a110453840518cc21ebc3308d0307520cf46908051149634ec26f84870a0e409c3e7817b099e04e46294c27820600b25ddc4830e310cf657580510c72269c57b84df090e141c54c813906060cf23d2c4df18c50cf683085fb067912ce283848705a60b5c185810f09650d7627484db1469014633087af161e01445dd824383661a9432e82a105ba47741ae836101fe0ca409282d7128a090c3d24bbb955a2eec54c4c258eca2c325ddc2ff06222eea028cb010cc21ebc3308d03075230940288d2102124adc6804c2580a204243208add09c22bdc2808b910d331dc434c4bbb8e261f641ea902d0c020cfa028cb01134e2eec62984e51312014469d4bbb934e139431c8bbb1532477c3e78712984703c416b4c21a18e463260fc329017d30760ce842c9807491c2748a3c977716f45864bb7860e48625c4ce351d0d28362499222941712dc8014a09a346306a4eec5d924ed272e32084f303661a944e58c1b04fe183422b853c93970c2c5dc42f986060c7c709850102720be43f849398ab244b48d446bf891e13bc81b45ed861239fa220c3011cfd067e64e85010a0e327a052c64724c614c4806914302e211042f6819f0efe0292260c09309f2059a203c1110a0e1afa099cac91a06101c6018a8f02660c7c49c84c1141a199c3e7874123fa04e465244c18b8a1302408c13909be2042260c6470cc61cbc70186650f9e1d048fe84c1194524e65db8cac880f300c0998bbb259e101a0d5c20b2519050635390448267300c4e58133060628345048e51141504ce60181ab139604cc0a089390cce1f5c19d89dd184e308c33e8c1f0c8e1a946108c1d025e06545c44c21984a10da60fcc2121b6140460f4c2586fe1f146124c1b8d4a4822601c1090265272e099810913952efe18f829f0c8240348128e430f9e1f343ec853102e21d0439b83d50882489415f921d01a236a2505c31f1c06282a5dec5d923552ede18f8e0319552e266e78c2493972e2418189ca8267340c099413b83661c3c09d823a826704cc65a8bbf1852329c18f8bbd176e1fc25dec64d0eca32ca5dbd2cb193504ce33387cf02662edc18f877118362e4460f4bb9a2da1cba099c6670f9e2edc55e86470cce1f34814813319321d9464b41338266199a5dbc771176e2e445dc4407977a101c2e29184973f38645cf8e19063e300a777cf171d5a04b47b24e3f841638fa751c1dd03e926e631d89b880ff01fc7514e3f87ca121c09c8e3f09a5378622892949aeb35d426947b982721ee26c9c48f21fd32c631a876c88171a3412844079396137c5dc41419bc205046014181830204a2202c0b1017606da1ffc407081610141ff8eee88173f642058ef0880f3bcc7ef84071fb5026604c853c995f13f485b4ca9a41e3d5264ac30d0342364c3914b4789b242724f9c5a31103340c7f341aba5a630a2076c0b3017202ec0c4818301da06ac2118b328d8f0244127442d89fa1b1a12dccb5192a32bc96b8ca882ab16fc2e28cb082830bfc18189f281db02ec90181aa800f0a7c94e830d110210b41a080ed02aa0504003825a8ef3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd9e32389111bd6243a1b1c21f11fa191c33187cf0f3a369c0f1866105ca0424159829d201a16fc32386630f9e448400b8703167a17a41b140178c8e198c3e7879d1ac618e42a187c706ce369c01c91210e161f3439b849d18724afc00b48fd955a087c32386630f9e1e746d381e30cc20b9408482b3053a198c3e7879d1ac60dfc6d381e30a8616fc89087cd18fe2a9454689ff093a23f251ec4810ed90c3633082e5061a06ec8558f5e861b087c3238c95061a25fc0848a3c83e307c44c44a3d922e244451e892585fe2422186c10906190d8e17f8c691bd630c2186cc950cc2087c32386630f9e44843ce87cd05ca338c5be830d1c2a150c6d38d630e164b1c0f1803909ae448c5c2829d1642249424e8363095e005c5494ce38c8e338c58081a11a822a62671c6630f9e44842df85e919721c0c17f8a931bd62a4264ac21f0c8e198c3e79121155a2aac0848aa518fe2a3427085e911fb110452e46f392123a1c4824643860e1bca186c21f0c8e198c3e787410c8623f41868a98963f368c7718164924b40943e687370f9e1d0432385bf163e4b1c24e89251b6a2a4a63fcaa51bd62a8a5c7c20b0bce377a5acc5bd0bb2359c7018b591ce2182244acf8b149108366288deb185d03be5c78c50802f40943e687370f9e1d043238639053e460444a820d026247e40778016861b3a1c1868d8516e924ee1d0917291fb24a46da893a8bd316fc2f4470982220c722f4cce70a861f142c4c1e306fe27fa18ed1f51e49029e33187d5061e15142eb856900a61b04791858901aa1c242de85e90f9a1cdc67380a711fa0c7439149c7860e0bfc4e34c7b8b8649022f4c5450bd2159a502c3071c8125ee50281a1148523ee47d897b1bd231ea39ac2ff1929028e2c98734801b028c00647098b7a1c220b8c0d302e131e668d9036980f152c89a4b438b8a3b2a598c68723312cbe0368c788de318e437841f384a207cc12743658b8a0d92040c031010106c617f81b0947b138433245eb8542496a0d3c1f70bd502862de8e26801b028400640cd819a36ba0b8c171034d26064c085c50b7a2fca4ffd2d1229a451247fc8ff0b7e23ec4bd8de918fd23ee4ff88fb034228f24f6cb2f06120c044f64b2f96760c0c4e049e39b8a278c5984937926e2d0c1808c06926f0c1417f8b2e91df24dc18382ff11dd23c6478830912452e3e17f867f0cfa087c625916d127a1fac3a581a11c6630ba5a2cb870606272249bc8f1060624da598cdc518112c7e5c786630f9a1cdc3e78b1f096619fc2a1810916622d141808c07256a30225a2c639124a2d148ad8b28966312cc5c781090cc61f3439b87cf163e19fc18282ff124a4ad45984b41860a0bfc59d49f599c627d41848b4099c70c1418389b6971f19143238ce305fe2e3a8d5d02b1bd61e5a8b6cc3705fe319a815d02b180a0c0c4fa515fa2be304c1818a0298d330e417f8c68a2bf0c1c17f89eca0570c1c17f89de9f17087c50c8deb14453cce2e8809100960944219827f20553c5e0cc8e6a9e0340047e2860320093bce8a883609d2b199c5de87d49a3334643b64e79891e445408190fe893b18e42a187c5093a09826a9cb771aa62fb48ac8c4c9cdf17647004cfba2f643fa245c9d109be2f820e2c29f0262122c0e24b5f9cf233ea492cb43165e2d7c95f892499f73e2c67d4ccf863e1c8a630c5d90f761fc48af860a86f70dec6304a419e6629042758cce9a330e2c2a74c99895a303e248854e96c32d845e84b5b920a0c044844b3793420c2453149879e2e26641848a5a8f33064c91e45ff8bfe1e62079c1b309e603cc0b34949944a0c1c634421f92923464320821f123e2cdc0848986966f26b41818a9c930f2b8c85a87cd0eee261c7808af0930f198477983a90f5d25262c78a9900a2163c54186610f5e3bcc48c83a924c62baa38bca1b06122d6a2c2c58513d20c2459b458586020c0c4de44c3898627a41838c0e8a8f39bc31b44c385fe0c0c4ff421f843e32642c780511505087e10f8c990b1e45b458084d915ed12262ec8e7485872c0427289a6843f130c64c82c302123bcc2c78581043d0b0e64c86391de6130c8d582b70f9e163c2c283a9204e2baa10fce9522c507c64c390531291071639b811116c60b0c0e2826303e21c5c10f854709120982261c4c31932163c8b68add0b1e138458044c39932130c8b6500d8bb24032261c58f1de62b7458684e909ce269c568846f0bb240342618aaca2db191c64c858f24862c325b0cd0916c2456461c4c99993204248b651fd91ca1c2c470516d95c619843d78ef322da0ea4578516d923e346481287cd0eee3c063238483022212d264cc91f135a45b464c8b190cc21ebc77985810c720ea457890270f9e492456a8e9588de3a5264ccd190c8e3bcc58384e5204a1c0c3eb8cd919320cec35a8f0121b546ae27785bb19b211bc1c78cb6945f27bc9318a2ea0c3121c2839060a2db19044d68ae309d21c0c64c8b0ea12b42545314e95871e0f6c84791cf1d2932de84784289427298c2588aa4941f284c50784eb09be32da7eccfd9133e13744d14fd989d6137c5664a1f943e288c2738a18943f13a42758cba941f19fc5098a1f141d2d367ec8b4ca2c7269c2758ad09d170c0c4084d1980a22a22687c19b0a592d3665e84eb14492d2e7258ca68c873a2c5a5439f8c86) (ReplayFast.packedGroup 6 0x2412634cf7b1d7204b47924c2ba00640041e18eb098170b8c9258c0a873b43741ce835e9827012c7214c0380962cf6741839a95df012c1cd47a194d629bc4ca87a114c526361d88b3d21090b3e1678fc68a773a7c7cf83bf1f41127e7c68a86873f3f5478982bb1f3504be6bb812e863b0e7c332412f893e0cdc29d83d923ba304c6018eb9131a24745438aef063a04b40974c038a760f642d1453b893e300c82e853b1827087c58d4c038b460b8c35189cc97f30ffc5694bc189d238da5a2c30320c110ce21982888e7f1cfc87b835a893f35dc24f4961a0063ae41df921f201514ee1588fe6893f127c114853b072a03142788691883a2d1229dc691043e2f048018eb90a7644b41df900b1d061aaa29dc2dd17f1127e348821f178214ec8ee912d0c82145c33187cf0ee20dfc3e28c0323ea127c4b08f24977f0efc355900a8a771a445e0821f0a763d140268517225914ee3488bc1043e2fe416e912d0ab6145e75c9003077e402c2d9853b177e145c8b74bf997821a4410f8fe68a8f0ab42a34bc19e0e1a422fac0af0be92efe4fd85b321f211f22fac0b9037115fe4c38664875715fc1d585f497770a8432e82d306520a8432e8c9c97631b9483e9294974f09ec8f04b87958e2aec73e8ac09693111c29b4b458e6611449304b4185ba06ba59ec4510e65281624884ac8ebf1d7c50283c3077a3a92502ceab077e3f724c9cd230a0e34f24b3cd2b0a0e351247ec5d9254517fe2ff90131f9a180c8054709a1ca281236ac5490a96153a348c69111fa2b2434888fd12ce264c16e8dbd0b461c248fa86d49327259c34888fd13252886545811115e51b566de86d51e4a2cf40888a20967b27643d08bf6947b2b5c1f28afe944328c43d08d228dab240c4b7898b09d21b52384c96919da1c245e949939b7a455a4b3c691163a23f6171906905c61a944e647a189d20e147338d6c8d231a441718b1d15ca2bcc58489af0b7a17643d08bba8d2323f44b3869114420d642ec8fe904de47a44c94a21a4de264e69a8fe48d2317643488fe891fb259c6ab899314ae34ac68588fd17c5259e3518673253619544b34a1392de347c0cd8a30941f13a426d8a3a940b3474283927293f702f48db451788a2145a4c6cab1131a27ea501c0e708f5273e159804920bd263658d82e30d46086c95889cf219a47d42f78f111fd2177c4c68bf9022234924fdcab113022c6a4efccb10565273e4c886a305c6433410d91f517fa44dc69349cd8ce619542ce49c7a10a38aa3afcfe31d4e0f047ed443f93560c0c54d42f58c7a0a1c17a8385087e18743af498185c61a8c33986550b3a41a24b3c049021a00a41da48fd8ee21e447a048e389de47cc1e486dc8c67160c2a0863291bf33d426f8a24907720ec27584dd13c920ee61584df13bd1f1e4d184db13411ec63ce91211ac6418c86c435d86ba33c426f8a208e97269426f8af48de742bc66f8da302ca074471d91ca8d6f2f044e684dd139d17a64e38b448b1301dc03988e2893b01dc039824e86c713a41b1437b8a861f142c48da686cf19ec5074315815e084a089c31502260b021b1c4db13f50d0e2a1879d0f8e369c14e822e84c331ac1bd41c58a8610fc811826083630c1c18288ec81df0dfc51e4007800e2a1c003891d000e03bc0d8821f0c8e198c3ec83d51e2e26aa0d8c0ef000e304c642821f0c8e198c3e78a030c7232342e28ed318e903be00381b101de2d0410f86470cc61f641ea81c4861b2b4c8d08afa838b29bc58c8a9b05023e92077c007036203bc0e241f1961a171458c41c5843e191c33187cd20522c646d68bbf153503be00381b1043e191c3318109038a2c340038ae10126174417f867f0cfa1f5c19d87cf043e1d2c6b5837f225a070407741c5800e0424586821f000e191c33187cf15c239dc56941b19562001e0d88007043e07140038a76838b2a2452c82811acd06c610f81c50362001c4e38981230a265c26f8a7e838b06c4003821f0c7227245d886670b7a1f3c5c38ed3174d06c610f80070cce1f3c890879d150616fc2a18df31ac6078c1bf810913fe29f43198a7a832f45cc15940a783362d22052c19912f500e60cb8342802f04445324007800e029410f86470cc61f3481481f1155a40345028a4a800f029410f86470cc61f3c3ce866105ca16fc6d381e3000e005c48588ef258e135c01c8367014e1bca01cc967176e240200bc007043e191c33187cf0f3a369c0f185bf014a0c3433082e50072005c0d8924309ae191c33187d907aa1f3c66480a7038a06645db8a12838b26647438994802f191c33187cf0f3a369c0f185bf20424b1c96a80168073001c10f86470cc61f3c2df80a5007106c625991ab09e2029e79986b68073266c54687b11549001e10f86470b7e02941868521093600e448580a711de490c32386630fb20f543e7874111d624248e984df000d029e32386630fb20f543e787410c72240418391d3127e4b1c769800680730c3410f81b1201a191c33187cf0f3a358c1bf84370c8e198c3e7879d1ac6369c01c91210e16150c3e6863910762a9c54680a7038906c610f80a5156626b40d88a9c814b087c32386630f9a40a41b181f111fa4034084836311fa0c34290821f0c8e198c3e7912123fa340446f80a518a50d8e47e821f0c8e198c3e7912102120d8c1b385e90de5)) (q (ReplayFast.packedGroup 6 0xb8c19b8d03052a02e4076434b83960eca0bccb4102f20e54349836d0a9d05e606c82e305ba145c3f0809c82a328f458d40f58cb6423204ec2b1013903366818136814711d402bc39500ad027605182e30b46340c09b86a5013a40e406282dd002e033494980f521da04cc0fa82270f4103d62788d030b461a9419b835f0a6e14f48e68513084603b689c80ec819b0ab43528b4105ba005c08186bf222a10dc6c98511071a0eca04ec2e30b46028c35282dd019a4a4c1ca809d036a04cc3ed8360813b0e5419b835f073a473425b809c819b028c00b91150aba10da04ec407019a010c110809c81470b8c16e833702f20d2c1aa85a31a06028c75c8fcd1f2e00cc0998fb903ae0d3488980f10b66043402580f481470b8c0bc835506961a0c15680a316820b7400b81030216364c0a8838d1a06168c1d980bd0176080c091834c83fb16fc2de8b0e82f305e40258b3d02f2012c15680a31682005c081838d03fa0d24842836f1b260eca0fec0a302f20e34081801700960b8c1568b41066e0d7c8e685a31a0604dc35d8d93084e0ecc05d814701d905e617182dd02f2271c2d1851682f30b8c0a882dd06be47342d18d030266400c7bd8eb91e4a04b45e041518146005c247873c826b04d422f846515a904d65838461159d028e25f8151210a155c8a882dd026a0d24171833709964a4c1cb81fd096e3ac477d909720023fbc78d8fc51f3e013c035826302f20aec8ec8a7914f62a0454580a31505132e25f8151210a155c0858103002e0ab45a082e30996167c2ae82e305ba145e1b081328997364c3439110897f0b8c16e80170d1611d488883970b46015e1b0805688a73dc4759812d1e3905461af91cd05ba0cdc0a89293072e07f42298043013a088425b80cd9e363ac47cf8fc5019a3db2229c397239a0cdc25b84079e363ac47cf8fc51eda425c066cf9504ae04b4066415186be0b740a890fb250d05460858103002e123c1af91cd055a2d041718337029a43fc2d085ef08ea1f9407685ff0b1a2c72076ceb91e4a3dec77f8f4b025a054200bcd6f002d01ee0c880ec802f260400b804b00f604242ad43bd82120e5212dc505157d060e94a8bb1017a08140f040178b46005c1b0825b0265005e03d80170d4a1a24345818284b70b74440418388ea07342228431011611f202bd12d04b5005e03d8109066e005c0d9813b05ba168c6818eb920063dec01a8056802f168c00b83610266060c8ee4017802e060e2d1807b077a08a427c905b1a0632ac203813303060efe16e89451775005e2d983bd00f608a482284230b4613e482d91dd025211143908d03002d0ef603d81090b46340c505425b88ea096a1b0cc2b06c20ef41df8eb886c33adc1e0900a80f735bc03d41fd873a17d40fe412f9442248203dc12f00f60b741718132825f01ec158812e869b3fe493384be825f04bc03d82dd06c2009c09382e30a2e12ac1a68453083e1a4c681841d026e1b6c12880179dfe3f347cb8f250462005a229c34d025e01ec1b0802b0a2e12ac25482dd004e049c15182e3039a451c229898d076208a421a857d1a063e5c75c8f25200e404c7bd84cb1f45145e1b0802b00f60b8c1a68d03080f400c5df8eb887ff314c4c48bf524c634821c9c39308e90d86097810b025e01ec5a0810306c20db4016430d887e0c321b0c07b05c60b74099807b025e2d04607873d00f604bc5a08360876b26b431c8afd1da62a721b0cc0f06c10eae18f829f080d0d8603d82e3025e1db423a80f4869b01ec06cc2e30b4501ee6b7834d23ba04bc03d885d05660d8406c84ef0c5e1bec151854f071a174a1b0c0d9025e277c1a6c07b025e03641a6804d09de40f40f582af0952075482b908b1a0604dc34886fa869b04bc06c807b0eda124431386310d4a19cc1a685a30e7e40741da434d8eda189c318862d055e042c02d8c20848b3b044968b73164e2cfc5bc8b690f72271207ac5a31a0630ac75c83bf201503664c080d9176a27ca03dc07b01ea1674605859881b3168406c40f5825e01ec08582b30c5e03d435284ef2072091207ac12f00f6042c15980f50d1a1744122c635095a48348bd40f585660a8c314862f0c6a467407a824b1c7a482c2fa835881eb0acc151810b00e6153c31791dd051a0a3c86e8d3101ea0eac3bc85a280f7091403d859d21161662122c07b0b3a03668a380d8830717bc8e2901281b341746ad8961033e1454808407b839a09140f4807b01b217442ae40d983ce04bc0c186a50eea0d841ad921300e603641c6854e830704bc0f481e70aba12ac1c688750a9d01ee12281e903ce04bc03d86850d121a347e4836103060d3408182af0eda189c5d8434d83d2079c0dc80ab23d501ee097807b0eea18b43b6407b848a07a40f3812f069a01ec0398493095a1cf43458ef280f72ed42d18d0303d2079c0f18c6b049a01dc24984ad00f60c2c5fc875f170d0d36097847509ea44fc8f5424583d2079c0978245051e454c60c8c431a0604dc3ba834d07d609140f484ab085e15721a6c12f1886340c09b915318d611d463a91f518fe49a41ff834d0a5e145c5d74c7f9a0614544b58fea98eb04bc150865d02062ec2635c4f5086130662d18bb58d4640ca5d7cbb518322ebc649850719212f0648883851231015e8fa8f25025a015c48989111782248200bca59002e) (ReplayFast.packedGroup 6 0xd9c17c80f3820603cc18e836796ba1bc465f80a304f21dcc1b3457f92d233b46678bd286cf26bc5798be315c90c7607982f8857f2d5c4c38da90e0507b617281e1865a1b3c7e940f381e6240a04ec98b013a293451d89d91462287431d831f1ca9027688c809d0c760a2c39b81e117ba41845f441e1853e0c7c40888810581027604e8bf71a7a264c309831f0272471a079c0f32246042c6db8011063a261c5ab8641117a1adc8b1883b19960a7c2c786630f9e1f343a0873705ee0afc10381ed03c215446d4431d930e2d5c45e86b7063e20ea097c12f1e1d0be65ab8641043e33242bf42459462310417c8bdc81e70d9c5ab8da90f5e091407991851205091618e824486cf3a6c0938a3d0b361ebc49487af0c820d9a51ed1230d4a042c2778a0f09de166c3d78137225d1eae07f82a103ce45dc3d581a52289289e1b886e683fb01cc51341f183fa07c2113c077044d289e6bd91c0844f0ccc0398226862b0c549434a0d941a18da510c07700e602ac05a92c4941f15746b74227844e4702506c1e10925282e0a28045049927ce2ca86d28423464410849ef923e118c48749df860e39b24e3ccdb1a7a0f946af46e783a61b9a4ddcceb02222f423c9ca93152e1e4c548493f8efe34e223fcc4d13de11fc49f48778c8e0a7c43b49b799ba172c6ac498d88c6343a4c5c98b1476137450e498b89d6137c6664989989a0c0c521420fa526083a4c1c5c90b8a29aa473c20b11cd14965ee8be313b1083610f820d186d08061008dc90a4926061468351206214f24bcc5cb197925462e585c5178d252e15981e70a9d24ae1618bab17d627445f08c1d17ad0d9e1b38b570afd1e063c08d3d18aa04e452647c78f8e137c2748ad8925304bc56b8a7317be26ba2aed1cf0aba017a481c0a314e62bfc4d784df15fe2c6c4d78af315162a7c71f8ad6863b087c4c3831c8f73042c6c942f58b220bd2349c7b9140e0c0c60b458d8b1a1a4a478c28116cd174e2e485d291bf35fc2df8df491033454088897888630df42184875949a13946a54803a02e09e23f2c45125651f8605580628e4313bc3908fce8fb70dfc3b647bfa2a239a429e47b9860e0bfc4f847819a9634f4691898b0f022fda23dc02d1c6a03c425e43a587b60e9423d40578f42441c02b855684bb097c12e8f9c8f4335a405d92cc8ef3010c0864775821628342a7473f8b9a26da391c103021600b41b88c9885df478c8f382ee8e43441c2ab4135834204d22b4c5410ad11aee46f84e909b628e2349cd490b922dd2348cbcb09ce2f0a09ac199137504ce09981348cb7172c15e45f597263032230c1a12191105e20b85f50342291220dc41b08c22d4a2ffc63b2475118620d84608beb254420b8a068ba70c143df45c798aa262c5fb87231a45166604983891421132e0968f1886b30d644814475899611d22c6c5cd0b8a2dda2aec4730a79155e2da81b70a791546085839c826704cc2e289288a5f14bc18f8317180914be5c583111741145e0de8e2a8a231b9483e90d489970c041828c16897f02f47274475967e0bfc5a9445f9c3e38821e0c3c108be3582104cba5063e08246044461860e271222fc5c50b963392219d245049510965078cf709be289a210cba306220c5c5c6441d988234a45b4441b86120c1450344178336066464144078b8a44121e0c5c70b8a336a1dec55111f50e762498d18872f147c29a4359930606744a8434d8d4219ca1a5cfef1d5a0f047fc43358c7639720d8c1b111e10b3e2b1894a852b3d447b586031ec505ae0b5870883af0e9c05f41cb994a0d620bcc68b06ae059a0b6ceab1ec204b478a416b82d627ac2c18e4a82d727ac2c18ca6826b24ac099c5c90b9a2622079cfdf0b0a27b488089be81db43ec1af40d9a4160922008cd6f0021033659080cb83ce45da045c511234501ee343868500060dbc21940178b460332008c011002e01ec04540c9854233e2051ce4d100627c204eca4d1a7a31547458bf6811700444f9407b8d46086a01ac475096e04d48004033859e3a82018c16b02da04fc8878152802308a40088017006200cc062803500f5020615686b2806b1a940d984f90a7a14dc14a8513006901ee0188011006603143528c1b00f61a940d984f90a7a108c01ac0f321ce2cca019c03100220b8c16e85a300660d4c41c813303961c8401a8360806700cc0088035821204142ad403385c600c40088d030b460b7419b8fcd0562168c6818eb9029e3e5c01981331f720d840eb84451f4611f4040808b1dfd00c600883bd002200c401a835106a613cc29e853701d2015e2238478806b005c00892b905c60b742d180a28063004417182dd021200c489880d900ad00c600882dd08ea06cc27986a5183614dc0c884470669004604e83470fa202740bc80350696032c06c834706a60d4417182dd01da08842e8828f20b6340c212925f20163dec7fc8eb91dfe3e8c80380c902de013c0188263002103b604e8179006a2d0407680168697106420b40ed855a012c6018103071a364c1a540cb883a106a01ac17901b202741a9835105c60b7407690391a06400c7bd8eb90196013c01a851706a23dec1a38ff902de0a3c11083fd23ca0a5486184351dfe385c80942958846108436d40ed813a0b74076911d222503b606c82e305ba145c04e80e91dd2027406c80e906a2))) (q (q (ReplayFast.packedGroup 6 0x135c008846f17ca0c7c39784fb0e6513fe32085d90445130e33387cf0e82266426189ab22b2265a261c9c1136222cc4e1429d8cce1f3c3a0829d09be39fc8c285bf167510763a584e51d250c7618e84d909be290a18ecd3309ca28e2186c41d0a4a08d40f184c30cfa1074186863b0c82199c81f87cf0a860c72261c23503c60c3466c91ed046a078c6fc8a40883b087c11a81e30b960c3432086670e4e1f5c2a1833b148226ac45c8c4b127a263462c439d8a0a28a2186c4c30a4a001c00884c3046a18e420e81e703d23364186839d10fe22dc40a8e8b11210c36261823503c63364320903f0c3a150c65d830d1431107611a841d09de078c5ab86670f9e1e7422c837f0eda18b4897441d898618e4333911709fe19fc20e871689ff08d40f18b57199247b2261c007043e130c32380110b9608d40f186390e4e198c2a187cf0f3a11641bf838717b247b44f681e703d213fc21b839d119223444128b45113513fe5118303186d130e00885cb046a078c35b91ed2286079c0f485cb0c82199c39387cf0a861e744428459073a0e1c5e7423589fe022c11a84c289ff08d48b1808b000e014466c9184846b08d42bf808b205508d62bf84ff0c2619f4028808b13c6467c32287cf0faa4484360915f0a861f1411a90208c2715fc27f805101161a44309848f060e0bfc477915f0c82199c3e287d70fb60cec4f3922d0eb23b62348c691011613fc2bf810b091e197c02884b322be199c3e7879d1ac60dfc36e868d0d0e10cc0ee82a5854a07ca348c6af0afe13fc028808b0cce1f3c3ea86911cee1b0463289dd12911abe27f857f00a2022c309843706fe45748af46138afe13fc028808b0c251a463928c668c271c943cb460d8c8a37aa2e3c38708b915fe2bf899f09fe15fc045805115462a446c18199121d15fe2bf84dd09d6268a2bfc4ff0b96158e02891848a4b163c56a44ff8116001a153c54b054d10fe248922288231a0c34385150a7a11bc221800308da1aba111c5c304450fb62478cb4876b18ec89543438b8a317a186c4e90d850ba626f8d7485830bfc43d420d866e158a079c64b258103b68d98166813b1bdc599408b843e03cc0458109013a03b433387cf0f3a358c2a18cd90f9a40a43ea86c12242190465c918508224a343b2823505d22a42076c0f30116027408481c4813b00440848cd90cce1f3c3ce91dd013a1a940d980ed1ac6373c4ae820d058248fc5e38c3124c6330a160cc3917a226ec18f8876841b1c3c8988bb9047611b41858513141103b60848cd90c82272c6848deb19c1022e0798cd90cce1f3c89087d523ba027404582c1041a2ef480f928d0d1209fc10380ec841b33640458a41087e4612076c249250e454407641c5960a2b4c3f58ae0811733648ee8641013a1a94186827f041a13bc04581c50c1a115c7e782e78a7a114403e41c58d4a13bc33387cf02f61e743e686410c72332c1f691850afe071430f834306a214dc27d872f05ce31245cc8c3e81171a9463c86bf10ba022a106c27f19b2199c3e7864109fe407c106430d8d4a336433387cf2242445c04e86390a4a13bc3df8249040e0c3466c83b48aff2ff44c88c5924c6349a292c6a519b2199c3e7911709fe149412582490d1a1efa292ccd9224218e4103830da51a0c32106ca1f112a100c10644ff8cce1f3c3ce8639169a0fb427f88b918b248fc61c44ff94a648fc51244118c822b8c6f58ad48583199c3e690290f9e18e46689185131210448ef89d7058228e2208cc490a0211fa204c64118921dfc61c43ed9436477c61842358bb21022079c21f23ba2b4407986670f9a40a43ea86c115320fb458789dd04690fb65f58d471166352211acd4717e631441608d3881e72b4466c80f3021208d454c88b913a222cc5244235949622e462940f399b203cc4e5857f17e903ce66c80f3046a274452588b313d108d645c8a9881e7190449f8cfe813b477404e409b9b0e026c900409d843e149404e82351972190407985c706021e4a11ac09d197229ac079830115310276330885d046a042404e423596ae13fc2e38613046a272c56a42358c26199c3e7879d16ae0fb411a86c508b10fb62738690846b184c33387cf07da2d5c079823508221b161c3869193962b8a208c41108ae44c2309c6670f9e190466480f30bda2cdc6f5899e8b8f29843928a6289ff29ac5ab885d09fe171c348857f97720c7c2bf45c790ba2d5c27f9185060215fe4e58c528a4b217408484ff8cc2027220ec99f0fbe29821e9c27b06bd063e6ca818f0a6d0d9e5a4853c863b290450c91df185d0a9602182a4862b02f487142a7854e4aba17cc3d30a650b0618f8e1281c3038412842bf831602fa152c31508650a7653f8afb14ce456454a412f94fa298c549915915c1027604e8007130e04bc5ab88bc825f004433d84d71992458c36e837f07521f9c4d440f38c82199c33287cf05f239fc27f409d857e027407980a30de22d7465f82b9064a04bc14e80a30de22d7465f82b9064a0af436291190afe149418f82c10b8e257c7d4841c825f27c461d8be31881027615f80f3054618d409780111a322d74051809d0c761e0204eccd305720cec04e89f1128231047a08c4e825f0afc07982a517660cb409382e5025d0be653585cf15a10afe17c80f3000e004431a82a31a32190415f40f381e6) (ReplayFast.packedGroup 6 0x2e1494881828387195427982431bc214ca0cfc58100221c14008819f1072297c0e18457173e2b1c84d8aa0838713cc1738532833f042439b4033856200440fe803280af0a4c36980e90ee500ce6b782b1055a004417287270caa00cc337868b0d42015c36a87230c6e00ac2548175033d015e158872700220b9432a866f0d4235bc1568e830d66015c0bac6ab06c1015e0dd8d6f23ea1e4c6348ac121563d32019c01105ca1c9c8fa82b1055a195433684990206042c6db863700ae1c8432a8103021636dc31b84910d561954081810b1b6e325c0088d6f0c6e303c2549299047a06ec0e184910abe00cc0e685730762283429d80bd016202ec21a832b02ea0794852820483cb095c0f29287165e13b211ec23d0ae63642390c01105ca1c9c156866d09321954081810b1b6e18dc24884a700221c84355853c8e4310141d8405780221c1494c84a70216004402b8721214a470c4978a5f173e0cb476b44998e4e0ab424c479f817a384224cce83093241fa39bc6550d661cda393c0110e4e35bc196879780060f740f741fd816a02ac03b829903f91e4e4ab88f312a624cc4a18955062e381a3c0c40912711cde4868a79157612dc0888f1a8e4f451c00882e50e6e49ec1558726817306fc05c92148e6f16746b78737077a25823b9c0bd24d91cde6b7859d0e6d1d6625b8ff28e971a8481c472f91d613a4488457f8afe2ab22c5c63b0c7a2b721dec58b24fe2c520cfc32d0a2a06ec0cf8b9f0e5e3e4c7f883bd1ff91cde0088735865a2e7c7fc8fef1f22204c756472f9ede3d3c74e88131efd1c9e397921f0e4e0d82397c5ef002247141968b9f1ff51c9e33592848e2f35ec92b4705921a2afc53c8aa1151e1cd455d4703855242a2261c62709851bde02f800921de0b4a370c59b0f5e04da36dca6b05022c3a362cf531eea3e0c3018f588a3b271c28e46c3923e2414140890a8d772eb46318c548d6f0a8432c81ff0206158436c439d8a020e72357c50121762e42348c1d30871193e3ac90b9172113fe32f84fe8c8f19641a64645a1b6295a292c1030f710f9e32e83e686af26bc1818a9e83ef18ec4d940b7854202dc32c81f70436123c33a86830d1618dc36886dc83ef008c0fb865906ad07fe150852503fe079c36c46138c262b6c26d8af48c27136472f45ed9c4a499405041f78542196435181f70022086c2cb81fe8bc319243258aec8b8f141432587ad0e0a46a22bfcaa5070a2a82292c2a10a5a14922b0d18d21e643c416a80b9024914b615086d9020a03fc02d918c8a4b4a4c0ffc1ff2312308c8c641ff85aa0b4c0ff91c88a1f17142e68a708a17478c56f4509921e0e1c488444f8b06113a27fc2a91f4d0df61be83f4898f2de4496819b1389130e31886351841127e5a785c6888318ec2e2844088ff143c82742f58b8a0bd2227c5df13c1110632785df0a0a1c5221cc1dd0865102647584df12290f9e73180f123190f866738a36849b01dc039824c87af18bc41c435785420084059925519650b5e32f82a10566079c74189cf1dda43cc16b434f83f2463219ed19524560b4a18ec019004a0e6c89f430d8c6a0a120e2c4a508b215042e289b6825f001c063c21f00aa031c0458c1500aa0424063808b03c6199c3e7879d1b4e0712063c055025e199c3eb833b0f9e1e741b28109018e0c340ca831d06ae42bc66f81e303ce07a403b8da722ee00a458f845716be14b4582431d812620e490987d0861b024c27c801102ce01d418e8683061a0e84066431d907246cc3e840c78022024c2e8822109f20eec19b814f063a0f5c114833d0d1e0d54370834f1dea3aa47dd80c71fa50d9604985d100221a9481c81b31662070219ec229012608840a7830d23ea3aa477a9269098d0c76747830d1fcd04be02a8011025e096635281b3173508ae2388e7a825f015408486670f9e1d040978b611aa6138419e412f96fa199c3e7874107fa00441dd8337025e1f3c12c831d088208ac54d431d89c2136c1f08b0484b31f3481487d50d8229bc416882b16b1031e12c80c6823748bc08d844f02c90c362e884f90db60ac4857429d8d120d7a02ac055000d071e172894a80ab087c02a40d5871e071a043c46f09e20e3c7e7876d0a7a48c4876842a80ab0c3402a8641010e1f141bf801101aa071c35a86670f9e1f542e88bbd0b7e18ec14e831d0e12477c23f429d93ae28bc48041c78d4a40ec3b640d5861a015404386670faa17445de80d50cce1f3c2df863b0d76477c20440d5861a015404386670faa17445de89ac810f0c3402a89ab093e004433387cf0c821a9481c903b010e438406a81390efe30da06acd43188e33cc274840280ab199c3e690290f9e0c341fe863b16fa130c00883bb053a13fc0e38a710bb201547698da5166901563cf86670faa1b042ec8609087219043e690290eca05f480f825901aa1f3c890870b0f8a18ec1f0836509ca01548ef88690bc1071e33387cf0f3a13fc6d38543053a00442618b7d0f9a40a43ea86c12242190431d85251da6142453885d90f3e407c8a086090a16035443481c707cd1496186852107762df41fe8a7107c319043e286670faa1b043e791210bb21e7c80f860906ca035421c83e10ac113fe537829d8986199c3e7879d0bda137c14e85431b4e13fc57e429d8986199c3e785ed09be0c24186829d146e)) (q (ReplayFast.packedGroup 6 0x2bc431e84db020e2c746a08a9c820f13cc18b82b50d4247cc8518107243606f492e813d088a1d6c2dd926d0b4e29c22e0cafd096a2bc44d68e6b0ea21dc42e08b9115c5170619b82b50d7e1a8417045179b32131608489ac896b2a74217d183217a4afa170c007163909c618b864d09362c1c30981a102ea1e2212dcdf715e20444329825b17222bf212dc4830ede1ddc25a41fd860209c20b8c1710ce106f60de8b0711c6437c57181fd0eca38c20fed0df162a195c8508581161e0c5c3f887f90f3a0f5494b8ad509e211bc88481950f861d9458c8a710ba21ec20dec91f062e05d48608d990fee26b419d810905c22b8a0bac50115f905c616f90df23e6067a0aac5c100222a8456081bd03c62b1c12d8a791c3219340b8819f02aa47cc2c091a7158905560aa825b021224340088aa11c322b0456385c502ea10ba0b8c15502e2243412d8011154238645608ac70b8a05d424d81fd085f2afc30981a1085e15620fec5c1037a078c5638ac100222a8412d8e1923c607f4561425b958e06f40f18ac102aa1704420865902120b7c150927b15720bbc08280ff00162b0c875848104b614b43d58ab709ce127c562425b8b820b7c0aa8109157224340088aa11baa2afc55e81a10c9d06f656385c1253e096c55b81bd1582171453c864d00222a8470c8175158a176444b842f85fe2a3a12dc25b14be05542e0929f14f219340088aa11c322b0496882071cde2b1212dc5c1253e29e40088aa1060a0a041768ac4837b0554273817082eb055431e817182122ae20aac15514f205d494f85c082ab0044550899d037a2afc0ce85c10c9a0c5c2628ab904b62aec32b848f02aa05c473589df09f61d4c30a842e84b726740de8abf00222a8412d8d98898b0044550899d037a2afc0ce84e50c7a055478441bd921a00444ce8aa1157a06f453c870d151d06f683985c082eb05d40aac155158105d6008899d0f7a16040ba82b115422b1c4ce83070b8247c48458f5f15762afc2628517037a41ac325825b09ca34bc730871482eb00440ba8aa08f7b0044550899d060e078c5608ac50fd6434a2e0cac90f7a2adc0088aa1158a17043f6899d060e42723f6c7bd158a2b2410f8ac10c821f1408484b68f7b004456487bd0ba22b0409780510ca21f545638bbd15891ef652f8ac90f7a087c56385c9203e2b121bdc5bf06f51fae26f8abc8ca30144333447f8ca2177c18b847e81af0c7c1054037871e1ad42378087006e3ba487680d68ef31744857877904a11ef6563926b1541130e3cf920489273d148ee82a105ba149424981cf0985173e18485ce86432d0c3ce87bb0f3640a42e285df1bfa1ef47118dad0642182a3f3c311191d1f96620894102222e723f0d08920b112263f884888fb732842a742c5858a049a2e7c4eb0b9e09e23dcc38f0b3d1e3e59f831116a517b62ec84f90ba217b217bc5050f1d082e10582f70ff5065e08585510056079c0cb462f841618ba3d6c96f033231b23c9c65920e91dce58e89ad1baa067458347658eca43f2265ceaf09963da2138c5450bce170c105829f04e11d962ef85d916251d8e22283cd2101052622281488e6f34d40978b4a8e6b04444e447278c76171414545ed8a86024c3b184570bd9185e32883170bbe366a17bc5d90cf619fc17b89d5079e185c3fc87648e430b8c5da47178ba20502382c2b5000d18be2a1867b0cfe380430d89d4823718bc137811a8c5f42bc9108cde859f18bc31182df253e1bdc00541ff8cb20b7c10d81fe814b02944a7420d841a0b3a36dc03102d11b5e71790e68dab1a5c85b43358f5e0cd22aec3e50fd90cf672492328473136495d41d1a4560a8416e91dd03a208e419e91950cbe072a29dd1f31c0a11bc3f244ed8e2e3bba263c7cb0e11126600f822901c71ac403180b101c643ec03d439780221a9a175c2df033d0aee0f1808a84e30c7c4ea4231843e37ca101c6db1559006600c87e083873af415d8eda82e32a846cc899c802b2ad41888a9e800b35bc1e891491fea05c400280151ff2181c0288b1c82e317f47df40378d123f42002c5fd1f7e3f4c00a82b105ca00440e181950bfa0d7c0a2814f10de038c05786a5066e3e4477c8005006e1b5c1758f9d1fea05c41018ff70752326a0e1c1951fa6005417285fd06be1a240a282b104a21a947c88ef91f7e08c42638055137a066c5ba4015802a3f4a0b5c195126100560e1858102d619540a281950cde1a2c35086a322fa00540b341c382d63fe42cb8d6e82d709c46b7803d10de0e5c0e184990cae19ac64d8ff902d63fda24ccd6f072e0f443374397828a09c40ca80ff21961a2c775427184e2065424c91f310de432c05880e3072d12661e88d6e84e30654498917c841b09c4106819b18f902964bd819b014a3202217cb2d0979108e0398079085d0d3602891ec86571b7c1b042e78b8a200a143c5bf0c760fc4869828706fe078c18989fe8487138473a92b50fe108f6196800283fb19541a641e59b16021470785f6838713cc2ae419f806635bc1144183884614f20bac1991219036e5328aa705022bc201ac1f30496036c35c4033806604246b782b1055a004417287270caa00d4337868b0d422e1435992910c6e0ddc0ba8734806b00441728727006647d415882ad0cda15cc0cf81090caa1acc08280ff0022070c01a84f91072) (q (ReplayFast.packedGroup 6 0x3ee403a8f4b1fce0ad46c486e9231e04541638ff922d2097c3d482b11f2d045603a8f4b1b121bbc89380771f7204547d143d78c7615921dad14b0fa10a1e93480a0844b189c24782eb0ce5088e22b84fb1ba5028648c80a102ea0f9411184091242110411282e30d461c84159891d12360f5c29d4225814210244908441253e241c111822502ea0f9448c85c5076a18ec485891d0a860a1c15e8905079e36d448444418446089448c83b503c6434c48e4409844610240ba42238446245c26c8914844b05d448c858f1242160c48d87211216160411189170b8a02841da863b123a45d40848613056e1fc473a90531226420c483422382ea246411182250b06110432a891a844b05d411184cf12160f9448c80a1121224748ba85ed0622241431782248447246448e854307ca05d42e280a11242163c8ba86410bda08c4111890487cb05d4050890f099a2474244891707ca04241da89190b8a18ec13c83ef122214246f38e2902aa437c48d4489921e145c48e8175121613341da891903ee1fc424482df20a6241a244c3b5123205d42e2863b121e2474271827907de1334050848912260424488923f0b0247c2244c3b5123205d4487891d03ee122228bc4cd02ea028448c8df70e420424489891b1af22442266c91902ea17141da863b1242163c3339117234224521f2c4dd12290286050872f076a246431d81750b8a0f9426689170a2e0b8c6fb86a30b8e244a29dd10112090bd617a81548a2f05d426689171232171447583b50142244490c875112163ddc48444cd82ea0f9426684cf12150f9648c85c501421cbc1da83e51241133e352891905c61c8448d83d903c60d0a266c91902ea1714050872f12220ed420489210d42133432a90df02aa0e14220863b05720c943a489b8899b028439781750812248448c85c5076a18ec48d81ff220a241a220c5812141102648c85c5076a0f962c79184814323ac48c863b01420554008890b07ca164c333911702ea1714204907687cb0284008890b11d6248422083e50c8e245c85584e502aa0ed448c863b02ea17142c884650ab21b544f043e587ca2482220c2df07cb241c0508011121623ac1da89190c7605d42e283170c9a277c48b84ef0d421e02050c40901420f9449082e305be241c0ba89190b8a242c47583b50c76101c784891b21be42aa1f2c409076a246402a8051230a08be2e281748143102448c80a11242015402883e481432464220822f0b2e18d448d90e10142243a117c441045e1332220c3b5123247c484590671226245c0ba8441123513361da89190c76165c0ba82e712350f96204891900aa0a8433387cf0c820ed448c87ff0cca39fc2e58905121e10fc4a543b5876a244408488eb060624221dac3b512320f9448d858302e90f961da84cd12421c841f244cd923213162c78174876b131448c83b512421334487860d1226199c3e7879d252e0ea448d44cd96b60ed449085d1123205d474a891c876b0f9424d867d123237dc35190cd0e420b8c489890712361784241854112120c04181829f120a23ac33c83b503c614241eb82b2898b00441f2c9251215028648e84c5122605d42c183fd0a82175c266891713de02841f28914899b10dc1bf8761122913160ba8915096b137424385071822388c3f8879d02f613345a1425b85be1ada0bac15b1566041c0ba8a8882b7056c58e8df715e20b8c0838a89123e47d489b410782b62c74866815b163a0b7c0838ab304b62bc425a81090ee64a0a25acae31566041c583891f0342193c57e4271891e074c391425b820e2c1c12d89ad033a0c1c13883411c361d3a138c3111539096e0838b0702122b8c309891f03421e343b88791099d056e330827102b5041e083825a877b437c29d42c587760ef20dec305037903ee07d82c487db16f4630434d86a62602170c03d141d08de21b83ec837b172411b418f8b7a23f2089c6530225041e083907302b7063c48f410782b62acc0de810915c6247c0838a8904e2191c58e427182122b8c3b48afc837b06f412dca8902b62acc0bac175123d06f60de810915c60b7c58e902d00a2056c5598a71060a2df48c241bd85be2c74028810915c62c3c0de872515a906f658782df163a014432087130f9e1e74890837b1631056e0ad813b05ba06f458e80c7161d06f60ad82e30275056e48f89ad0d4a217c0c78df705c61c840088b15219a422c1ec8673151247d42c081e30f32189c12d9211161e2b8c2a0819721c229c42878fdf15aa10f4275815a831f2c744d6818f15c61c4c3e7879d161e01540288b1903e2369c5db81e323ba2aca0c7cb1d135a2c3c02a80510ca21f5c19d827115e23d04583818f037909c658e8b0f00aa19443e7879d00a219044d68b1903e2369c3e281e306fe477421b8ab3195a2c1a0decab303320c1c6c18a9c831f063c58e8641037a2b8c3bf8afc837b00444d6885f0d6a154456a808b19b22c3c27581e303ce031c7ef834c831f2c7457886a5135a217c00887130f9e1dc45f18ae309de042c0818551031e0a8c58780c700a20b748ee8fe7032e016c731859a82eb041c0ba8ae2820f041c0d08b07033226b42798195066e0ad417086a10a6e13ec57e8ddd25961fc20bac10703321312083c107160e09c457181750a2d041e08384fb1d0a0bfc54e41078b821d342e08afd096a) (ReplayFast.packedGroup 6 0x48c42e80ad015602cc0db802102460b94934880d00aa2022026c1c5009905463678294815b195c47190c4809b0ea4084803b009a1ad424782351e5e0f2405686570cde1a2419240ad8f5e17bc6b28151201100ee36e868d015a093401d81c5855e0ac41d0894a815b00ec1d484370d6a0114056807f051e166c1d240ad8dba1a2c01d80ad008a0ea421b86b513e603862cd83da815b0ac410d403b8dba1a2c21b8017091e00ec05681c50436040c927812301c1071600b86dd0d1a02b424e82e5021624ec15940ad80761ad41d4843700fe0a3c2cd886f074900ee36e868d25721ad434580170752123c21b825100761a54943915107b602b42c09113050e0384128915106be0c2c11a807f162e19246b2851d0a82159c18787f50d3d038617286572189013600b86b50d0e1b747978003065a01fc1d483cb0dc1005e150801701c21ad4080838b038a0fd400183a90cbe43cc4ed804d0cbe047c1a182c90ded071600b82a101c2040432f848f0752289a080c65f091e1b7434383a901d70e8437340e18212038400b82f90542197c247801101d635cc513853f086e07140dd81e31ab6167c0808f6081d7356c2cf927b026d038600b81e901d6038427f81c58562005a070c0e1038a174427a848f05421e9c32f801703a6364c83e80ab084647942c441c5891e0a8407087a70cbe005c0e982f9085a0e640818f2d20fa02ac23b8f2d00320ac42d182f282030b8c47d88ff046103ae247865f002e038415087a71ae615b407584f503a60ac42a7801124aa0712075c2a101c235cc2b68017002203ac29282b100e601e492a86ed038903ae0708017091e012400882a10f4e0e642e885890a490386343848f075a0ebc2569193002e1a1c02486850732038400c8423049a1b8c00540e1802e0a84158894a802f042400b91dd0d6a0a84247823501c212b4913837f0db20a940758a2102010a9632f8685054a10cc797821700063e1416484bc81d70be435a82a10cbe35cc29f85ef1aca166c3d783c106fa262c80486931372271a070c0170d6a197c247868d0d0e0c9200bc2a1002e1a142e8868d0cbe123c3728e890959005e08580e1093a153c07582a1002e35cc070854b1d7d038615080170cbe1b9200bc0e105f2005a080c48f1ae643ac08081d881d7127417c82a10cbe123c08f812106b2012c070834306e243ac1cc802d03ba4b4412780eb083e1b646ad87b9223e03e48c38535206a45a454b4343a11e0d0a1acc48f06b21a1c2564359821210dc17c865f091e0c941cb90a4864b0c9415243438016447c0014063801643bc03142f985f20a8424792270cbe0b3c16f929f016e09c217cc4ab05f10c9600e843885f31b7434590ce81c31ac4070806285e71d7c0aa41d984aa197c1e481d923e6125c1e583a90dc21c0a154cc690141076612a811f0cbe0f2c24b83a905520bcc15881d885e70bcc8ee90aa83b3002c0ec42f384aa197c1e58497075247740dd81690e050b8e20b835884ab00a40818aee8403125c15484ff001615f2004c00900150716199807900ee01d4179888f1fc1070e0c2907083030f446bb416b83023b0c29b415b879a25f203fc2e300fd025604a80c1012d03ce8a38360813b094404e824880ff1a8c03f867707b2078c0ad834301e619cc2ef85810c7e05ac185869b0fe610542b38545161905ae351821b219a47d45da8201208103ce1ec81e300fe1a8c0ad8343219a2a0a03fc6a30cee16045da816b07b2078c03f8cfd01e6369c68240f380fe2ed40b586a30cee341c2c086730c7e1e741f68d0480ff0f640f186a30cee004433990cd176a2174079813b064a160431f86270eda13bc1cf819721c20dfc17c8b571d3613ec12a81c317e2291c4c28b7b00fe33520e1c1c50f3640a40e1425597f63374528898f00fe2e020e1c2010d3a0c2c1ad827f137e095483c81c3178a13ac4e941c3a2f2070c2068c2c873f1a8c10d90cd23e903ce192816b0d4619cc3138bb50436433400880f321c2126c5e640f38d460c945da821b219a145c5da8b0309c61a8c33b867307b22ed4866832502d6160431f821b0a0a0e7c5fd8bf112a22f342318109213e47d449a87990baa49a4079926f22fd0e7e1cf8324893747d489b8962873f1a8c5da90cd0402086c8fa839f226e263a1cfc46309c6141428a839f061603ca0b5c16b064b1a8c10d8bb515d905ae24d86a30cee16045da848307b2078c0b583251a9e356427089b70a123372192cbb516161a8c5da86770b020f640f190cd0906086c2e283250a12145e5e291f5226e256a284c38721a23e3a192c6a3176a19dc2c083d903c605ac24d84e1064a369c6a643258936184c3d183250f19138635186730c52188c09d874b19f105ae6ed87710f221384282877b0a520c2c0b544cf9a461aec69e44cd8c5a0dbc3b644898932464a1b4c683082214da030c41d043e18e433387cf00c228ac2448309230a170c1b4448996ca2daa030c39d0a0a14040308c7b1a21110678f8eb5025a3dca204ce45208d0f9647a819b0e690bde0ba90ab0d8904d653082811545029e05388ed1246067449340a7826a029c4da425f964a031c593425d83360bda07ac657055a1acc11280f50b3904567f384af022a3c9403b8fb9059a0b2412e807522d201cc77f82b505623e8c7cb85550f5104560398eff00ee))))) (q (q (q (ReplayFast.packedGroup 6 0x1d441f4815909be21c207cc03b001a218c16f80f90c8e21ca07cc03b001a056c036806f0e0e1bf48de874710d500360ad800d03321ff2006c15b060e01b4035800d02b2137c427400d86361d5c00688311cd6056a006c15b060e00ec431800d05e601b4035806f0cb205d414081bd0526045c3aa833f06160b7c1508f3b01f20b520adc00d101d043e16f80c88077056c43182f300da01c40b0803b1152232c26f818b15b6060c38086fd07ee42b426a84d109a6373446284fb0c32187c32b8017097a220c08787308307056c01d81611196137c17988a9060e01b4035818302b1062e46582f311520c1c036807100d6121417481838332201a0aec199014100ee43186a102c201b4038806f03061ed43d983cf067206440ae84df0df2135401d83070e5a378c2de88e08077218c350800d05f20bcc450803b11450576179806d00de05720c1c8630d42060c0c5819180da01c446784df0df2135426888c1118e13ec00b86be831701c4037818a830701c403790ad0306062e2db91fc83070bcc45688cf11b60c1c26f872711c905860ad800d00e201bc40f81610f060c4c41185b7104d058643186a1001a206c17c806d00e21be426a8817103200ee277803a82b70034036807102b6206c38e878306260034410870b1045056e179806d00e2056c18388a50e3a1e0c18988ad05e61c2c455415b89ca0bcc036807100d6056c452871d0f0e0dac0ac819b1009056e272806d00e201bc38386fd215a1c744668de3119d046631d865a813318ec6fd400d90c60bcc04c811905be0034036807100d63bc40b08f3e8233003408c807100d601bc196815b030621ac43c83171f623bdc44e82811f7a09a49144183823200340ad832d00da01c403583111e8e058477b415b80da01c4436888d115221f418091ef0e8a0ce438e88a4801b0464036815b09f600340c1886d111a21f418091ef242e45e20c1c00d02b613ec08c806d00d601bc0c188370e8e35443a1864d022e06f4443418380da01bc197886a801b00340ad85f100da01ac16f929f047e3b1a006c15b0be201b4037800d03060b7c79a4183911a01b4037832d10fa0c7c79b400d82b617c441b84fb00da01bc6a883110c9219343258f37065a064419882771e6a3cc4164800d1e05056e037815b0316060c03581611dc9056e08c806d00de056c439886d10d61d1c3a08751251220020adc1f500e201ac037815b111a22740de872920520bc47d9889882b704640ad81f500da01bc18082fb0e821d443a18313022e0f3c109820500d601bc47281bd1159084e038806f0a460d0445885b711590816038806f0b8616e430882bc83eb062c0c18161042607d41024213862e4932102c87d062221e20fac06b00de0b7c76e418b864a060a0c2c5df02e9060e08c8183040a07d405e8e2c82b701b4035806f11522a5c43987470e86045c0de88d88233046403580711dfa04640ad8cc52122337c92791b082b70f7c7178711064a061408c806d00d63b3c0ad8ed0830b046485f818b030a2cbc260909082b71a5c76441198426024c036807100de056c46588d50b6e04643d9415b80e2056c45a829b1175084e46c806d00e201bc458889d11a60bf43a3415d914a1d1c449415b80da01c4035840f05821d9c8cd88ce82330ce437c810915b50266038806f013204648b2815d04823edc08c86a1107213cc0ad418380da01bc79c415d8d42046441c84f302ba1254350815a82bb0d64036806b064a3b320add065088614ca08cc07100d601bc6ec81191b560c946d941199bb244cc0498119232a084c00180bd05110266350807100d601bc04c8dd923f636ac71c91f72252113429c409985e64594350815b06fa02640c18b9b08320574597437d82b60424082916500e201ac037839507361064213927d1dc1056e08491650b76056c1be8155105a2114423883d060a139c1c0437da2ca1a84279807100d6060c1be815d0a7a104c77e418389e6058c0c1415ba2ca13cc35090df1bda02642378b9b1c0a0ef42da815d1a7e056c2288b2f07420fea04cc6a109e6041407f809906fa057493885368133454404c437d80da01ac766435980e201ac77e432f90ce19346a843259c761b5a17ccdd71bb10bce03f8862858301c4035806f081e1c7c2db42a58a2a27ac7f54295802e096a118d019097646b20e9c2ff1525063e0e98109052a08c406386510f9e1e7402881d3031e17341108639046a078c739845906fe004416e82a1128a0a9408083e6854b26fc50b91b5147d0a5611880c700a219040e9818f0b9a088414a91dd00220b7415081e3128a1ad4739903f07ce28b451f861d0a0a0cba118c231052b04240e94231831e266c0c785cd134a0b044cc41d38462031c11091dd05ba078c4a282a100a2074c30985cd0c8219448c2903f1ce61f3c180861d0ee212341f38c3483a7184c2e6812f00a208c48ee801103c6074c73983010cce37cc3e7861d0ee212341d48c34846304bc6d081d380a2184c0e2c5cd2309063e0a780550b9a063c184805103c646140a784e523ba42ac55586510fb20f542588174831f053c02a8051061217348f684e50cce1f3c3ce8da71609055e0ab877d24a5048e1938c1e815b005c1728017000e0cb45d98fd2809b19340c7403ba14a4444010c03b0722005c2478109009a008405580b300be) (ReplayFast.packedGroup 6 0x79c7a28029005a16ec04681d105ba477415080c31416002a046d1dd03ce336486691dd03c60b747a285bb0542237c2f787af0b3619447f68e650f9e0314142879d0a2a0a947f584c702f900a68ee90cd05ba3d142dd802901ee03c466c81d1011a282c00580c511be25fc028816d22ce06e62cd8fe682db429c7c391af065215b40dc816c83231cfc50a40f585d619b407a418da1d2003a0c5cb1115ca0e1c56b418998ba176462d417d8bce177c6ae417786ca024c2e8846f02ca17cc3cf86f282e70664217415396563bba089d08f047903460cc8be31b0239aa006c3170e721d443f8909916c6044c19f8ddd1c620994068850d0019015e2ef864904f2225c1eb89e10e2a10543dd817d0ad2182c1318056829b35bc09e41438502465a092c58308fd045633786770cae0baa07ec011001e001a07ccaa506c6098422e40e989e20c74237842281bb137c15b40d984de0f4a05fc9d104be122c3ef40b586e210c2057c38f085501ee3c2846880cf0e7451540659a6a0b8c7bc4063842227da030c5830a8219443ea830f1b6101762808c10801b00343104057801a4762025c00d07c50106006910c805f018428a8f78801f003c0aa402785c6029c0c788fa801f009c007836d002209540179255009600b2017c00f06da00441508dc3004e00bc031805d0766010402b82db0aee35f41b68aee80c709541b6804100ae370c150804b1761017605e8315075e3d7202bcdc30542004400583b505b60c5402e402f801e0db46e182a1002200bc02b811f01fa49840e68637062a000a02bc04100ae12e41a18d70805f003c01780f100ad00be0078027023e00bc368836d1b860044577862b0c62005c424854f0522089a017c36d009641f2013c00f06da0a840088027005e152c0ed9187076616c405d831505b20b7c2d082c522dd00be013804106da370c150802f00ae12e41a1863680af498405d8124805f008c1b682a1005e015c0848011080a1b240dd83b3076245842668e7880af00742ad402f814200741b68dc30542374431b84a90735009665480a0801f003c0158029054200941bb801f06ea00bc00190eb06f20a141db80b100ce487c1b0800f05420dd4017800303161b92017c00f06f20ddc00f8029004a00ac1508065005e018c372828521d6487c0c5875e805f0dd401582a105961b940179195056205da007c07b001e015c16f85a2812b13cc29940579ade0d82007c07b1b860a8400884450d561b7c00780af00ba025402b80d9017e02d40fd92390972047c6508575005a09f423c8ea303d2024483640d9854241fc2b984b9247102fe057844508fa1aac03d86df015e0044222800f012a0b7c15080dd017e048428992390af6036206ec3330229015e0088057016a1b4a02bc01100ae0a4a06cc34b01b245ba02bc011012a01ec22286df001e1aac02e80af0542015c6b884b9247207ec14c40578022015c36f86ab088a0a842a585772472047c090802d07f207a436384c2812b004405786b900f602bc04a801124aa1b7c06e82b122ee0a9c3888edf09f213cc35e40dd80f60ac405784450022495403d809501d21b7c00786ab00ba0b7c15085252526037405040e9a4da094206ec30b043235ec06e805114e503766bd899514e6190c52e4095888a004492a82c90dbe003c355805d05be0a8406e80e900860ac48bb8b8904e60252074c6df05be168c60340dd8022495436f84490ade02846818c6880bb0fec0f7919300ba309c16481a902a6037409f817323b6475a06ed1f703121b6c8eb40af801e111406e80e9015e05348c940af80f60ac405740d980a20052057c0f9001e1b7c3558dc3002203a406e80af05421aa491c84b91ae21d8c06c92a51af6050c1a540f981d2039c06e80af0156003c36f86ab00f60b7c150801103f215cc2bb82c7059a2e246be82b1020a36fc1078d7b06961e3c02882a880f701ec0c68dc30dbe1aac007800b01f2004492a8201054207e42bb802d1afa04142f5418d9b861b7c355800f001603e4008925504020a8473184b91e5a0aca03dcdc3031a1ac403380b107660ec403d80f924f63b9a07cc2a10e7603e4169407b816243bc03d418d8ebe16743af800b1b860a8483f856b0ae6431c4b68e63031a12e4092418b8cb215c42d04183897e15e20b0c161033606646374161928e06744b8415b8b0e2be20accacd070e2b620abcd3721be34b20a7d08714cd00ee2e4819d248200ea08bcb3914fd03e625c857c81ab111c15f407189be053c0108865027201c427d89931a6a18ec0cb84ef0aa2259c15885c5014218144fc920706aa0d4406a8733035a06d43df824908da085c05f407182720c0c26f8021014201c4883886f1ca23a640ab8db91a4634ac1b5809880e304e426f814f004237bc038819501f21b2426791611e924a2c3f340f980e204e47a18def1be2008416e8355069242947a4831f17ee2f745e485cb168901c609c80a11e860c0c26f814f00423cac0cd807105ba481c5098bef090e0c7c8e340718142066409c830309be321c3d69253215a1c9c647406f85c606ec66b82931ead01b652b85d914a901ae006832080771d44258400d801a00ec0358663043e0032035c641001900ee3e7912123fa1f3c890807100de16dc42d400d85e620f4006803b02b60c1c036806b1002066407c88671cd6)) (q (ReplayFast.packedGroup 6 0x3262055c18d0529020e0dd86a7214a42ac0b4403d807a13d404140658c8a355a01ed08f0079016e1508f4523ba0b7402d8e62807b10fc01e838f09ea10a40578685016e030c0398b7d01561ad42498515021206ec20e84b30ac60192061c0730fb502de1c780b7007a038205bc0b7071e0514215843f07f502de058886e807b0e3c8708491016e00f40a2805f1cae10aa05bc38f0d6a0f6c2cb825a816b0a8416e83e680df34d403740aba29e00da03ec631061901ae2e28978803314c461e4007800e006403f8aa88033006457b40618caa1a840b8401995f6006400380b70cb20a84035929f03d20b3c0848337001e0b7c0308ad9159a078c16f800f05421964273849f0902063407586b680d701ac53f8019000e0cdc32c8109253e0b7c082852d059e02ac149807d0d02016c6ea896d0c260c2c204830514cd018627c85d10126018405a8b85019902de53f806b80d618ec0ba8a67152a2bec14f80d680d705d403585c5062e193431d8afb0bb2225c17f8a9480d7006408484d700d6001c18b82b5066e006430986a1159a0184196814d20b501ae00c806b09ce042456c406b87fa001c18b864d02ea01ac05b80c30b02160c57c865521422bd408084632349030e2e58a9505fe49d44dc406b909a05d42e583fd00320884326810902b2030c0358a950c760bfc15b828b07e21ce48de8230818705d42c1859115f20ea40aa40ab8b9a17145b8406181261744702846f07e5001e57b80ab15f62bfc03080070ca21f3c3ce821f1ac602de00c810902b102ae57f864100c202ac00386510f9e44843ce821f00320dec57d40ab95fe05d4030821f00fa359c57d4039863200e2030caf701562bfc06380610ca21f3c3ce8051016d02ae57f8af7018e19443e7879d00a202ac05bd1dd03c6369c6a140ab95fe2bdc063801915f202dc0558010816f2bfc57b801915f6031c32887cf0f3a01446d385ed057502ae32e82dd075214b2046c00f033d01661c28154807718ec203401981ee01fc00c80f7134602dc02c808d0c76437c01d8a7f1552299c57a83170b9a277a046c0c317c1016657b80ab016e02343e380588157043c00c862721c202dc01d808d00fa02ac6388d3b1a6e185c5f040ab816e02aa087c0f7016e00ec087866f0b02044c0ba8aa914fe2be40928a6682272db46388d3b1a6e11fc5f0410f81ee1a8405b808d15ee107402c40b7807603dc16f82a10cb20a4c03e8e47031a043c05b929f219e1adc3458270807703dc00c803b21be1c8408a811314722f9c63b8d33257a0ea4689411381ee006401d90df0e4242ac57b85c501ee00ec390801921be045457b863b011a2aa420e81170ab100ee07b807f01ee045457b803b011a016420e81130e95045657b803b0ba203dc86682df0542196494f858903c6045414a8ad903fe1a8408c8129147234cc0ce8d9f05ae344a094c2a105de2be208ccc7705de31ca08ac18d01ed00ee01d8af68187157c390815718e24af41d48d0c8077030c6d4803b011a05d42e2863b15ea2b3457c8463089d030e01d80f70d42433c03f80ab811a3f6402cc63b02ea2aa453f840715f100ee07b801921be36a456680f70032437c2cb808d02320f5401d89a315ea1e4c9618a7e80771c84554401981862bfc00c8011001e05544d18af715522b643e38a7f014206641c290b31cd5006601d85810032004400781551346299c57b8aa914fe02842e6863b02b6066464486552142107201dc0190022003c0468293014201f40558e451346299c0ba8af71552143c53f803b033201646ce822315e902ae0558011003201f40078293022603d40dd89a302c23d5207ac00f033e03d421b410195ce2bd2055c01900220a4c7e6807d829e2bf200cc0a1020200641998155058a195433a8011001e067c08982ad0a4900666b781010032004409b80ab037610143a586a109de47cc03e87a0815704dc0078c69022a1a2c35080ab033e123c36e80f12222042c889838d19f645c2055c15523e204a483385b301e50066008800f015602cc92a88590032229c0db882f0995040642881010d121a342e891110b3a0bac8194101801e04040f3854f09320ac4157816d24f606f434586690e4506f6008800f02aa023410d86730d1e47d432a84d709de06ec934897312b20e0c4ba416d83ce1dd2080c10105660a8c2a7843f1c1a0acc151929b0d163262080c1030022003c0cf866b0cda089408990a502160ab487f86910dca363207bcaff018703dc061808d02ea299c2e488bc81ef03dc061841d0f8e00dc07e40f79fb203dc04688bc81ef2d5c061c10101ee05b42e286510fb20f5462480c314724ab44bb40f7820202342b1816d0ca21f3c3ce805101ee05f611a81e31b4e2f6207bc101011a158c26b80f70f8e05f4007416d8202003c07b808d02da158c26b916306ba05f62378083871e423c041416d946a311408086510fb20f540148c71255a25ca07bc0f70203015457b40f78c7219443e787d907aa03dc6228a35058634b48ef8f77005231c207bc0f7066e19443ec83d502da05848c18101152d05b64f28a33227a23da080c6510fb20f547bb8a9481ef0144320808d0186158c74691dd03c60f82061c5c5005231da046c9a306062a52014c88b23ba079c16e8f45005200b404686251b6e0dcc150800f021a04042b0408da3ba) (q (ReplayFast.packedGroup 6 0x47741ee86ff040e030401a86cd0f3e09ac8c992390fc6112a014c0fd00b611bc278803100321984097805d006e019404885d1196e001c32887cd20521f3c3b8837f008e00a48ee871b01f233a46148c3680b7198401880fd025e017401b80fd0032016a032c03101fa0064330812f00ba00dc94985d103e600a40e0805b800e184c328805b0f9d00a601881e30ca21f641ea87cf0ee21e74028837f094a116430e867b005211745118965186e4ab46334037819a05dc16e810501260ac496890af21261c5c01b8c271c5e06fa02ec0fd003200c432887cf0f3a01442e8807500e601e424e824d01d21b2c0f18c271b4e202c44d88d7227a22bc5aa81792089016e3b88b91009730dc51184031a11011e0ec810c806300c406386510f9e1e7402880470096369a023c05d008e00c406386510f9e1e7402882b50cc247747a282dd03c625140f58dbb0f963e640ea80631f5a166c32e805b193e0ca403285d522aa4722032c0511f5a15bc7d7405d808e00c406386510f9e1e74028804b1b4e2e0a025c1e323b9011e0c78031018e19443e6902901fa47747a28039003607ac1858329064e008c818872b008b0b743528dcb1f9e17aa01cc6a523ba0b74150835b128a006c168911d254d00c6022805d098a04bc32887d50d8200c48278174806304bc32887d907aa1f543608045031e148402383fd01fa0eec262805d00620194050817520360a042f285e30506119c01c876b106a012a02ec045025e19443e79121156205d40d58a8c808b00c431c80fd008a148409786510f9e07dc53080190c26014a022c045008d01368248b76808b00c407e801914c604bc1178045000d011e023812f021219443ec83d50faa1b043e784c5009a2a9473b8aa2809b13140ba80fd07760134530904f20363874258843b01a6119c133816f0ed6210c025404d9cee298c7058e1c808f015401880fd009a006402385030ca21f3c31c80dd000d011e07e804d0032011c2e58190808f18e401880550ca2445c02680fd0032011c4cf404d809a266c026899500aa01944cc404d80aa19443e7804d00ba3e242748a9300cb19443ec83d506223874083405d80aa01742748a6280bb19443e780310c72014e5be82b6809b19443e78aa509d20134594840316a1013602880310389011e8d08006808b136c2b14031806224dc020c6410efe001a018c1090965004e0188685008a09440a280310d0a0114125922b04a2023c857868304420cdc0d4800b0346014c12b80470db60d7c64591d700260102023c3370692057c001813f051241948dd8233086a0102022c6850062022402281f3006e007472d4045812605140058347194500de343868503e644cc0b3403180620114343868303260d7c0a280ec8063002c3cb8349068e1b6c0d491d705ba2e9a012c6a509e60b8401880370366306c8c591cd004900c601b8c1b0476004403f830b06ca1c3c0188581008e022c8988457088e11cc09181751516013458d4047806e0ac48c54031806200dc0d9807f1836462c8e683650552087c084818a806300dc60d823b09e600440d9807f0062115437d918b239a1c3c03287af01420e9c898847302460ac4084809d008e01740ba4065806e306c0d9918b239a0aa202ec4530c021102018d18b183606cc3528169006206a48eb80d908aa47446e54037802200dc38781b309e604ec11d834d0a26104201bc28d051e1c3c0d984f30df6091c0b3913101aa08ea019c00f0065009e86f8aec80331ad41c7802700324384003848100fe04248fa80371c0a06ec02e859720ce0ac41968c97015618ec033806f152e17d4032807f037644ec7b3917d11f101be35a8027003201fc08480371c0a02ac8fa8007010e01ba055c32d03762d2c47d8b951ecd021e2f489e311de04445b7406f800e140400c807f006e381400384d90c761ad41c7810900ba165c83382b100ce0ae419d90e1043a1a2427a848120860f742148457215614aa033c1bb0b8a1c24052855280bb006403f80371c0a009c35a91f50212001c64b80670a020cb40dd805d045a094c0cd8f7880bb06ec8178f6708ae23ec052805d0419019e19681bb152e17d403290ab1ecd0196003896b00ce3bbc09c80051e5100de00c810900fe13d435a8515220e1a8423785568033009c01b8065025e0424003838f09ea1ad432082c30e6e42d43e787cd02f640a403785d1010e33bc22b842907ba405400c8bd6810f2a5c8bc8bea80df190485a87cd0eee445c3e783ff01560b0c31c80070b0a02fc15b8019026641642c64065806e04240038027071e13d435a8ec1014234d40578245010e16ec2e880a300ca18ec0374087890e021c1ee842908ae149c6cb879118022fdc4ec84031739021e3f087ef0336276201bc0370d121744043403789ea0e3c89f876d0c6a18b421f8109004e03140e38036815f2a5c5f783ab1a3d019613c82b708021e443f88065015e436c4ec8ed5146102be6638d5481571c1449540838fe21e4473a8f4100d901be6b08d5f1a96348c526887504b900f67828a96804f1ad4013802f831a096a013c6b5007a11bc04180ab021201bc01381bb005d01be28a806e8157020c01e846b08e21ad4150810b0206477416e81eb128a008c09182d9223a072a041c03d08de11c41c784f50ba244fc084810b00be02ac04191dd03ce) (ReplayFast.packedGroup 6 0x6406b87af0212017407585fe80730ea400b80210032035c07c810900ba028c32480030c76001c0c280390e29005e005865700fe005c00c813b091e0424085803f11c600841498681008a1b74345821b055a18dc1d0854d03be17bc05483cd07a23a6c0dd8175014242ac02b823709d9015e2d48150808b01fc0dd894d079205d485585ef0d89005e01f800b0cae123c022836d002e1462022c03f0dba1a2c2ce80a8807f123c1d483ad075e00fc36e868b0d0e086c05482ad210100fe0058657075e123c1d48103021601fc196836f19f602cc42c84bd0a36428407a8dd4802f02ec889911a8017197c00b848f0542042c022800b23ba000c00b8109091e197c085804501d6123c00b865f001e042c022801901ae00c41d480f90c76042402e828b05e2016c5c7806680171a04158803f001501161678681253d00e62808090803714dc1b3851e801300242cd87af0036027c06a85ef1d2d006e3d7859b01f200c406a801b008e016c0fe8066801303a400187af001200940ba808f00ba088431d80f9066e03dc02b40098f5e166c07480f90006150431d86a502ea0614032805b00722d0c807837f006a13bc3b686dd09220b8400440398f361e741f790290f76173c7118609220602ba00dd1dd00720b7400d83271fda061c2fc80448277424411e4137878e04ec2238581026e412c32a90a120a104ee09d8581026e412c32a90a106660db41f5848f015211ec82685b30d063284889413b8b0204dc825865521420e441c94137800605d41e38122825b3df4793812d1d7504ce2c087af2142196454281750b062a0a097c3c502a904a61e18154824b11940aa41238b22055201fc623007d01f603e87c080ab0a8402a411989ca097208bc4dd0ab901f6316807c822b1a1c1b4403f807e1bda078c4d9195d038626d86ae815b18ec173409d82860c44307861b041501be00780d280bb0174078400d862e1d44006834080bb038400c8011001e01bc0508067015e01740288173008d01be070800709be000c0358031022a02b4037809d062201b4317411581c203c400c801082270cb408785f5041213f47e5410f9f7a3cf42648fc081e703cc0aa40098b560022086c02100e202ac01b91b90081000e0018b10807b000c01e410580060622041c00301050406001824480e3000c038406d800601b207ec0030fc903e60018b16802b000c00a40f780060d5a078c003131503b6001869281d7000c20d40e980060f02070c0030849037600184748147000c05140d98006335a06bc00316b903560018d6481a7000c5d940c780063b12062c0031111030e00188288183000c47440bf800634aa05bc00317b902d60018c40815f000c4d740ab8006291204ec003138902460018b08811f000c430408b8006355a044c00317dd021e0018c3280f3000c62e40738006227a037c003140d01ae00189f080cf000c54f406580062b5a02ec00315e5016e0018a7280a3000c55a404780062a2a020c003146100de00189d8806b000c572403180062c6a016c00317fe1764600400986560552001c02d00062a640848003134e002407e801915a2138c3208cd924f100b6001804115b90026004871302ea000c3208aad0f9a40a454c8311184900260018b0101fa000c004802510ae269c0168aeb204e1f3c3b88be315ba00640cb82b1011500b60018641004a269c07e802115ba07c427492791531002610f80fd02ea000c53589830cce1f3c88b87710012269c084803515b9002600186390612173c90c8ad100322b72001c009025e014432887cf0f3a000c023823503c6369c88b8007006e18e48af91be801300dc2e5812f00a219443e7879d0006011c11a81e31b4e00b400484910c6a00c402a88251172226a02ac2dd1295002609780370b9600b400180310cc2014432880170f9e1e7402a82a1021208d40f1843d0f2a116429f837f0eda016c02e865d00120f9a02ec1bb041a166c7b0405b805a042400182b1046901560168109006e172c02886510f9e1e74001808b03c600b46d38031002e10f429f879500a2012c52788b918ad012e15082dd0cba02d4004c0090c6d00de0168109006e163c02a80c70ca21f3c3ce8003046a078c6d3804b1432100c617404b80aa031c00180370b1e194402587ce80ab00dc2e2858f0006011c02a8235205619440f187cf23da012e3ce817c808f04240164037898a199c3e7879d000600b46708da703c6042411a402d825e00b432887cf0ee200d65c88006805b00b40018aca805b00b40018035054200c4082806b0ca21f3c3ce8051006e009400991dd15b6078c0f38da7087a14fc4618d09050a118c6748b47000d00de0e98aa4806b194488b8639237e001a016c00300d619443e7879d00a218e411a81e31b4e00b450f82b6805b000c11a80510ca21f3c3ce81e31b4e19fc02540298bfa05141284003825e000c07e80190cc200c402880291d060e242e89145045616b4158800b034a06e2014c02b00321744741809303e5000e097805d01fa006415080310ca21f3c89087710f3a01442e88661005216fc2a18d631b4e0dfc0f189ff252607cc048802d01e200dc0038003040e48ac8ca8ddf24722e4422f4003854203c42e881f3028a477406080350d9a09ac00192390b361f8c2d54037854203c42e885bf0a8627fc00c929303e6)))) (q (q (ReplayFast.packedGroup 6 0xc2c32c82d505a60004007801504b6002c10d811f02424a7c34585eb039e43c45c280bd0092146c03e401b803e1b3a00ac01b003e0054367401b8036007e03f8000803700541968fd2802b41cc00040138a0e1404574400983422a02001c0010d1601fc00584f509de13dc00380150cde189c31f86550cb214540dd80090006115c2ca8187052e2d5c009801b003e141c7bf8f570c023e0200fc00100fe06ec22d8507003e38240788c80803f141c7048e8501e22fb200dcaa715da006c68e8bdb062e01ea00dc5df1f063d6c2c188f08027135c47d80a5041a029c00d863b0b06177c2e98aa680071a2c00a800b0026000c25583da8027000434580150cde189c33b84f7001213bc03f800b0caa0a4c04687190026017a00dc0a5041a177c26b88fb041a029c31d85410b9a141c00d801f060a1c5200fc507090e007c1f29124803f121c4fe8ba90f922a5a00dc1b10e290056000868b003619cc313800900021a2c00d86730cb2002c00384ef00fe13dc0dd8015043a13d414991f52536040c655814b003e0a1c000851500fe16b408980b10429006e00a83d10035007e0008b5700fe036c101863b003e116c4fa84b51401007e000807f02ea42ac09a904908c603c200dc0010cd61a2c00a821d00161a1c00d80fb239202ec86a401b800213d4003909109ee005425380091d3601fc149866b0d0e0ac427781bb0d160874005929f055a040c085851521aa144405d84bf03ba051c276822d0d86043a00ac0010d16006c4e6400989560022009c0850041002600084ad0d1a1db439e8d8f001201fc0098e69002a27cc00ec2b104a10056000868b001601fc33986770cb21ab40dd91f5050d004e00084ad0d161db46c780130ce619dc000807f0cb2002c0dd91f503020a1a009c2b1000212b4345868d0016004c3378655002a00a41ed40159ade03ca009c001095a1a2c0058013011a4a6a009c001095a1cf46c786870d16002c10e8015250e02c41dc83790026000200ac001095a1a2c10e8687001601fc205879f07720de4009d29b055a19ac31b40098002002c03f801f244e1a2c004821d0092010c205879f0771002600092270d1a007c005807f0092010c205824f076209a47084003800219bc32a80f2800300040128002800300240008019001600540098d030b4600cc7eb40098012000400c800f0659006e005808c8007006c0578067001203b407480030c76017415e83d5007d006e0048050802b00240374013801e04f408580e280130004008800300160024009804501f2150408480a30032035c02e91dd03c60cd2009c00905ba00040058013092200543d781b8802b47742a4804a80270024000810900220154003807500e601c406140098022004c0118025002a002400e4015802600240088001004a028c00c80d7000618ec050801500360242012c1090001008e0818000803b007400380010016049c05080c70a2a052c08680fd007a3c2a00ec0010016049c050801924de42140bf8a03000e043406380fd010e2a5c790807880370174000800b05720cec7a08101000d0056000800b006e02aa009c001002200640748013000618ec05081090062017400a808b152e02ac91b8088802b01740188001001600dc00a80bf016a48dc05b401580ba00c408c808323be01e2009c007000213bc00886a5002a00c400982e10aa20064074800b02d60424001863b0142007400d922f025a00b40368e8b0209004e3528001001644640018333018201cc0d780c500260fb200ec1ad036a000400884ef0212006400e802303ce025c0cb834d0492085c0eb4015802213bc084801910ba026c2a8802b225e0064005811507ea473c6e040138a8618ec3ce813101de358a000c06702ea004c00080310bb2000c02d830111cd004e00a8613011e004412c805c8003004c02386f1002a00e40008091004a001c0578e8b00cd005e070800680030004032817508c6004c0238067063e011c3268239000d004e01a800100ca00548ee800303c6128c0184001800e05d401885d9002e0f7400985d1002a0044020809f08de375c2d28001028a41ba020c0130072019c057803502720c0c0488501117d005e0ba801300ba005c01885d900ce0c0c4258002802f02bc009c5d1002a00440ba8025002620e404984f9002e01040668007071245141ee803105360242020c07502f2093201bc037008246e403540178026435c1aa83530562005a022c3bf23b9005601a8045015e014401c8bb70ea20054183815d06810116028804505fe019a022c04502ea019400a8007022e00c2022c06702ea0114018809900ae000c3d785ec813300c400780030132174404985d90bda16242c0811b180e3a440f9814103c611bc508816506fe0f7442a40998062015e06e805100b6176404e404580ce0144023804500ae023e03284e70069015e14f82ff065a034c01c80a105ca396415b85590e720654002864d165620ca022c32d01a600e4022805701b20a4c19e405785fe00e411080030de219340ba83d70132225c8828739079e17641184045865a034c30980450ba2162417280cd0b32168c6818fd6808b03640ba82ff05da00c201fd2ad014100e60ba85bd006100860dd82f6802f0a74128400b80160084008400b802e002c0f64021802e00e41d4800901f2000c21b837f0042) (ReplayFast.packedGroup 6 0x184c01284af1502011c01d80448027000c3098175034200d4001801305fe460c3a883d715b9004e0018a9280173d9400291131ddd00260ba8013004a016c0048091010e002c7e68133002e04448fa8f0c802f0244013858315d5002e0098009010e010c06281850b0617bc80940098006016c01280130c260024035800b016a005c00c806d017e120c12180690c06365a00cc3a9018a17bc0c29012802f000c004806b00b6002c05a8607002d002e038800300d6184c012806f00ae00ac3268fcd0b06015403980331ca6025c9488007009e140434c40098006184c01280190c7a00842e2800b05020c147d58e810011002e01280190042171431e8a59062e002a010c63d008629ac00186130b920c1474080751f5500660018613004a2b6c0d080208027000c00780250126006c2c589830c2602dc00587b700e2012c18082f48017000c309805100ee29a2001c02500061484020800b0006148400940038036002c01c800b007a01b4014808300322bb4001805f00922a5c68b8bd519820bfc31d85cb0c9a061444b84dd000d017e005806115d1000e0338002807b019c02f803d00070f34001802900fe189c25681371ff1017e02f807900c30074277802900c214ca03cc04100bf012454b800702121e944d24049a3fe00a601e808d009200a422287190016009405d812b016201ec047805f00f1012600e802500f6002c009c0070212019c28a801b0092004c7b3407980ce028400d8eee80ef3854940407583422faa034c1750bb22a1a032c077003a021413a8069014e070c0c3809f00f60252031c07122162a62007c075001d014e040800e809f151c007404d80f2003a016c2ab001d007600e805d007a00b201bc025002100b600e805d009a00b42b780c7001e007402e80df005a0e542b78037200a01342b98f9f04ca400475880cf009e10ec2af827f00b6415405e80ab04da1f4c1108fef039242447ff85af00c60c8c8ea4037803a017425b802d803a017406f8229001e00b4026801d00ba01f401b803900ca027c04e83ad09e216d437a856b00e60fec609842a806f003c016801d00ba00dc0398080806f013401b83ad075e058c947404d803a017401e80e7003a052400e805d088a38ac026802501520044244404d801e00743ee805d009a014c012801101823efa029c04d001e007402e80df0fba06a403980811f890136064801d00ba010c02c84570b0204bc0ba875d0f3a1dc46e3861d094100de00e805d00710076007803700e601fc03d868900ca02cc0b1801c806f00dc039807f00f601060848064806f0104039807f00f6009401b8613009a006c0ca878b075201b2026c07300fe01ec0128613032a0134010ca6314fa00842c58c88809b01cc03f807b004a184c0ca8e15009a2df431e87e90ab1013631e80c3068a014c3a8404180e601fc03d80b901ca00940208613032a2b6c31e80cd01a6032c026807300fe01ec2c68c88809b2ddc0268fb5062e3a042fd8fc281a70c1453440cd80e601fc03d805681972fb459185c916fd032603580c314c500de039807f00f600dc2228e2a806f01cc03f80df00b601ec064803702ea049405a40c99d423f1c0948fcc818f0e540ba84b71e010316536805501870a040ba40bf817e141405a4041a1f6010205bc06b14fa2a4c05b9234811b01f4007407580ea0232060c08900b2026a030c4510053000c00583b90bba281200fc01f0051013600f804c8003018400040bf803e036a05ec01f11b902e600f8dfe816f007c84a40b5803e4122059c01f017102be00f857e8157007c3cf40a98e960002053c01f03c9029600f924e8147007c297409f803e101204ec01f0d91026e00f8b948133007c5cb4097803e45f2049d0a1000102468f98000811f007c6c5408b803e45aa044c01f0841021e86f800081070874000407f8cde000203ec66d000101ee350800080f319ac00040758cae0002039c655000101c600f8aac80df007c41f406d803e2a9a035c01f1549019e00f832c80cb007c0dd405d8b2e000202dc01f0525015e00f8aaa80ab007c5574051803e2972025c01f1519012600f90aa808f00048f98b00804f00048f98026808b2ba41d48b028087007c1014015802a2682020c01f0dd500fe00f8025065900de00f8025065a00da01ec00b0073023400740378d9e3fd2017c01f065a00ba018c01f00220e54017c6cf1fdd00b6000800f00160064175402b803e29da00ac01509be001a012c00105be003a00ac01515b9008e0928460802b007c0008aa50c76008c56d801505be028453e8199045e3c22011c01f00022a940ce863b001e0b7c0118bd1004a3c22011c01f154a067431d85c5004500966f28d0880473c2453e402194c6173456e400f80020094007802f23e2165c94f8021014200ac016810703c600c40118029006b0684019c64f000d00c62858adc805f000401282a1005e4a7c07f800f0cb215841a785972162069c1d180ca805f0004012818d005e00040128023005a07fc344858905ae096a017c025019200b60008025001600ba015c001004a041c00a8b0100424a7c0f191e3031a2c0a014caaf23c62ab2012c001004a37dc0f04025800201fc0108015004a005400380131fc900960c18fd2802300441964021800201fc0104023a19a0002010c0010d9e063400086cf0542)) (q (ReplayFast.packedGroup 4 0x9ec02e85f6800b003405080051ddd00360008d6f10de017404240058baa002402d8025000a078c0ca806521da20740288a5914b6193488540098002002402e800b8eca17bc012803f00363fea004c001001215bc0018d6f004a004400d80a1001200747778039000a078c0ba800d1ff61764586800b00b2029408e87790061003600180010072009400483ad003600440ba8581002a2b7457085ed15de17643ac40098b3a0002003c7651ff500160508007056a019c00483170c9a05d4000800d001e06146fe91e30fe6018c54c83f7032a001414f8152801f0c5c02e864d0b022c2c8d38b12801b00046b780390b3a04f41d6801d1dde3e4401683af0bb5002600382b502ea000404580670006007c02e8039015e0eb45778fee800f000c004802514fa136c003400982ea00040128a83004a00ac00482ff14e900260018a7d0b0202b483d8a8500ba0162000c0a1000605d401280670002003c049861300363fe40918b0100e22a6417f80228003003400480930c4602a40488001004a019c0ba80131ff247d409992a1002d004e00180890132026c31980a2801b000c006806b00ae0094033817500361dec03680711ff2160c1d48054801b004c54b81750032009400182ff15b6184c540885315d20a7c068878d0ee2003200cc00305fe) (q (ReplayFast.packedGroup 1 0x4026813d1f7e0324005805d0086014c02c802e800b009400d80a1000200fc002801d00ba35bc7774005800a00fc0034005804a0004002803713f6) (ReplayFast.packedGroup 0 0x4a001487a8003004a00fc00d800900b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33465 : (runProg 6 (evenMask 217) (s33465,get4 s33465 0) p33465).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4157 := (m.poolC true [19, 44] [2] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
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
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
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
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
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
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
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
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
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
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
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
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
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
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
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
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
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
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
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
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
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
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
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
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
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
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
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
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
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
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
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
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h44 h63 h64 h74 h76 h84 h90 h93 h94 h99 h108 h109 h114 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u35 := (R u99 Z1765 99)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s33465 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3983 u76 76),(R (R Z7808 u44 44) u108 108),(R u1 Z4 1)⟩,⟨(R (R Z967 u67 67) u84 84),Z4986,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1926,(R Z5506 u120 120),Z1926,Z1926⟩,⟨Z2885,Z6320,Z2885,Z2885⟩⟩,⟨⟨Z268,(R Z4340 u109 109),Z268,Z268⟩,⟨Z1197,(R (R Z5095 u20 20) u84 84),Z1197,Z1197⟩,⟨Z2083,(R Z5635 u120 120),Z2083,Z2083⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z6664,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u74 Z473 74),(R (R Z4748 u76 76) u120 120),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R u62 Z1509 62),(R (R (R Z5172 u20 20) u84 84) u114 114),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u63 Z2404 63),(R (R Z5776 u114 114) u120 120),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3454,Z7173,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4886 u76 76) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1723,(R Z5304 u120 120),Z1723,Z1723⟩,⟨Z2666,Z5956,Z2666,Z2666⟩,⟨Z3737,Z7487,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4099 u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1076,(R Z5015 u114 114),Z1076,Z1076⟩,⟨Z1965,(R Z5525 u93 93),Z1965,Z1965⟩,⟨(R (R u57 Z2948 57) u61 61),Z6408,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z308 7),Z4431,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5115 u20 20) u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R (R Z2159 u10 10) u44 44),(R Z5680 u109 109),(R (R Z2159 u10 10) u44 44),(R (R Z2159 u10 10) u44 44)⟩,⟨(R u126 Z3302 126),(R (R Z6835 u44 44) u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z538,(R (R (R Z4766 u20 20) u76 76) u84 84),Z538,Z538⟩,⟨(R u63 Z1571 63),Z5209,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2454,(R (R Z5804 u114 114) u120 120),Z2454,Z2454⟩,⟨Z3519,Z7284,Z3519,Z3519⟩⟩,⟨⟨Z777,(R (R Z4911 u20 20) u84 84),Z777,Z777⟩,⟨(R u99 Z1793 99),Z5432,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6036,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3780,(R (R Z7623 u44 44) u108 108),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4144 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1112,(R Z5038 u117 117),Z1112,Z1112⟩,⟨(R u7 Z1997 7),(R Z5557 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6488,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z334,(R Z4575 u117 117),Z334,Z334⟩,⟨(R Z1364 u28 28),(R (R (R Z5132 u20 20) u84 84) u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2299,Z5718,Z2299,Z2299⟩,⟨Z3335,Z6918,Z3335,Z3335⟩⟩,⟨⟨Z621,(R (R Z4824 u76 76) u93 93),Z621,Z621⟩,⟨(R (R Z1629 u28 28) u64 64),Z5236,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u57 Z2509 57),(R Z5830 u109 109),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3591,(R (R (R Z7358 u28 28) u44 44) u108 108),Z3591,Z3591⟩⟩,⟨⟨(R Z810 u76 76),(R Z4933 u117 117),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1834,(R Z5456 u109 109),Z1834,Z1834⟩,⟨(R u62 Z2780 62),Z6180,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3830,Z7702,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R Z4181 u20 20) u84 84),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R u7 Z1145 7),(R (R Z5062 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2042,Z5608,Z2042,Z2042⟩,⟨Z3071,(R Z6557 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4683 u114 114) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1427,(R (R (R Z5153 u20 20) u84 84) u117 117),Z1427,Z1427⟩,⟨(R u62 Z2360 62),(R (R Z5747 u117 117) u120 120),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3386,Z6976,Z3386,Z3386⟩⟩,⟨⟨(R u74 Z683 74),(R (R Z4862 u76 76) u114 114),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R Z1658 u94 94),(R Z5274 u120 120),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2620,(R (R Z5860 u114 114) u120 120),Z2620,Z2620⟩,⟨Z3663,(R Z7451 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z859,(R Z4969 u93 93),Z859,Z859⟩,⟨Z1874,(R (R Z5482 u109 109) u114 114),Z1874,Z1874⟩,⟨Z2831,Z6252,Z2831,Z2831⟩,⟨Z3874,(R Z7757 u28 28),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4028 u76 76) u114 114),Z7842,(R u1 Z10 1)⟩,⟨Z1027,(R Z4996 u114 114),Z1027,Z1027⟩,⟨Z1936,(R Z5512 u93 93),Z1936,Z1936⟩,⟨(R Z2899 u64 64),Z6337,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z287,Z4364,Z287,Z287⟩,⟨Z1206,(R (R (R Z5099 u20 20) u84 84) u120 120),Z1206,Z1206⟩,⟨(R u57 Z2097 57),(R Z5643 u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3201 126),Z6680,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨(R u62 Z1520 62),(R (R Z5176 u20 20) u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u63 Z2415 63),(R (R Z5783 u117 117) u120 120),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3470,Z7193,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4891 u76 76) u114 114) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1739,(R Z5419 u93 93),Z1739,Z1739⟩,⟨Z2671,Z5976,Z2671,Z2671⟩,⟨Z3742,Z7510,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4116,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1080,(R Z5021 u109 109),Z1080,Z1080⟩,⟨Z1971,(R Z5530 u93 93),Z1971,Z1971⟩,⟨(R u121 Z2957 121),Z6432,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4443,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1277 121),(R (R (R Z5119 u20 20) u84 84) u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u74 Z2171 74),Z5691,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3318,(R (R (R Z6844 u28 28) u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R (R Z4778 u76 76) u114 114),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1585,(R Z5222 u93 93),Z1585,Z1585⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z5812 u117 117),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3527,Z7298,Z3527,Z3527⟩⟩,⟨⟨Z783,(R (R Z4916 u20 20) u84 84),Z783,Z783⟩,⟨(R u99 Z1799 99),Z5436,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2729,Z6052,Z2729,Z2729⟩,⟨Z3789,Z7641,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z4152 u20 20) u84 84),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z1123 u94 94),(R (R Z5043 u114 114) u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2013 71),(R (R (R Z5563 u93 93) u109 109) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6497,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4608 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1373,(R (R Z5136 u20 20) u84 84),Z1373,Z1373⟩,⟨Z2310,(R Z5727 u109 109),Z2310,Z2310⟩,⟨Z3351,Z6923,Z3351,Z3351⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z4832 u76 76) u114 114),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1638,Z5240,Z1638,Z1638⟩,⟨(R u121 Z2547 121),(R (R Z5840 u114 114) u120 120),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3609,Z7367,Z3609,Z3609⟩⟩,⟨⟨(R u1 Z823 1),Z4953,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 Z1847 99),Z5462,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u62 Z2787 62),(R Z6196 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3837,Z7724,Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z194,(R Z4197 u93 93),Z194,Z194⟩,⟨(R u71 Z1158 71),(R (R Z5066 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2053,(R Z5614 u120 120),Z2053,Z2053⟩,⟨Z3102,Z6572,Z3102,Z3102⟩⟩,⟨⟨(R u71 Z370 71),(R Z4724 u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1449,(R (R Z5158 u20 20) u84 84),Z1449,Z1449⟩,⟨(R u62 Z2367 62),(R Z5757 u117 117),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3424,Z6983,Z3424,Z3424⟩⟩,⟨⟨Z705,(R Z4866 u76 76),Z705,Z705⟩,⟨(R u1 Z1677 1),Z5283,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2635,(R (R Z5869 u117 117) u120 120),Z2635,Z2635⟩,⟨Z3672,Z7459,Z3672,Z3672⟩⟩,⟨⟨(R u90 Z907 90),(R (R Z4973 u93 93) u114 114),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1888,(R Z5486 u109 109),Z1888,Z1888⟩,⟨Z2837,Z6272,Z2837,Z2837⟩,⟨Z3878,(R (R (R Z7765 u28 28) u44 44) u108 108),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4052 u20 20) u84 84),(R (R Z7849 u44 44) u108 108),(R u1 Z15 1)⟩,⟨Z1046,Z5003,Z1046,Z1046⟩,⟨Z1950,(R Z5516 u93 93),Z1950,Z1950⟩,⟨(R u57 Z2935 57),Z6356,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z292,(R Z4380 u93 93),Z292,Z292⟩,⟨(R Z1229 u84 84),(R (R (R Z5104 u20 20) u84 84) u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2117 121),Z5654,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u63 Z3228 63),(R (R Z6700 u44 44) u108 108),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z503,(R (R (R Z4758 u20 20) u76 76) u84 84),Z503,Z503⟩,⟨(R u63 Z1557 63),(R (R (R Z5181 u20 20) u84 84) u114 114),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2432,(R (R Z5792 u109 109) u117 117),Z2432,Z2432⟩,⟨Z3489,(R (R (R Z7253 u28 28) u44 44) u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4898 u76 76) u117 117) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1753,(R (R Z5423 u93 93) u109 109),Z1753,Z1753⟩,⟨Z2678,(R Z5992 u28 28),Z2678,Z2678⟩,⟨Z3759,(R (R Z7535 u44 44) u108 108),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4131 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1088,Z5027,Z1088,Z1088⟩,⟨Z1975,(R (R Z5539 u93 93) u120 120),Z1975,Z1975⟩,⟨(R u121 Z2961 121),Z6448,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4459 u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u90 (R u74 Z1328 74) 90),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨(R (R Z2210 u35 35) u44 44),(R (R Z5702 u117 117) u120 120),(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,⟨Z3322,(R (R Z6859 u44 44) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4800 u76 76),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5226 u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2489,(R (R Z5819 u109 109) u117 117),Z2489,Z2489⟩,⟨Z3547,Z7320,Z3547,Z3547⟩⟩,⟨⟨Z799,Z4922,Z799,Z799⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z5440 u120 120),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2738,Z6068,Z2738,Z2738⟩,⟨Z3806,Z7654,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4160 u20 20) u84 84) u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1128 u94 94),(R Z5048 u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R (R (R Z5573 u93 93) u114 114) u117 117),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u57 Z3033 57),Z6516,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4636 u109 109) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1388,(R (R (R Z5142 u20 20) u84 84) u114 114),Z1388,Z1388⟩,⟨(R Z2319 u61 61),(R Z5735 u120 120),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3372,Z6931,Z3372,Z3372⟩⟩,⟨⟨Z654,(R Z4836 u76 76),Z654,Z654⟩,⟨Z1649,(R Z5244 u120 120),Z1649,Z1649⟩,⟨Z2576,Z5845,Z2576,Z2576⟩,⟨Z3615,Z7435,Z3615,Z3615⟩⟩,⟨⟨(R u65 Z843 65),(R Z4960 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 Z1854 99),(R Z5470 u120 120),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u126 Z2818 126),(R (R Z6220 u44 44) u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3860,Z7730,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4223 u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5070 u20 20) u84 84) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2069,(R (R Z5626 u109 109) u114 114),Z2069,Z2069⟩,⟨(R Z3119 u122 122),Z6592,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4738 u76 76),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1459,(R (R (R Z5162 u20 20) u84 84) u120 120),Z1459,Z1459⟩,⟨(R u126 Z2388 126),(R (R Z5762 u109 109) u114 114),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3434,(R Z6995 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4876 u76 76) u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1694 65),(R (R Z5289 u109 109) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u99 Z2647 99),Z5894,(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3708,Z7466,Z3708,Z3708⟩⟩,⟨⟨(R Z940 u20 20),(R Z4977 u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1897,(R Z5494 u114 114),Z1897,Z1897⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6284,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨Z3882,Z7773,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4087,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1072 u117 117),(R Z5008 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1956,(R Z5521 u93 93),Z1956,Z1956⟩,⟨(R u57 Z2940 57),Z6384,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z296,(R (R Z4407 u93 93) u117 117),Z296,Z296⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R (R Z5109 u20 20) u84 84) u93 93) u114 114),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2131 u109 109),(R Z5669 u120 120),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z6775 u44 44) u108 108),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z518,(R (R (R (R Z4762 u20 20) u76 76) u84 84) u114 114),Z518,Z518⟩,⟨(R u63 Z1563 63),(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R (R Z2450 u109 109) u127 127),Z5797,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3501,Z7263,Z3501,Z3501⟩⟩,⟨⟨Z770,(R (R (R Z4907 u20 20) u84 84) u93 93),Z770,Z770⟩,⟨(R Z1761 u114 114),(R (R Z5427 u93 93) u117 117),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R (R Z2713 u114 114) u120 120),(R (R Z6016 u44 44) u108 108),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3764,(R (R (R Z7593 u28 28) u44 44) u108 108),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4136 u20 20) u84 84) u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1103,(R (R Z5033 u109 109) u120 120),Z1103,Z1103⟩,⟨(R u7 Z1986 7),(R (R Z5548 u93 93) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6472,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),Z4528,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1353,(R (R Z5128 u20 20) u84 84),Z1353,Z1353⟩,⟨(R u99 Z2230 99),Z5710,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3326,(R (R Z6879 u44 44) u108 108),Z3326,Z3326⟩⟩,⟨⟨Z609,(R (R Z4814 u76 76) u93 93),Z609,Z609⟩,⟨Z1608,(R Z5230 u93 93),Z1608,Z1608⟩,⟨Z2504,(R (R (R Z5824 u109 109) u114 114) u117 117),Z2504,Z2504⟩,⟨Z3574,(R (R Z7339 u44 44) u108 108),Z3574,Z3574⟩⟩,⟨⟨(R Z806 u76 76),(R Z4929 u109 109),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z5446 u109 109),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R Z2744 u61 61),Z6092,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3826,(R (R Z7683 u44 44) u108 108),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z163,(R (R (R Z4173 u20 20) u84 84) u117 117),Z163,Z163⟩,⟨(R u7 Z1137 7),(R (R Z5058 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2031,(R (R (R Z5581 u93 93) u117 117) u120 120),Z2031,Z2031⟩,⟨(R u121 Z3048 121),(R Z6533 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4663 u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1392,(R (R (R Z5149 u20 20) u84 84) u109 109),Z1392,Z1392⟩,⟨(R u62 Z2351 62),(R (R Z5740 u114 114) u120 120),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3378,Z6957,Z3378,Z3378⟩⟩,⟨⟨Z676,(R (R Z4851 u76 76) u109 109),Z676,Z676⟩,⟨(R Z1653 u94 94),(R Z5264 u117 117),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2584,(R (R Z5854 u114 114) u120 120),Z2584,Z2584⟩,⟨Z3619,Z7442,Z3619,Z3619⟩⟩,⟨⟨(R u65 Z851 65),Z4964,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1863,Z5476,Z1863,Z1863⟩,⟨(R u63 Z2827 63),Z6236,(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z3864,(R Z7742 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4315 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5090 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2079 u120 120),(R Z5630 u109 109),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u62 Z3190 62),Z6620,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4744 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1470 u61 61),(R (R (R Z5167 u20 20) u84 84) u109 109),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u126 Z2394 126),(R Z5768 u114 114),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3445,(R (R Z7005 u44 44) u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4881 u76 76) u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5296,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u99 Z2656 99),Z5918,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3719,(R (R Z7483 u44 44) u108 108),Z3719,Z3719⟩⟩,⟨⟨Z958,Z4982,Z958,Z958⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5499 u117 117),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6304,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z3886,(R (R Z7792 u44 44) u108 108),Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3996 u76 76) u93 93),(R (R Z7813 u44 44) u108 108),(R u1 Z5 1)⟩,⟨(R (R Z968 u67 67) u84 84),(R Z4987 u117 117),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1927,(R Z5509 u93 93),Z1927,Z1927⟩,⟨Z2888,Z6328,Z2888,Z2888⟩⟩,⟨⟨Z269,Z4343,Z269,Z269⟩,⟨Z1202,(R (R (R Z5096 u20 20) u84 84) u114 114),Z1202,Z1202⟩,⟨(R u57 Z2086 57),Z5636,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3195 126),Z6668,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R Z4749 u76 76),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨(R u62 Z1510 62),(R (R Z5173 u20 20) u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2405,(R Z5777 u114 114),Z2405,Z2405⟩,⟨Z3456,Z7176,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z739 71),(R Z4887 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1724,(R (R Z5307 u117 117) u120 120),Z1724,Z1724⟩,⟨Z2667,Z5964,Z2667,Z2667⟩,⟨Z3738,Z7488,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4107 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1077,(R Z5017 u117 117),Z1077,Z1077⟩,⟨Z1966,(R (R Z5526 u93 93) u114 114),Z1966,Z1966⟩,⟨(R u121 Z2954 121),(R Z6412 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4435,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5116 u20 20) u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R (R Z2160 u10 10) u44 44),(R (R Z5683 u109 109) u117 117),(R (R Z2160 u10 10) u44 44),(R (R Z2160 u10 10) u44 44)⟩,⟨(R u126 Z3303 126),(R Z6839 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z4771 u76 76),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u63 Z1572 63),Z5215,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2458,(R Z5805 u114 114),Z2458,Z2458⟩,⟨Z3521,(R (R Z7287 u44 44) u108 108),Z3521,Z3521⟩⟩,⟨⟨Z779,(R (R (R Z4913 u20 20) u84 84) u109 109),Z779,Z779⟩,⟨(R u99 Z1794 99),Z5433,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6040,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,⟨Z3782,(R (R Z7628 u44 44) u108 108),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z4145 u20 20) u84 84),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1114,(R Z5039 u120 120),Z1114,Z1114⟩,⟨(R u71 Z2007 71),(R (R Z5559 u93 93) u109 109),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3020 57),Z6492,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4576 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1365 u28 28),(R (R Z5133 u20 20) u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2302,(R Z5722 u120 120),Z2302,Z2302⟩,⟨Z3337,Z6920,Z3337,Z3337⟩⟩,⟨⟨Z623,(R Z4826 u76 76),Z623,Z623⟩,⟨(R (R Z1631 u28 28) u64 64),Z5237,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u57 Z2512 57),(R (R (R Z5832 u109 109) u117 117) u120 120),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3594,(R Z7359 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z811,(R Z4934 u120 120),Z811,Z811⟩,⟨Z1837,(R Z5458 u114 114),Z1837,Z1837⟩,⟨(R u62 Z2781 62),Z6184,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3832,Z7703,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z4183 u20 20) u84 84),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u7 Z1146 7),(R (R Z5063 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2044,(R Z5609 u109 109),Z2044,Z2044⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z6560 u28 28),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4684 u114 114) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u90 Z1433 90),(R (R (R Z5154 u20 20) u84 84) u120 120),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u62 Z2362 62),(R Z5748 u117 117),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3388,(R (R Z6978 u44 44) u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u74 Z689 74),(R Z4863 u76 76),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1659,(R Z5277 u109 109),Z1659,Z1659⟩,⟨Z2626,(R (R Z5863 u117 117) u120 120),Z2626,Z2626⟩,⟨Z3666,Z7456,Z3666,Z3666⟩⟩,⟨⟨Z864,(R Z4970 u93 93),Z864,Z864⟩,⟨Z1876,(R Z5483 u109 109),Z1876,Z1876⟩,⟨(R u63 Z2833 63),(R Z6256 u28 28),(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨Z3875,(R Z7761 u28 28),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4036 u76 76) u117 117),(R (R Z7844 u44 44) u108 108),(R u1 Z11 1)⟩,⟨Z1032,(R Z4998 u117 117),Z1032,Z1032⟩,⟨Z1937,(R (R Z5513 u93 93) u109 109),Z1937,Z1937⟩,⟨(R Z2900 u64 64),Z6340,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z288,(R Z4369 u93 93),Z288,Z288⟩,⟨(R Z1207 u20 20),(R (R Z5100 u20 20) u84 84),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u57 Z2099 57),(R Z5644 u120 120),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3202 126),Z6688,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R (R (R Z4755 u20 20) u76 76) u84 84),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨Z1553,(R (R (R Z5178 u20 20) u84 84) u114 114),Z1553,Z1553⟩,⟨(R u63 Z2417 63),(R Z5786 u120 120),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3471,Z7199,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4892 u76 76) u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1740,(R Z5420 u93 93),Z1740,Z1740⟩,⟨Z2672,Z5980,Z2672,Z2672⟩,⟨Z3754,Z7513,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4121 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1081,Z5022,Z1081,Z1081⟩,⟨Z1972,(R (R Z5534 u93 93) u109 109),Z1972,Z1972⟩,⟨(R u121 Z2958 121),(R (R Z6436 u44 44) u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4447 u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u90 Z1316 90),(R (R Z5120 u20 20) u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u74 Z2180 74),(R (R Z5694 u114 114) u117 117),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3319,(R Z6846 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z545 u67 67),(R (R Z4781 u76 76) u120 120),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R Z1600 u93 93),(R Z5223 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2478 u64 64),(R Z5814 u120 120),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3531,Z7304,Z3531,Z3531⟩⟩,⟨⟨Z788,(R (R (R Z4917 u20 20) u84 84) u117 117),Z788,Z788⟩,⟨(R u99 Z1803 99),(R Z5437 u114 114),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨Z2731,Z6056,Z2731,Z2731⟩,⟨Z3801,(R (R (R Z7648 u28 28) u44 44) u108 108),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z4156 u20 20) u84 84),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1124 u94 94),(R (R Z5044 u114 114) u120 120),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R (R Z5568 u93 93) u117 117),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6500,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4623 u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1374,(R (R Z5138 u20 20) u84 84),Z1374,Z1374⟩,⟨Z2313,(R (R Z5729 u109 109) u120 120),Z2313,Z2313⟩,⟨Z3352,Z6926,Z3352,Z3352⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4833 u76 76),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1639,(R Z5241 u114 114),Z1639,Z1639⟩,⟨(R u121 Z2548 121),(R Z5841 u114 114),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3610,(R (R Z7393 u44 44) u108 108),Z3610,Z3610⟩⟩,⟨⟨(R u1 Z828 1),Z4954,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u99 Z1848 99),(R Z5467 u114 114),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u62 Z2789 62),Z6200,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3854,(R (R Z7727 u44 44) u108 108),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4199 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5067 u20 20) u84 84) u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2057,(R Z5617 u109 109),Z2057,Z2057⟩,⟨Z3106,Z6580,Z3106,Z3106⟩⟩,⟨⟨Z387,(R (R (R Z4733 u20 20) u76 76) u84 84),Z387,Z387⟩,⟨Z1450,(R (R (R Z5159 u20 20) u84 84) u114 114),Z1450,Z1450⟩,⟨(R u62 Z2368 62),(R Z5758 u120 120),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3425,(R (R Z6988 u44 44) u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4868 u76 76) u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1678 1),(R Z5285 u109 109),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u99 Z2642 99),Z5874,(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3689,Z7460,Z3689,Z3689⟩⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R Z4974 u93 93),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1893,(R Z5488 u114 114),Z1893,Z1893⟩,⟨(R u63 Z2839 63),Z6276,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3879,(R Z7766 u28 28),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4069,(R (R Z7851 u44 44) u108 108),(R u1 Z16 1)⟩,⟨Z1047,(R Z5004 u109 109),Z1047,Z1047⟩,⟨Z1953,(R (R Z5517 u93 93) u117 117),Z1953,Z1953⟩,⟨(R u57 Z2936 57),Z6360,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z293,(R (R Z4391 u93 93) u109 109),Z293,Z293⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5105 u20 20) u84 84) u93 93),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 Z2119 121),(R Z5655 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u63 Z3229 63),Z6704,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z512,(R (R (R Z4759 u20 20) u76 76) u84 84),Z512,Z512⟩,⟨Z1558,(R (R (R Z5183 u20 20) u84 84) u117 117),Z1558,Z1558⟩,⟨Z2434,(R (R Z5793 u109 109) u120 120),Z2434,Z2434⟩,⟨Z3491,(R Z7254 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z754,(R (R Z4901 u76 76) u120 120),Z754,Z754⟩,⟨Z1756,(R Z5424 u93 93),Z1756,Z1756⟩,⟨Z2680,Z5996,Z2680,Z2680⟩,⟨Z3760,Z7536,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4132 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1089,(R Z5029 u109 109),Z1089,Z1089⟩,⟨Z1976,(R Z5540 u93 93),Z1976,Z1976⟩,⟨(R u121 Z2962 121),Z6452,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4516,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R Z5124 u20 20) u84 84) u120 120),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2212 u44 44),(R Z5703 u117 117),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3323,Z6861,Z3323,Z3323⟩⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),(R Z4801 u76 76),(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,⟨(R Z1604 u127 127),(R (R Z5227 u93 93) u109 109),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2501 u108 108),(R (R Z5820 u109 109) u120 120),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3548,Z7332,Z3548,Z3548⟩⟩,⟨⟨Z800,(R Z4923 u93 93),Z800,Z800⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5441,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R Z2740 u61 61),Z6080,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3808,Z7659,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4161 u20 20) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1129,(R (R Z5051 u117 117) u120 120),Z1129,Z1129⟩,⟨(R u99 (R u71 Z2022 71) 99),(R (R (R Z5574 u93 93) u114 114) u120 120),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u57 Z3034 57),(R (R Z6520 u44 44) u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4639 u109 109) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1389,(R (R (R Z5144 u20 20) u84 84) u117 117),Z1389,Z1389⟩,⟨(R Z2320 u61 61),Z5736,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3373,(R (R Z6942 u44 44) u108 108),Z3373,Z3373⟩⟩,⟨⟨Z655,(R Z4839 u76 76),Z655,Z655⟩,⟨Z1650,Z5245,Z1650,Z1650⟩,⟨Z2579,(R (R Z5847 u117 117) u120 120),Z2579,Z2579⟩,⟨Z3616,Z7439,Z3616,Z3616⟩⟩,⟨⟨(R u65 Z845 65),Z4961,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1856,Z5471,Z1856,Z1856⟩,⟨(R (R (R Z2821 u114 114) u117 117) u120 120),Z6224,(R (R (R Z2821 u114 114) u117 117) u120 120),(R (R (R Z2821 u114 114) u117 117) u120 120)⟩,⟨Z3861,(R (R (R Z7737 u28 28) u44 44) u108 108),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4227,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z5071 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2074,(R Z5627 u109 109),Z2074,Z2074⟩,⟨(R (R Z3120 u108 108) u122 122),Z6596,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4739 u76 76),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1461,(R (R Z5163 u20 20) u84 84),Z1461,Z1461⟩,⟨(R u126 Z2390 126),(R (R Z5764 u109 109) u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3437,(R Z6996 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4877 u76 76) u109 109) u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1695 65),(R Z5290 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u99 Z2649 99),Z5898,(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3710,Z7467,Z3710,Z3710⟩⟩,⟨⟨(R Z941 u20 20),Z4979,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1898,(R (R Z5495 u114 114) u117 117),Z1898,Z1898⟩,⟨(R (R Z2874 u117 117) u120 120),Z6292,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨Z3883,Z7775,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4091 u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5009 u120 120),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1961,(R Z5522 u93 93),Z1961,Z1961⟩,⟨(R u57 Z2941 57),Z6392,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z297,(R (R Z4408 u93 93) u117 117),Z297,Z297⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2136,Z5670,Z2136,Z2136⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6788,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z519,(R (R (R Z4763 u20 20) u76 76) u84 84),Z519,Z519⟩,⟨Z1564,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1564,Z1564⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z5798 u117 117),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3503,(R (R Z7268 u44 44) u108 108),Z3503,Z3503⟩⟩,⟨⟨Z771,(R (R Z4908 u20 20) u84 84),Z771,Z771⟩,⟨(R Z1762 u114 114),(R (R Z5428 u93 93) u120 120),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6020,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,⟨Z3775,(R Z7594 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4137 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1105,(R Z5034 u109 109),Z1105,Z1105⟩,⟨(R u7 Z1987 7),(R Z5549 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6476,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4539 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1358,(R (R Z5129 u20 20) u84 84),Z1358,Z1358⟩,⟨(R u99 Z2233 99),(R Z5713 u117 117),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3327,(R (R Z6880 u44 44) u108 108),Z3327,Z3327⟩⟩,⟨⟨Z615,(R (R (R Z4820 u76 76) u93 93) u114 114),Z615,Z615⟩,⟨Z1614,(R (R Z5231 u93 93) u117 117),Z1614,Z1614⟩,⟨(R Z2505 u108 108),(R (R (R Z5825 u109 109) u114 114) u120 120),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3575,(R Z7343 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R Z807 u76 76),Z4930,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1818,(R Z5448 u114 114),Z1818,Z1818⟩,⟨Z2772,Z6100,Z2772,Z2772⟩,⟨Z3827,(R (R (R Z7693 u28 28) u44 44) u108 108),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z4175 u20 20) u84 84) u117 117),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1139 7),(R (R (R Z5059 u20 20) u84 84) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2035,(R (R Z5582 u93 93) u117 117),Z2035,Z2035⟩,⟨(R u121 Z3058 121),(R Z6548 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4679 u114 114) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1393,(R (R Z5150 u20 20) u84 84),Z1393,Z1393⟩,⟨(R u62 Z2354 62),(R Z5741 u114 114),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3382,(R Z6961 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z678 u10 10),(R Z4854 u76 76),(R Z678 u10 10),(R Z678 u10 10)⟩,⟨(R Z1654 u94 94),(R Z5265 u120 120),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2585,(R Z5855 u114 114),Z2585,Z2585⟩,⟨Z3620,Z7443,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z853 65),(R Z4966 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1870 u108 108),(R Z5478 u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2828,Z6240,Z2828,Z2828⟩,⟨Z3866,(R Z7743 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z247,(R Z4316 u93 93),Z247,Z247⟩,⟨(R u71 Z1175 71),(R (R Z5091 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2080 u120 120),(R Z5632 u114 114),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u62 Z3191 62),Z6628,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4745 u76 76) u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1471 u61 61),(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2401,(R Z5770 u117 117),Z2401,Z2401⟩,⟨Z3446,(R (R Z7012 u44 44) u108 108),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4883 u76 76) u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1703 65),(R Z5298 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u99 Z2658 99),Z5930,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3722,(R (R Z7484 u44 44) u108 108),Z3722,Z3722⟩⟩,⟨⟨Z961,(R Z4983 u109 109),Z961,Z961⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5500 u120 120),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2879,Z6308,Z2879,Z2879⟩,⟨(R Z3976 u76 76),(R (R Z7793 u44 44) u108 108),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3999 u76 76),(R (R Z7814 u44 44) u108 108),(R u1 Z6 1)⟩,⟨(R Z969 u67 67),(R Z4988 u120 120),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1928,(R Z5510 u93 93),Z1928,Z1928⟩,⟨Z2890,Z6332,Z2890,Z2890⟩⟩,⟨⟨Z270,(R Z4356 u117 117),Z270,Z270⟩,⟨(R Z1203 u20 20),(R (R Z5097 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 Z2089 57),(R (R Z5639 u114 114) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3197 126),Z6672,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨(R u62 Z1515 62),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u63 Z2407 63),(R Z5779 u117 117),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3458,Z7179,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4889 u76 76) u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1726,(R Z5308 u117 117),Z1726,Z1726⟩,⟨Z2668,Z5968,Z2668,Z2668⟩,⟨Z3739,Z7503,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4108 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1078,(R Z5018 u120 120),Z1078,Z1078⟩,⟨Z1968,(R (R Z5528 u93 93) u117 117),Z1968,Z1968⟩,⟨(R u121 Z2955 121),Z6416,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4439 u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5117 u20 20) u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R (R Z2162 u10 10) u44 44),(R (R Z5684 u109 109) u120 120),(R (R Z2162 u10 10) u44 44),(R (R Z2162 u10 10) u44 44)⟩,⟨(R u126 Z3306 126),(R Z6840 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R Z4774 u76 76),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1574,(R Z5216 u114 114),Z1574,Z1574⟩,⟨Z2463,(R Z5807 u117 117),Z2463,Z2463⟩,⟨Z3522,(R (R Z7288 u44 44) u108 108),Z3522,Z3522⟩⟩,⟨⟨Z780,(R (R Z4914 u20 20) u84 84),Z780,Z780⟩,⟨(R u99 Z1796 99),Z5434,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2722,Z6044,Z2722,Z2722⟩,⟨Z3784,Z7634,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4147 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1115,Z5040,Z1115,Z1115⟩,⟨(R u99 (R u71 Z2010 71) 99),(R (R (R Z5560 u93 93) u109 109) u114 114),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u57 Z3021 57),(R Z6493 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4595,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1370,(R (R (R Z5134 u20 20) u84 84) u117 117),Z1370,Z1370⟩,⟨Z2304,Z5723,Z2304,Z2304⟩,⟨Z3339,Z6921,Z3339,Z3339⟩⟩,⟨⟨Z625,(R Z4829 u76 76),Z625,Z625⟩,⟨(R (R Z1632 u28 28) u64 64),Z5238,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u57 Z2518 57),(R (R Z5835 u109 109) u120 120),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3595,(R Z7360 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u1 Z814 1),Z4935,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1839 u35 35) u44 44),Z5459,(R (R Z1839 u35 35) u44 44),(R (R Z1839 u35 35) u44 44)⟩,⟨(R u62 Z2783 62),Z6188,(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3833,(R (R Z7708 u44 44) u108 108),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z4184 u20 20) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1148 7),(R (R Z5064 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2047,Z5610,Z2047,Z2047⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6564 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4711 u117 117) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5155 u20 20) u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u62 Z2364 62),(R Z5750 u120 120),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3390,Z6979,Z3390,Z3390⟩⟩,⟨⟨(R u74 Z696 74),(R (R Z4864 u76 76) u117 117),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨(R u1 Z1666 1),Z5278,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2631,(R Z5864 u117 117),Z2631,Z2631⟩,⟨Z3670,(R (R Z7457 u44 44) u108 108),Z3670,Z3670⟩⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R Z4971 u93 93) u109 109),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1879,(R (R Z5484 u109 109) u117 117),Z1879,Z1879⟩,⟨(R u63 Z2834 63),Z6260,(R u63 Z2834 63),(R u63 Z2834 63)⟩,⟨Z3876,(R (R (R Z7763 u28 28) u44 44) u108 108),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4044 u76 76),(R (R Z7845 u44 44) u108 108),(R u1 Z12 1)⟩,⟨Z1041,(R Z4999 u120 120),Z1041,Z1041⟩,⟨Z1939,(R Z5514 u93 93),Z1939,Z1939⟩,⟨(R Z2904 u64 64),Z6348,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z289,(R Z4371 u93 93),Z289,Z289⟩,⟨Z1210,(R (R (R Z5102 u20 20) u84 84) u93 93),Z1210,Z1210⟩,⟨Z2105,(R (R Z5647 u117 117) u120 120),Z2105,Z2105⟩,⟨(R u126 Z3207 126),(R (R Z6692 u44 44) u108 108),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R (R (R Z4756 u20 20) u76 76) u84 84),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨Z1554,(R (R (R (R Z5179 u20 20) u84 84) u114 114) u117 117),Z1554,Z1554⟩,⟨(R u63 Z2418 63),(R (R Z5790 u109 109) u114 114),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3472,(R (R Z7244 u44 44) u108 108),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4894 u76 76) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1743,(R Z5421 u93 93),Z1743,Z1743⟩,⟨Z2674,Z5984,Z2674,Z2674⟩,⟨Z3756,(R (R Z7518 u44 44) u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4123 u20 20) u84 84),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1082,Z5024,Z1082,Z1082⟩,⟨Z1973,(R Z5537 u93 93),Z1973,Z1973⟩,⟨(R u121 Z2959 121),Z6440,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4455 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u90 (R u74 Z1317 74) 90),(R (R (R Z5121 u20 20) u84 84) u114 114),(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R Z5695 u114 114) u120 120),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3320,(R (R Z6852 u44 44) u108 108),Z3320,Z3320⟩⟩,⟨⟨Z551,(R Z4782 u76 76),Z551,Z551⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5224 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R Z2480 u44 44) u64 64),(R (R Z5817 u109 109) u114 114),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3545,Z7308,Z3545,Z3545⟩⟩,⟨⟨Z794,(R (R (R Z4918 u20 20) u84 84) u120 120),Z794,Z794⟩,⟨(R u99 Z1805 99),Z5438,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2732,Z6060,Z2732,Z2732⟩,⟨Z3803,(R Z7650 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4157 u20 20) u84 84) u109 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1126 u94 94),(R Z5045 u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2018 71),(R (R Z5569 u93 93) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6504,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4627 u109 109) u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1375,(R (R (R Z5140 u20 20) u84 84) u109 109),Z1375,Z1375⟩,⟨(R Z2316 u61 61),(R Z5730 u109 109),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3353,(R (R Z6928 u44 44) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z4834 u76 76) u117 117),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1640,Z5242,Z1640,Z1640⟩,⟨(R (R Z2556 u114 114) u117 117),(R Z5843 u117 117),(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,⟨Z3613,(R (R Z7407 u44 44) u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u1 Z830 1),Z4955,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u99 Z1850 99),Z5468,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u62 Z2790 62),Z6212,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3858,(R (R Z7728 u44 44) u108 108),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4203,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z5068 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2061,Z5623,Z2061,Z2061⟩,⟨Z3115,Z6584,Z3115,Z3115⟩⟩,⟨⟨(R u1 Z398 1),(R Z4734 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1455,(R (R Z5160 u20 20) u84 84),Z1455,Z1455⟩,⟨Z2370,Z5759,Z2370,Z2370⟩,⟨Z3427,Z6990,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z710 7),(R Z4869 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R Z5286 u109 109) u114 114),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2643,Z5878,Z2643,Z2643⟩,⟨Z3706,(R (R Z7464 u44 44) u108 108),Z3706,Z3706⟩⟩,⟨⟨Z917,(R (R Z4975 u93 93) u117 117),Z917,Z917⟩,⟨Z1894,(R Z5491 u120 120),Z1894,Z1894⟩,⟨(R u63 Z2840 63),(R (R Z6280 u44 44) u108 108),(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z3880,(R Z7768 u28 28),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4080,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1049,(R Z5006 u114 114),Z1049,Z1049⟩,⟨Z1954,(R (R Z5518 u93 93) u120 120),Z1954,Z1954⟩,⟨(R u57 Z2937 57),(R Z6364 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z294,(R (R Z4392 u93 93) u109 109),Z294,Z294⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R (R Z5107 u20 20) u84 84) u93 93) u109 109),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 Z2123 121),Z5661,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u63 Z3230 63),Z6708,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z514,(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109),Z514,Z514⟩,⟨Z1559,(R (R (R Z5184 u20 20) u84 84) u120 120),Z1559,Z1559⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z5794 u109 109),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3498,(R Z7255 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z758,(R (R Z4904 u20 20) u84 84),Z758,Z758⟩,⟨(R Z1759 u114 114),(R (R Z5425 u93 93) u114 114),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2683,Z6008,Z2683,Z2683⟩,⟨Z3762,(R (R Z7542 u44 44) u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4133 u20 20) u84 84) u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1093,(R (R Z5030 u109 109) u114 114),Z1093,Z1093⟩,⟨Z1977,(R Z5546 u93 93),Z1977,Z1977⟩,⟨(R u121 Z2963 121),(R Z6456 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4523 u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1341,(R (R Z5125 u20 20) u84 84),Z1341,Z1341⟩,⟨(R (R Z2213 u35 35) u44 44),(R Z5705 u120 120),(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,⟨Z3324,Z6862,Z3324,Z3324⟩⟩,⟨⟨Z599,(R Z4808 u76 76),Z599,Z599⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5228 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2502 u108 108),(R Z5821 u109 109),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3550,(R Z7333 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z804,Z4924,Z804,Z804⟩,⟨(R u99 (R Z1815 u67 67) 99),Z5443,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R Z2741 u61 61),Z6084,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3809,(R (R Z7663 u44 44) u108 108),Z3809,Z3809⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4164 u20 20) u84 84),Z141,Z141⟩,⟨(R u7 Z1132 7),(R Z5052 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2023 71),(R (R Z5575 u93 93) u114 114),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3046 121),Z6524,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4659 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1390,(R (R (R Z5145 u20 20) u84 84) u120 120),Z1390,Z1390⟩,⟨(R Z2321 u61 61),(R Z5738 u114 114),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3375,Z6950,Z3375,Z3375⟩⟩,⟨⟨Z656,(R Z4840 u76 76),Z656,Z656⟩,⟨Z1651,(R Z5260 u109 109),Z1651,Z1651⟩,⟨Z2581,(R Z5848 u117 117),Z2581,Z2581⟩,⟨Z3617,(R (R Z7440 u44 44) u108 108),Z3617,Z3617⟩⟩,⟨⟨(R u65 Z847 65),(R Z4962 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1857,Z5474,Z1857,Z1857⟩,⟨Z2825,Z6228,Z2825,Z2825⟩,⟨Z3862,(R Z7738 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4240 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5088 u20 20) u84 84) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2077 u120 120),(R (R Z5628 u109 109) u117 117),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R Z3121 u108 108) u122 122),Z6600,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4742 u76 76),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1464,(R (R (R Z5165 u20 20) u84 84) u109 109),Z1464,Z1464⟩,⟨(R u126 Z2391 126),(R (R Z5765 u109 109) u120 120),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3441,(R (R (R Z6997 u28 28) u44 44) u108 108),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4878 u76 76) u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5292 u114 114),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u99 Z2651 99),Z5906,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3713,Z7481,Z3713,Z3713⟩⟩,⟨⟨(R Z942 u20 20),Z4980,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1919 u109 109),(R (R Z5496 u114 114) u120 120),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6296,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨Z3884,(R (R Z7787 u44 44) u108 108),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4092 u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5010,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1962,(R Z5523 u93 93),Z1962,Z1962⟩,⟨(R u57 Z2945 57),Z6400,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z298,(R (R Z4411 u93 93) u120 120),Z298,Z298⟩,⟨Z1235,(R (R (R (R Z5112 u20 20) u84 84) u93 93) u120 120),Z1235,Z1235⟩,⟨Z2141,(R Z5672 u109 109),Z2141,Z2141⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6790,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z532,(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),Z532,Z532⟩,⟨Z1565,(R (R (R Z5190 u20 20) u84 84) u120 120),Z1565,Z1565⟩,⟨(R Z2452 u127 127),(R Z5799 u120 120),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3505,Z7270,Z3505,Z3505⟩⟩,⟨⟨Z774,(R (R Z4909 u20 20) u84 84),Z774,Z774⟩,⟨(R Z1763 u114 114),(R Z5429 u93 93),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6024,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,⟨Z3776,(R (R Z7601 u44 44) u108 108),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z4139 u20 20) u84 84),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1106,(R Z5036 u114 114),Z1106,Z1106⟩,⟨(R u7 Z1992 7),(R (R Z5553 u93 93) u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6480 u44 44) u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4540 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1360,(R (R (R Z5130 u20 20) u84 84) u109 109),Z1360,Z1360⟩,⟨(R Z2238 u108 108),(R Z5714 u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3331,(R Z6907 u28 28),Z3331,Z3331⟩⟩,⟨⟨Z618,(R (R (R Z4822 u76 76) u93 93) u117 117),Z618,Z618⟩,⟨Z1620,(R (R Z5232 u93 93) u120 120),Z1620,Z1620⟩,⟨(R Z2506 u108 108),(R (R Z5826 u109 109) u114 114),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3579,Z7344,Z3579,Z3579⟩⟩,⟨⟨Z808,(R Z4931 u114 114),Z808,Z808⟩,⟨Z1830,(R Z5451 u120 120),Z1830,Z1830⟩,⟨(R u62 Z2774 62),Z6172,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3828,Z7699,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (R Z4176 u20 20) u84 84) u117 117),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1141 7),(R (R Z5060 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2036,(R (R Z5584 u93 93) u120 120),Z2036,Z2036⟩,⟨(R u121 Z3059 121),(R Z6552 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4680 u114 114) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u90 Z1421 90),(R (R (R Z5151 u20 20) u84 84) u114 114),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u62 Z2356 62),(R Z5744 u120 120),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3384,(R Z6972 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u74 Z679 74),(R (R Z4856 u76 76) u120 120),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R Z1655 u94 94),Z5266,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2586,(R (R (R Z5857 u114 114) u117 117) u120 120),Z2586,Z2586⟩,⟨Z3653,(R Z7444 u28 28),Z3653,Z3653⟩⟩,⟨⟨(R u65 Z854 65),(R Z4967 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,Z5479,Z1871,Z1871⟩,⟨Z2829,Z6244,Z2829,Z2829⟩,⟨Z3868,(R Z7746 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z259,Z4319,Z259,Z259⟩,⟨Z1177,(R (R Z5092 u20 20) u84 84),Z1177,Z1177⟩,⟨(R Z2081 u120 120),Z5633,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u62 Z3192 62),Z6656,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4746 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1472 u61 61),(R (R (R (R Z5169 u20 20) u84 84) u109 109) u120 120),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2402,(R Z5774 u114 114),Z2402,Z2402⟩,⟨Z3451,(R (R Z7023 u44 44) u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u7 Z725 7),(R Z4884 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1704 65),(R (R Z5299 u114 114) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u99 Z2659 99),Z5942,(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3733,(R (R Z7485 u44 44) u108 108),Z3733,Z3733⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z4984,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1924,(R (R Z5503 u117 117) u120 120),Z1924,Z1924⟩,⟨Z2882,(R Z6312 u28 28),Z2882,Z2882⟩,⟨(R (R (R Z3979 u20 20) u76 76) u84 84),Z7794,(R (R (R Z3979 u20 20) u76 76) u84 84),(R (R (R Z3979 u20 20) u76 76) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4023 u76 76),(R (R Z7838 u44 44) u108 108),(R u1 Z7 1)⟩,⟨Z1023,Z4989,Z1023,Z1023⟩,⟨Z1931,(R Z5511 u93 93),Z1931,Z1931⟩,⟨Z2897,(R (R Z6336 u44 44) u108 108),Z2897,Z2897⟩⟩,⟨⟨Z271,(R Z4359 u120 120),Z271,Z271⟩,⟨(R Z1205 u20 20),(R (R (R Z5098 u20 20) u84 84) u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u57 Z2095 57),(R Z5641 u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3198 126),(R (R Z6676 u44 44) u108 108),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u74 Z484 74),(R (R (R Z4753 u20 20) u76 76) u84 84),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R u62 Z1516 62),(R (R (R Z5175 u20 20) u84 84) u120 120),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u63 Z2413 63),(R Z5780 u120 120),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3469,(R (R Z7184 u44 44) u108 108),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4890 u76 76) u114 114) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1729,(R Z5418 u93 93),Z1729,Z1729⟩,⟨Z2669,Z5972,Z2669,Z2669⟩,⟨Z3741,(R (R Z7508 u44 44) u108 108),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4111 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1079,Z5019,Z1079,Z1079⟩,⟨Z1969,(R (R Z5529 u93 93) u120 120),Z1969,Z1969⟩,⟨(R u121 Z2956 121),Z6428,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4440 u109 109),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1276 121),(R (R Z5118 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u74 Z2169 74),(R Z5685 u109 109),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6843 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z4777 u76 76),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1584,Z5220,Z1584,Z1584⟩,⟨(R (R Z2475 u44 44) u64 64),(R (R Z5811 u117 117) u120 120),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3524,(R (R Z7289 u44 44) u108 108),Z3524,Z3524⟩⟩,⟨⟨Z782,(R (R (R Z4915 u20 20) u84 84) u114 114),Z782,Z782⟩,⟨(R u99 Z1797 99),(R Z5435 u109 109),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2723,Z6048,Z2723,Z2723⟩,⟨Z3787,(R (R Z7639 u44 44) u108 108),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4151 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1118,(R Z5042 u114 114),Z1118,Z1118⟩,⟨(R u71 Z2012 71),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3022 57),(R Z6496 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4607 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1372,(R (R (R Z5135 u20 20) u84 84) u120 120),Z1372,Z1372⟩,⟨Z2306,(R Z5725 u109 109),Z2306,Z2306⟩,⟨Z3341,(R Z6922 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4830 u76 76) u109 109),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1637,(R Z5239 u109 109),Z1637,Z1637⟩,⟨(R u57 Z2524 57),(R (R Z5839 u114 114) u117 117),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3596,Z7364,Z3596,Z3596⟩⟩,⟨⟨(R u1 Z817 1),(R Z4952 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 Z1845 99),(R Z5461 u120 120),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u62 Z2786 62),Z6192,(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3835,(R (R Z7723 u44 44) u108 108),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z4195,(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1149 7),(R (R (R Z5065 u20 20) u84 84) u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2052,(R Z5613 u117 117),Z2052,Z2052⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6568 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4712 u117 117) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1448,(R (R (R Z5157 u20 20) u84 84) u109 109),Z1448,Z1448⟩,⟨(R u62 Z2365 62),(R Z5755 u114 114),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3422,Z6980,Z3422,Z3422⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4865 u76 76) u120 120),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u1 Z1668 1),(R Z5279 u114 114),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2634 u35 35),(R Z5866 u120 120),(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3671,Z7458,Z3671,Z3671⟩⟩,⟨⟨(R u90 Z895 90),(R Z4972 u93 93),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1885,(R (R Z5485 u109 109) u120 120),Z1885,Z1885⟩,⟨(R u63 Z2836 63),Z6264,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3877,(R (R (R Z7764 u28 28) u44 44) u108 108),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4051 u20 20) u84 84),Z7846,(R u1 Z13 1)⟩,⟨Z1044,Z5002,Z1044,Z1044⟩,⟨Z1948,(R (R Z5515 u93 93) u114 114),Z1948,Z1948⟩,⟨(R u57 Z2933 57),Z6352,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z290,(R Z4372 u93 93),Z290,Z290⟩,⟨Z1222,(R (R (R Z5103 u20 20) u84 84) u93 93),Z1222,Z1222⟩,⟨(R u121 Z2112 121),(R Z5650 u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R Z6696 u44 44) u108 108),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z493,(R (R (R Z4757 u20 20) u76 76) u84 84),Z493,Z493⟩,⟨Z1555,(R (R (R (R Z5180 u20 20) u84 84) u114 114) u120 120),Z1555,Z1555⟩,⟨Z2423,(R Z5791 u109 109),Z2423,Z2423⟩,⟨Z3488,(R Z7248 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4895 u76 76) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1749,(R Z5422 u93 93),Z1749,Z1749⟩,⟨Z2677,Z5988,Z2677,Z2677⟩,⟨Z3758,Z7520,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4124 u20 20) u84 84),Z35,Z35⟩,⟨Z1087,(R Z5026 u120 120),Z1087,Z1087⟩,⟨Z1974,(R (R Z5538 u93 93) u117 117),Z1974,Z1974⟩,⟨(R u121 Z2960 121),Z6444,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4456 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u90 (R u74 Z1322 74) 90),(R (R Z5122 u20 20) u84 84),(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨Z2189,(R Z5696 u114 114),Z2189,Z2189⟩,⟨Z3321,Z6854,Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R (R Z4799 u76 76) u93 93),(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5225 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2484,(R Z5818 u109 109),Z2484,Z2484⟩,⟨Z3546,Z7309,Z3546,Z3546⟩⟩,⟨⟨Z798,(R (R Z4919 u20 20) u84 84),Z798,Z798⟩,⟨(R u99 Z1808 99),(R Z5439 u117 117),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2735,(R Z6064 u28 28),Z2735,Z2735⟩,⟨Z3805,(R Z7651 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4159 u20 20) u84 84) u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1127 u94 94),(R Z5047 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2019 71),(R Z5570 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3032 57),Z6512,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4635 u109 109) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1384,(R (R Z5141 u20 20) u84 84),Z1384,Z1384⟩,⟨(R Z2318 u61 61),(R Z5734 u117 117),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3357,Z6929,Z3357,Z3357⟩⟩,⟨⟨Z652,(R (R Z4835 u76 76) u120 120),Z652,Z652⟩,⟨Z1642,(R Z5243 u117 117),Z1642,Z1642⟩,⟨Z2572,(R Z5844 u120 120),Z2572,Z2572⟩,⟨Z3614,Z7408,Z3614,Z3614⟩⟩,⟨⟨(R u65 Z840 65),(R Z4958 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u99 Z1851 99),(R Z5469 u117 117),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u62 Z2792 62),Z6216,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3859,(R (R Z7729 u44 44) u108 108),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4221 u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2067,(R Z5625 u109 109),Z2067,Z2067⟩,⟨(R (R Z3118 u108 108) u122 122),(R (R Z6588 u44 44) u108 108),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4737 u76 76) u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1458,(R (R (R Z5161 u20 20) u84 84) u117 117),Z1458,Z1458⟩,⟨(R u126 Z2386 126),(R Z5761 u109 109),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3428,(R Z6993 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z713 7),(R Z4874 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1692 65),(R (R Z5288 u109 109) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u99 Z2645 99),Z5886,(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3707,Z7465,Z3707,Z3707⟩⟩,⟨⟨(R Z938 u20 20),(R (R Z4976 u93 93) u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1895,Z5492,Z1895,Z1895⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6281,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z3881,(R (R Z7772 u44 44) u108 108),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4083,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1050,Z5007,Z1050,Z1050⟩,⟨Z1955,(R Z5519 u93 93),Z1955,Z1955⟩,⟨(R u57 Z2939 57),Z6380,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z295,(R (R Z4405 u93 93) u117 117),Z295,Z295⟩,⟨(R Z1232 u120 120),(R (R (R Z5108 u20 20) u84 84) u93 93),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u121 Z2125 121),(R Z5668 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u63 Z3231 63),Z6712,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z515,(R (R (R Z4761 u20 20) u76 76) u84 84),Z515,Z515⟩,⟨(R u63 Z1560 63),(R (R Z5185 u20 20) u84 84),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2449 u109 109),(R Z5796 u114 114),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3500,(R (R Z7261 u44 44) u108 108),Z3500,Z3500⟩⟩,⟨⟨Z764,(R (R Z4906 u20 20) u84 84),Z764,Z764⟩,⟨Z1760,(R Z5426 u93 93),Z1760,Z1760⟩,⟨Z2700,Z6012,Z2700,Z2700⟩,⟨Z3763,(R (R Z7562 u44 44) u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4135 u20 20) u84 84) u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1100,(R (R Z5032 u109 109) u117 117),Z1100,Z1100⟩,⟨(R u7 Z1981 7),(R (R Z5547 u93 93) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6460,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4524 u109 109),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1352,(R (R Z5127 u20 20) u84 84),Z1352,Z1352⟩,⟨(R u99 Z2226 99),(R Z5709 u109 109),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3325,(R (R Z6874 u44 44) u108 108),Z3325,Z3325⟩⟩,⟨⟨Z606,(R (R Z4813 u76 76) u93 93),Z606,Z606⟩,⟨Z1606,(R (R Z5229 u93 93) u114 114),Z1606,Z1606⟩,⟨(R Z2503 u108 108),(R (R Z5823 u109 109) u114 114),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3572,Z7334,Z3572,Z3572⟩⟩,⟨⟨(R Z805 u76 76),Z4926,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5444,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R Z2743 u61 61),(R (R Z6088 u44 44) u108 108),(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3823,(R (R Z7674 u44 44) u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z4168 u20 20) u84 84) u114 114),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1135 7),(R Z5054 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2030,(R (R Z5577 u93 93) u117 117),Z2030,Z2030⟩,⟨(R u121 Z3047 121),Z6532,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4660 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1391,(R (R Z5146 u20 20) u84 84),Z1391,Z1391⟩,⟨Z2348,(R (R Z5739 u114 114) u117 117),Z2348,Z2348⟩,⟨Z3376,(R (R Z6955 u44 44) u108 108),Z3376,Z3376⟩⟩,⟨⟨(R Z675 u10 10),(R Z4842 u76 76),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨Z1652,(R Z5262 u114 114),Z1652,Z1652⟩,⟨Z2582,(R Z5850 u120 120),Z2582,Z2582⟩,⟨Z3618,Z7441,Z3618,Z3618⟩⟩,⟨⟨(R u65 Z849 65),(R Z4963 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1860,(R Z5475 u114 114),Z1860,Z1860⟩,⟨Z2826,Z6232,Z2826,Z2826⟩,⟨Z3863,(R Z7739 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4313 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5089 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2078,(R (R Z5629 u109 109) u120 120),Z2078,Z2078⟩,⟨(R (R Z3123 u108 108) u122 122),Z6608,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z4743 u76 76) u109 109),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R Z1469 u61 61),(R (R (R (R Z5166 u20 20) u84 84) u109 109) u114 114),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u126 Z2393 126),(R Z5766 u109 109),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3443,Z7003,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4880 u76 76) u109 109) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5295 u120 120),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u99 Z2655 99),Z5910,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3716,Z7482,Z3716,Z3716⟩⟩,⟨⟨Z943,Z4981,Z943,Z943⟩,⟨(R Z1920 u117 117),(R Z5497 u114 114),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6300,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z3885,(R (R Z7791 u44 44) u108 108),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4095,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5013 u109 109),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1963,(R (R Z5524 u93 93) u109 109),Z1963,Z1963⟩,⟨(R u57 Z2947 57),Z6404,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4416 u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1248 57),(R (R (R Z5113 u20 20) u84 84) u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2157 u44 44),Z5673,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z6814 u44 44) u108 108),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z535,(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),Z535,Z535⟩,⟨(R u63 Z1566 63),(R Z5208 u93 93),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2453 u109 109) u127 127),Z5800,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3517,Z7271,Z3517,Z3517⟩⟩,⟨⟨Z775,(R (R Z4910 u20 20) u84 84),Z775,Z775⟩,⟨(R Z1764 u114 114),Z5431,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R (R Z2716 u84 84) u114 114),Z6028,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,⟨Z3778,(R (R Z7608 u44 44) u108 108),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4140 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1108,Z5037,Z1108,Z1108⟩,⟨(R u7 Z1993 7),(R (R Z5556 u93 93) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3018,Z6484,Z3018,Z3018⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4564,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1363 u28 28),(R (R Z5131 u20 20) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2297,Z5715,Z2297,Z2297⟩,⟨Z3333,Z6915,Z3333,Z3333⟩⟩,⟨⟨Z620,(R (R (R Z4823 u76 76) u93 93) u120 120),Z620,Z620⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5233 u93 93),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2507,(R (R Z5829 u109 109) u120 120),Z2507,Z2507⟩,⟨Z3589,(R Z7356 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R Z809 u76 76),Z4932,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1831,Z5452,Z1831,Z1831⟩,⟨(R u62 Z2777 62),Z6176,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3829,(R (R Z7701 u44 44) u108 108),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z4180 u20 20) u84 84) u120 120),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1143 7),(R (R Z5061 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2041,Z5601,Z2041,Z2041⟩,⟨(R u121 Z3060 121),(R (R (R Z6556 u28 28) u44 44) u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4681 u114 114) u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u90 Z1424 90),(R (R Z5152 u20 20) u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u62 Z2358 62),Z5745,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3385,Z6973,Z3385,Z3385⟩⟩,⟨⟨Z680,(R Z4857 u76 76),Z680,Z680⟩,⟨(R Z1656 u94 94),Z5268,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2613,(R (R Z5858 u114 114) u117 117),Z2613,Z2613⟩,⟨Z3661,(R (R (R Z7449 u28 28) u44 44) u108 108),Z3661,Z3661⟩⟩,⟨⟨(R u65 Z856 65),(R Z4968 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1873,(R Z5481 u109 109),Z1873,Z1873⟩,⟨(R u63 Z2830 63),Z6248,(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z3873,(R Z7754 u28 28),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z267,Z4328,Z267,Z267⟩,⟨Z1182,(R (R (R Z5094 u20 20) u84 84) u109 109),Z1182,Z1182⟩,⟨(R Z2082 u120 120),(R Z5634 u117 117),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u62 Z3193 62),(R (R Z6660 u44 44) u108 108),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R (R Z4747 u76 76) u117 117),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨(R u62 Z1504 62),(R (R (R Z5170 u20 20) u84 84) u109 109),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2403,(R (R Z5775 u114 114) u117 117),Z2403,Z2403⟩,⟨Z3452,(R (R Z7032 u44 44) u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4885 u76 76) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1712,(R (R Z5300 u114 114) u120 120),Z1712,Z1712⟩,⟨Z2661,Z5950,Z2661,Z2661⟩,⟨Z3735,Z7486,Z3735,Z3735⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z4985 u114 114),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1925,(R Z5504 u117 117),Z1925,Z1925⟩,⟨Z2884,Z6316,Z2884,Z2884⟩,⟨(R (R (R Z3980 u20 20) u76 76) u84 84),(R (R Z7804 u44 44) u108 108),(R (R (R Z3980 u20 20) u76 76) u84 84),(R (R (R Z3980 u20 20) u76 76) u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33465 ok33465)
