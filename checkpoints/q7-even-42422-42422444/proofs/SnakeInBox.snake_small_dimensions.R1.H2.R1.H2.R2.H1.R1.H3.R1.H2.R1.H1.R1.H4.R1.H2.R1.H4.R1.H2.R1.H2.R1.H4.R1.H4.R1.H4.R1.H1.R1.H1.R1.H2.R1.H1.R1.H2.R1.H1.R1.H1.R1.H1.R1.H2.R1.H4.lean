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
private def s30264 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94564040146951) (lf 90117) (lf 90117)) (node (lf 100067236438178) (lf 13690945612) (lf 100067236438178) (lf 100067236438178)) (node (lf 130306155323589) (lf 1130493675550572552) (lf 130306155323589) (lf 130306155323589)) (node (lf 8121147447) (lf 111061680865316) (lf 8121147447) (lf 8121147447))) (node (node (lf 80999653353768227677749252) (lf 123154631311456) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11215908654132681342992) (lf 954857686519414828) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 120960574963908) (lf 10738376736) (lf 120960574963908) (lf 120960574963908)) (node (lf 3293449) (lf 111063828348996) (lf 3293449) (lf 3293449))) (node (node (lf 1286277) (lf 112160655638556) (lf 1286277) (lf 1286277)) (node (lf 4094009373) (lf 1116998268757737530) (lf 4094009373) (lf 4094009373)) (node (lf 1013431976714698912) (lf 16846028880) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3277119)) (node (node (lf 12819095707) (lf 9150593952646429409308) (lf 12819095707) (lf 12819095707)) (node (lf 14295801989) (lf 1008918474234003532) (lf 14295801989) (lf 14295801989)) (node (lf 13355938164155175485482) (lf 936849886958714892) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3441021))) (node (node (node (lf 1335435) (lf 100064886997046) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 14362165334) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 1130494775330652172) (lf 7449731147) (lf 7449731147)) (node (lf 1693419988264583272) (lf 7010555475006696325162) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 647199) (lf 13422362648) (lf 647199) (lf 647199)) (node (lf 12282388643) (lf 918834384642457654) (lf 12282388643) (lf 12282388643)) (node (lf 12765570287955624935450) (lf 1130514568285077542) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3424537)) (node (node (lf 117659959279767) (lf 9150359765465805717532) (lf 117659959279767) (lf 117659959279767)) (node (lf 105015575691422) (lf 123152819290170) (lf 105015575691422) (lf 105015575691422)) (node (lf 15906709701) (lf 87970057289736) (lf 15906709701) (lf 15906709701)) (lf 3391829)) (node (node (lf 123708011454623) (lf 126455380754476) (lf 123708011454623) (lf 123708011454623)) (node (lf 44535120437257) (lf 1117009263874228308) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584211047) (lf 909828289865531414) (lf 7584211047) (lf 7584211047)) (lf 105557411430411))) (node (node (node (lf 13221568645) (lf 954868683447631936) (lf 13221568645) (lf 13221568645)) (node (lf 130304007577741) (lf 16643981418) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750395977) (lf 138001058545686) (lf 53331750395977) (lf 53331750395977)) (node (lf 2105581) (lf 882806693846089776) (lf 2105581) (lf 2105581))) (node (node (lf 2214731789) (lf 100061598367768) (lf 2214731789) (lf 2214731789)) (node (lf 135802505339063) (lf 900819988549009462) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101304989) (lf 138001058758704) (lf 15101304989) (lf 15101304989)) (lf 3195173)) (node (node (lf 86871888846986) (lf 85769423634460) (lf 86871888846986) (lf 86871888846986)) (node (lf 141300197630113) (lf 1035933474928508992) (lf 141300197630113) (lf 141300197630113)) (node (lf 135805726957799) (lf 127552476479496) (lf 135805726957799) (lf 135805726957799)) (lf 3490145)) (node (node (lf 6644129827) (lf 12885426234) (lf 6644129827) (lf 6644129827)) (node (lf 50033081294923) (lf 1117010363386036310) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129722695729) (lf 6493992588950267789338) (lf 62129722695729) (lf 62129722695729)) (lf 11543085067))) (node (node (node (lf 109960827576452) (lf 116557561413716) (lf 109960827576452) (lf 109960827576452)) (node (lf 7449600047) (lf 7822284272944942678060) (lf 7449600047) (lf 7449600047)) (node (lf 5839167571) (lf 1130507970409906202) (lf 5839167571) (lf 5839167571)) (node (lf 3219847) (lf 909834889216999492) (lf 3219847) (lf 3219847))) (node (node (lf 11879587985) (lf 116555346771992) (lf 11879587985) (lf 11879587985)) (node (lf 34638710399003) (lf 100062672404534) (lf 34638710399003) (lf 34638710399003)) (node (lf 1008928926440472734) (lf 1130511271360757822) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3178801)) (node (node (lf 990879889489084556) (lf 918820093004709916) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1859779) (lf 9150593976835685220424) (lf 1859779) (lf 1859779)) (node (lf 16712016103) (lf 87970325725196) (lf 16712016103) (lf 16712016103)) (lf 3457393)) (node (node (lf 11611185315) (lf 123158187999296) (lf 11611185315) (lf 11611185315)) (node (lf 51132727140427) (lf 136347495825514) (lf 51132727140427) (lf 51132727140427)) (node (lf 2056439) (lf 107762877497376) (lf 2056439) (lf 2056439)) (lf 1138778)))) (node (node (node (node (lf 286727) (lf 94565113888779) (lf 286727) (lf 286727)) (node (lf 1400875) (lf 13691125836) (lf 1400875) (lf 1400875)) (node (lf 121509793800333) (lf 138001058430984) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986798679) (lf 130852890460196) (lf 7986798679) (lf 7986798679))) (node (node (lf 95118293082253) (lf 9329049706) (lf 95118293082253) (lf 95118293082253)) (node (lf 106114751783085) (lf 94565114265644) (lf 106114751783085) (lf 106114751783085)) (node (lf 1540295949585891350) (lf 1130494776941264932) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3260685) (lf 122059750096976) (lf 3260685) (lf 3260685))) (node (node (lf 1237015) (lf 126454307012636) (lf 1237015) (lf 1237015)) (node (lf 4362592315) (lf 112156226453562) (lf 4362592315) (lf 4362592315)) (node (lf 1153045214430625952) (lf 15972868206) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3473729)) (node (node (lf 14966841503) (lf 85769424027676) (lf 14966841503) (lf 14966841503)) (node (lf 15503843529) (lf 9150621000632472748108) (lf 15503843529) (lf 15503843529)) (node (lf 7315742765) (lf 107761535320076) (lf 7315742765) (lf 7315742765)) (lf 3359103))) (node (node (node (lf 1597603) (lf 105557411708935) (lf 1597603) (lf 1597603)) (node (lf 24741897609229) (lf 15435874394) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966989007) (lf 1130507969470382092) (lf 14966989007) (lf 14966989007)) (node (lf 140754200477928) (lf 936849888971980842) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1302673) (lf 737304) (lf 1302673) (lf 1302673)) (node (lf 1466533) (lf 100062672142390) (lf 1466533) (lf 1466533)) (node (lf 6510321755) (lf 1130531060959739942) (lf 6510321755) (lf 6510321755)) (lf 3244315)) (node (node (lf 153933775577096) (lf 819740900128636956) (lf 153933775577096) (lf 153933775577096)) (node (lf 35738221944865) (lf 136347495825466) (lf 35738221944865) (lf 35738221944865)) (node (lf 129757943185604) (lf 93467615510536) (lf 129757943185604) (lf 129757943185604)) (lf 3539285)) (node (node (lf 123708011454609) (lf 12214288438) (lf 123708011454609) (lf 123708011454609)) (node (lf 14027399365) (lf 1035944470044786772) (lf 14027399365) (lf 14027399365)) (node (lf 61030076833871) (lf 8191210135125922136086) (lf 61030076833871) (lf 61030076833871)) (lf 819740897712504843))) (node (node (node (lf 1351813) (lf 105560230330379) (lf 1351813) (lf 1351813)) (node (lf 1062944631225090188) (lf 864785690750566444) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 101553310987325458780586000) (lf 1130517865746268182) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7986864223) (lf 104465416306736) (lf 7986864223) (lf 7986864223))) (node (node (lf 3288473609) (lf 117653516009496) (lf 3288473609) (lf 3288473609)) (node (lf 7010591510958326464662) (lf 8265060179407863906358) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690034775) (lf 1130514568956166192) (lf 53332690034775) (lf 53332690034775)) (lf 3211559)) (node (node (lf 18143888236557) (lf 7822284264148849655836) (lf 18143888236557) (lf 18143888236557)) (node (lf 1153027620231053472) (lf 918844281186779208) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15638257831) (lf 7231799293808627335180) (lf 15638257831) (lf 15638257831)) (lf 3424615)) (node (node (lf 15235063971) (lf 14362001466) (lf 15235063971) (lf 15235063971)) (node (lf 58829979639883) (lf 1117015860944044122) (lf 58829979639883) (lf 58829979639883)) (node (lf 13577312605488510795824) (lf 909828290133966874) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 475147))) (node (node (node (lf 1138699) (lf 116555749425163) (lf 1138699) (lf 1138699)) (node (lf 16040468655) (lf 864785693971841068) (lf 16040468655) (lf 16040468655)) (node (lf 14295916739) (lf 16845586458) (lf 14295916739) (lf 14295916739)) (node (lf 3285391) (lf 936859785516154954) (lf 3285391) (lf 3285391))) (node (node (lf 1812127763) (lf 1008923970718318616) (lf 1812127763) (lf 1812127763)) (node (lf 34638576050203) (lf 9150620988537844842550) (lf 34638576050203) (lf 34638576050203)) (node (lf 122609909481630) (lf 1130525565012131902) (lf 122609909481630) (lf 122609909481630)) (lf 3309873)) (node (node (lf 4228128799) (lf 954848888949997596) (lf 4228128799) (lf 4228128799)) (node (lf 46734412161093) (lf 1117002666804641864) (lf 46734412161093) (lf 46734412161093)) (node (lf 136355080093896) (lf 828755799320117260) (lf 136355080093896) (lf 136355080093896)) (lf 3375481)) (node (node (lf 1417381) (lf 136352327729216) (lf 1417381) (lf 1417381)) (node (lf 59928820162629) (lf 137999447662624) (lf 59928820162629) (lf 59928820162629)) (node (lf 2056419) (lf 130852622024736) (lf 2056419) (lf 2056419)) (lf 15436177510)))) (node (node (node (node (lf 548883) (lf 1116987274916986924) (lf 548883) (lf 548883)) (node (lf 90068884478223274941366282) (lf 123159530176596) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854109071898132620) (lf 16845438984) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16712130775) (lf 909828290939273254) (lf 16712130775) (lf 16712130775))) (node (node (lf 112711552966797) (lf 918820090991050776) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318457409680) (lf 1035922479409578028) (lf 97318457409680) (lf 97318457409680)) (node (lf 1108007568553951382) (lf 1130514568150859812) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3244303) (lf 127558247841886) (lf 3244303) (lf 3244303))) (node (node (lf 84023517438318590189256710) (lf 6715389547731715719196) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638576148527) (lf 1008922871206674490) (lf 34638576148527) (lf 34638576148527)) (node (lf 1859747) (lf 1130534363252768862) (lf 1859747) (lf 1859747)) (lf 3408201)) (node (node (lf 53328528777241) (lf 11543199788) (lf 53328528777241) (lf 53328528777241)) (node (lf 15503909071) (lf 963886874530332756) (lf 15503909071) (lf 15503909071)) (node (lf 1941709) (lf 130851279847436) (lf 1941709) (lf 1941709)) (lf 3473791))) (node (node (node (lf 2483101701) (lf 116557561364538) (lf 2483101701) (lf 2483101701)) (node (lf 90673421238059478307651620) (lf 126458870415456) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16040714443) (lf 1130525561656688652) (lf 16040714443) (lf 16040714443)) (node (lf 140754200363192) (lf 104465013653546) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 1433739) (lf 917528) (lf 1433739) (lf 1433739)) (node (lf 34638307680295) (lf 7527136373262611120182) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510321749) (lf 138001058709546) (lf 6510321749) (lf 6510321749)) (lf 3440925)) (node (node (lf 50031738740763) (lf 864776894657544220) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691389105) (lf 918839884616663104) (lf 106115691389105) (lf 106115691389105)) (node (lf 129757942939812) (lf 936849886690279432) (lf 129757942939812) (lf 129757942939812)) (lf 3391835)) (node (node (lf 8265006124671624773776) (lf 116560447045686) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14027399305) (lf 117655261102166) (lf 14027399305) (lf 14027399305)) (node (lf 16040706222) (lf 7674755344256643710998) (lf 16040706222) (lf 16040706222)) (lf 85767946993675))) (node (node (node (lf 188423) (lf 109960491647048) (lf 188423) (lf 188423)) (node (lf 3288719399) (lf 963864884029112364) (lf 3288719399) (lf 3288719399)) (node (lf 123709085524113) (lf 1130531059885998102) (lf 123709085524113) (lf 123709085524113)) (node (lf 210014640652382) (lf 8191291214212866113584) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 5436219409) (lf 954873077803057176) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651826838) (lf 8265096208204882935862) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510338135) (lf 1130534360165761072) (lf 6510338135) (lf 6510338135)) (lf 3162411)) (node (node (lf 85837127663781805736280076) (lf 7822320292945868685340) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5570650179) (lf 9150503904843137646664) (lf 5570650179) (lf 5570650179)) (node (lf 16040911015) (lf 6051225687487578062860) (lf 16040911015) (lf 16040911015)) (lf 3441003)) (node (node (lf 12013887651) (lf 868410) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385855918090) (lf 7517061210) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 958547) (lf 127553684439066) (lf 958547) (lf 958547)) (lf 13422911560))) (node (node (node (lf 614411) (lf 123151745499147) (lf 614411) (lf 614411)) (node (lf 12819226791) (lf 900814490990870572) (lf 12819226791) (lf 12819226791)) (node (lf 963886882651390098) (lf 1130494776672829472) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3449251) (lf 14899675230) (lf 3449251) (lf 3449251))) (node (node (lf 1728659) (lf 126450951569432) (lf 1728659) (lf 1728659)) (node (lf 11584834534455803985946) (lf 900825483422728250) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 53332689952801) (lf 1130525565414785092) (lf 53332689952801) (lf 53332689952801)) (lf 3522871)) (node (node (lf 4228112407) (lf 9150539909450900865052) (lf 4228112407) (lf 4228112407)) (node (lf 13758931139) (lf 954875278705459276) (lf 13758931139) (lf 13758931139)) (node (lf 61030076801099) (lf 8191120057635816423436) (lf 61030076801099) (lf 61030076801099)) (lf 3473785)) (node (node (lf 10846928735012479320070) (lf 13422510152) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 100344827939109294114897932) (lf 138001460928574) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1859763) (lf 8560054952304818077732) (lf 1859763) (lf 1859763)) (lf 1138800)))) (node (node (node (node (lf 1204357) (lf 864791188308672523) (lf 1204357) (lf 1204357)) (node (lf 783720904639398026) (lf 136353669906516) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436465227) (lf 1130485979237498892) (lf 5436465227) (lf 5436465227)) (node (lf 16577650871) (lf 107763280150566) (lf 16577650871) (lf 16577650871))) (node (node (lf 7527046286980976582794) (lf 11543085080) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3959873587) (lf 1116987273641803820) (lf 3959873587) (lf 3959873587)) (node (lf 52232909840411) (lf 1130496976098770982) (lf 52232909840411) (lf 52232909840411)) (lf 3211543)) (node (node (lf 118209782210711) (lf 7527046286976412385308) (lf 118209782210711) (lf 118209782210711)) (node (lf 105565935550638) (lf 1117010363385823290) (lf 105565935550638) (lf 105565935550638)) (node (lf 15638225061) (lf 82472499068936) (lf 15638225061) (lf 15638225061)) (lf 3457357)) (node (node (lf 87046200935750735069642768) (lf 116559775957036) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 126458200178888) (lf 9150548947436481200212) (lf 126458200178888) (lf 126458200178888)) (node (lf 62129856929895) (lf 90170020102166) (lf 62129856929895) (lf 62129856929895)) (lf 196619))) (node (node (node (lf 4630814725) (lf 9329000506) (lf 4630814725) (lf 4630814725)) (node (lf 97318390292621) (lf 15435907174) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 1130493676490096662) (lf 1712209) (lf 1712209)) (node (lf 1711431637323710524) (lf 122057199960106) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1695919) (lf 954857684640038936) (lf 1695919) (lf 1695919)) (node (lf 11437512784544503578662) (lf 9150449851752004452406) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6241820701) (lf 16845717546) (lf 6241820701) (lf 6241820701)) (lf 3211553)) (node (node (lf 85232590957989897477251082) (lf 85767947239452) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 141300197744801) (lf 963875879414054976) (lf 141300197744801) (lf 141300197744801)) (node (lf 65428391780391) (lf 107761266884616) (lf 65428391780391) (lf 65428391780391)) (lf 3277151)) (node (node (lf 2617548835) (lf 126456051843126) (lf 2617548835) (lf 2617548835)) (node (lf 128106595131529) (lf 1035945569153761366) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129856913489) (lf 127553416003606) (lf 62129856913489) (lf 62129856913489)) (lf 85769423388683))) (node (node (node (lf 79791760533807327459983364) (lf 1008918476045942860) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4228243499) (lf 94565516656684) (lf 4228243499) (lf 4228243499)) (node (lf 1008921229322190992) (lf 1130494776270176282) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17249018049) (lf 8781695110963702595632) (lf 17249018049) (lf 17249018049))) (node (node (lf 14026940557) (lf 1008918473160097816) (lf 14026940557) (lf 14026940557)) (node (lf 136902151184567) (lf 8486466144289054965814) (lf 136902151184567) (lf 136902151184567)) (node (lf 6376054863) (lf 2056376) (lf 6376054863) (lf 6376054863)) (lf 3309867)) (node (node (lf 88521223397517) (lf 7822338307344378200092) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161584323) (lf 963880278936961096) (lf 14161584323) (lf 14161584323)) (node (lf 66528037642343) (lf 7453178237092054122508) (lf 66528037642343) (lf 66528037642343)) (lf 3285391)) (node (node (lf 1315075282931302404) (lf 112163071557696) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 113263389532298) (lf 1117015860944175200) (lf 113263389532298) (lf 113263389532298)) (node (lf 974899) (lf 8781442900588476366880) (lf 974899) (lf 974899)) (lf 14228217940))) (node (node (node (lf 1663115) (lf 7516930059) (lf 1663115) (lf 1663115)) (node (lf 1450033) (lf 918828889500385324) (lf 1450033) (lf 1450033)) (node (lf 1531287650685304900) (lf 1130507970812559392) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3383707) (lf 107764890763326) (lf 3383707) (lf 3383707))) (node (node (lf 14161240211) (lf 100066027552796) (lf 14161240211) (lf 14161240211)) (node (lf 4094124077) (lf 1008911876090232890) (lf 4094124077) (lf 4094124077)) (node (lf 123710025113761) (lf 1130525565817438282) (lf 123710025113761) (lf 123710025113761)) (lf 3473723)) (node (node (lf 10805829783) (lf 85769423896604) (lf 10805829783) (lf 10805829783)) (node (lf 14295834821) (lf 1035940071327088716) (lf 14295834821) (lf 14295834821)) (node (lf 13355938164705535475786) (lf 96766418878476) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3219847)) (node (node (lf 88859811120685952352403462) (lf 13422690376) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121509793849541) (lf 1130480481410842632) (lf 121509793849541) (lf 121509793849541)) (node (lf 958549) (lf 909828290805055524) (lf 958549) (lf 958549)) (lf 94561892663303))))) (node (node (node (node (node (lf 155653) (lf 94564040146955) (lf 155653) (lf 155653)) (node (lf 126455515504802) (lf 123158993305676) (lf 126455515504802) (lf 126455515504802)) (node (lf 114912724033677) (lf 1130494775062216712) (lf 114912724033677) (lf 114912724033677)) (node (lf 974951) (lf 114360215797796) (lf 974951) (lf 974951))) (node (node (lf 81000833945388945089052676) (lf 123152819290123) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11216124826914795126800) (lf 9150539918246993887276) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1761367) (lf 16845635616) (lf 1761367) (lf 1761367)) (node (lf 3178765) (lf 114362363281476) (lf 3178765) (lf 3178765))) (node (node (lf 1745053) (lf 116558702215196) (lf 1745053) (lf 1745053)) (node (lf 1564735) (lf 918844280247222330) (lf 1564735) (lf 1564735)) (node (lf 1153045214564941984) (lf 1130525566220091472) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3375425)) (node (node (lf 14966579355) (lf 1035913683316555804) (lf 14966579355) (lf 14966579355)) (node (lf 7822338331541218279556) (lf 9150593979034708475980) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1941613) (lf 12349177868) (lf 1941613) (lf 1941613)) (lf 3473789))) (node (node (node (lf 1597579) (lf 1008906378532012043) (lf 1597579) (lf 1597579)) (node (lf 26941055131685) (lf 14362214486) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 1130496974353940492) (lf 7449862223) (lf 7449862223)) (node (lf 206716307161204) (lf 96768432144426) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 647215) (lf 13690830872) (lf 647215) (lf 647215)) (node (lf 12282388627) (lf 954863182198292534) (lf 12282388627) (lf 12282388627)) (node (lf 12765561280206010400794) (lf 1130517866820010022) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3490073)) (node (node (lf 18143619768329) (lf 819740897981153308) (lf 18143619768329) (lf 18143619768329)) (node (lf 1581121) (lf 1117019159478976570) (lf 1581121) (lf 1581121)) (node (lf 15906709669) (lf 90169080578056) (lf 15906709669) (lf 15906709669)) (lf 3424597)) (node (node (lf 106113677893777) (lf 11543593004) (lf 106113677893777) (lf 106113677893777)) (node (lf 57729259970569) (lf 1008922871877861460) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856897103) (lf 12349259798) (lf 62129856897103) (lf 62129856897103)) (lf 123151744958475))) (node (node (node (lf 1155205) (lf 105559156588555) (lf 1155205) (lf 1155205)) (node (lf 792728653582860428) (lf 16643981424) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62127843418185) (lf 1130507970141470742) (lf 62127843418185) (lf 62127843418185)) (node (lf 2105565) (lf 936849889374634032) (lf 2105565) (lf 2105565))) (node (node (lf 3288473613) (lf 100062672109592) (lf 3288473613) (lf 3288473613)) (node (lf 101717107859607) (lf 9150485880549023481910) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832804045) (lf 855780694075883568) (lf 14832804045) (lf 14832804045)) (lf 3227941)) (node (node (lf 85772310036618) (lf 1116978477548388380) (lf 85772310036618) (lf 85772310036618)) (node (lf 869299194036617376) (lf 105560633327680) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16040927463) (lf 130851011411976) (lf 16040927463) (lf 16040927463)) (lf 3514795)) (node (node (lf 11208532131) (lf 13422362682) (lf 11208532131) (lf 11208532131)) (node (lf 58829174317131) (lf 1035951066443415642) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129454063665) (lf 6494019610548032061466) (lf 62129454063665) (lf 62129454063665)) (lf 11543863340))) (node (node (node (lf 109960827576452) (lf 1008922874092453972) (lf 109960827576452) (lf 109960827576452)) (node (lf 11879702699) (lf 864785692495446060) (lf 11879702699) (lf 11879702699)) (node (lf 6107603027) (lf 1130511268944838682) (lf 6107603027) (lf 6107603027)) (node (lf 3227907) (lf 936856486981271620) (lf 3227907) (lf 3227907))) (node (node (lf 14027071633) (lf 116555749425176) (lf 14027071633) (lf 14027071633)) (node (lf 33539064422427) (lf 100063075057718) (lf 33539064422427) (lf 33539064422427)) (node (lf 123160269340830) (lf 1130514569895690302) (lf 123160269340830) (lf 123160269340830)) (lf 3211569)) (node (node (lf 1302559) (lf 918820093407363100) (lf 1302559) (lf 1302559)) (node (lf 14161633475) (lf 1035937872572366920) (lf 14161633475) (lf 14161633475)) (node (lf 15638257865) (lf 7010501415318493364236) (lf 15638257865) (lf 15638257865)) (lf 3482023)) (node (node (lf 11611185315) (lf 126456722931776) (lf 11611185315) (lf 11611185315)) (node (lf 59928820162635) (lf 137997837049864) (lf 59928820162635) (lf 59928820162635)) (node (lf 2023651) (lf 114359947362336) (lf 2023651) (lf 2023651)) (lf 15033171975)))) (node (node (node (node (lf 548871) (lf 94567328989228) (lf 548871) (lf 548871)) (node (lf 58827026571307) (lf 136353133035596) (lf 58827026571307) (lf 58827026571307)) (node (lf 8707854109071898132676) (lf 1130507969201946632) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7986798647) (lf 8781695104366632828964) (lf 7986798647) (lf 7986798647))) (node (node (lf 112710479126669) (lf 136348770959466) (lf 112710479126669) (lf 112710479126669)) (node (lf 106114751766673) (lf 94565516918828) (lf 106114751766673) (lf 106114751766673)) (node (lf 14967038163) (lf 1130496975964553252) (lf 14967038163) (lf 14967038163)) (node (lf 3293453) (lf 127557308317776) (lf 3293453) (lf 3293453))) (node (node (lf 47832447000599) (lf 10469851164) (lf 47832447000599) (lf 47832447000599)) (node (lf 35738356211759) (lf 112157300195386) (lf 35738356211759) (lf 35738356211759)) (node (lf 7181492323) (lf 16846274670) (lf 7181492323) (lf 7181492323)) (lf 3506497)) (node (node (lf 8191210140627843104918) (lf 1116978477548781596) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15503909065) (lf 112157703094348) (lf 15503909065) (lf 15503909065)) (node (lf 7584194637) (lf 111060070252556) (lf 7584194637) (lf 7584194637)) (lf 3383707))) (node (node (node (lf 873787397950750852) (lf 105557411708939) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 33538393350181) (lf 868442) (lf 33538393350181) (lf 33538393350181)) (node (lf 16040730831) (lf 1130514566540247052) (lf 16040730831) (lf 16040730831)) (node (lf 1153058410315186360) (lf 12349423658) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1433745) (lf 15033171992) (lf 1433745) (lf 1433745)) (node (lf 1515685) (lf 100063074795574) (lf 1515685) (lf 1515685)) (node (lf 6241869909) (lf 1130534359494672422) (lf 6241869909) (lf 6241869909)) (lf 3277083)) (node (node (lf 1269787) (lf 8264961085922410414108) (lf 1269787) (lf 1269787)) (node (lf 1441187619047702576) (lf 7527172407557188288576) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 129757943185572) (lf 828759097586614280) (lf 129757943185572) (lf 129757943185572)) (lf 3359063)) (node (node (lf 864779649745649808) (lf 105565330604086) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 15638012101) (lf 116555749605460) (lf 15638012101) (lf 15638012101)) (node (lf 7449960527) (lf 7453367393773962166294) (lf 7449960527) (lf 7449960527)) (lf 864776894657298439))) (node (node (node (lf 1613957) (lf 105562445267008) (lf 1613957) (lf 1613957)) (node (lf 1062946280693858444) (lf 900814488306401324) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 101553901283135817486237712) (lf 10067288086) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7986864191) (lf 8191210149419573297200) (lf 7986864191) (lf 7986864191))) (node (node (lf 5435957257) (lf 7516667928) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651925158) (lf 8486421108292781178934) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690034767) (lf 1130517867491098672) (lf 53332690034767) (lf 53332690034767)) (lf 3227943)) (node (node (lf 33537319477275) (lf 864776896402423836) (lf 33537319477275) (lf 33537319477275)) (node (lf 1153027619828400288) (lf 8265060189303468556360) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 16040911075) (lf 7453160222693544607756) (lf 16040911075) (lf 16040911075)) (lf 3457383)) (node (node (lf 11476983971) (lf 737338) (lf 11476983971) (lf 11476983971)) (node (lf 58829979607107) (lf 126450951569498) (lf 58829979607107) (lf 58829979607107)) (node (lf 13577312604388730732592) (lf 12349292570) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 1138746))) (node (node (node (lf 106507) (lf 116557561593940) (lf 106507) (lf 106507)) (node (lf 11745452199) (lf 9150449846254446313516) (lf 11745452199) (lf 11745452199)) (node (lf 14295916691) (lf 1130525562596212762) (lf 14295916691) (lf 14295916691)) (node (lf 3293443) (lf 13960151120) (lf 3293443) (lf 3293443))) (node (node (lf 1237139) (lf 123151745499160) (lf 1237139) (lf 1237139)) (node (lf 32439015923739) (lf 100063075188790) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843297) (lf 1130531062570352702) (lf 1843297) (lf 1843297)) (lf 3359031)) (node (node (lf 2080595991) (lf 8265096193911231774748) (lf 2080595991) (lf 2080595991)) (node (lf 112713432342723) (lf 954875277229064268) (lf 112713432342723) (lf 112713432342723)) (node (lf 61030211084363) (lf 7010528436916257636364) (lf 61030211084363) (lf 61030211084363)) (lf 3408249)) (node (node (lf 11611185285) (lf 112163608428616) (lf 11611185285) (lf 11611185285)) (node (lf 44535388872717) (lf 137999716098084) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056403) (lf 828755800930730020) (lf 2056403) (lf 2056403)) (lf 868359)))) (node (node (node (node (lf 548899) (lf 100059450884103) (lf 548899) (lf 548899)) (node (lf 90068884532267570048622602) (lf 126458065109076) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8707854107422429315212) (lf 1130525561388253192) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16712130743) (lf 12349390886) (lf 16712130743) (lf 16712130743))) (node (node (lf 6346382602072256233604) (lf 963856087935844376) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 864788446912544912) (lf 1035922479812231212) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52233044189259) (lf 1130517866685792292) (lf 52233044189259) (lf 52233044189259)) (node (lf 3260687) (lf 130856782774366) (lf 3260687) (lf 3260687))) (node (node (lf 84023517546408279848181766) (lf 774704901707366428) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4228341815) (lf 116555346772026) (lf 4228341815) (lf 4228341815)) (node (lf 15504007363) (lf 76974940848136) (lf 15504007363) (lf 15504007363)) (lf 3195211)) (node (node (lf 53330676293661) (lf 105564659515436) (lf 53330676293661) (lf 53330676293661)) (node (lf 117661570236610) (lf 8265105231896812109908) (lf 117661570236610) (lf 117661570236610)) (node (lf 1941677) (lf 7010456384819777716246) (lf 1941677) (lf 1941677)) (lf 3506559))) (node (node (node (lf 4630585349) (lf 9328869434) (lf 4630585349) (lf 4630585349)) (node (lf 90673421238059478307651596) (lf 15033253984) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1827023) (lf 1130534357749841932) (lf 1827023) (lf 1827023)) (node (lf 893021) (lf 8781505956480817807402) (lf 893021) (lf 893021))) (node (node (lf 1695883) (lf 16643981336) (lf 1695883) (lf 1695883)) (node (lf 34638307680279) (lf 7822284278442500816950) (lf 34638307680279) (lf 34638307680279)) (node (lf 6510321741) (lf 1130507971483648042) (lf 6510321741) (lf 6510321741)) (lf 3490077)) (node (node (lf 50031738707987) (lf 918820090991296540) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115691389089) (lf 8486457142587358347328) (lf 106115691389089) (lf 106115691389089)) (node (lf 1892455) (lf 12349145096) (lf 1892455) (lf 1892455)) (lf 3473755)) (node (node (lf 1008911880453079184) (lf 117659958689846) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15638012041) (lf 1117010363385856086) (lf 15638012041) (lf 15638012041)) (node (lf 131407076245678) (lf 111060741341206) (lf 131407076245678) (lf 131407076245678)) (lf 85771235835932))) (node (node (node (lf 319495) (lf 954875280517398604) (lf 319495) (lf 319495)) (node (lf 4228259887) (lf 94564040261676) (lf 4228259887) (lf 4228259887)) (node (lf 1008921229322191048) (lf 1130534358420930582) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 210014640652350) (lf 127555160834096) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 9731940489) (lf 1008916274136809496) (lf 9731940489) (lf 9731940489)) (node (lf 9076653868811560468630) (lf 8486457137089800208438) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6376087639) (lf 138002266783818) (lf 6376087639) (lf 6376087639)) (lf 3195179)) (node (node (lf 10478164998020038606860) (lf 900805693421453340) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 6644392003) (lf 7896161336625625464904) (lf 6644392003) (lf 6644392003)) (node (lf 16577781927) (lf 6272586616372495335436) (lf 16577781927) (lf 16577781927)) (lf 3457387)) (node (node (lf 15235113123) (lf 917562) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385788735498) (lf 136347495776346) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 958515) (lf 90170691190816) (lf 958515) (lf 958515)) (lf 13690830859))) (node (node (node (lf 1155211) (lf 126453166162010) (lf 1155211) (lf 1155211)) (node (lf 16040452263) (lf 7822338316140471222316) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 1130496975696117792) (lf 1744981) (lf 1744981)) (node (lf 3482023) (lf 15570763880) (lf 3482023) (lf 3482023))) (node (node (lf 10403111059) (lf 7517061144) (lf 10403111059) (lf 10403111059)) (node (lf 11584825526706189451290) (lf 918839882200645690) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1585320401457348688) (lf 1130534361507938372) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3359035)) (node (node (lf 6375596055) (lf 963856089278496796) (lf 6375596055) (lf 6375596055)) (node (lf 14295802051) (lf 9150539935839179931724) (lf 14295802051) (lf 14295802051)) (node (lf 61030076801067) (lf 8560054939110678544396) (lf 61030076801067) (lf 61030076801067)) (lf 3506553)) (node (node (lf 10847144907794593103878) (lf 123158724870216) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912724082885) (lf 138002266234954) (lf 114912724082885) (lf 114912724082885)) (node (lf 1728691) (lf 7010555471708161441828) (lf 1728691) (lf 1728691)) (lf 16643981323)))) (node (node (node (node (lf 1335429) (lf 864791193341919286) (lf 1335429) (lf 1335429)) (node (lf 95669055742090) (lf 14362034262) (lf 95669055742090) (lf 95669055742090)) (node (lf 6376005711) (lf 1130488178260787212) (lf 6376005711) (lf 6376005711)) (node (lf 1117028512710705334) (lf 114360350015526) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 7527046286980775231620) (lf 12214255640) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1499315) (lf 1116987273641852972) (lf 1499315) (lf 1499315)) (node (lf 50033349713947) (lf 1130500274633703462) (lf 50033349713947) (lf 50033349713947)) (lf 3227927)) (node (node (lf 100066162565266) (lf 7822194192156302082076) (lf 100066162565266) (lf 100066162565266)) (node (lf 105565935550622) (lf 123151745499194) (lf 105565935550622) (lf 105565935550622)) (node (lf 15906660549) (lf 5903651732698609958920) (lf 15906660549) (lf 15906660549)) (lf 3490125)) (node (node (lf 87046201075363972919820304) (lf 117659287601196) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 126458200178882) (lf 1008922871206723668) (lf 126458200178882) (lf 126458200178882)) (node (lf 7584211051) (lf 828755799991205910) (lf 7584211051) (lf 7584211051)) (lf 1138712))) (node (node (node (lf 9463472261) (lf 7516667915) (lf 9463472261) (lf 9463472261)) (node (lf 95119232770189) (lf 15435956326) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523156041) (lf 1130494776001740822) (lf 44535523156041) (lf 44535523156041)) (node (lf 2105595) (lf 127554758180906) (lf 2105595) (lf 2105595))) (node (node (lf 927837191354318986) (lf 94565113888792) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 11437512784544503578646) (lf 7527172402059630149686) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6241755165) (lf 1130525563669954602) (lf 6241755165) (lf 6241755165)) (lf 3244321)) (node (node (lf 85232590957989897410068490) (lf 1008892084880883740) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115288670369) (lf 1008911876090445888) (lf 106115288670369) (lf 106115288670369)) (node (lf 13208400242012188368994) (lf 111059801817096) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3318163)) (node (node (lf 2885984291) (lf 12214681654) (lf 2885984291) (lf 2885984291)) (node (lf 128107132035209) (lf 9150621006130030886998) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129856913457) (lf 130851950936086) (lf 62129856913457) (lf 62129856913457)) (lf 85771236016156))) (node (node (node (lf 9740205138888510980100) (lf 112157300195339) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449468971) (lf 1116987273641410604) (lf 7449468971) (lf 7449468971)) (node (lf 1008921229322158224) (lf 1130496975293464602) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17248821441) (lf 909831590682116158) (lf 17248821441) (lf 17248821441))) (node (node (lf 10805715081) (lf 1035940071326973976) (lf 10805715081) (lf 10805715081)) (node (lf 16711688377) (lf 9150548930943806783542) (lf 16711688377) (lf 16711688377)) (node (lf 105784551419033653416149022) (lf 122058139672670) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3375405)) (node (node (lf 10537361549) (lf 7896125283639350624284) (lf 10537361549) (lf 10537361549)) (node (lf 15235326147) (lf 9150548940839411433544) (lf 15235326147) (lf 15235326147)) (node (lf 62129454243913) (lf 84671790792716) (lf 62129454243913) (lf 62129454243913)) (lf 3375473)) (node (node (lf 1315075282931302404) (lf 116561118134336) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 113263322349706) (lf 126451354255462) (lf 113263322349706) (lf 113263322349706)) (node (lf 811091) (lf 12349341728) (lf 811091) (lf 811091)) (lf 14362001415))) (node (node (node (lf 1155085) (lf 9329049690) (lf 1155085) (lf 1155085)) (node (lf 62125695688749) (lf 9150503889449974857772) (lf 62125695688749) (lf 62125695688749)) (node (lf 1531287651155091524) (lf 1130511269347491872) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 3178761) (lf 114361960628286) (lf 3178761) (lf 3178761))) (node (node (lf 1286291) (lf 10469457948) (lf 1286291) (lf 1286291)) (node (lf 4094124061) (lf 1035933474257109050) (lf 4094124061) (lf 4094124061)) (node (lf 123709890896033) (lf 1130531063375659082) (lf 123709890896033) (lf 123709890896033)) (lf 3506491)) (node (node (lf 12819112095) (lf 1116978477548650524) (lf 12819112095) (lf 12819112095)) (node (lf 13490495621) (lf 112157300310092) (lf 13490495621) (lf 13490495621)) (node (lf 13355938164705535475754) (lf 8560081960708442816524) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3375485)) (node (node (lf 100617059360931) (lf 136352864600136) (lf 100617059360931) (lf 100617059360931)) (node (lf 130305886871749) (lf 1130485978969063432) (lf 130305886871749) (lf 130305886871749)) (node (lf 991351) (lf 12349374500) (lf 991351) (lf 991351)) (lf 94561892663307))))) (node (node (node (node (node (lf 286725) (lf 1008900880973791243) (lf 286725) (lf 286725)) (node (lf 126456052433063) (lf 126457528238156) (lf 126456052433063) (lf 126456052433063)) (node (lf 121510062301325) (lf 1130496974085505032) (lf 121510062301325) (lf 121510062301325)) (node (lf 974935) (lf 122056797306916) (lf 974935) (lf 974935))) (node (node (lf 81000834017446539126980612) (lf 123154631360608) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91882494649641645491191824) (lf 963864885371519020) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1540295950055694418) (lf 1130525562998865952) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 3195149) (lf 127556503011396) (lf 3195149) (lf 3195149))) (node (node (lf 1745029) (lf 10469720092) (lf 1745029) (lf 1745029)) (node (lf 35738356244535) (lf 109958679560250) (lf 35738356244535) (lf 35738356244535)) (node (lf 9445746397716005126304) (lf 1130534362313244752) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3408193)) (node (node (lf 12819095703) (lf 1035913683719208988) (lf 12819095703) (lf 12819095703)) (node (lf 14430052547) (lf 1035940071595622476) (lf 14430052547) (lf 14430052547)) (node (lf 7584194667) (lf 1071957875780075532) (lf 7584194667) (lf 7584194667)) (lf 3506557))) (node (node (node (lf 1335443) (lf 100064887128118) (lf 1335443) (lf 1335443)) (node (lf 26941055131661) (lf 136353804124246) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448523) (lf 1130500272888872972) (lf 14027448523) (lf 14027448523)) (node (lf 136905775456441) (lf 8560081977201117233194) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 81605370723245044590002182) (lf 14227767320) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12416606373) (lf 963870381587251254) (lf 12416606373) (lf 12416606373)) (node (lf 12765570287405265141786) (lf 16845684774) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3522841)) (node (node (lf 153933775577110) (lf 7527091322972686172188) (lf 153933775577110) (lf 153933775577110)) (node (lf 35738356260913) (lf 7517061178) (lf 35738356260913) (lf 35738356260913)) (node (lf 15637979301) (lf 91268592222216) (lf 15637979301) (lf 15637979301)) (lf 3473749)) (node (node (lf 123705863938193) (lf 11543642156) (lf 123705863938193) (lf 123705863938193)) (node (lf 57729796874249) (lf 1008922872280514644) (lf 57729796874249) (lf 57729796874249)) (node (lf 7584211023) (lf 1071957876451164182) (lf 7584211023) (lf 7584211023)) (lf 10469212171))) (node (node (node (lf 11074117765) (lf 105562445135936) (lf 11074117765) (lf 11074117765)) (node (lf 1062946280693907620) (lf 7822239236948668891180) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62128917192781) (lf 909809595953266710) (lf 62128917192781) (lf 62128917192781)) (node (lf 1941725) (lf 1071957878195994672) (lf 1941725) (lf 1941725))) (node (node (lf 5435957261) (lf 1116992771199516696) (lf 5435957261) (lf 5435957261)) (node (lf 135802102669479) (lf 7822338321638029361206) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832738461) (lf 1130507971886301232) (lf 14832738461) (lf 14832738461)) (lf 3309861)) (node (node (lf 86871821664394) (lf 7379562406379015110684) (lf 86871821664394) (lf 86871821664394)) (node (lf 1153027620231119024) (lf 7822338331533634011208) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 131407277777063) (lf 5682272791614206427148) (lf 131407277777063) (lf 131407277777063)) (lf 3539297)) (node (node (lf 11476967587) (lf 13690830906) (lf 11476967587) (lf 11476967587)) (node (lf 50032947060803) (lf 123152416637018) (lf 50032947060803) (lf 50032947060803)) (node (lf 13577312605488510992464) (lf 93468823470106) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 12214255627))) (node (node (node (lf 13422895236) (lf 1035944471856726100) (lf 13422895236) (lf 13422895236)) (node (lf 11879702695) (lf 8486367059599694495788) (lf 11879702695) (lf 11879702695)) (node (lf 6107619411) (lf 1130514567479771162) (lf 6107619411) (lf 6107619411)) (node (lf 3252619) (lf 13154844740) (lf 3252619) (lf 3252619))) (node (node (lf 14027202705) (lf 1117009263874179096) (lf 14027202705) (lf 14027202705)) (node (lf 34638576115755) (lf 1035927976967716918) (lf 34638576115755) (lf 34638576115755)) (node (lf 123160269275294) (lf 1130517868430622782) (lf 123160269275294) (lf 123160269275294)) (lf 3244337)) (node (node (lf 2214846491) (lf 9150503880653881835548) (lf 2214846491) (lf 2214846491)) (node (lf 15235375299) (lf 1035937872975020104) (lf 15235375299) (lf 15235375299)) (node (lf 136904835915977) (lf 90169349013516) (lf 136904835915977) (lf 136904835915977)) (lf 3359091)) (node (node (lf 1351843) (lf 12885770304) (lf 1351843) (lf 1351843)) (node (lf 44535388921869) (lf 137998105485324) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023635) (lf 8781587015776552484896) (lf 2023635) (lf 2023635)) (lf 15033524320)))) (node (node (node (node (lf 286731) (lf 94565516541963) (lf 286731) (lf 286731)) (node (lf 58827831877675) (lf 117661971955796) (lf 58827831877675) (lf 58827831877675)) (node (lf 8117504253868195217548) (lf 1130514566271811592) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7986667575) (lf 828755801064947750) (lf 7986667575) (lf 7986667575))) (node (node (lf 95118293049477) (lf 10469212184) (lf 95118293049477) (lf 95118293049477)) (node (lf 864788446912544912) (lf 1008900882047959084) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430134423) (lf 1130500274499485732) (lf 14430134423) (lf 14430134423)) (node (lf 3162383) (lf 130855843250256) (lf 3162383) (lf 3162383))) (node (node (lf 47832447049751) (lf 10469900316) (lf 47832447049751) (lf 47832447049751)) (node (lf 35738356211743) (lf 963886874261880890) (lf 35738356211743) (lf 35738356211743)) (node (lf 1892579) (lf 1130531064717836382) (lf 1892579) (lf 1892579)) (lf 3522881)) (node (node (lf 1318945) (lf 1116978477548830748) (lf 1318945) (lf 1318945)) (node (lf 15503843523) (lf 1117004865827848268) (lf 15503843523) (lf 15503843523)) (node (lf 7584194605) (lf 114358605185036) (lf 7584194605) (lf 7584194605)) (lf 3408255))) (node (node (node (lf 1089541) (lf 105562444922938) (lf 1089541) (lf 1089541)) (node (lf 26941055082509) (lf 917594) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695947) (lf 1130517865075179532) (lf 1695947) (lf 1695947)) (node (lf 140754200477880) (lf 1071957877793341482) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1695889) (lf 15435874328) (lf 1695889) (lf 1695889)) (node (lf 12349489316) (lf 1116992771199549494) (lf 12349489316) (lf 12349489316)) (node (lf 6241869901) (lf 1130500274902138922) (lf 6241869901) (lf 6241869901)) (lf 3375389)) (node (node (lf 50029725442067) (lf 819740901202378780) (lf 50029725442067) (lf 50029725442067)) (node (lf 1441187619047702560) (lf 918839883140268096) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 127558517031076) (lf 96766150443016) (lf 127558517031076) (lf 127558517031076)) (lf 3490135)) (node (node (lf 1008894837821505680) (lf 109963377180726) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13490495625) (lf 1117009263874359380) (lf 13490495625) (lf 13490495625)) (node (lf 16040902862) (lf 7674728322658879438870) (lf 16040902862) (lf 16040902862)) (lf 864776894657298443))) (node (node (node (lf 13221798021) (lf 105560632983563) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 918828887084318764) (lf 1433647) (lf 1433647)) (node (lf 123709085573321) (lf 16845553686) (lf 123709085573321) (lf 123709085573321)) (node (lf 7986733119) (lf 107763951239216) (lf 7986733119) (lf 7986733119))) (node (node (lf 3288604689) (lf 136347495383064) (lf 3288604689) (lf 3288604689)) (node (lf 9076653869361651925142) (lf 918834387058524214) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510338139) (lf 16845766704) (lf 6510338139) (lf 6510338139)) (lf 3260711)) (node (node (lf 51129505521691) (lf 864776897476165660) (lf 51129505521691) (lf 51129505521691)) (node (lf 1597507) (lf 918844282260521032) (lf 1597507) (lf 1597507)) (node (lf 15504007335) (lf 7674521151578461880332) (lf 15504007335) (lf 15504007335)) (lf 3359083)) (node (node (lf 12013854883) (lf 15033172026) (lf 12013854883) (lf 12013854883)) (node (lf 99739700883462732043010058) (lf 126451354222682) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974965) (lf 7453340374375221149722) (lf 974965) (lf 974965)) (lf 12885426187))) (node (node (node (lf 221195) (lf 1008923970718318603) (lf 221195) (lf 221195)) (node (lf 12819226795) (lf 7527172396562072010796) (lf 12819226795) (lf 12819226795)) (node (lf 14430134467) (lf 1130534358689366042) (lf 14430134467) (lf 14430134467)) (node (lf 3318163) (lf 1044949475108126800) (lf 3318163) (lf 3318163))) (node (node (lf 1269907) (lf 7114276888) (lf 1269907) (lf 1269907)) (node (lf 11584834534455804051498) (lf 1116992771199942710) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 53332690051153) (lf 1130534361105285182) (lf 53332690051153) (lf 53332690051153)) (lf 3408183)) (node (node (lf 4228112411) (lf 954848890023739420) (lf 4228112411) (lf 4228112411)) (node (lf 117111478853827) (lf 8265096220299510841420) (lf 117111478853827) (lf 117111478853827)) (node (lf 61030211084331) (lf 7453250294686092181516) (lf 61030211084331) (lf 61030211084331)) (lf 3424633)) (node (node (lf 1351813) (lf 116561655005256) (lf 1351813) (lf 1351813)) (node (lf 100344827939109294114947084) (lf 138000118751274) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056371) (lf 7010528450110397169700) (lf 2056371) (lf 2056371)) (lf 868363)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100059450884107) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884532267569981440010) (lf 14227947604) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707854109071898083468) (lf 1130531058946473992) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577781975) (lf 1071957877524906022) (lf 16577781975) (lf 16577781975))) (node (node (lf 7526974222789667537028) (lf 85769020735512) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105564995960976) (lf 9150620983040286703660) (lf 105564995960976) (lf 105564995960976)) (node (lf 51133398212635) (lf 1130525563267301412) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293455) (lf 130857453863016) (lf 3293455) (lf 3293455))) (node (node (lf 84023517546408279781031942) (lf 7084324429206577840156) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 96111964126363120197550110) (lf 116555749425210) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504007331) (lf 5682272789415183171592) (lf 15504007331) (lf 15504007331)) (lf 3260747)) (node (node (lf 53330676293657) (lf 109962706092076) (lf 53330676293657) (lf 53330676293657)) (node (lf 126457663258818) (lf 963886875604074580) (lf 126457663258818) (lf 126457663258818)) (node (lf 15906480301) (lf 8191048005539336503318) (lf 15906480301) (lf 15906480301)) (lf 3539327))) (node (node (node (lf 2483134469) (lf 7114014727) (lf 2483134469) (lf 2483134469)) (node (lf 90673421238057828838834188) (lf 15033303136) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1958095) (lf 1130488178931875862) (lf 1958095) (lf 1958095)) (node (lf 892989) (lf 111062083518506) (lf 892989) (lf 892989))) (node (node (lf 1433759) (lf 819749693805658136) (lf 1433759) (lf 1433759)) (node (lf 34638307581975) (lf 864791190053584950) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510321693) (lf 1130514568553513002) (lf 6510321693) (lf 6510321693)) (lf 3522845)) (node (node (lf 85231410240267290920763402) (lf 954848888547131420) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 141300197744825) (lf 954868681233039424) (lf 141300197744825) (lf 141300197744825)) (node (lf 61029942616103) (lf 1044936277747367944) (lf 61029942616103) (lf 61029942616103)) (lf 3490139)) (node (node (lf 1008911880453062800) (lf 12214550582) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 128107132035269) (lf 1008923971792142422) (lf 128107132035269) (lf 128107132035269)) (node (lf 131407076245678) (lf 114359276273686) (lf 131407076245678) (lf 131407076245678)) (lf 1008892084880637963))) (node (node (node (lf 1122313) (lf 112156226453515) (lf 1122313) (lf 1122313)) (node (lf 7449485359) (lf 1035922479140782124) (lf 7449485359) (lf 7449485359)) (node (lf 8265082710607389065360) (lf 1130491477735243802) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 210014640521278) (lf 130853695766576) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10805715085) (lf 109958679560216) (lf 10805715085) (lf 10805715085)) (node (lf 12953526455) (lf 954863184077553718) (lf 12953526455) (lf 12953526455)) (node (lf 6376087631) (lf 138002669437008) (lf 6376087631) (lf 6376087631)) (lf 3244331)) (node (node (lf 10478164998020239958028) (lf 8265042150715703230492) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1614019) (lf 8265096218100487585864) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266394278) (lf 6493947545257412608012) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3506539)) (node (node (lf 8338730055520019054755) (lf 16643981370) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 927853687049044106) (lf 136347495825498) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 974947) (lf 7674638256163890004000) (lf 974947) (lf 974947)) (lf 13691347020))) (node (node (node (lf 1269899) (lf 7114276875) (lf 1269899) (lf 1269899)) (node (lf 16040583343) (lf 918828888023990316) (lf 16040583343) (lf 16040583343)) (node (lf 12544308438262509879364) (lf 1130500274231050272) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3514795) (lf 15973417070) (lf 3514795) (lf 3514795))) (node (node (lf 12013723795) (lf 136347495825432) (lf 12013723795) (lf 12013723795)) (node (lf 11584834533905444192282) (lf 954868679756480570) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1585320401457348640) (lf 1130517869235929162) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3391803)) (node (node (lf 6375858207) (lf 1008892084881145884) (lf 6375858207) (lf 6375858207)) (node (lf 117111747322053) (lf 9150548943038434689100) (lf 117111747322053) (lf 117111747322053)) (node (lf 61030076604459) (lf 7010555458514021908492) (lf 61030076604459) (lf 61030076604459)) (lf 3539321)) (node (node (lf 10847144912192639614982) (lf 126457259802696) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 130306155323595) (lf 138003608412254) (lf 130306155323595) (lf 130306155323595)) (node (lf 1126035161941164210) (lf 96768029491236) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 16644137080)))) (node (node (node (node (lf 1597573) (lf 918834388870463542) (lf 1597573) (lf 1597573)) (node (lf 94569476931722) (lf 123159664394326) (lf 94569476931722) (lf 94569476931722)) (node (lf 7449747535) (lf 1130491476795719692) (lf 7449747535) (lf 7449747535)) (node (lf 2039929) (lf 127554489745446) (lf 2039929) (lf 2039929))) (node (node (lf 385041) (lf 475160) (lf 385041) (lf 385041)) (node (lf 1466531) (lf 864791188308705334) (lf 1466531) (lf 1466531)) (node (lf 12765570287955625001034) (lf 138001058676774) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3277079)) (node (node (lf 117658348609682) (lf 774704903854850076) (lf 117658348609682) (lf 117658348609682)) (node (lf 105565935485086) (lf 7114276922) (lf 105565935485086) (lf 105565935485086)) (node (lf 15906660517) (lf 84671522357256) (lf 15906660517) (lf 15906660517)) (lf 3178833)) (node (node (lf 87046201075363972919787536) (lf 11543461932) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1646665) (lf 116555346821204) (lf 1646665) (lf 1646665)) (node (lf 62129856929871) (lf 7010555464011580047382) (lf 62129856929871) (lf 62129856929871)) (lf 94560952975371))) (node (node (node (lf 1122437) (lf 136348770959418) (lf 1122437) (lf 1122437)) (node (lf 130303739125901) (lf 136354877866086) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750412361) (lf 1130496975025029142) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056429) (lf 130853293113386) (lf 2056429) (lf 2056429))) (node (node (lf 1187857) (lf 1116987273641295896) (lf 1187857) (lf 1187857)) (node (lf 105015777091751) (lf 7822320307239519846454) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101305045) (lf 1130531061228175402) (lf 15101305045) (lf 15101305045)) (lf 3277089)) (node (node (lf 711654513434574986) (lf 1035913683047759900) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 141300197695665) (lf 105560633196608) (lf 141300197695665) (lf 141300197695665)) (node (lf 108203214782563847118798886) (lf 114358336749576) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3408225)) (node (node (lf 2886000675) (lf 12214730806) (lf 2886000675) (lf 2886000675)) (node (lf 1044949476249731208) (lf 117655261233238) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 62129856716849) (lf 8781695096670051434518) (lf 62129856716849) (lf 62129856716849)) (lf 1116978478823964700))) (node (node (node (lf 9740205143287027277830) (lf 112159515033676) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 4228243495) (lf 7379562415175108132908) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229187940496) (lf 1130500273828397082) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3187075) (lf 12752191550) (lf 3187075) (lf 3187075))) (node (node (lf 11879456905) (lf 112157702848536) (lf 11879456905) (lf 11879456905)) (node (lf 136352328261814) (lf 1008906378532306998) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025162911) (lf 138003608961118) (lf 123710025162911) (lf 123710025162911)) (lf 3391789)) (node (node (lf 10805813389) (lf 918820091930968092) (lf 10805813389) (lf 10805813389)) (node (lf 1663171) (lf 109958679707720) (lf 1663171) (lf 1663171)) (node (lf 66527500755017) (lf 8191048000041778364428) (lf 66527500755017) (lf 66527500755017)) (lf 3408241)) (node (node (lf 160531180961796) (lf 117660629778496) (lf 160531180961796) (lf 160531180961796)) (node (lf 1679437) (lf 1117019159479009382) (lf 1679437) (lf 1679437)) (node (lf 679987) (lf 1071957877122252832) (lf 679987) (lf 679987)) (lf 14362435670))) (node (node (node (lf 24740152582149) (lf 136348770959450) (lf 24740152582149) (lf 24740152582149)) (node (lf 62126769446957) (lf 8486457131592242069548) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916741) (lf 1130514567882424352) (lf 14295916741) (lf 14295916741)) (node (lf 3211529) (lf 127556100358206) (lf 3211529) (lf 3211529))) (node (node (lf 14295474323) (lf 105563585773596) (lf 14295474323) (lf 14295474323)) (node (lf 4362575917) (lf 105560230330426) (lf 4362575917) (lf 4362575917)) (node (lf 141302345375905) (lf 1130534361910591562) (lf 141302345375905) (lf 141302345375905)) (lf 3522875)) (node (node (lf 14966595743) (lf 1008892085552283676) (lf 14966595743) (lf 14966595743)) (node (lf 14295867589) (lf 112157702963276) (lf 14295867589) (lf 14295867589)) (node (lf 13355938164705535279146) (lf 882806691430170636) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3391869)) (node (node (lf 127005875298467) (lf 116561923440716) (lf 127005875298467) (lf 127005875298467)) (node (lf 112713566560397) (lf 1130488177992351752) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147495) (lf 1071957877390688292) (lf 8121147495) (lf 8121147495)) (lf 864785690750451723))))) (node (node (node (node (node (lf 548869) (lf 1035922481624170540) (lf 548869) (lf 548869)) (node (lf 1035927981531652258) (lf 13691076684) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 130306155323533) (lf 1130500272620437512) (lf 130306155323533) (lf 130306155323533)) (node (lf 974903) (lf 127554355527716) (lf 974903) (lf 974903))) (node (node (lf 81000834017453136398098442) (lf 7517061131) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11216124835161333678096) (lf 9150548925446248644652) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12618104422856248672278) (lf 1130534359092019232) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3244301) (lf 127556905664586) (lf 3244301) (lf 3244301))) (node (node (lf 116558702723204) (lf 123155772080156) (lf 116558702723204) (lf 116558702723204)) (node (lf 35738356244527) (lf 963882476215304250) (lf 35738356244527) (lf 35738356244527)) (node (lf 1153045214564843680) (lf 16846143582) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3440961)) (node (node (lf 14966579351) (lf 9150620974244193681436) (lf 14966579351) (lf 14966579351)) (node (lf 15503794371) (lf 1035940071998275660) (lf 15503794371) (lf 15503794371)) (node (lf 7315742797) (lf 7453340366678639755276) (lf 7315742797) (lf 7315742797)) (lf 3539325))) (node (node (node (lf 1597587) (lf 100063074762763) (lf 1597587) (lf 1597587)) (node (lf 59926672416811) (lf 15033172058) (lf 59926672416811) (lf 59926672416811)) (node (lf 1712335) (lf 138001058463756) (lf 1712335) (lf 1712335)) (node (lf 141303956185273) (lf 882806693443436586) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1187979) (lf 14362001432) (lf 1187979) (lf 1187979)) (node (lf 1515699) (lf 100061598400566) (lf 1515699) (lf 1515699)) (node (lf 1810525) (lf 1130525563401519142) (lf 1810525) (lf 1810525)) (lf 3195163)) (node (node (lf 1261025489527685128) (lf 7822239228152575868956) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 35738356162593) (lf 136347495776314) (lf 35738356162593) (lf 35738356162593)) (node (lf 15906414757) (lf 828755799051681800) (lf 15906414757) (lf 15906414757)) (lf 3490133)) (node (node (lf 123708011454621) (lf 136350985551916) (lf 123708011454621) (lf 123708011454621)) (node (lf 1477237857751474244) (lf 1035944469642133588) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 7449960551) (lf 104463671476246) (lf 7449960551) (lf 7449960551)) (lf 10470121500))) (node (node (node (lf 13221601413) (lf 1008911876090232843) (lf 13221601413) (lf 13221601413)) (node (lf 1062946280693907596) (lf 9150404810258172526636) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62128917192777) (lf 1130514567211335702) (lf 62128917192777) (lf 62128917192777)) (node (lf 140754267504860) (lf 7453340386469849055280) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 2214731785) (lf 112155286781976) (lf 2214731785) (lf 2214731785)) (node (lf 105015642742935) (lf 918834385582129206) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826911) (lf 1130511270421233712) (lf 1826911) (lf 1826911)) (lf 3162407)) (node (node (lf 1286173) (lf 7527136358968959959068) (lf 1286173) (lf 1286173)) (node (lf 1153027620231119008) (lf 7896125307828606435400) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577798375) (lf 828744804203675660) (lf 16577798375) (lf 16577798375)) (lf 3408231)) (node (node (lf 12013838499) (lf 14227767354) (lf 12013838499) (lf 12013838499)) (node (lf 58829979623499) (lf 123152819290202) (lf 58829979623499) (lf 58829979623499)) (node (lf 13577312605488510992432) (lf 828759098794573850) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 12214951990))) (node (node (node (lf 13422952585) (lf 116555346771979) (lf 13422952585) (lf 13422952585)) (node (lf 12819243183) (lf 864785693569187884) (lf 12819243183) (lf 12819243183)) (node (lf 14430150867) (lf 1130517866014703642) (lf 14430150867) (lf 14430150867)) (node (lf 3260675) (lf 1044942878038360132) (lf 3260675) (lf 3260675))) (node (node (lf 1204243) (lf 117653784674328) (lf 1204243) (lf 1204243)) (node (lf 34638576115739) (lf 1035927977370370102) (lf 34638576115739) (lf 34638576115739)) (node (lf 1008928926440472734) (lf 16845881406) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3260721)) (node (node (lf 2214846487) (lf 7896161312436369653788) (lf 2214846487) (lf 2214846487)) (node (lf 1613893) (lf 109958679838792) (lf 1613893) (lf 1613893)) (node (lf 16712016073) (lf 8560027917512914272268) (lf 16712016073) (lf 16712016073)) (lf 3252619)) (node (node (lf 11611185285) (lf 12885819456) (lf 11611185285) (lf 11611185285)) (node (lf 42336231399437) (lf 137998776573974) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023603) (lf 127554087092256) (lf 2023603) (lf 2023603)) (lf 15435874315)))) (node (node (node (node (lf 286739) (lf 94567329038380) (lf 286739) (lf 286739)) (node (lf 90067113590792198824411146) (lf 14227816532) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707800064226900869260) (lf 1130517864806744072) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16712130791) (lf 96768163708966) (lf 16712130791) (lf 16712130791))) (node (node (lf 112711552835717) (lf 819740897712504856) (lf 112711552835717) (lf 112711552835717)) (node (lf 105564995961004) (lf 9150593961442522431532) (lf 105564995961004) (lf 105564995961004)) (node (lf 14967038103) (lf 138001058660388) (lf 14967038103) (lf 14967038103)) (node (lf 3211535) (lf 8560289163674697580624) (lf 3211535) (lf 3211535))) (node (node (lf 84022336846697872777953286) (lf 136349911810076) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4362592311) (lf 116554273030202) (lf 4362592311) (lf 4362592311)) (node (lf 1859779) (lf 1071978764957499486) (lf 1859779) (lf 1859779)) (lf 3547567)) (node (node (lf 35736342732825) (lf 100067101294636) (lf 35736342732825) (lf 35736342732825)) (node (lf 15503909059) (lf 1117004865827897420) (lf 15503909059) (lf 15503909059)) (node (lf 7315497005) (lf 127552744914956) (lf 7315497005) (lf 7315497005)) (lf 3441023))) (node (node (node (lf 872488965) (lf 112159514787898) (lf 872488965) (lf 872488965)) (node (lf 59926672416805) (lf 16643981402) (lf 59926672416805) (lf 59926672416805)) (node (lf 14966972619) (lf 16845471756) (lf 14966972619) (lf 14966972619)) (node (lf 136905708339384) (lf 7453340383171314171946) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1302667) (lf 868376) (lf 1302667) (lf 1302667)) (node (lf 1499191) (lf 7379562420672666271798) (lf 1499191) (lf 1499191)) (node (lf 6241869853) (lf 101166479220778) (lf 6241869853) (lf 6241869853)) (lf 3391773)) (node (node (lf 50031738724379) (lf 9150404801462079504412) (lf 50031738724379) (lf 50031738724379)) (node (lf 1441187618913386528) (lf 8265060184905422045248) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 129757540286628) (lf 882806691161735176) (lf 129757540286628) (lf 129757540286628)) (lf 3359067)) (node (node (lf 1008911880453079196) (lf 112162400469046) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 15638077641) (lf 1117009263874408532) (lf 15638077641) (lf 15638077641)) (node (lf 16040902830) (lf 107762206408726) (lf 16040902830) (lf 16040902830)) (lf 954848888546885643))) (node (node (node (lf 73735) (lf 105562445316160) (lf 73735) (lf 73735)) (node (lf 3288719403) (lf 954857684640153644) (lf 3288719403) (lf 3288719403)) (node (lf 123709085556937) (lf 1130525562327777302) (lf 123709085556937) (lf 123709085556937)) (node (lf 7449862207) (lf 114361021104176) (lf 7449862207) (lf 7449862207))) (node (node (lf 5436088337) (lf 918844280247222296) (lf 5436088337) (lf 5436088337)) (node (lf 9076626847213796245654) (lf 9150503894947532996662) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690034719) (lf 1130525564072607792) (lf 53332690034719) (lf 53332690034719)) (lf 3309863)) (node (node (lf 10478164998020239958042) (lf 7527172387765978988572) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 5033730115) (lf 918844282663174216) (lf 5033730115) (lf 5033730115)) (node (lf 16577847527) (lf 82472767504396) (lf 16577847527) (lf 16577847527)) (lf 3391851)) (node (node (lf 15235080355) (lf 15435874362) (lf 15235080355) (lf 15235080355)) (node (lf 99740291179273090748661770) (lf 1117019159478976602) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 958563) (lf 8191210137324945391642) (lf 958563) (lf 958563)) (lf 12886040640))) (node (node (node (lf 352267) (lf 117654858416139) (lf 352267) (lf 352267)) (node (lf 16040452267) (lf 900814490588217388) (lf 16040452267) (lf 16040452267)) (node (lf 14430134419) (lf 1130493677161185312) (lf 14430134419) (lf 14430134419)) (node (lf 3416479) (lf 1071971072872398928) (lf 3416479) (lf 3416479))) (node (node (lf 1466515) (lf 123152819290136) (lf 1466515) (lf 1466515)) (node (lf 11584834534455804051482) (lf 1116992771199991862) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 53332690051105) (lf 1130514570298343492) (lf 53332690051105) (lf 53332690051105)) (lf 3424567)) (node (node (lf 6375596059) (lf 954848890426392604) (lf 6375596059) (lf 6375596059)) (node (lf 13490495683) (lf 954875278302806092) (lf 13490495683) (lf 13490495683)) (node (lf 59930564976683) (lf 93467883945996) (lf 59930564976683) (lf 59930564976683)) (lf 3449251)) (node (node (lf 1368103) (lf 117661166649416) (lf 1368103) (lf 1368103)) (node (lf 100344827939107644646129676) (lf 138000521404464) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1859795) (lf 93469494558756) (lf 1859795) (lf 1859795)) (lf 1138794)))) (node (node (node (node (lf 1138821) (lf 100064886734902) (lf 1138821) (lf 1138821)) (node (lf 96218878664867) (lf 14227996756) (lf 96218878664867) (lf 96218878664867)) (node (lf 1695823) (lf 1130534357481406472) (lf 1695823) (lf 1695823)) (node (lf 16577781943) (lf 104464745218086) (lf 16577781943) (lf 16577781943))) (node (node (lf 7527046280383705464964) (lf 1116978477548142616) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105564995944592) (lf 94565517049900) (lf 105564995944592) (lf 105564995944592)) (node (lf 52232909905995) (lf 1130534359360454692) (lf 52232909905995) (lf 52232909905995)) (lf 3162391)) (node (node (lf 118209782145171) (lf 7379472334386467536924) (lf 118209782145171) (lf 118209782145171)) (node (lf 864796144030826654) (lf 1117009263874179130) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15638225093) (lf 5903633718300100444168) (lf 15638225093) (lf 15638225093)) (lf 3375437)) (node (node (lf 87045020344130017658339344) (lf 112161729380396) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 126458200129730) (lf 963886876006727764) (lf 126458200129730) (lf 126458200129730)) (node (lf 1957999) (lf 828752501456273430) (lf 1957999) (lf 1957999)) (lf 85771235328024))) (node (node (node (lf 4630618117) (lf 7114014731) (lf 4630618117) (lf 4630618117)) (node (lf 97318390292645) (lf 136354475212896) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845519) (lf 1130491477466808342) (lf 16040845519) (lf 16040845519)) (node (lf 761917) (lf 114360618450986) (lf 761917) (lf 761917))) (node (node (lf 1695903) (lf 918828887084204056) (lf 1695903) (lf 1695903)) (node (lf 65425170161687) (lf 864791191127326774) (lf 65425170161687) (lf 65425170161687)) (node (lf 6241820749) (lf 1130517867088445482) (lf 6241820749) (lf 6241820749)) (lf 3178785)) (node (node (lf 85232590831888008332066826) (lf 963856087936090140) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691323553) (lf 954868681635692608) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029808365607) (lf 104462731952136) (lf 61029808365607) (lf 61029808365607)) (lf 3539291)) (node (node (lf 1335331) (lf 123157516910646) (lf 1335331) (lf 1335331)) (node (lf 114912455598217) (lf 9150593984532266614870) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129856946225) (lf 122055857782806) (lf 62129856946225) (lf 62129856946225)) (lf 85769020735499))) (node (node (node (lf 9739988966106397196292) (lf 112159514902604) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3154468903) (lf 94565114003500) (lf 3154468903) (lf 3154468903)) (node (lf 941365585509941392) (lf 1130493676758532122) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17249018081) (lf 8560289146082511536176) (lf 17249018081) (lf 17249018081))) (node (node (lf 11879456909) (lf 1117002666804314136) (lf 11879456909) (lf 11879456909)) (node (lf 16711622839) (lf 9150539923744552026166) (lf 16711622839) (lf 16711622839)) (node (lf 6376087583) (lf 1507445) (lf 6376087583) (lf 6376087583)) (lf 3260715)) (node (node (lf 10805813403) (lf 900805694897848348) (lf 10805813403) (lf 10805813403)) (node (lf 13624713411) (lf 9150539933640156676168) (lf 13624713411) (lf 13624713411)) (node (lf 1908841) (lf 7010456379322219577356) (lf 1908841) (lf 1908841)) (lf 3539307)) (node (node (lf 1351717) (lf 109964048269376) (lf 1351717) (lf 1351717)) (node (lf 927853687049044106) (lf 1035951066711900256) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 974931) (lf 96767761055776) (lf 974931) (lf 974931)) (lf 14227767307))) (node (node (node (lf 1400971) (lf 9329000538) (lf 1400971) (lf 1400971)) (node (lf 8781505959783715651750) (lf 918828889097732140) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1531287651155091538) (lf 138001058627616) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 3547567) (lf 1071978769453793374) (lf 3547567) (lf 3547567))) (node (node (lf 14161207443) (lf 94568469331996) (lf 14161207443) (lf 14161207443)) (node (lf 4362575931) (lf 105559156588602) (lf 4362575931) (lf 4362575931)) (node (lf 1585320401323032608) (lf 16845979722) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3440955)) (node (node (lf 10805829787) (lf 85769021243420) (lf 10805829787) (lf 10805829787)) (node (lf 13758963909) (lf 1008918473160212556) (lf 13758963909) (lf 13758963909)) (node (lf 58830516477995) (lf 7674638245168773726220) (lf 58830516477995) (lf 58830516477995)) (lf 3187075)) (node (node (lf 10847144912193109417990) (lf 13422641224) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912724082829) (lf 138004682154094) (lf 114912724082829) (lf 114912724082829)) (node (lf 991349) (lf 8560081973902582349860) (lf 991349) (lf 991349)) (lf 819749693805658123)))) (node (node (node (node (lf 1204363) (lf 100061598367755) (lf 1204363) (lf 1204363)) (node (lf 95668988559498) (lf 126458199326806) (lf 95668988559498) (lf 95668988559498)) (node (lf 6375989323) (lf 1130493675819008012) (lf 6375989323) (lf 6375989323)) (node (lf 1693419988264583272) (lf 130853024677926) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 385035) (lf 12885426200) (lf 385035) (lf 385035)) (node (lf 1466515) (lf 900819985864540214) (lf 1466515) (lf 1466515)) (node (lf 12765570287955625000986) (lf 1130507971215212582) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3293463)) (node (node (lf 117659959222418) (lf 774704904928591900) (lf 117659959222418) (lf 117659959222418)) (node (lf 864796144030826654) (lf 7516930106) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15235326117) (lf 7674566185375712411656) (lf 15235326117) (lf 15235326117)) (lf 3375445)) (node (node (lf 123705863954589) (lf 123156845821996) (lf 123705863954589) (lf 123705863954589)) (node (lf 57729796874309) (lf 116555749474388) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129856929839) (lf 96767089967126) (lf 62129856929839) (lf 62129856929839)) (lf 9328607256))) (node (node (node (lf 11074084997) (lf 954868679756480523) (lf 11074084997) (lf 11074084997)) (node (lf 97318390243469) (lf 917610) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843434569) (lf 1130500273559961622) (lf 62127843434569) (lf 62127843434569)) (node (lf 2056413) (lf 855785096081817648) (lf 2056413) (lf 2056413))) (node (node (lf 1140957193) (lf 918834384642424856) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091735) (lf 7896107283534492270646) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101305037) (lf 1130534359763107882) (lf 15101305037) (lf 15101305037)) (lf 3178789)) (node (node (lf 711654513434574986) (lf 85769020981276) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 141300197695649) (lf 1035933474525855808) (lf 141300197695649) (lf 141300197695649)) (node (lf 15638257891) (lf 122054918258696) (lf 15638257891) (lf 15638257891)) (lf 3440993)) (node (node (lf 3422904355) (lf 136351656640566) (lf 3422904355) (lf 3422904355)) (node (lf 1663051) (lf 1117010363385987158) (lf 1663051) (lf 1663051)) (node (lf 62129722695761) (lf 6272631660065350516762) (lf 62129722695761) (lf 62129722695761)) (lf 11543085063))) (node (node (node (lf 9664798852) (lf 1117004867103031372) (lf 9664798852) (lf 9664798852)) (node (lf 7449468967) (lf 7527136367765052981292) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 138001058578458) (lf 1728595) (lf 1728595)) (node (lf 3195139) (lf 999903583229689918) (lf 3195139) (lf 3195139))) (node (node (lf 14026940553) (lf 1117004865827602456) (lf 14026940553) (lf 14026940553)) (node (lf 34638710399019) (lf 1035927976699183158) (lf 34638710399019) (lf 34638710399019)) (node (lf 123160269340878) (lf 138004682702958) (lf 123160269340878) (lf 123160269340878)) (lf 3457325)) (node (node (lf 14832378013) (lf 8265060165114212745244) (lf 14832378013) (lf 14832378013)) (node (lf 1728707) (lf 1008916275210747976) (lf 1728707) (lf 1728707)) (node (lf 66528037642313) (lf 8781343810401557757964) (lf 66528037642313) (lf 66528037642313)) (lf 3441009)) (node (node (lf 160531650748420) (lf 12885639232) (lf 160531650748420) (lf 160531650748420)) (node (lf 44535388921925) (lf 1117019159479058534) (lf 44535388921925) (lf 44535388921925)) (node (lf 13651122103079349665842) (lf 8781505950983259668512) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 737291))) (node (node (node (lf 42334217805837) (lf 123152416636939) (lf 42334217805837) (lf 42334217805837)) (node (lf 62125695672337) (lf 954857686116761644) (lf 62125695672337) (lf 62125695672337)) (node (lf 14832804037) (lf 1130517866417356832) (lf 14832804037) (lf 14832804037)) (node (lf 3227913) (lf 130854635290686) (lf 3227913) (lf 3227913))) (node (node (lf 1745043) (lf 109961632350236) (lf 1745043) (lf 1745043)) (node (lf 4362575901) (lf 105560632983610) (lf 4362575901) (lf 4362575901)) (node (lf 1153045214564942032) (lf 13959602256) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3244351)) (node (node (lf 10671579287) (lf 1008892085954936860) (lf 10671579287) (lf 10671579287)) (node (lf 13758931077) (lf 1117004865827717196) (lf 13758931077) (lf 13758931077)) (node (lf 13355929156955920744490) (lf 909828289194442764) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3416479)) (node (node (lf 127005875364007) (lf 117661435084876) (lf 127005875364007) (lf 127005875364007)) (node (lf 121510062301381) (lf 1130491476527284232) (lf 121510062301381) (lf 121510062301381)) (node (lf 8121147479) (lf 104464611000356) (lf 8121147479) (lf 8121147479)) (lf 864785695783780396))))))
set_option maxRecDepth 524288 in
private def p30264 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31942de8575147d3f4e7e98c6b02e630d27e9c16b02de313a004ccc11f9e105c00480d11fa63f562138cb69fa7032402f8bfd1f9a109476b8c0d0da315d4515400984aa0a047bd86e10012014432e8c3d0da23be41088fd18aea311a7e7c06d00de316a7e6c0d10192303a7e5cc5d02d630fa7e4cc5b02d630f27aec07302ba3dc2005c00b04e217b47ae82009f3f01447cf4f7780a200c4063812300ae02947bb867a9f8f310466e8051084602927e2c2711f870af410046ab8eb21aaa7e0c25b00de10842ba8a8904221b4c330868f014a033462a849919093efe0128f9d005202dc0c4818507b630fc61c8c35188e313c111857509322a22005cd0b0bda002c7aec2bd0559200631d80a901aa3d7215cc9a30b4e2682005c0251f3a00a400d863d04e201cc1fb824503de0c0c18c8f6706420c8c04b8093016e058c0c4818502f60f740a383db001630fc61e8c37189e30e461a8c4704aa01bc06684230932088c4008f7a801718f41228051001619bc2ba82b9137519be12d806f1992324463e8cf9044603342118f7a857315d44d189d114560be414c860705721bb433786f505de126464a8223199d002e6398cad18b632ec65a80cd04aa01b407484230932002a1fbc1cb043d00e60dd806f08060fdc6798cfd00720d3c00a4fbd8646065a7ddc3311f730af418c4fb784a2014c0528f7b0d220c8c33283190d963ed615781f09f670c8c15783189f0f3dd47bd8d051ede3e1a7d8c1591f453bc61408ef103e13ebe3bb86c69f5b18f4123824b00ee09b438a4fab84961c560e2821e8cd31de4347400b826e1a9c35586610cd21a3c38a80a500160f327d4c17b04ce0cdc18e4fa78d6e06627afc63b1ebd3e960528f770d6d3e8e03a81409ee73dcc0a4807318653e860bd833306393e7e07480a50d1a1a3c348865d0cc2199435b86a70d36066409b84c902213e760c08f509f0303ac08d443f819a3e0402981970d6e1aec35e865d0cca19a434686c70cfe1b9c05281f300ba015c1438533087e00cc68284e319e53e6e08780570d2e1ddc33d4f9987ba0f327c4c0771f113e5e1fb83d89f2b19b43674f9385ee18e27c8c03b00bd3e3e3bf874e9f1b0afc08d4f8b8d9e029433686949f1309b410d4f8789f234427c2c2bf1f070ccc18c4f8182c605940b38c6d18a63df603a8f7c9eff06f40f84f7d81e605127bdc2811ef302943708f778eee1a327bac0d105021b8432e868d014a10647b64f73828e05246198f718086024a7b7c41f1edb3be467e4f6b934a15644d04f699eca325a7b3c0a901560c827b2c1c304013d8e1388f618386080a3b0c5c70ce719cc3b04f5f815603747aec34b06393d6e2fd86531d52187a7acc041076d3d5e06980629eab18fc2f5837909013d4e21c840a9ea301d40a24f4f886613a2756c5fb1d593d362f585e1072a0e5c21984909e970d5431f863b09c60e5418dc43309fd0c6618d80b506313d2605b831c9e17111c2af8f0a8de30dd433bc4c30901073e33b86f0839b07340e785f4834713140d14f478aca18a27a2c4770e4e188c33ac6750ee53d0e25a819109e93d06381832c829f04bc0a746798cf21e242fd86549e3f3c7c37946718eda19c4383832a9e7f184c16b862c9e7b184c32c82d90c593cee2eb86549e731d0433a870b0659071e0e3802a8e7f13d42fc84610e7e1c8c23b4f378e0619e43c48f358c0e1952799c7030dd71e2c3754f318172139a797c7210efe1cf2796c5f70c453cae08582ba9e531ac4391c76f0e451cbe397878b0d593c9e071834a8d4719d43514f258e6a1d0c37d4f238f161cba790c72f1e3f1e2c3b44f1d8ce21bbc15d4f1b8e3e1cae3c5872a8347068c04581609e33183478bc10b090d3c562f48ebc9e2709ac10c4f11898616441be840a9e1f195c3144f0d8ca217143c4878b0eb53c2e30f8f0989e611763b6876f0e7d114e22980ad08b93c1e294864509013c16303830f05713c0e2fc846108e93c0600c802707053bfe13682189dfb037402f4efb86ba0f5277cc079085a0d741ed4ef78a7e17d277ac6570c613bce1418ef18d8e1ddc3704eef815a02dc0d64eed8eb21a72775c3951dd314fc773c5470be90726059802a838f071c0e485f49dcb10b41c94ee380f2304c21783da9dc3184426f447181e211c276fc4bf08213b762f185ef092113860be84e09db719643184ed981b6017a76bc4f91d993b560758106836b12fc20a41af836a02a40d74ed3852a02d40d84ed18772018a767c0e106760a521eac079085a0f5227ec63b0c7e142227dc4fd09f6191a766cc0d0932304a765c4910c2a138a763c07906ae3b1a271c42707520d541ca44df89c602dc26f4ec5884e3b1227cc17d09f210a42724ec9884e0ec41ca43b781be0edc0304ec787e610941ea4ec58762116a761c46d08de17cc75f82ac9d8318e4195877d0efe1c1275fc1ed03ca00aa75ec4c50c8d3aee3c5877a9d7309bc10d4231895a163c11886390dbe1d8c3c14eb78b2a3ad625f86469d67135425284210ca13ac6254849e9d5f113422880ba9d5b1884755c6531d531da4753c78b0f113a962fb85ff0c4504fe07c813e9d4717dc750c6010c453a7e234846b00553a6e74d8e9d8b1228fa74dc1e91349167e2ce859f01493a662c6827d0b953a5e14c830505ee0bb230fc5f70c3d2e0e22184471705) (ReplayFast.packedGroup 6 0x2a40578f709f1b06147c64fcd882e16c215cc2b904ea3f3481ec0b70b613f3615c82751f990ae681d82b9207a058c80a503d807a3b6480882bf1ece017a15cc9a32076342c7c4903d057240fa7e6cfcd064140468088c3502ca30da81fc16318e605940b38c5b1efa30f281ed03b1a163e247c282b9202e3f2215cc25103de014c2ba82b90a663bce2cd8ef91de540ee13c90368cd3029433486d2a06f40ec32e4c1fa06e307c611503b807a017c05480ab1ece3f3616a831c9f6f037c7ff4f578842107477c8c2b19ea0ec4332c03b1ead19763308d0b204640cc32e8665084240b2332cd0b204640cc330865d019a1994602806f1dad199603b826d0436087c1108025036e3e747db806d17f91976066865d00ee09b410d821f1f5a00940148f9d0cca40640368799024630d2332c417083a108421183db19ea33e406c818901751976332865d08423be462381230b5622ba7e0cef9196919960378799024630f232ec0cd00a60954052868d0d221974332867b0d963b5c61e812300ae22bc00285a703e53b5e0298255014a1a4433286cb0d1a19743708ed68cc3408c6858fc10cc22d047e690399df231f27e6c05304aa01c421080a50d1a1a4432e86650dc21b2c7e68c73203301dc136821b043e08840db8fb69f9b014c12a8ed79efe3fa415785a106320c8c14346619f8240cc12a817b1f420ccc05580b1017209b418c81ab055e051c80c86611f5a02447d883d9207640e40648fcd180a2ff476b86d0a07730340649038a033107421084231df233d427c8cf88cc33be41998319055e3e84136805304aa19846068cb5019201bc0528fd91efd20063b386ca8cc3051c1998319055e3e8413680b902f640cc029825520763ec43308575207203247e68bfd1dae28aa330cc3d10024064330503b80e2051c0bd805304aa40ec05286910cca1b2c81e8c3d1002055c330503d80a609547bf503b8192030c5fc50399f9e014c05286910cca1b2c7bf8c3d1002198465a5037845a08946454fc19f8240d606d866e9f83014c12a803d00be02a405580d301be0c747d68c1d18fe0c8c7c4806b1f8208946395033830a0afc7c050318d7640be3b3867ea05b3be46064fe580d201b40378c59193206047f2502b8aea3282814c0d300bd409e21090259df23282811c00919493f6e02880a51fb6045280ec0e701d24072810c78b0de5407e06480c31f9a3e5c5fc501d9f3a316280dc0b706412d0606680c917fd2cfe59f85a1168119860388fc918b6029434786910cc21994353869b026e045424c848309d232ea80ccf89017a033406880c9018631cc65b8c05184605ec199803b00c201cc04b844f0365405e0c0901581da3d42809c5a1050540460b3816b18a931462f485e10aaa31442dd853517b5307e1118c1ea01f2bac2d08ae4a01b17b42f0817b1f420b3c1904f799ef20a0a75dc5df0c723aec3b2500b8caa1e2631c8ebb0f1140267f98d02a00f3fcc6184ed79dae2ffa802c0d920070114049500180e2400402981851fe632ec0b79003014a3dec34883230cca0c6436582af03ed400e0c28ff3197612640b7807100a63ff40529001817a03440648cb7180a3ffe1d88fec9ffb088403880530d1e1a4433086650d4e1c4c36581f703e60abc00780131ece0c8409b83cd0162051c1ee807f0132308a7fdc2110d923fe63bc86d29fef0ec40304fd99fb21b2a7fac1a706953fce2198fd69de732846068fe901923bca7f8c165029202940418fef8d1a1ddc3414fed807a01827cbc4251f2d3fae0db821e9fd306f40f94f9780e63e5a7f3c63b0bda1784167834b06313f967a8826d004a087a142c2af050a0c627ebc48f09d10a161998cc08017108477c8cc8801300247d68f891a16002c1428cb09ddb1a6c087480181ce03a47ce8c5a850b342c004800b04e218ec0378801050a0d2c18c831d055e0b1c054816303120604620866f1dd90a164008d0b0012002c7d6827102f60c7419082c7050a309a7e9ca3f041a274a7e1c0570006043a7e0c0d1083a3f4a336c66d01490a166208fc102d60a12546cfd7083a303a142c05101860894191825b00de3f0c54680bb082e0294346865d0dc20a142de8fc7884e3352546c0ad01c606a466a84e50b7a337454584cd15193f0e03c880b0aea334a7e0cc5f1f7f055c7d146e381020a0434287790dc52006685800900163302337c03d00bd002e7d68f8904e218fc15e8fa106320c841008323015e02dc0b18189030200a40db81c302c20f6c005866f18ea31746128c8d195a333c6648149093208a448e466f80a220043378fc10446089460f466f80a219ba400c63f02c2308c6458c5b18e632d465d822d0292126448e400b830a02bc7c48fbf18790026138800b03863f0c00582711a1618ec400800902c606240c2818102f60d2c18c82af1f8d3f8e7ed80a49fbb1d9c34d4b419686169c5a04fc780e60fdc6608fdd1f8d3f864f2859b13cd3f7e2cd88b09fbb011402f4fdb8d363f663b386909f8f3f3c6208eed9812014412a80c918ee317c7e3812301d21a4c776810e801309c4400800b008a01cc1fb8d0b0c760c7419080bb06460d2c1638fb11eba08840044fd784aa3f346078fd3814a16f4336c695050a19b4374400980123f247e58fd309f210bc7eb816b1892311c2de8575164a04c45e84fd798ce)) (q (ReplayFast.packedGroup 6 0x2d485c90c18aa216d285ccced190e32fc12c8f769fd702d40578f7f03e23fac61e400d801a1db27e1c0c7168231d27cdc0b5015e3dfc0f88feb18e5027e0278fc30e761b3c0f8800f000a3e6a006c09f02ee060c0b180b5015e013c85c825d2182003464281231f861cec3678f7f03e23fac65d4fc3809e1a0434f8fc2a18305dc06380bf216b413c60e400da172097404f8163016e02d402790b50eb21a4c36681f103ee003429980a50b6a42fe2118f6ea16b42e404f90bf217642d27eccfd903ed42d60bb80b7016a42d285fc09f1efa06042f685e103de0b4c4da50b9813e06040bb818302c602bc027905318f233a4063812300ae19ec33f87770ece1a5c35d810f0226039c26890b8a17b0c2455350bb8d7a1a740b180af009e048c087811301ce132485cc143028e066285bc64f197d42d632790b38b62321a855c163015e013c091810f032e039c855409f813e1db2858c0a9016a0a52857c31310551db67be8181188602d43b650ada13a3062854c41f0cfb3be4623409f82ee060405a80af009e0ad48298c79018e048c02b867b0cfa1ddc3bc868d0d0a42a404f825104ae3314659905b213a087c1108c29004a0204855c147028542a60c0817718f2031c0c18ce902c6013c77c8ce300e2429e20f80a4a14b107c82f50a3998a0ad461f4fbd82c602a405a863d049231bc7de828ca1432adc57e46d98d2a083c39d86d88e2b323465680770e29427e84f8c6c846f071411b509f85d232fa84ec0730472086a84dc417204e32ac84cc2690b613fbe7f780a4a12f1de484ac68f0149424e06380bf18e2415c6105091995a0ba4662508f80ee3e92846c0d7051908de03b8237043940c681881969f8b070c7e2508b809e02fc0408059205e1a1a844c0e9021d421e174820ea10b12a423284c9093d41c60709070a107099c18e50719efa17b42f08fa920e20b4a840c06f041d3d067a080a489af17dc26b507f84ca0a340549014a0fb0bdc184832aa0f7098c10f50798806340a83bc78d0deb1dfc37a4fdd809e031c0b38197021e3f7435d50758db241ce39d868aa0e3099414a500381ae08fc1464ffb80e6035c11f90029f6331443834fa5839609ac10f466b8db2005439d866a8edb3df43b64f9384ca0802310c6211f0b18e43b5877f0ef93d167d2819a9e831d643494c83989a320c0918c109e7702a43374eb38c9e16c4636476d816e060c627864f0e6316c462946f38bee118c2558f448ceb19d4393466184ca3d92311c3310631135e2fd862086531e340a0c77f0e61021e4e88087031a05044f2830905ee0ca44dd904b0de61e2c7a04329810e27440a089e505ee0c2426b8109031a17b42f0832917e20b3419687050e0e1dfc3b786f50eda0bbc2ec86231f250ca615787ef010e0ca40bb814501ce00647d889d10282279417b830909ae04240c68a2b0fda17b42f08fa9063a02ac126827104ea0b3c19687050e1a1dfc38786f50e621e54177805f0bba1764759865502e6134c3308fdb184a02fc603432993a205044f28309010e31847d4817b06320c7462e82af049a09b41388c591ff609f451f4141810e0ca40a08c610666317a0a0c329010e063451587ef02ee05040d38a33099a12a427a84cd0e7a1d043bf87430e621e4c79d8eb08653135c08489d10bda1784181831313760ca41664c518ede1db226bd071010e2744515832920e63ea47d083331f0a0c6415e8c3f04ea2f9c16b8c3b1a16290462885fb0aae135a839cc611efa310a194c30906260ca44f2408793a218ec043830306120c4c4f289bb05aa0d1a838cc411efa317a3f5c72d0e861e4a043c7eb010d3e4e16b8a408fd7405c63447218efe1c82043cc6118f23df46218087115e048c2dbcc0b07ef0374337432985aa26ea043cc7918c218ec1a48cc513ca021c110905b196608948278c28810f331419480cd18c23df462181670c7a268c043904f048d021e6308f7d13a21fbc2f685e104120bc437e870f0f2a021c676865304de181c1fb82d31375021e37e870f0f2a1cdc379878b0ef628ac0438423084219542eb84a4810f09544d18bf113a228ac3f687eb014a3de434685b70eee3e4c34184af095a242c5038087012230a2834c21f19652ade1918ab720d141be2de8b24a0db295c1848a669ff7014c62d8fcf037a3fec7bf506b95fa2ade1898309156d41a61878aa8a0cf069c1a45065842a1b543b386cb1fd2418e29985aca0c318142688654a0bf3be4671505d99c61084676505b80ea087410d8025016a3d4282cc1b70439415e0bb8fb0a0ab3d741a54f7d82fe3df2827c075209d414e03a802f1852413e076815b0285412e14c831305dd3d7606a8f5ca06f09d433cc42b0b61135e13c83030c4240dc3b484d70cf10ae615c8d0b1346166c4d24f5f98b615d46324ecd8152036c7af47bf9d9a2ff215ccf89209617842f6827506420ae482782cf1efa3f3c823831d064626444ce87bf0b62105c218842b086e41447bd80d11a0633d424c8c66a0a304c426b8c6aa09f09d42a885aea09b10dc2d8504b84ea0ae413c80b7030a05ec2da85511fcd412621580baa08f093c1288c98a08b40f41905043883e4092820c185057e0c8215cc2b904f2408c820899d04ea3e8431f863b016e10ac21b83210a0a0af44cf84cd194d410615c8279204640fe13a85b09ee3) (ReplayFast.packedGroup 6 0x10f483c8cf0984f0aac62b4ae1840e048c063800d02c602d4057804f15c219ec33f87770ece1a5c35d86e5033a065c3b68c5d04a20a0411082230436316a3b6c1470312058c0748149022213446678c3104a20a041108f70840f07d4157862319b107d60068163060e081c62e8c5f066207d2103c163060e048c063804f00da03a48448fdd0d2e1a740a381490eee1d640fa867b0d261b34570820706621db2570c04f1eed1db66138ffb191d0c46673876d02c6048c18880c704ba027a2cecae10b3a2b8a3b6c311031a0424006818b021e048c0638163016a013c62c8c9f01d242247f18fdd0d3630840a387670dfe3dc48178c9904b21ae6174831486230634084800d0316043c09180c7016a013c3b68c59193e3f8c6108311028e3dc481786b9193a18f41558244a08f02dc05a85b0a05f0884027909d0476326c644825300620a0402b902f0dc90c467f18c21001a31640878123018e058c05a80af009e065c34286bd06220ba43ac8c990dce086c84e82210502326a7f1c00d18b201b40878123018e058c05a80af009e05240cb86850d7a0ba43ac8c990d12086c110802f01011ae60368163016e02d484e8ffb1932322412c82e903763dc4110820f0b621b4c6558779204e4252342c0e900da1ae409a410f8646043c15783190eda1a127e1c0b5015e06dc0de90689f7b100c04a476d856a339a35cc6a90d4e1d9c3bc869b0d7204440ccc199090613ac26f46858646043c1578319061e327a087c3230246031c0068163009e043c0fa8c5900da422434b869d0eee1d6433d86930d0a02943b68c891eef00c402b476d818e02a4057804f00ae00b40178c211ff6024c64d823b208d0a36017828c8d0b410c6538189193e0c9c84d8c9a83eb00340b180a9016a0c1c0fa829518b907d60b1830703ea048c063804f21121a5c3bb867b216230940178056860f048c0638251013d0a360a48080841732fc11b8c96840f058c05b80b50e2a06f412b80a503f2002c29985b519a1043e087863f031a00340b081f5809e048c0b1820721121a5c3bb867b0d3a1d643668123018e058c05b80b5009e027c02b825104ae097c00280310e2a07d484e85330b6a32fa103c123018e00340b180b5013e094412b8c5d213a316a087c00d028e048c063810902c6013c62c806d01d2422434e869b0eb21d9c34986a9026a04dc812806d02c617b42f08499194e06241698c9f156e0c1c1e480a4801b058c05b80b5015e17b42f08f7d0302060c0bb800d0eda081c08782d32126327c6538c712196433c64c905b043e0884012802902860f6c0a38ca100e2082c19390bd193642ec84e875918421a24040420b8246432c84981970d7a1d64344904f01023082087c0b7016a423c7bb81132192043a089c06f00e23f02087d08f040e1db40bb818102c6013c0898cb318e6031c091820b014a1a44087876700063bb2105d08f016e02d413085b1197d043e3b68177211e31cc09180c7030232cc7bb820702c602a405a80af009e1a3434887770ece1a0c35b869b021e42ac0738323064e050c6568147051a4314110808082271db40bb818102c602bc027820b0226048c63b8c79216a096401780ed014a050c34681470eee1a0c0408229055631ba089c20b040e1db40c08163009e044c0019053021e09647f141138416081c3b6818102c602d4057804f0226050c01280e7021e1a743ac8693014a096412d82030aa233b2105c0bf1f79044e0bb805504163f0c0c0820b21aa051c7bb82070eda05dc0b1804f014a1a3434890c50eee1d9c34286b70d360894089908b18e9435612c824f1989082e0a38f770302058c05b80b5009e082c7de90c5014a096412d85b119d94316103876d02ee058c027868d0d221ddc3b386b70d36044c85a908b89a206627dec12b010e05dc05b80b5018e032c63f8c1d1f2e431463e420b828e423c095808702ee06040b1804f0c7601ec05f86850442082c11480a50d1a1ddc35b907f1f7a0aac1a34685817e081c3b6818102c602dc027808121161a1c342839d0ece1de434d868f02260294241825904b633b42a883989eef423c103876d02ee060c0c08163015202d4057804f19d2321465d80c7024601bc12c8f77014a1a3434887770ece1a0c35b869b2156043c191832701ce000c6678143051a051c8278221010230c27bbc18321a1081e3b6800d02ee060c0c08163055e081c6538ce9190a423c65d806f04b242e464a8f7721a34344869cef919f1434605b80b508424304688430b8aea33e2103c76d001a05dc0c08163016e02d4057804f040e424c64f8c710246410c86590cf1932416c10f8221004a00a40a183db028e3284038830b0ef21a140408c21213a326c19382531ef50c2e34786b9014a0c2c0cb50cf801a04ac04380b7016a3be46508575219b16c465550cb805e413c6104207816e02d410390c9884616c47b750c784c232fa862c5752165430e77c8c90840f081c84782af0eda05dc0c08163016e02d4057804f04020094014814307b6051c63e8ce3196a031c091806f04b2029434687770d6e0c3c0cb4207a11e0abc3b6812b010e05dc0c0816300e2081c2ba8cb318e6098485c8c8b9eee322a85cc0b51ec9081e15790b9040e15447b4c2af016a3da2103c0b7016a081c2da81c3192d42e6038908f0eda05dc0c08163016e))) (q (q (ReplayFast.packedGroup 6 0x32ec0de800d18d601b40b1804f014a1a3c3bc86d3042a0a362ba90d2829b0034635806d02c602dc05a80af009e087c01481b7038a0f6c64a8cf900621084345405d862200040c2828d029a1b9c02e8715030a193c7e147158846058c027806d014a1a343bb86e1030a10fc32780b5015e32cc662821b0442404a373c001030a00343278c60829b18ec000818502f20a341a48423001a058c037814d18b2318462a8c5d037a0c9c55a428d88460c44006828d010e31643738ef91ebd1b9e0068163016e02d4057804f043e427401481b7183601ac017868b814a19f621f868d0a661ddc33d8ae0851b00040bc8185051a193c63c428d88460c440b1804f00da02940a6868d0eee1a0c00081850c9e01b405a80af1966086c84e8221051a30a22d4c64f19650536211831102c6013c03680a50d1e1de438986d30d4e00040bc81851df201b4211816303ee193c64f8fc317e2338c24c8575163a08441e883d305c60bac324814c83ef07dc63c459f8aea2c72188c00102f20614087800d016a031c06480bf0196315463c8c85190e31d460e8c7f213a3e5c63981f798fa0ba42ba8499163900060878001001a058c05a80af009e30d461d8c4f00da0c4485481f7187a087c014904718a6097c2cf843f019202fc8568c3e8b3f02dc2f085eb0a6612441cd443f9f1607ca0fbc001016e02d439880011876095c0878c4f21520c440068c3500da2f9c0b180b5009e3be462384990aea2c74324864f05c60bac621900d186e031c052868f0ef21a9c369871304220f441e9814d8b1e00441a883531d76053409b410f8002061c61d8189188605f461b85ed0bc20b4c0878ab7040e0c440068c3500da09740638163009e07dc367873b0d2a02941e4867c83ef097418781f0821f00040c38c3b0622003461a806d0312310c12e817d186e031c2f685e105a6058c05b80b5009e043c0f98533087e16d461f8c531df2311c21080a50d1a1a3c3bb87790d061b4c0fb8c3d05d215d410a443f8622003461a806d1886058c31d8279069241ac8238c530b522ad2188c0b5015e06dc0de821f1879043e0278001030e0624621800d186a30ec0be8c37018e043c036825d0bda17841698163016e02d431d86cf0d8e1cec3bb86950dc20c448518349050e41ac2cf87308623061c000817d186e031c0068c3500da30ec0c48c4304ba058c02786cf0e761a5405286cb0ece1b5434580b7016a07dc61e81bd05d208542d5873083ef00340c38c3500da05f461b80c7016a02bc10d909d04420a3460c410f80da09740b180b7016a02bc7f586cf0d961cec3b386950dfe029418a82e9187a087c01483db188e108439840018bda17840848001021e1db4552830305a6309c21f86e7056a0c0c084800d03161c5407482b504ba02dc05a80af009e0c441748cf103ee07c429981b70b6a087c85b4cf182c61b3c39d869f022a134426981f503422b72663c42120711c56181800d03163374667833b03ea1c5454e443f8002043c3b68aa5056a04242f685e106060b4c613804f0192411c21f86e7198e3442373c6e7184d331e036825d198e32ec17489a8998f058c05b80b5015e087c10d802904420f6c7bd842119f110fe027825d056a03248238c2700da00340b180b5015e10fc188864f1f0e427c647c2210435309e00680b7016a3acc21e431186222a9a552caa519cd2cfe2ba8cb2956b097c02780c9014a1a3434887770ece1b84365828703e616642998b3e954b02d4084800118be2a94087800d201a315455a800d18aa01b40b180b7016a31dc1988c75019242cc63a842320323b5c639476d8002042400680b50eda309c630900d18a9317e0be818918f1309e3b68323156a339a570c395073a016a55ac10f0002042405b80b5201a0c64157843f04be42ca21fc04f0212058c02a843e954b33a48068c848edb043c08485ed0bc20c0c15a82d30dd11c56036825d016a02bc02782e9025e32ec10f821b213a06dc1108c3103e202fc017808120e61b3a374c30913511b9e15a825d0212058c027805502fa10fe641843f2111168e110820e887f1a743ac86cd1f3510f6635817d18a90c4626381090bc217ac26984911549081e18790bc821f02d405b810f219907d655a831315ed043e0008c7102fa329c05a8109201a01763278c9e8003043c188800100ba07d41578623193907d602e810f062200040c48ca7208640747f2800d18b2048c0638163016e02d402790891fba1a740a4875918421a4c84e80a51932096c866405d8622043c00080b7016a16c481140018246031c027820715c207d435d86bd0ece1d6433f869b0d961a4c37380570246058c02780030222120c09180c7016e02d4027805d073a000438a82571fd214cc1cc4001805e0014000802d018e058c05b80b5009e09443748287014a07cc0a385a30b6210fa0fac2070312048c0638163009e06740cb814703ea1a5c34e87770eb219ec37086930d9a015c0168001000a00bc01986e9199e13c421e46e982c602dc05480b5015e09441408287014a07cc11085a3012616c4619443d815202bc6128cc71f7a332a0fac163018e048c0cb8147033a2b8431d81f5055e0c640c682070696062400680a9015e013c613806d01d205243b681110dca1ba426887670e76333c6188c950cfe1a541288045012a015c02e80a50066) (ReplayFast.packedGroup 6 0x30cc20c83c90782088411f8d051616084c64b80390daa1d9c331456d9f82108465f414b832e0624000908f1f66052c159c76d0e29052e0cb8189030e3ecc0978147001a00048478fcf02c602a4057804f014a1a3434786910eee1de43b386b70d4e1b4c389869b051a3be40a58c8718be31f42118575079e084c1ee807f0442026460e414b825a12bc0978147030e0624113800d0002423c7e78163009e052c0a485a3024633c4844848308ca0abc26f84eb033a2a945fb856d0ae615d46718bf305652fde55b8ce6954b0abc5fb8ced1eda2adc2bb856f0565168e60c8ffb0b450a360068001211e3f3c0b1804f014a1a443b3869b0d1a1ddc35b8227196631cc61e8cbf154a3fec6454197801a00048478fcf02c6013c7c58fe1051a062c7d98d0b04b6029434686910eee1d9c35b869b1ebe3e7c627819719093e7e7af8001211e3e2c006828d1f66342c12d8fe11f9e058c24c8ef918fa311c0918f9e9ebf0034000908f1f9e3f840b1804f1f163ecc685825b014a1a3c3bc86d3028e04bc7e1812f028e0034000908f1f9e089c7f08163009e3e2c7d98d0b04b6029434787790da6126477c8c7d029230ac7fd8f7104423d7a7d9c001016e02d4860428d80023f848478f8b001a3f3c0b1804f030a3e6c1748259014a3ef434787790d4e1b4c8238135001e08547d9828d1a213f8605b80b50b6242fc8684fbd828e00048478f8b030a3e6c12c82e9001a3f3c0b1804f014a1a3c3bc86d3208e3ef46888fc3990a3be40a48cf9186215d47b8822104253ef67cd8fb38932193c7b64f9b99d23be424c8ce29f173f0424c8cba9f0f15d46714f778b362c7a7b7c0e918791c56659825b19d9066638a8123033233c20cbc123032e3ecc8444f5f801a00048478fcf041e084c0dd8c970aea430a776cae1197d3ace33082ab0599168e61e8c1918723dc40dd85a299e3013c091811099d702a462ec0b50521316e0e081bf18ab163c75d4c278002423c0068be7810e3d7c63643d38aea0f4a5a1c2e705c23aea342c00d0002423c62d8163009e1a12552c001211e31cc0068c5b02c6013c61181490c9e32ec342c187187a048c8448685060a065a3b6c259218d1bfe09186848b4b3eec66e4227800202dc05a82270b4a331486080088b4b089c05b80b50b4a002c2d88cd08b4b00048478227195a09640068c5d05d22fbc7e78163016e02d402780a50d1e1de435386d30e263be46648423218233442ba8b1d042a084c1e7864b092a126c00781c1037e163c09a83011d75108e12c82e90022004c09d83cb04290c563278cce844f02dc05a85b10b4a0034000908f1f9e058c027800903b20c5462f8c7918c22fc46768cb319d205e415b8c43014a03a4347905f0ef215d424c86a70da61c4c09d813707a20f4c17582e309761924009835306a2089c10843158dfe0004847800903b21694006863b154a0adc18a8c5518e60d24174842315f90ade21082b6862b05f42d280010012423c0ec86ff154a00347e78163009e029434686930eee1d6437087010c9e10f465d82e9062a0abc85c876d19292a960068001211e3f3c0b1804f190e32fc84f817d1a223dbc052868d0d261ddc3ac86e10e020c547b4876d84460a0237fc001211e00240ec85a5001a3f3c0b1804f0dfe1db46368c87213e05e40be8c531a2203a47b780a50d1e1de4353814d02751db6027800d00021694004908f03b21bfc5528b43084715d432790d302fa40e215bccc708461db2159c2b705663aea552c087154a2d0e639817d15c3193c65d4aa585d227423b6c17d21a51bfe8478fcf02c6317c63c8c6117e233b46598ce902f2429462180a501d21a3c3bc86a70da61c4c82f857509320f4c1a8813707a2004c09d835305fe12ec324821105d6089e1138eba8b4b000484780b7016a02bc31d863d031a16c400483490eda2a942d2832719da32cc2dd8ceb0dfe00a40e183db048a338c2ba89a28dff000405a85490405169600080b7016a16c4004863b031a0d243b68aa5211e0764006863d15c216946368cbf062209140e18001211e003484f8c6d02c602d4027820119be0abc161831518a61bfc09180e90ece3bb22d2c00d0002423c7e78163009e1692570c00d0002423c7e78163009e33b42d2c5a51ef52a9605b80b50b6209f45528fe119d92a9613e89c104fa02dc05a85b1001a00048478fe1213d1db631d818d000202dc05a85b100120d24847800d0eda2a9459e8aff1686083465f8c5b1966193c099812f062632ec0c38c3d156b048c7ee4aa5a11e0c9c7e98cb28edb000484780b7016a16c400481d90c7606341a4800d02c6013c3b68fcf0cda2bfc5a185ab213e33b23b6c32719da1db4210905e8edb0034000908f1f9e058c0278f788e63048c844471599d2061c621468b8d1a0292188c32705d229220ecd0d504a632ca000c0b7016a16c4000405d85d22c6a000c001030a0174087c10f04be098464f410f99560974676405d862200040bc8185021e00340b180b5015e013c02e8cab18da321c6768d111ede01b4052868d0eee1afc3458cbf043e086c0db81c50442325c01881d88d170034636806d02c6013c7b780a50d1e1de436986a701520ba40de820f04423dcc09c814d89323db202ec31100020614087800d00ba329c6748c6b029a32ec174868b0dcf1084869468b829a)) (q (ReplayFast.packedGroup 6 0x316c37f867c98b7032405f8cc9213a30aa62acca11dae3322613ccfd04da2fde3278ce297e70b1c7d481970e6231f233ec04f00ee3e9410f8ca1005206dc0e2825f19220294018867c956b013c7bf4aa58c9e33f237fc0b30266126467e90bf02de01b4000804f1f4a087c6508025036e097c05286910ece1b2c0f882af02360c840cb82b519c504ce77c86ff026601b40278cf9154a10ac55a824d04d209cc13a826f199e329c6748cbb019206f40b68bf3079241925f9c42b0cd7013c3354ab58cf22a9637f8cf900da013c68180cb0832052c05c824d04e609d41378ca719d232ec0de816d0cd51db61988cdc8dff052c24c816f00da3be437f4715819202fc61246ff84de09cc134824d0172013c65a8cc9194203240de85ad0a66135421f444b8e3a112a335d063087d198e7d48cc88b4730ac1238431844a0c4211fc63d00ee086c10f80bb038a08fa0a5c4350b6104ce098812f0266168c0a5843104ea198c6744431989e00043318ce906420c741578323156a32147d08cdc8297052c21882751f3510c6218866a8d0b088c15c466b829612642d18133025e00040cb8ce304ea0c8418e82af06462ad463e8fa119a5168e09885a30cc633a413a904119b9198e03682e9197601dc7d2826f044e087c6538cf9036e097433186791a05198e02780cb083210fc2dac533086a16d22d1c14b1f3609d424c85a3086310c42d845a399c609d48208cd282971264098806d05d23e2c03b8fa504de087c0db82270cf2052a11fc0d90495089e03b826f043e00a421883da8297013c67a8ca1086a032c20d825d0b6a00e6299843e801b09bc2d84001816a02dc0068039017e032c0008c1b18ce3e5c2d88c26800302dc05a814b02f605f477c82270b62000411f8ce919f23444174859e847f00041138ef9029605ec11f8b1d0b46193c7c345a3816a02dc1e1c5b11a1508fe000814b02f61bfa000c0b5016e00042d8814b02fa05ec8478572844f02dc77c814b02fa05ec05a8f9b0b62053415b814b02fa126468341f7856e33f20a5c0390192031c0008c7502963eec63b414b8072031c05f8c1d019631fc7cb8c7d0002423c6399047190e15d463c814b05d20d3c58e8c7b078a100c585414b8072031c05f8c1d019631fc7cb8c7d0002423c6399047190e15d40648c75013a00347e785ed0bc231e40fb82e9190a061c61b80e902963acc637414b809e00c40dd866b042900e600080b7016a00e477c90c1184d00e60068001211e3f3c0b180b7016a013c0a5803902f205ec0be83c11fc2029434787790d4e1b4c38990c1044e04dc11f8f6e844f3be42b98059051a03a409d82fb05d20bac5f88ce919c615d41e983d100260d441a984bb0c923154108405998a633b407482e9027500e60a5800d0002423c7e78163016e02d402780590312061c1e0904700723be4113823f0d4e1de434780a50cfe41741748b1d0b4616ac643423f826e04e407482e91885089e05a80b7000206241e0800d211e3f3c0b1804f0ada08fc0524039a08e01640c3818902960034000908f1f9e058c0278147044e1a1477c867f20ba03a41748b1d027616ac3548c871eda1d9c0a4812308320f0c331869b186642246828b0900723da2342c147044e411c05a80b7000201640c483c1030e052c006908f1f9e058c054804f014a1a3c3bc86a70da61c4c3428ef9051a03a409d86ff85d2339a146cc43188e108c1e94227a08e02d405b800100b206241e08187211e15b414640598002423c02c9047016a02dc1e08d0b04b6089c7dd8cb080b3411c00082271fc2052c006908f1f9e058c02780a50dfe3eec0c28d0b001a00048478fcf02c6013c052868f0ef21c4c0a587151df2016400880e907a6311a02cc71518ee3be40068001211e3f3c0b1804f014a1a443b3869b0d1e1de4389868d0eee19ec0a58c4119e2048c241805907a6334a02cc0b7009e0d340038393073a016238ac001211e32c237fc68f0ef21c4c36986a71f9e058c37f8139026e00442b982e919da3be41e98ce28dff058c05480af028e15cc34286ff18f23be40a48ce3185215d402183d107ba025237fc2e9163a3be4185c64f06151a166438ced1ee60ba4110813b001e083a2b9ceed1965052e0068001211e3f3c0b180b7016a013c0a5817902f605f47cd83c11f163f8417480a50d1e1de435386d30e26411c77c814d032e15cc07481348ae7066415bc64f19f1066625782e90aea126424d8423042608541e78bf50c960c0462d4197989e1264623414d829a34420a5c00102c602dc05a81970312061c0a583c1033215cc77c90c120ba0ba433f85a3056d19fe6298421188d168e02786fe8ae7423c860856c87830f0412c825b218233b21e0d08f196643043b641998296065c0c3800d0002423c7e78163016e02d402780a50d1e1de435386d31df2430411f8199026a003c07482151fa2314a0ccc197029608fc34887670d361a343bb86b70312131c0b1813305d2066463c423f8d221d9c34d868d0eee1adc0c48001211e32cc3428c728297065c0c3814b208e08fc15bc2b7190d08fe000908f0ada028c096812f028e089c0068fcf02c602dc054804f029208fc2108ef9188e30ac0918ffb1ee2324411080310376083c36a87670cc619fc34d801500b233c41a6839d09060e4a11fc149014604b40978f6d1ee6) (ReplayFast.packedGroup 6 0x18ec31f8505013a3444643820b09e20172088cc29033232ca04ec001013a084c08880bd018e032405f80cb1a1a317c63782671f5201cc63f8285885202ea088c09d02220a147b48271209a0022142c111050a02740008ced09ca084c09580550c7e099467b8f6906420b1c27e80e5190631ec039879f02c204bc3cb4111850a02740008ced09ca13ac2748483098e04ac02a8ecf0b2e3da47af8c8b1ede13e477c8ff320223f9c64190230222331c005867f01d20c1c67882af0d2e0c643bb83230d6e0672088c59700da013c052868d0d221ddc3b3867b0d6e1a6c32e826d1f0e3b5c02b8c3d000604427c3cc5f187e3dce0748cf08cbb000402a831d064619740ce8c5e9edf01b40008ca319961db477c816b19ea108476b9019196d3d7e7b4809d000233b427485ed0bc2099c18e83210662123c1674ecf99da3b3c685428599da0a1429b8f5f00123da27afcced013a000427284390c7e18ec7b78f68850b10e404e800119da139427484830c7e18ec7af8d0b083a3da47b88c8b1fe61424806826d050a16f47b981318262274a7b9c41d00da329476b8cb8850b01b40958fcb187e03a41428fda9ee3139431f863b1edf3ea42844f698426339a7afcced1d9f084c81f8ce69d67001c02d4d0d99ca13e463c4d01825605948088c79058e0c8267bc4f91f5233921edc07907b533b6219809c99bb28ec2d38a3e9917095412f8c9a8427027400085ed0bc20c0c10980bd018e032405f80cb18be316c1748c6f00e610cc63d8ef9191613e463e8c711fe642641698c37190e325615a8c918aea2aa2645c4330606131c2f685e119ea40243b68ca305a60ad484c8aa90aea341263dc265017531be61684f91839317e63a84f91995316e62a84f918e6066460e4c55985a066465b4c39997e06646194c2785d215d44e841bf8d4e1b4c38981be84273be41094beb883a098629b8f6c836b01e41ed835707b218f41328bf30176035c0da421399ee02741308213082e0ba4210841907922fac29b8d0a97d7000420b83030bda17845f59099042a32ac7f982b505a62aa25f5c303000217b42f0863b1fe60b4c55b8afd069213e46804b25864e2bf2109c26104b205b4036804f014a1a3c3bc86a70da61c4c109809d0866342c29b8b2497cb09942d84b25813a000421984e90906098412c806d02da32940de812d0cd608523b6d00918911d3e0278038842b3fcc629412d82da01b40964213837e33da0e0c0ad01720a420dfc2e904b205b4036849b092a108c2ba83cf042a20e410983dd0b1e003c0dd81c1037e08843258135028e0c0403f8ebb17ca2fac022809a8dff10dc29b46c78e9e1dfc33ec78d0ca1169621484371a09098677c816d013a000419285a504c21074210856d1fe633d403b8fa50cfe13e481382b518fa0c1c33e8cc884c30984141d08f197109862d2809d0a721b1c04e816d00da329403b8261009e029434687770dc20c0c00085ed0bc23fcc1698ccd0dfe087411082810506166c55b46ff8d221d9c365868d0eee19ec0278029036e07140f981f10a660ad47a68c39073a309a363c077013a000433ec2630cbf18fc31d843309ca02ec07280e10a1114e6130806d02da000464c8ff3086614e461e45a5813a0c94685453989d203a415a84831fb5082e34887670d9632fc03b8fa519560c0c0878001009e082c13181b9043e07c401282af056a046c629453784e616c2192c437001a32e204fc2b5013d0ac6129825d193504ce21b9098825b03a415a8fda813b3be4099867d1a2201b467c812d018e032405f8c85199e30c47d48ce9033232ec2ba82e9013a09947678cdc813b032466780bf1862066465d809d1a22329c0de82150daa1d9c36582b10b422c92158c09d009e3fa20ccc263213904b6099867d1a2233e4210812d19d2066465d85750562329c2d28008856304cc33e8d11033232ec036812b045e333c76b905113a108be00082670eda0c720ccc06d0002013c03b8fa504da3e24653821f06420c74110825f036e0abc19181f10d9e1b1c39d87770d2a1b84052828102ca333c7d48c84825b04cc33e8d11084201b4027816d04c2029434787790d4e1b4c389812d211e32ec2ba82e9033208540078134825b04cc33e8d11084201b40b6804f04c2029434787790da6329c0968cbb0aea0ba40de8214825b19f465381331a221084036816d009e09840528495093604b4667822f0b7a16ec6818d0d056202ac05c83af08ae0f7419243c58ae23aea192c421014a1a3c3bc87130b3616841e78013087d0ac60008427047d08be03b8261014a1a443b386cb0d1a1ddc3708bf5050e3de41928221043a06dc0e2843f03e2325429c8537056208bc75d412d80ee1a3c3bc865f0d1a1ddc341867d00da013c131909d0436087c6188221036e00bc37f8081078a04b400a4c278062016a5fbc0ad05292fce03c842501ca02ea33ecef90cf91bfe01780848cfb126409990bf02de01b467e867d0dfe32d45f98ce304e2099c3318c5497e712640998aa48dff19f40998499184d198e06380c90cc631f233ec133093233f433e8cb504b642fc0b7806d009e1bfc05280c7019231f46648fa917ed2ad619d8cd28dff04cc24c8cfd0cfa32d412d816f0002013c34887670d361b2c5528ce306420abc55a8ca117e6002233ec133093233f485f816f00da)))) (q (q (q (ReplayFast.packedGroup 6 0xf0e0de866a878316f412d4315998a0b1e18a8cd0800b01b464c906300090986671857517a1000e04e806d009e04ec001805a84b72f442d38bcc836b322c685405d85d2272a003c09d0002001c132805d082e096c2d890bf1a1610840da80e5017616ac43b41b59a0633d40da84e484b7105c20e841904c1017600382650002017412d816d1a023ea467b822e84b701740038265211e0274036812b0002013c31f83c11f520c741908323055e0b1c1f085b11a1613f412d80a50d221d9c34d83c301ca2fcc05d807310ee05842ba87b318fa052461544fd800232dc6398c3d01ca048c07480bb1fba01cc0a48c2287c301b40278fd509fa096c05286910ece1a6c21383c3809e31fc3988c48878301740038265211e0274000819d0b620f841e083c30b510f866728d0b01ca2fcc1f080ba8b5316a465f419d886610d427e819d0b3f193c17144fd886a109c68243c385d220cc32780bb01ca3412175c4370856340a02ec00704ca0004175805d02da05ac6808fa906a308bc7eb8c4280bb0174003800104ca0c8416382af1f763ea4175908f06a20f0a02ec2eb000e099404e800100ba14dc1e08d0b19d23be432f83e18616338a1e0c265211e027400082e319720ba4419865e85c732ec6888ef905d2167c67c405d80da013c175800704ca0f04052868f0ef21c4c847809d07c201745f88cb31a163be41718ce280bb0bac0038265211e0274095800100ba038405d88330c9e427a02ec4c70c9e01721f0c2eb17ca001a1a9c3e510ad0bae0038265211e000417583031f520c847dd8d01055e0b1c21a8d0b06a301b40278cb104b6029434887670d363104844812318ed0bae1758433045d0bae003908f086a0acc04e806d009e029434787790e2613f45f88cb31a163be42198ce319d20b8e2ba8d07163a0f441a8835305d60b8c32483e107c63aea27ec007211e10d4159806d009e029404e87970c9e13f41748f77163913f62198cba845f05b40b78ce8800f00042f685e1000e099c18e832106620b3c117841709fa42641338d0b217e10848048bf31fe633e227ec41708723dc432e422f800e0274341822f2132342c1338001063a0cc466a8ef901ca334c05d807710ee15d4658422f8d06001c13380011f52027431f863b08723dc4282822f18e2329c2788bc50b622f1c2cd8d0a845f3ea427e8267045e0f0a341c683000e099c000831d06623f1a341c0b3000e099c0008fa90d06197c27e4683800e10d468580b304ce000418e8331193a099c000865f045f1b9c21c800104ce0c841578fa90c7e18ec2828683045d1b9e0008267063a0cc47d48c768d0701b4027825f013a13c45e285a70b3b3f6405244fd82de0594642403984ae3dfa003c039000e105c84c820b9df24172003c007007233940368001009e082c6748d0d0852059484c84e9021e120c05286911fe61d9c621869b1ee5082e003803919ca03945f88c9f013a01b4000804f02de082c84c810f1a16029434787790d4e1b4c3898ef919c60c2c05d8263196606f42ba83d3163a08441e8801106a20d4c17582e30c92163c09b84bb1d750c2e03b8b3f10ed082e0038039033b109c6724039813a00042f685e10072105c0ce90991df23fcc169867f1a16409c15a859c833b067485f86e71a21067620b90988073329401c8007086605b4036804f0002027484c810f014a1a343bb86b709ca13ac2748483098e01542f685e1025a1db427c8ff305a630dc6418207033900e601c90990f3e001c01c9099021e027477c820b09fa0ba41858b1c89fb00041ecc64f1a0632ec072834c841705b4036804f014a1a3c3bc87130da61a9c04e8d0504163db407282e9037a108c1e688330272083c1ee807f028e088404c8c328073001c21a84271a06193c682400799ce001c20b841d083242647b6400782da001c21c809d00da0004027863f0c7600e427484e50906426408780a50d1e1de435386d30e26342c6528ef91fe604b414685090a7203841a6c07704c602ea109c07907b100e62198007813a01b402780070cba13f46748c9f02de3be46719099021e342c052868d0d1e1ddc3bc867b0e26341c1a6801304260e7401c83948cbb106c20c90d289fb001c84c810f0f3e3be4036816d009e029434787790e26027427e865d0d0633cc685465d873a01b40b6804f014a1a443b386cb0d1e1de4353809d069a0044009839518f604ea27ecef90d1e1de438986a702da0274036865d18de0ba409c814719e6000402e84fd19bd31be77c86838d1e1de4389809d00da33b410544fd81c213f2002c04f014a1a343bb867b00b6001421f4007813a01b402780b30172105c6378ce917e205bc77c843519c6043c68580a50d1a1a3c3bb87790d061a9c36987131a0e001c008801306a20d4c09d813705f63acc65982eb0aea08441e886490b1e0f8475d4eb38332086c614822107ca0212683c3d3079a32cc1f28199185133ce1e982b699db193c67c8cbb079a06641f28c3098df013c21a841700da05b408780a518de1e5a63dc533062607e2637c64f1a0d1e5e34787790da61a9c0b6806d1eda082c21187968f3f329c3278caa8f2f1a3c3bc87130d4e05b420b80ad016602740368f6d04160f3417483dd07be0f9409c8cf31866051c02380948cbb1a343bb867b042513f619d81aa8427013c759405d8872) (ReplayFast.packedGroup 6 0x3c1a88d0a801f09d48244007800a000c06386e6800b003c04e8003019202fc0658005000e00446148d0b1f2e1b446714011813a0174007c0030192032c00280c7001e317c18a400f800602fc0888003017e031c0658c5b000a30e400083d9013a000c06480bf019600142138007999633946828c5505d22c742ba8138800b0014215909900060324000809d0196003c02e8cc4800b000c06580bf019202746658ce500ba3152001c09d0002001c00284170146000c0088d0b0012002c09d82b300b215b2008c003000a105c81f4003800a001c04e863b0022000c85f800b027600cc1748b1d0b56344427c8349190e01561938af6806700141058003800a000c1398fcc8007076400880050142028c20b80030002013c02a8207214a327c67484e91a1a13e424784831886320c0748cf10d2e1a743bb87590cf61b3402b8fe9006614cc073420780220ba404e89ca83eb089452941d98022001420b8003013a00042f685e119ca14dc1748ca31df233d420f876d20120ad41698aa6836b081c0fa4011800a001c04e80010bda178431d8011217e002c09d8d0b084215b403b8fa521a613e41a48cc71df23fcc1698ce3064e07d209dc0050006341421081399df233d2005c00b19a10046002800d1f82107c1928cba801b105c006400f999632b4137823e800b001c04e8649000a00446858009036a003c02cc04f00aa272c51585a7041a15d4779400f800e00140088009036a342c3248003013a01b40958001009e003c02c82b3193228ac2d3859b1f8240047e480a51ffa3de202cc00500061924213800f996e09b40074011800a09d400180110cf213f465140118c9200441278001000a09d419082af000601b40278f7f0d9e1cec34a80a502de0bac2d840118c92000c0028275206e003e0008321055e0c74191804f196e01dc7d28f89043e328c11081b704a23bc2002c6490006001c04e806d0002013c1f08005211e0764052868f0ef21a9c369871300b2094c0078ce51a163be4671830b0aea0f4c1e8801100260f7409b8211028e08841128c2901b20262007c1d907c201b41748833027604e4140800f01d2051c1078221044a088c77c8283051a193c7f982e2850730cc8028c9685032c747bb8d0484a70a0c002405980060f84036804f0c92001c002908f03b2029434787790da61a9c129828100b23392140c2730006027403682e9106604ec09c800f028e083c1108225044619e46168c930a6e0124056809284a7423c65b8059885614da002c00307c2192404e806d009e001408780a50d1a1a3c34887770ef21d9c37086a70e261b2c129805919ca327c6858ef919c63fa41e98533069e039e2718ce080b3027408782e9163a3be402c902b1955016600183e100da0274174813b01ce00040278f7f1fd20abc1e0811b00b1094e6738ca500060f84036804f000a043c052868d0eee1b84324809d0502094c68583c18b4e16843988b1c8503001404e8cbf0a72167a129c077014a1a343bb86e10b3a10fc15781b7040e08741108280800b000c1f0800700da10d400290d504a60f041e18c9e878301b402780a50d1e1de436986a7086a192404e82e9106604ec09c800f028e083c1108225044619ac1e6425380060f840368007000a435421a83c31945001621a8005001a32ca002c3c100060f8421a864904a600347e08c99000a0e74036804f014a1a3c3bc8713086a02742d885ad01561d3c22b80131f310f860b681651a1a08ba1e6cc21200a32221e0c6490006328c65b8ce504ba01dc137821f043605b40db82210d050d4621382b30da232b2159c26d047d000e04e80010bda17840018417083a106432e8f6d17d640fc77c8ff319c6328419282d3188e098617482b5154d000e04e83e11a16000c2de8a2c8007001c1f080030012342c0da806d025600040278c9b04c202940b78fcb1fe6333a130c001009e1a443b386cb04c232b403b826d043e0c840db8fb484c33be4664809d0da1000e1f0809d0c920d448478261000616f458f82e91971000e1f08351211e0acc036804f013a1924130816d014a1a3c3bc87130da61a9c34687770cf604ac0014351879a00041a883e1021e192404e806d009e108c6858c9f04c216f41e080770a663de421f822120b1108e1f0810f00da013c052868d0eee1b84324809d084616f458f873186120a1a211c3e11a150f3632483e1013a108c84782b304c205b41e642619a1632cc2de8ef904c10f36036804f014a1a3c3bc87130da61a9c34687770cf6423c1f0809d025610cc1e64423886608bc04e83e10c923be408780b9016601b402784231a16338c2de8bd11ef215d4110821b1965108e1f08433017202cc211821f043606dc110879f0d0701b402780a50d221d9c365809d1ef607c41578206884701b402780a50d1e1de438986d30d4e1a343bb867b07c2027409583cd85c6193c001cf6d197e427c2118003163e110c1e64649800e33321f0c3e10b5310d481f43e187c213f621a853687c3000421a83e106a305b40b5835087c30f8421a806d09fa327c0068251078632ca27ec06d009e0f8412980a50d1e1de438986a70d1a1ddc33d8435013a16b427e82e9000604ec58f8011001e110c3a783cd204913f621a85ad0b6209bc0028543074a32f21f0c00700da33140b68435001a14dc6568c9b0562)) (q (ReplayFast.packedGroup 6 0x319462c807100a609748238be718da08dc0cc821b043e108462b8c1b0442006c01a810f001e0304327843c821f00045fe83e707ca318c1db8c66802b001400a810e82673394671863f0c7a30a4208816107ca05244b0410f80023cec6054059807e3bf200ac005016a02bc00085ed0bd217841308015181a328467e805905a6311c15a810f196a087c01482850aaa33ec7648535029633d2087ccfd05d22aa403ec59b15550166130801519fa082c002401584c2043c00280b5015e18fc2f685e90bc20164169807d02fa04cc11b8199043e05840148015037e01b40008c0317f6305c5ff8c0117f2014c15a8421006a0524060892d1fe20f1c4944015800a02d40578133043e086c1108199046e098403681630bd218f400a82850a5504ce002805904c217b42f082d31e7604ca03ec5ed0bc201641698261000a058c05a80af0bd2062c09a8209046e066410d821f044200a403e8197037f0a142aa8ec880fb01b42f485e1002a0a142aa807c826b3bb41748135037d016613080050152061c02c8fff032d06fe5548aa7029b15d40a64059800a061c0bc8261021e058c05a80af032e0a0402c806d04b60ba40fb8d1105c6321468184210aea06fc06787790d1e20d405241f78932193c0fb4281816e02a408c85e90bc2017c033801d076615541cd4261a08e001212dc63b0c7e141465b8c731f1632ec2788add06262c6a129cc31190a340c0a483e51265093e31d863f0a0a00043df8c13181e2ffc2788b1a8417061c15b413985d23242099c001180a0ba41054005800a00041298bfc800b00140008253181500160368139000a01dc131821b0442066411b816d04c2094c140407d8c7a18fc20881330506093c03e82b504b6328c2dc8ca8849f093c2d3900e850732ac15a8282850b037400d83b300c50a0e6828c39029a0f94563428180020054606426181ca109c05d4253800a01dc131805980b2087a00ac001182e108460180530029093e56f8ae5078e2b2a11fc2e705c2192c75d419d81ca0a1202cc0dd00b1065e0008c170277193c6094139800a10d413185b0826718f431f8411032e312460c83e516120c4c56340598036017a00ac0011806303c6008bf904ba00d41f280c5001f3fbc0424005801e00145f3816d02d608bc7f98c42800b0054630813300090056099822e801f3f3c000800f00b22f9c09c80150b6d00ce0008c0b1f3604ea00ac5ed0bc20b4c01982e9002a32846238cfd00a606f407482b51552193c2d38cf903f210cc27486cf09061cec34f8114802b0ba42f685e105a600cc10580dd002a067411f8b1d013a15d415a8caa847f0ba410580dd002a01f42728ca501ba0ba431f863b00a60ad4629809d0cfe31040df8ab70ef22bf4347833b014a142461b83b10182018c01d8c18833b17b42f082d30866067409ac07d05c606d4327833b19bd01f624c8197056a329a00ac2e91026205c5538aa90792126404e8575079603a46558d11086606f42748483025a045434e869b0eb21d9c33386d70d5200541078135005a01f41108147012630ca105c00118062fec64a8c16827301645f3800f006600046028cb3196a326461e8cbf01ba1084570843309d2120c096813909f20ec463980c11846081e01d8062827310cc2728001180a037431f863b0c7a32dc28480c5184600ec09c840b075a018a09cc03b00e603740ae809481430b9c170849b092a192c2b8856b1d7501662f685e1001e0b4c000863f0c7a09a40038139010e31846328bfd18b230d463380dd056a10d405d807301420162008c64d05be0b940084139800e09a42f685e1001e0b4c31f863b0c7a04e421a82070cbe139403984110a12339c1748817106620e4417830f078e2ad44164207800e09a42f685e105a618fc31e820701ba02ec03984110416338c7cd8ce506a630a2105c2e9102e20cc41c882f032e0f1c15a8ca0840f17b42f082d30002300c5fd8c0b0f7e098209cc00704d217b42f082d3000218fc31e8c05196632d464c8c3d01ba0ad421a80bb00e6209441080a188220f1c40e400f8c7e18ec09c800f17ce082c06e8ff30142081c0d98fff09fd028609c800f17ce3fcc10580dd006602846718f9b1a1615d409dcfff19d231e431f863b0a0a33942788bc481433fcc5f38fcf047e02841748ff3021210842ba8835163a12640df8c850ef21a3c05280c1019e30c43b683b1027508fe7f980dd029a3ffc0fbcd110c7e18ec0fb42078bda178410341f78a0a08fc682419d884e07dc31d863f0a0a105c019819d19d2329c6888c851a060b8c02980cf212e06fa0cec499033a08fc63c8d0b09e215d45e2423f85d2193c58d84f1190d07de0fb8ce2841700046058c0d182e0ba42ba8b1d1fe61efa103c33b0596046c00c8ed883b300045ff80cf181d052e2dc8ae68273003c09c413b8076037403141399fe615ca088c03b205100ce019825904ae327a019c0331965027604e8c5280073324656857519a10006000800281cf264c1848990817b0ad408a4011892e124c75d400180ea00040084003800631a2051c3c713e1028632790d2813b15d461e40598c7e18f403a807300f2306c208835318c900ce12e8c98802303b40a2400f84d2052a003c42b213100160b88175189e3df463540038002027400180bd0192032c00280070e2a332c0398f970cc6) (ReplayFast.packedGroup 6 0x30346508cc919fa31f40298327019a02f403b8aa519f2043c03d814b09ca142401d86bd0eb21a4c7ab80a48297105c0cd410f999231f4066806d0c7e30ac0b0810f029202e44a684e50b5613ac7a240bd999231f41938cfd0c760d2465a82e915fa01862cd8afe801718ec002834900ba018400580a1029602f4000811117fd034e2b8856b047e2a7205ec077056205b403680010c7e18ec19380cd017a32ac601902708661394284803b0d7a1d6434980a500a23fcc61d40bd819a0c9c03b816d00da18fc31d8053017a1084052868d0eee1adc069819b09ca00ec284419b80a601dc05c821b04423dea069c16d00da03340298421064e000406984e9090604b47f98bfa81a701dc00080b90852086c1108a8c817b014c066832700ee05b403680010c7e18ec60b820709ca13a4241850900761aec3b3869b042a03a405e403b89d6034c01d819b028e0a0c04a420780a601dc05c85a5043608847ba414b898e0ac431f8161021e02e427284e909d6120c0a58c71190e331c60e80c3025a3fcc61b414b82da01b419380cd029630840a487ab0415052e0b6806d00a6082c0a48c33084204b48038c188143001402e80a10222065a050c63b069218fc0b080a1190e193c64240a1864e052c3278bf5186205244a58931014225320a5cd11186612640a4894a80170ac464d8c75001633443278ccf04c23094060810f017213a4241812d1fe630fa087c0770c7a3eac10d40618c7600141a4805d04ee081c087820f00c201cc069843301750186002805d0c760d24103863f0c7a091c0b0825300c2043c31d800506920ac412d842909ca13ac0a5425b8c7618fc08784330029094e31e8247056232fc5f68c9918e6308c02983270292096c4a5891512622534254849b0b120be4173864b0789083e0008c17180a2ffc2ba82e91649081e2f685e1000642446688afd0c9e2adc6678ff305a50176103805d04de40f2103c63d000a017403b826f0436087c0e2824b040e035421a80ba840f017413780770436088400282b102da01b41038ca1199231f40298327019a00347bd4207800a0174137903d0c7a01dc137821b043e0714125801b04420ac40b6806d0002003410384370176034c1078c06840f18ec1a482b102da01b41039029041f00046018bff1682014c1938f7a840f000431f863b180e31d466780d3093202ec2158505199613c459d830916350176823805c80c331c42188c2080bb0014158816d00da000402e8c0d194232d402981bd05d201841298cb519920004606863f0c7a091c61582250186294c10786d30ef21a3c05284d519f213e467a8411149a10ec1f58a4b075a33ba030ccb505d200046068cc90c7e18ec1a48c7d064e0184069803b037e10dc2728ff70a1107d62ad8f0c837f2bdc31f863b19f213342818af880c332d4664863d0b4501760028061040e13e465c8ccd037e094c27c80010f7e01720dfc2e9000a0ac40b6806d0c7a091c0fa81bf044a030c52987f914ae12641e48ca7014a06f436c41f580021efc0fa8bf8840f01842158005056205b403680010c760d241428c031932326c63880df05d20c9c066882915fa2bdc1e383c909322bcc0528ca70d1a13943bb84eb089e1adc0cd8149040e3082142c63b000a0d24030842b0562043c27284eb029604441404283889e018a140c001182109860008111180d052e029816d00da18fc31e824702c2096c17481bd04c2052c1408c1d044a030c52b820f079219a2140c28105d2052c31f863d064e0c4457e8c1f078e00fc57983b708250a060008bff08622fe2130c0011f6e301a12dc16d00da32b46118c730292030c193820b833625344a586bd07923d0209ac6930149043e31d800506920154088863f0c7a091c0b0810f05d204d40a58499190a10c4618414b95ee294c1938225183904d663a8c25199e052424c8938821f32b46118c73197605241938499129501560008c05180e2ffc3df82e900a90186002813500c23264174810f04a6326c64c8ca30c7e18f4123841118420f941128a4c821f018464c82e9000a326c31f863b069231c41938af70932043c6534061800a04d40a5820b04a610dc27284eb056218fc31e8247082232e41748061199630b41128a5714a60f1c5264061985e106417480db00a605b403680c507ca0294526868d044a08a43bb8c8d0e3a00fc224839d00c1082e105825380763b62105c63f0c7a091c208820b05d206fc1298ccb1a06089424c8a52837f18f41238c25186212640df8a5284a70f945268b09044a1264667420b8c7a091c6568c23197632dc24c83e514ea06fe60f8199807e3b620a5c005026a0ac431f863b0692052c087805302da01b40c582e9037a06fc34787790da6083c1108198837f06fc6658c7f1a06033485341bf8832029406880cf18e9066601d80d300e618fc31e80971fda0eb4205418b8c7618fc2828cad18e632ec65b8327093213c459d414b8c7600141a4863f0c7a10440b0810f0c7a091c31f863b0a0a052c1748253093224e45848b1b15ee294c03f81931839052e31d863f0a0a32b46118c73197632dc1f2832709e22cba09ac2b102da01b40008c03181e3014603805301a2106417481bd014a1a3c3bc86d3041e08841128bf91eba0ba431f863b049e043e21b80158a121392002c005015e02d40b1801518c2))) (q (q (ReplayFast.packedGroup 6 0xc7220cc3770b223c5429443e186220cb21adc35b06b217d21ecc25305ca13ca1e8c251018600d411683d087af038c22a42d185a204721e9c6d5100200e2052c04302ba0292168c61905950b2616485e705a10f4603586e2801f01ac00743cf80a610fa1e6c0530b390f2e037908687930384769430782ce0c1a1e2c0010f7d016e027805a83e3014c0f8408580d6021209bc06d026d0206035808083e7014c0f9411580a20452041c06b01050f0e2fc8478878317e423d43b78bf211da1d9c5f908e90ec63b78748873b1dbc37743538ede1a82127c77f049d0d463bf86dc869f1dfc35743258ece1b0a18ac7770d150c46387870c86171c3c37e42eb8e1e1ad2173c70f0d490b963a1874085c71d0c39a42e18e861cb216fc7430e4d0b1e3a1871a856f1d0c35942b38ec61d4a158c7630e950a363b1871884371e2c10d42858f161d32141c73b0d8909be3ac873884c31de4360425b8f0e18e2129c7850c71093e3be8638847f1dec31c421f8f0618e210ec7810c71086e3b285de80af031c02780568073014c01c42198c2218b210ac0771e25084603b8efe841f037c762409b80e6026a04bc073012d082e03c83d6840f01dc10f41f980ee08620fbc0770435076603b821c812b01cc04a409380e6024a04cc073013104fe03a813e827b01d409e414380ea050a008c3bf002106fe03b907a836b0004816419b86ba3b920cbc001182d062e0008c0e82ef00046034169800230120a6c0011805052e0008c00828b00045ff413b80022fea09cc00117f104ce0008bfc825b0004605412b8002305202bd03100ad043e0bc8f8081a71d8c36f40a581aa01cc04a8093035a01540d540878cb63ad203ec59504890186308862880ab196c75b4033815616ca00ac0270729004e70882b51b4100461fb80078016000c1338331063a02a414a400580d6030c11680350101000e00180150006000402a8003000200cc0028007211e18ec1a48003002600046038bff064e00046028c0717c618f482780ed17f2091c7a8822520da298c0c18a490ade15dc0088c12800f000c000800700ab004c605403380263032003c0031efa17b42f082d30c7600141a48007002703b479d8f50800f3df40008c03180e2fec5ff82b5064e26aa002c00500063df403a85ed0bc2001c0bb8145004a3e4c166833b20e1001e0038005211e000c7be812b0bda178431d863d00260d1c166907f010e19847c9824900fa00ca009c005000604ac00980871f26006c0128f510152017c019c005211e00046068c0509fa15d460b401387ee001413280030002303427e8c17002604ec03a81830339004e000908f180a15d421082591efa2fec0288bff02d201c41328c0f03b2029434787790da61c4c16a907f0442084400981bb079e30041f2900317f100160018005002b05dc7df400b80023022002c005000f00042db400580060fdc09580871efa01d40008c03181a2ffc5fd825d02d20ad40028c170aea3014131821f004a3d440c1813a800b01c4029800104d2001c60781d90832029434887670d9600140fc81b7037a087c602400584d216d2001c003211e001427e8be6800b001400a8001206a302a002c015206a01541748033002a000c84780051396000437f87be800b00046038c0d182e001427c800a80ab0054001908f000240d46024033802a000c847863d01c200cc0cc810f00770384132829080670384132829500020cec604401580020054605803301be3fb400083b1181500ce00a8ce30006423c65984fd1a1615d463c80011816044409940158c7600cc1a48003211e00546648c7d196a0c9c1748afd037e1bfc0308cfc802b000c019863b069201547db8003006618ec1a48055211e034c01e803b00be18fc31d80a9015a005201dc18b03ee0ba46678c85064e00ea069c4fd000501568478001180e015437f820e806700cc0018001025a302a019c0330002303409680028067000c019812d0002305c000908f184e3012019c0330006099482640338006423c00080d31816338c65980dd09fa342c2ba803281a7000c069812d032d034e001908f000e034c096c05901ba0994847863d0522043e7c8824881a7000460282e9049d000e0018c68817b088c07340a1830e3fca04ec0771d71000e0018ce680fb006c8144003800640d4140405d814a16f434687770dc20a1a005c001180a303c174857520dd0016000813a8007017400282b102da01b42f685e10c760d2400580af016a000c6508cc919fa31f40298327019a2a9467c818705a6311c83582b5153a0ba42d5859b196a323c3364003801602d4057863b000a0d2402e85ed0bc202840c382d30006086c04e8c7117d2321c61b82b500f9027611085ed0bc20b4c0da82b102da01b404e8327019a41ac1e480bd021e30ec02880d2821f41ac02980d38b3619b205eccab00a63dea04ec5ed0bc20b4c64d8bef19a2428c03ec09d156e0c2403e409d836a125424d80d320d5000e2f685e105a618ec1a482b1000602746388c73190e30dc15a8138813b06d424a849b02da01b419380cd20d60f2404e8051014a1a4c3ac8701017a15d42b8856b17da326415a812d153a18145a140bd82da32ac65f82b50d71000e001909121410286002805d01420b1a01dcaf7029a2bf2005c63b000a0d2402e82b102da01b4000863f0016) (ReplayFast.packedGroup 6 0xcba04fc171013d0b862ff848505c2198a355c4d70d561712042c22d01092c761068e96963719d426b43cf8b420c3c39841bd837a0f3a342c68502d11db6255876c8daf187c36b876895f30aac12e421b84361da257bc50d0a5509762b4850d0a5d027e12e809e902717ec32842d98c260b644094ae18b26191a56fcd991a46048c6e94add86562ade1888794956b164c0f486a705592aae2c98530955309441e74aa78bde17cc0ea4aa58372097c0f94a9d83920e52546c435072900ce056803284030734100411582d603a408a436586ca17d2531c1a509ad1c1e391870694a740540b04929833e1412440c2b30e651cbe397815090ef17f430f486388ce217630c85f4885710ac1de46c7807a0192282c4c10a090a5e2c284cd052e176c2eb86c70af1216668582750b5d0a5e2668585052e20d2366c4b10d990fc618083f09003143440043f18b1e01fc146c21f051a0fc241ac4a9099a1272417c5990a1615e2416c5950122091a414c36f06f600aa412c30f0e3920861a282790b8d20767068e110aea38523f4c5590fd1205e30788138cb218aa3a0c7410f95202e25c86d49003158c2944793896217e43c947f98a5617c415647e59102133443b47d9888617123dfc7bf1a9a0f7c6a447bf87ca0f9c6d6405782ca015a3d9c0b3014e116a27ac70f09e91d060d18741016202bc19047ab85220d2a3c9c2990f251e7e22785088f2f3a9c32947938626074a3c5c4b70eed1e1e26284108f0b093c3b584d68347068c3c1c74f0f851e0612d830b20951d3e03980770b261d3a0d1c1a30f951dbe03980750edd1dfe2fb83131d591dde2d5821c8ecb08a41118d7483470b6c3fa81a30eca1e9c09787e08ecb1e043bb877f05561d923c0c0b10442029c039807700ea354c1558dbf045a0a446e1477f80e601d411482231aa91df66b182251be51dee19083488eef088439d41a380e601d40d1876f8982069c0b041a381620be405980af00f201d43bb876f098a068c199833f0206000c32385830fb21f94326c4b10c991dde17c85f70b1e1ddc3bcc21d18a2197a326c5f704a6087416f864c8eef12dc259810310c51dbe17c85f7103a21647508c510ede0874258810310a51dbe2c4885c8edb118c1db47678c1a3caa3b2c07300ee01d46a88dbf044a37023b1c64502c11d8610f86730b891d6615986f88ea71d8410f474f83d2092231cc6390af51d363c4865283a70be40e945c9843e19cc2e4474b8e9622242c6880a8e9716142c4880e839f18040e747499e3a1e3a0e7c2bb1e5a073c3ba474388b610423a0c07700ea372c71582e91cb91cfe33a83b68e7702c405382908cc3198410e46a58d4a0eca310c5f70c4109ae13581cb04051ce61328f6083a71624106823f20420bb20e8c1d103a617d239ac0e508b104f60c0813c8e63180c329472d9cca0e847354727884e115a38ec2fd06591c6e1c2802a8e3317dc75182fd1f091c5617e827d1d811c4e2e386ab8ce61dc2344c3a11b5d020e355868901051c3e17282528e1b09c41004701809a00aa37fc1bb0452420237ec5130de3185c2fa46ef8a5e16442c9809a8d6f10b435b429785c61e4c39982b30b3615e42ea8650851f0a5c055828e8dcf08342cd8e328dc70c4c7518ea90ca91b8613383208dbf06741a546dd8c6e1b5426886d98e3e1b5e75386508b6718dc26886cd0dae0c0c2d9419d833a142236bc6370e7d1b5623083b68da7168432946cd88c21b32368c4f50d9f0b943c946cda0c20edc391878e8d97196432346c5897a1692361c4bd09011b062fd86f28d7b166c32946bb89021ae62f785288d2f0bdc34b46b786ba0e5235ac6a50781172e10f86730b951ace06c80968d5f011c1fe835707051aa631485e30a551a9e2f8852e8d4b0b7c12946a18cae191a34ec4cd0d3712a427a44a589a61292346c5850d191a5e18482f08afb162411f82850af91a5630c82cc8d27196c27f4691861e0aea347c37d0a5d1a362cd857c8d171c8c37b46838cb6069c1a3467f856e094a33dc2850e2d19b61bc8f068cd714440154669899a1282333c2df0cc71dcc79646618e460eda32fc5fb1e591976136831c8c9b31441db85d71e59192e0ca84f687db11142c583ec8c931444287802a8b6b12d42da4639850a08fa2d1c4ab0b4506967d8832c833f06940cf80ba846709f411945dfa0421ab22dbcc510ea116d6036806b05fe064c0a845b3831a0d1a2d5cc511e59169632d864685eb0a6418982f48b47118c25141a3898a068c05d807302c105ce023809482db05b40b585a282db05b46c981731b9d05b60b8816d02ea36522d1c16f02da36a22cfc0cb017e03246bb459d82fe03cc09e45778b2a104a283c0ad015616c2280c5070c8614022b9c0dd00823b4208dc17f023515c614880b908ad15be0c484e68adb0394148456b8a96153c2fa429384ce0a4a29cc36106be17d2009c0131cb514de1a086468a6b109c1ca44fd88ce120227cc33d0c8d13c614d82ac89ab039414a449b830e046a24bcf330655125605a81aa8927038422b448f8986191a23dc267052906761338189033911e608380ef055911de23386f080af00bc0a4805688eb12dc12d444b831213a2224c427072510fe05580a9063910f61aa8382862b0c547d3443b862a112a218c355073510ae213839a88470c4412d441f84ea)) (q (ReplayFast.packedGroup 6 0x364e18482f70caa41dc17841a5860a0bdc0d24d898c3211bc15185f49aef03f40154d7583d2092a5cdc0910f0d2e4e2f982ca91d32e4c2698b9a91cf239c47584d311d1358e26884cd143535460258d510705355657a831315652ab618783091559354614d835a961f2c342698b0e9a9b130435040ef81de03c42fa4ce38bf6338a6a4c17b06393446262857696872d0c4fc4d078612301a2e5c4430b951df62208d06833f067c05d80890ef9172e2c585ca9a1b162c310478b8bee1e2a683c3691d05341626085a49a07195c79f449f88c612ac24f4d018802142267ecdeb1bfa15d46fc4cfb86aa0e5a679c4d319e533e62308a1a97e33034654830317e133de0858da299eb185c2aa4cf388ca3c5a29dc5990a7533c632d8cef834e13042844ce78c0e0c3c6734ced89822fd47c18502893f127c11f4ce9898e140a673c59b04fa2b72672c2dd0559338e302860715b5338616d834699ab183c32b8f4699a7195c3cf4cd1815a13a262cc50b0af52a3630a85f50a262a323f5cc730055121e302810b17fa1fac24347978962283a38ec0d10b7a09547bc442385fa108c38e475b8f2e1d6a26dc30f065509be187859b18b104d609a826f09b5333e32c82db04311b4636886548e1f11143874ccd899a13445d848e7899a13444734ccb896212a45cf4881910215e2664c43309c9331e1b48e831d020f946c44cc5815a139a65fceab1e590b7e16f87730cbd32f6339870888ab02dc22a4cbb88da3afa65cc27d13b532de1df8f528b9309f417e85c8996709f44ef4cb18c220b5c3174cad885e084a655c46d0be9109621282129953166c389475384fa1d4a24fcf23093d329e32c82db0c61329623284c91e31328e1b48c54994309f42e34c9f86f614b264ec99f04fa2782328c59b0c0e194233ec24f0cf9082e217820a99370da47814c998b3609f43894c618a1a14b25aacc6116a92f9e7848f2c96db006c014838296ab2d5425984a916d52d565b684ad17351bc628686f095032d142598b5490ef2f9c2c285891501086e2fb85fd0a16086c43b4b1b8c0e194a1e1cb1b0785325e0878eca8e8701cc03c80a701661d0a64ac50b0b3215ea3bbc5f70eed324e28881d4992306cc0b04c8f8036025a54bc26303f1204e2cd881294f32a5c2c385890b0a29e2544ca8917a216245454a898b0a16345444c7798ee16242c28a9a991b32342c3858914f5323654c858f1719322e2b0862e95bb2b743294c898a22143454e4c8789a6204a389c71309ad32160fe8c7f8aaa10d41c94c218b22308263ec59b0af217543294c7b8e461d7a63bcbe10b1a2a625c5c4d11e852a5e63b8b8b0b1e2a5a63cc35707a931de2c5858d14ed31d6021809298e7185c28a85f498e3010c06b8092976f134c2668bb6930331c45e484af130131c625484b512f531be25489048ef317dc3bc4c6d8c2a17d2635cf37065931a625d890698cf0c3c760496b98ce12a4257896a98cf2e6c25a896898cb118c2308bb292eb12e425584b112e9318e2318c5498c312ac25b84b116ed317e268865098b712dc10f492b896224aa335c5310a560dfc3354c5995ba30a262bc617059d31562fc86a482ab01ec0aa436586c60d92629c45f076d313e6278c5312b212cc4b54c53896a12ec5b64c4f896e12c425c895e989325c425d8b72988f0c3c1964c4384f20912620c0d9012913d626884f4987f169c39843e187c21e5261ec33b00be002a613c0ab015a309a61dc6cf09e530e605b831e986f009c1ed4c359e4a0bca619c5ff0eed30c60128027040e02e41ed4c2f816a02dc613473f8e7e135a616c46d005530a6303830f0ca5309e1038c2580520f6a5f5c5fd17d620ba604c559182a30243c748778ab221da610c3771001307e071845a983b3e3c3ae85c4982b180c2d08650974f2eac2d08ba696cb166c2d38b649753166c2d38ba8972313342688b90906b118c41a85fb1829306e23785f498333a9c8304c1789a6397a396c72d1a653056790861e8ccf199c1e04c138516092a22ec45d09ad160628585a70b01304622784fe981f0ddc2974c0d8b363d6a0d2c1a51d45302e1bf81eb83d614ba604cc5109ad301e2d08730980b064c3874c0384c60a522dbc5b70d1930062cd877e94a741dc329477d8982294a1f8c4bb07e11b8e30386e2814b18f405247658eca1df236ec6050db9053e17d814e810b00d404242978b360a5a252c465094919a62548668879709641e545ad830616b25ffc179023920be2c2882e97fb0c3c79a411b81e6046a000c0011dc52fee03680711df231925fcc143004e3e8c05b83db0302000a5fac65704312fce322864109fd2fc613c83488ceb19d47524bef80da01c422f84a310e12fb6132820497d716dc7964be9831213925f2c4ab17c92f9e53f858d17552f9625c84b712b92f8e30c8617072d2d8e2d0859b16c52d0e4fd855913e92cfe2458f4e801f031420e800e829f12bc0a74b3b8bea0d6c546c51500551b5e2fd86d68d930d5422442158a862a320e5c1cb042916be07c8f508b5b10bc27242618b5a02e42d741f1837207c40ee82610d91011e0238092965f019c03280ad003a0e4a343c687064a076a0acc15901292c96255846307652c7e3288ea91e592aa60dc8aa88ce319c426b470f8e1e13da331c32f09ee0b9438544858b223af20b8c27d05fa) (q (ReplayFast.packedGroup 6 0x8412986e70f761d3c6f681030e96203c260886b05f2193444246e784a606cc18b8073003e005c03a85570ab21b9c08387630e9e1d2c1188af70a622194403836705f2318a118c74f04611b9e08187a684a70c5c2fb801f002e051c25782fb025e041c3a7874b04a60adc0a984c30f0601fc3ea44c38b22130a2becea31e3e3a5a27ec07900e601dc03a807f1ada354c1e3812f107113ee1bc86b90d85130e261837d1cbd0c761bc84fc836702bc053857d035606cc081831d0e2a1d3c3a586e7062e17dc3b2884510821ffc23182f90cc10c7605980b1015e01e403980230b223b7c18e8e1509f51d962be80af014e06ac08186e70e9e063418b874b05ee17dc12d83111bd51b9e37383168e2b215c43084ad10a51b9e41886c1106515f63a0874f1de208c60eb83170bee1f843f787f10f961f0c10687e90abe0be43e88c210faa0f1c11884ad0b7615f224ec3c70b0e220424e44e58b2a3af218fc58d0e290c5e3fa8e4b180a392c18b86130aae0b5c272862a862f1f2c18f82ab0162392c05783170f9e1f1c18280a7052a1d9476b431f815e02c47258557063e13943158611015e02cc27480b1063e1f3c3e387cb0fc21f741828c1689cb02cc05880af014e01cc03b86410cae16c42728295048e029c05882950f9e1f2c3e186e70fe1392e2ab82d90e81301605880af06391d0e2c8874306ee397a3f2c4b518091d9603980770ec91b9e184807704fa1b9c3f28e4a8cd716443354fa58bce0ab27d1c6b70a6a1042588c5910a5124ee588893b096224d2588c4b509722c420f5c593070207aa7d0c2491f3f035c04a4f9b8b0a1dda7ccc301096a093a7c8c59b1f093e2e0d3850281a3100c0b9405d81a201727c3c61705a53e16303831305f61d32621c2f7060a3a5c195820918850d8e1b183da9f0703bc0154f7f85960b3c0c28dcf10c604727bcc04301353dde2c981e915ed3dd62c9852a9c9b0e847264f7389860df42404dc39b8600aa29dc55b0a75347e0648d1e9ee318f412286849a3f03340688d1e9a2f05ac0b28d16818f032c0638dd4808b011435943579c2a0d5c0014f6f897a3db60258480886f10dc81f4f698b2214c25c9c5e5172502fe05f805a8f1316147b482b30af231f42e787889ed31e4410f85cd0ca53d9621383989ebf17742444f5789fe038c2814f538bf212e41274085806a08b434380849e9f34cc0918da29e8f0aac1a54f459b3e048c6964f41840a080c16281cc9e6f07441034f2b864202ac22b4f2997f204ca790c0e508ad3c761d486c8957f18042ff8abe9e3302a405b84569e2f0a641774187830e048212ac06f00da354a02ec25500b93c5628685610a5505fe7b2803f0156017a079c0f302fd3c4e090811f01520064031442d885a0d741cd4f0d81ca3fda105c35704153c26075811e9dff0614090469b89721dda264c4c90d353bf632b80608c5f18443174c4785fe311a3bfc5a10ab21dfa410c3030eba2082389cf5b0e2634461818d109de70bec1274ef185aa13c260ecc1d0af136566ca865e9ddb27d44fb859913f13b962c58a069dc716142c38a089daf01dc03982430f850ce619c86468e231c8438847498c0a1d248304ed3956e37aa768c12f210936563b587211e05344613c834490030de44004cd38aa23652608c4bf1821302e0488d1092eb12fc669496b92ea25aa347c5951815030e2c8868e810b030c0424bc98b262f225ffc0eb17fd103e77c8002881b103c322840c8cab13cc36786549d9f12b410e4ecb80963c040834c9b896e326a764c04b070534362ac8d0c9d8b12bc23183b71e52053a5c6cec517c2162c5c64ec58b0a161c5c74ec18496092414482069827133479a40898112304a648c07500e6324275cc30915b9397e0398079082538c608b8df90921388e08b82ce9b8736846e14e21860a0caa702c50f06e614a242bc4ab096e215a631c4ab18c537fe7d480029beb062418e4a81950212c425b8b4a9be737fc7028e089bdf19740bd818102c12f2628881e30a552e465db8b91179132ae30c8caa9bdb058407d8dec8dfb0a6c37e42b982ee0ae409c4c1b8c2a306a6f6c075005535ae6f98e308ecb1d947108d6b045a37b2648c0a7015e32426bccf5102c135be03c8e5e9acb35947118d79045237d26b2cd65044608b46b74d659aca08946f74e058c9e3812342c17700061a140a54eb7938a12dc4e34eb384c607da756c04100c91156054845482ff05fc08e404d809a14a2149c43f05253aae17e8adc85733e2415c822502d13a860e281d89d233c8c3344e8182c201d471980ed202e012c0018e5f86ae00aa72dc3d50a1e0d5c2974e3984da081a342cf890d0938ce01480251ea23e7405b8e1587b6000a708c2cf0596061408e4cbb90ba370c65d4cd181523342706c43f012d37f613882029bf310cc1ca4df39c7a193c71c47858bee1e126f5c2f706120cb242ec29b10b90b4616882c89ba703ec75f4ab98c2e36842fa4aad955a2ae254fc309153d36661aa8dae8dd3366437489aa9b9f0b3c6e5c0f70be9370e30c8c1a9b8314ac28785111b7f03ec0154daf853a0a7c0154da1854236826d6c0b7072936a674a8e7d0c9e3a426d0c2a3005536661878313138136561398202997f17ec65f42e99c7639f41748dd0963f17ec58f4ab996020c4c55c4b9189a22eca474cb9111d1) (ReplayFast.packedGroup 6 0x16e42e18e5480bb107402e47bf8706164457b40098012328a3c4c06b00e23562273c59b0f11002615580088183334428040098182042400440cf80de01ac0388d6c818b03140678d6082ff32ac6e140c1818200fc02f80ab1ec20e2c61b40c1807e017c0558f610aa200fc02f80a701563d840bf800903323f1430b80df015a02a42a68387071603042738b3f0a01139e2738dbb1b6e193c6d344cf8f7e36ac2678d4a801300fc02f80ab1ec2154400444cf87d636c2004c17f007e017c0558f610c2e029c02c81c30a9a0e1c6d082cd0012133a4acc95912ca256c5f28c329893290c4d3827d13d130de0758f3b0239301e284817d09fd10de21b8002970311f42384409881205ca4a8c4b318d124d668b8d1b02ce34523a2c2b51cf51c462b3862e8cff37944b184b5170115e605480b708b50fa61f483df0af116fe7518ea9185116ee6fc8edc899f00f47c144cb897612dc4a8443b989212e425b8964885f249c0e7893488233a342dd8e4e87c7039422d43e187c2301a1d3c183085e30dc7a843538bce17c42aa40478822011c20542ef9e061c441d3414f9ee617bc06141298dea050417785dd1d61032e792866880a306442fb812f029e19fc35886ad05d631441a98f2320421d1479684d700a204a47a184f70bae17642df83a50196133c26584a305de0bcc03883e308753f5e2b18af697572eac2c38b709fab14344194fd1888e1e0a7e7c20304d609941214c6b861e31aa7e6c4670d853f2e7ab81ab0a053f26390876c9bcb12cc25d897e87b3193c1ec4dd9832a37aa6eacdd91baa16ec6f24dd98b8616e46ec4fc7861227427c5cb6f0b0a2dc279ac5e70bda17cc79b4ca186263cd262fc58d19410ae63028c5e8193196c7c540c79f5a0ae205fc0c9018d00be01780be9823195c6084d5382ba354a12ac06b04a93dbe2338f6e9f8710d477c903f0005034606c80d09a1b17f46864c338bf230ca6e7c2a31b9d1c7620e871c98fb161463e45c98b1a1722676c65719d933ce3028cf28f3f12fc3cf43ed89660fb2644c50f191131ce1508c728d93066c364841081ab03540b9415981aa05620e3c049038d3f066928d231a260f446964fbf8cae13fa7dec5e30be217a46854fbb897e164422783770815394632c8e5088bb11747a146638326198a32ac4d10ca90c1618286de8d47042c3514fb7821636d21ffc3ff09f13ed626686549f67168474b4fb18bfe12c4796876b102f1c8436a443188620ef22b2c565102d21960be8864956f064c55b4c638b16318a7d5c1fd03a91b7e14c87668cc317e433046838cb6130436f8682910b17e44424f8b89823e2a7d3c3010b1a087264bcc970d853d3e2698b1e956f2ff455b8c469e3f3d5c22b84fe97bf16146544bdd97ba2f7c2d38be097bb166c2d08bdc9d7b14541034e978eb6171264bc4ff192e140a3f8c2cd059e09c43f846e184ce0a4405486e09d1f0c6471f4e5785ae13c2728c2db1c95177e09782fb031e0c140a785df1e2d392e15685e70c5932ee14d8cba824f0c4c52d405180a2013c0934c598b4e3162721c30920c1390625b900a9c4b115c2844df78246344a670c65919c137c61bb8f688e371eec08b871a922b37c448a82f7122537c617e82f9126137b618082fb14b51ad62fc86b49b571efc6d54dcb8a720e4a6bdc01b004a041a24ac0ab092935ce01280290cd62db204cc0d5013130b6106883881e303c461647598af61d6417647eb85361bf637e87ea9acf19240f488328cff0bec33f814e9883010c6204d5381aa34ae02180949a1714e41cb4137835e376a060cdaf1c2a17d2041cd2b1c860e847204037806e03040a48083026d328e01f8064993f0bec3bb4c958c9214b2631c4450b89305e2868563193d2f1e3218414973701247784a63831e298a351c4d7024a1a8c3b94a9f9de210fa01dc29b05aa0d141a3803b0595245e2c58ca2910b12e4330422595362a3c2228a7a844708946bd8d67044635ca440c641068921ee43d8e8f0b76394243dc5b90b7a395a439cccd178d21ae0c18f5090cb3bbc2734861816a080a42bcd3f1a86193c69b48538a1e14e41aa863d0a5d21462ca8456886f10dc68541bd84ae06f2422cf4f1bb521062338f729073161464a48338b2614ba418c5e30bca19b20e7c3130532042c0e7480f841a0a6418982f905d9201e17c89cc8fff190c320840b08260364049449f8bf2127a3fac59517351fa62f885e305951c061fe8c78844b089471282291bed089611682251be11a061aa839283b70a9438041b988ae1fa422d85950b49016e0dc803100b6076c141c2830d011fc60e6820287770eec3f247d586aa1f523f4c457097e116a2a9c54d0aa617d23f2c0df00cd03d607a8dca8e030d6c38047e1872602b4031405b8196016a1b1c42f06c506f603781bc8fbb158c2c9825c8fab0eac10a47cb838613c23e3c2ad0092041a3e1c309138d0fe61fc84f88f77186424847a7898a102a21dc2590875198e17f84b50cc51e0e17f87e48e2b1c543b2c765032a064447e476593c2063c48347159156227c0c9888c8e1f080c16946e7861e2a7a326d07d13850c5e17e82ff122d094e2338c6c846317fc3c541b389661c3a00fc25303660c5c039801f002e01d42ab823110f6157c2ac885110e62bdc630876306f2041a129c7cb03660c5c0398023002e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d40c29000839b22b42ac88b0808b0e347e781e5039a332c2ae801f077a011441480eb1fde0b221dec38d0ada07a416a87cb01ce1624763404583da07942ab804501e60ef42158427004e143c8018b110c821cd421f845881e707b40f2829b003e186416781171fda18f4801404583da07a414d87e905920b2c2948b110c3203cc1de80eb17fe01143b181069fe715644f1456d8ada28fa7e7c38d1f9e3fbe18187ca9f9f0e342ae82c506f6073477885571be2332c7e78f830f953f3e14d85570b262f247ba90030bc603ac1694f8394f2039c763c77905fa0be44e042c5871a157477885571be2332c00f852d0a62143c28885931b7e0b123e5ccbf0c9733742cd856d8ab228e20e6c38d0aba007c2ab856d039a070c1018dfd01721f2c28f882906ae362421842c594f2192a0e6c38d1996157400f85571be213c416287cb06ce0dec1b782d5039a164c5e48fcf1b82080c0b9c0ab02e507362ab855d1be2007c53c8779122a37046df863d039a117c80382df076522e6101826504891f2e1c685570aba15b41de464b922a1de22b6c7cb05560af41c6843904d615742ab8df11f063b1c5aa8a3b06ce0dec00182031e822f2422f86b30ada359416a865f0ed61dcc39082e50766284445c864b14c11f2e1c6855d1fde0ddc51d87cb040515b6132856c9fdf0e342ae85571f06070c10180ab017211642c88b110a1e3fbc7f9811708553fce287801f1d7d332e6658559146212c45094ccb999628d274ece9d13492a4e5ed858915253e0e6f8852d0a22080c51dc0ab017211622aec3a90c3a2d0a1d4c55f0aba28ea1c6c38d07520eb41c6838b003e0ea41bd836f1b42143430b855705020e247c185551fc3185c823903f01ea3e1a7c1c6170a1a0e341d4837b003e0dbc0fe82811f050ea61d4838d0a1a185c2ab852d077a00fc02f80090a0e1552706c3d51fc10e362ab8f77003e383414d838d190a328c0f281ed05023a7c378438d9c1a155c7fe829b19460a043788ef3071a11c27eec3e513d532162868617003e155c2958c610c7a0e041b98c851fc53836286801f0aae0a6c7ee82530c7a14a47f88ff31c0a0df47fa83d5051e000c70680c69fbb143400f85571ffa328c7ee4ffd8a1a185c2958c610c7a16446a84ef38c2e3bca7acc50d07023f8a793c0c700050ea62ab84270a1a007c7ac8c2108b2037c1c383a90a5a3ffc75f47358e6a3c9c22c4f598a1a185c00f855708a616445888af706e23d647fe8ebea00f271c17c89989fe700641c090071fe5402625784bb16f1401e2ab8e05003e14a42f785e90bc6071a802c5571eed3f967f28002a007007c2ab88290c9214a2800c51104061fa27ffc50d0c2e3ff614080ee9fef239c7384e31885a103220fc6191c6106060c0841e9feb3bc407f8ebe9fdf17c47f74ff3803e155c298852b070219227f8cca31d5a14c235cc37d0d723dca7f7c5e312b53fb675f850f19753f761408cba95f7007c2ab853106e219aa532c5111e69256e167895b059916ee28785ba92b7256c6fe41b1815a02dc0d84a4994ca0be457d4915922a3f7417d830114913fae5ff82c89fd33bec0014fe7895a25a2662c0a919893f9600380c69fc73a7c55c426d84da3af27f0c003057a002a79ac1051e6924de49b84d312713f7617f89149edb3db4363800b15712f9e2fd84a9099a2f9a7edc4271b953f660818a16899313245164fc39f86155279ac0ff0055221623088849cc3162c7674c6d861232fa5a4c0eb059d2d161c485b092a70bfc7a940f181e231b2236c46d1519253e5a4894f12a5132e79a84cb168904a617d83131826133409781290f19325e23384bd192d365e04884c502c11d2608587488f0304bc257878095e3196c8334683834e1dbc34180c8955f1b9c55786e706262bc261ac20d186936060e881d8986b0f1c232812f186a128a6bec4b50c411cbe39784a29697119c5464b49895e12ec5a4494f895a253a4aac955097612d45a5495592aa12cc4a7417982f204826a3c0ad016e06aa1f3cd471b2e08a46cd43e587ce0f7e6c083e507be35f26c0ce6107d635fa1f3cd811cd20f9c7314f9d9e321acc6bc4f458d66142278bc6b31f3a05826ebc4ad0eed36b67a28dd68147028c4f54cbd9b5a3e02525ccbd15e20bf4525492981ea0b4a057c0af016a02dc0c0817b1e2e24a420387628e8f3e3c3a34fc585fe063c19740a3814627da52ec08f049125162ff85aa862f0c5c4a2830114b93ce617c87769e6b12e425b894e9e4b08343ac4f17816e3c644944c5598aa175c3bb4ef38536372a75dc6010eed1a2e097876d0d163c5a758c59501220922754c6010c4132f617c82f714b913de2b4852a879709f44ca417182e232f462f41bb9e7213da040c035045206ec0409075079536fe0808dbe980703846014cf583fa33d2751c0eb023903d607a811c8a77142c29d4de588c219826e1c1e90b261fe26ddc591010d36de32d8ff4899f042c267405185f601426d8c3350c8d36ae2638b1e9b4f161475d4d6d812235662ca824a8ceb19d425c8f029a97183c3164d1b897a13fa68bc5850b32171268ac4af1de5248617c82fb124131a61368f34986f0ddc58846bb8ace0de431486410c861aea619c6290bc614b21f4c59907d217123ecc58b0fb12cfe077847d038d256e28881c30a55170e84782428b73) (ReplayFast.packedGroup 6 0x3ddc53c4abb8bee08746288ea50eee18044d94ab983da305a536c3871b5d224625b88908d73164435c495997ca256425d84af16d524065368ab91201257e254895e957312b44824a6d897612bc500496194da25b425b896094db12e425d8b6e92b318dc5f28fe712b11cd639a8a6c952316147724a7185f61e024bfc02f137925be4bf896f096a2e924bfc4b1097225fa536cb71097625ba534c8451fed295616e8dc29493292417e82f714a916ae2fe85aa94a323e4180898e949724042c3890a92c7009c00e8106926f12dc55844b389662b2425b8ad0896712cc2588ac4924f0ab40808dae8cff19fc56884b5124d24ae4a88a03096a240233ac5fb197e2c7c33a893705f20c4c48846758c6a327c1808b0f0cea2942492c47d167524264848ac50976249a484c4b9096e2492079cbe501e522e650384bb121503f607e855c8f970dfc6e046b5a01224222d5c5ff0c022b62193c3690d6903f62ab8f7701fa040c2d540fd8aae16ac07e8327129e03f445c87cb0c021d943bb48b9932a0c0447f47cb8f9603f680280fc8afb2cc46eb8b3c87130e244b184ad12f10e2625d84af16f903f61c488b90afa00bc2af85ab125603f44de89d31162073c51140fd834e196c25e8f6f19de03f47ce492b917229e42af8a091002243425d8778917316ac2ab83278a1a0c9a2bec5571eee22e21c4c55f005e26f41c489e70afa274a45cc55f0aae16ac286832714f200bc4de8a35141226944e984b312551c661b9864b853a3cd22d5c5571eee16ac4f685ab0abe285a2d5c50d117229a42d5864b13ae1d940178a4b132a26b44f584b70e31292e00f855709f6374a325c8b914d21d94017855718c22bdc1b385911496315425b8b2b14da2d3455d864b160529a645c802f14d216ac5388a9115270aac3414a91935a18044fb899513e6270c25882f91f3529c62ab8c6115ee16441aa8ec88b5700bc45c8765132a26b447f86010b5529a601788b915821804286855714e21d94796876b0e422a445a784b714d12a465888367164a2d72534cf391609296653482f705fa2962534ca6905f22bfa45cc55f134a274c17c88b9140b12ac51648b9805e157c4de86010aae22e43bb495b934a26f44e9892b8c023ce245cc5831d362bda400c90d060226923b2c76516ce162453847cb805e26b23b2c5850b1a29ba39ac4b9096e258a38dc299186919fe25c892a825328cc4e8890b025228aa329c2fb05f223da325c20d0af916ae180869a8aab07a4298451d86e635da27dc3711621035e124824501ae34aa135c26b117113d6077810688e305a42ac8e9c88d73e2c2c58baa88b300ac3248caa88a30bf417b899082d305a45494045808a15647718a3e808b01145ed8587170d0ea62c88afa864f0df458842e18a1e11a478342df9662163c5344283841a38b20e6c5930b4905a62c2858d152101162c2858b170900be2ab8045005e12f40b481cd0aba13ec1bc86c30c8211a421581dfa06a1424228866e839b011401781690a1a007c2ab81df0c7a0a6c3788469020a11ac7f18ebf03fa073464241df8a1a185c00f8557100238142948ff118fe0df40fe8e0d1eb105a625e801f0aae186418e84671ede15747b986c30a1a0dcc55c8c7900063db415e8fc2805f05a401785fb05be164c2c885830bee0b2417085591342281425b85ab043a0be44e7402f85be007c017863d0a3a32ea017c16905be192c13085930b220ea47788e0908b20a3c72a87cb064e37a46a990351b22350c01a822d005e0a0c0ef42df82d20b7c32584710ab228a47a78a1e88e3288c7a78a2c863724342ac890885bf05a42ae86190536155c16f81e503da400c08b82ab12b50b7e0b4855d003e155c29585310c9617bc288837b1b561c6a0b4c1690536011431e86410c8a0b7c1c586f1070e11c2170c5f7134a285c5118a09096e251410e82f913a50b7e2ab850d003e3ff465d8ef3084e0c6a0b4c16907160b7c5068a0f09a6119417042df82d2155c1c58c210a1a14a41b382df077b2c9450d8a01096e3c0a1c6c4b716f905a62ab8af7003e143429483671eee3fc40b48cbb077a157c4f689f1071a27ba1deca2d142e288c1c6c4ab1b2905a6750816907130e242af899513ee08344e143899fa62692168c59b19b90b265098559142d0b1635e8cdd0ca506761a3819d0a05073628686170aaa0e247f040f393fa12ec4814045871a1574079837914ca0aac1c6855d01e60de453281ed039a011402f80df033201641308103058a1d946ee8dd519b90b1600f85571fea0d2c3208e0481e70b14079838d19960ef2079c38d058a1574022803f00120a6c0f280f300be01640cc80ad01520e6c013900305a219041a5843e858b0e34022855d058a0dec778811100be03742ab855d1be2332c3e58f830407164c6ba4045871a1574022837914ca0aac022838d0aba0de453281e90aae079400f81ed1d8e1cd4081829b01fe400c3208203071a09842fb81cd1fde0b2222ccff313cd0b2653c82c905a22ffc05480b719d60d1c22c8765122a375451a8a230cfe13d2101c045071a15741bc8a6503ca007c0f68ec701fe400c08181e90aae1cd404d82610e72080c6fe88811476125421681cd0eca0f946ea8a089d8f3d5407f8fec94cb007c2ab852d0fd3143c5324735962215b62f185f10bd217bc3f880eb023a)) (q (ReplayFast.packedGroup 6 0xbba4a8c6491b42218a4a3c9510c6618dc4af8b33095e2dda48dc91b097629ca48ec947097612b448e4947923212bc53a4939928e12ec2568938928f2c2425789329097212c59684af128d25f648284ab1205256648384af144d25362ff8620926f166c2d38ae6925b29dc53f8a85193629ba45dc8bb096212e44be48b780ee01cc124484f8b121e12425c4bb095a252a412c63312b1206e2f8829f053a14bc1b8837f00550c360558206857719942b9824a821b0c3408682ba8c03166c3ec458789f63afc335457d8b2209747b444db897a0c72235c5890b0e22da1c6c4c3029e27fc7b9431b86f22cea0e7c1cf1376073c45781cf071a11ac56084db063511ae0e7838d08d60114300861f0eea0c4455d890a88d70e3402286010c3e1dac39081cf0c3a0b744a6846b166a12e41e08367156911ae425857c871b073c18d838d15920114300861f0eea0c44235478b940e3b3c515446b934628fc4e8827d1c410e3618d80450c02187c3ba83110ed61c8437a81cf0c3a0b742c9874f020607a455a8a5718860d9c1b88b13161612dc1e0431b93ca073e0e7831b008a0e3418d89aa871b26f44c7827d17bd073e30e82dd109e0c6c30e82dd008a0e3426b876b0e42040c3a78ab514ae0d9c1b881cf0c660f0423541cf956a0d9c26b876b039e26bc3c584b7181a0c24551478b8e4217dc1e0892d049d073e2fd8ad5159a073c3c5438d8636187416e80451036135c3b5872102062ad452b8ab306ce0dc449b83c086370e3444f831b11610e36412831b104a0e340228b1d0c02187c62885f711fa264c7d384af13bd20964f3838d163a0114300861f0eea0c4448689a5031e2092598c50d04a52c761c6861d05ba213e4278aaf83d224fc55a484f8e9e15f60f48ab50e320ab21c6c57d063615f402286010c3e1dac37a838d134a2c744e9438d8afa040c02286010c3e1dd4188876b0e421bd430e82dd0b261d3c0f48ab514ae310c1b38371162a0e341e0457d820615f430089e713b6264c4e089df05f212ac7cd457d808a180430f87710ce6187416e857d0e9e2ad452b837106de30342cd8313155e1f64579457d8c3a040c30082dd166e213c55a8a57039e0dc4598857c974b35b46018eb0970f0bdc44e4b8585fe298a599c4b50f0925fe1848c3e89b70114300861f0eea0c443b8867309b60114479897f131129865308b37166630b457a4b8184c239d2598c5850b0e2cc25b8c2f705fa29325b7ca5f05f22bca5b3c59918c5236e64d810b11ba14ec46d4b4d8e9e164c5a641cf956a0d9c0e74891897222425aec2ff05fa246a5a7cf091b712d360808dc0967b16247cc474b8e9629e43f480c292bf257c4ae4b3b81fe041457d4b2b8e9e164c7028bc91e6916ee28685ba964b00846b9466b89f619aa58fc51519e920c62b3883086b30d645c04b058c7e3a0227dc50f09f51e260368788960718f457fc24b037e092239fc4b10e7d1f1e14d87c695fb161460e449d895a127257dc74f1acd14ee304853a94af374c493493f809611e248fc91f06020be449f491f94ae0bec48f4ad995b2298417c8af495b30bf417b8a4e92e725b436a897295a3134422e4a679592299c17c8afc95930bf417b8a5692932984180894895832b04533830112992b0617e82ff123d24b617b831b1545225644a892d12e633cc4bb4abb831e311a548c4530e590d6e2fa835b08fa3b22164c2c90d8526a62338f6f01fe2a324bfc30f14c522ee5d184b512d9136e022830f09b63a6448f8a631175251613e907c8ccf0c2460645bf86261b7a26dc4db0b7a16fa1b6c10b1ebe1d9a164c36d1e6903f624084691e69011607e80450cce25142c9855703d214c41b38379152225fc4d482c8952300bc2ac89b9142626a630081ce928b4014333c0450cce3dac17c89d30cce01147b582f90ab2273a333c0fd008a007c2ab866702062b042fd8c6106ce073c80348f993520be44c746678b720112329c903060226622dcc65311f60c044c844b38ed61da4390872b077a22945088a0f194a2832208c5b9082111c60d384c101da05820e7c6370ccd06ce62985f4808b00bc02284710ab226e401780fd08e201142ac81cf03662b1461089b1135e12dc1c58aba836700bc02284710ab226e401781b3008a03f461084b308e215640e785f7043a25141c589b2836703f42388559039e011401785f7020626dc47c89b91136064461081b3135d19b62cd82b88637166c2df4045808a03f418d855706f2318400f8ab903ca3a7c336404581fa0c6c610804516aa03f42388559039e3aea18dc4710ab203f40e78045146218045648777096a040c18d41cf8b0a28e46108a90808b011407e81cf158b007c1bc86c314ca27fe07f84691d7d073e23880fd1d762b14610838b13fe28340e788a493ff12dc45189ff039f073c75b4ac58ab20b242558a28871b12ac1c6447188e2040c2fd80fd158a30840228777141212dc50b4ac5958a0b22564cccb0eed2b164bf860108e203f400f8557008a1ddc25b8a0906ee2c446f8850f1ba52b060f283871b7d1a6e1bb8b11097e16442f4864688e311c407e837914ca07940f6801f1d3e155c336c66d0a1e3cd2238c04501fa17ec238831b18421cd43bb44718bf60114238869b059111c602280fd18421cd43bc404581fa155c560804508e207a46f84ac19842) (ReplayFast.packedGroup 6 0x9742be8583189e16e43c24597808a135c3b5872106ce0b542cb85a98c660f0443b459789ae0d9c2fb859712de19fc600893a8b2f1dac3908c510782165a0d9c2a70365165e329821c86db0db44cd442f8a1a20cc0a0c36705aa048402284d70ed6050439085fb12d60f045088597085e2aec2c285a8885f10bc4b345a988ba327c587459791ce234478588e28a27048430e85690a1a0a0455786df0e8e11e42cb801d0096097432086450a26301c28481a90d2616cc4408ac10725144e32085130d720d2a289c5a9068e099c2898392835b02ac0d64747824207b430e85690a1a0a04394c54709e906b605a81ac8e4b114c3d985868def011436ec5b90c411ae677783928b670a4405c84e88b53038462e81ac8b2f11e400e84488ae3151c2a7c5390392372a2a2cb5b16ae16cc5b04541949a29d448c8ec514e5133e13a9044886b0cdc37043f1818e0d1215ac6c30bd617942a041a185aa12f432d837d0a42169463c800306663d9c5608e24808304841588041056a0b5436381a1086a0fc42cb812b01fe047c1538f65084e372c2a784ce83470b540d143f1886a10e416a836701fe047c1be8b2b1166289448789bf134e282c0858c4b07e110d636384350d8611a4224453b917a2a1c29d8a4685df03942b841a182420ac402084bd056a1b1c16a865b0a8a0bbc2cb812b0c8e03fc08f819b097a196c0d08508899f22cc5218a25137e042c2cd8dbc83430684052840d116628944df84cf1415165e1558a6485df196c1774545856a15a4020865b086a066c2a385410c7a000c003825d06663d1a2a0c4bd054e372c283c4330d2510d625e85210502169215ac041097a0ad42248f1d08d2120215ac6c70082196c15a82ef07cf29fc1f383a5073e34ba1f3cd350742399a177c355072610cc68d42b58082196c25e86c70016191c2b48dbb15c2148429182ad09e2066c2a1829d1e12076408280f501360f7c5ba88df14f62b3c08583e6841f151c1aa8381072603fc05982a7124903d67378e690aea38a2020c04105aa1b1c5218281041e03d415a84350a9e16a215ac6b905dd03d6521820f0b0a0a042ab850d0dba114c5c182ef1a7a165c28390470a8215140d680f51c36338c74b8de31b6a0ad409188c48dbb0aac06142ef88a62e0c2cd8e8c841f2f74130856905de3a52020ca3f008239cc2a18e750b36290a020c6dd1a66083c735839f1cca0d5402087e08dbb0e941d18e6b1e3a39922d4c2a71b9510462088e951ca616f474545018172144a158c65905b61404158862d0c1e098473a8b6316be23544ab8b5903222d944794513815a3bbc3d5450185b6336453742b18cb20b6c728862d1db617945424283999a2b22092c5130a2a3cd2090c5a9024a04844fd41b991ae2d6c7848cf7158504862d4812505061b7416a82b1116628640908a250b0a26fc08586f7121e155c4428f771bd9048632d81211dfe061c78980b5015202dc0d083490a020a040dc82908def31346dd890f1416202c63d860085630b542b48a19056222ca36ec2830b0a16a40928cd9147e36ec286859b0dba1b7e3e3861701dd1b7621d8cd71e12368c36e89bf0216289236ec897118a3e1446646619732042c56b453b821636cc249ca0b078e28ba158c2ef169e289408582b1125d0bbe2ad8a3c850716a452181258cb60b6c6a58283024a0b6c130895e85cf234455e810b16a50a0e16d8edb0cb60b6c6a581250cb614ec2ab82db1e7a3c241308d7b155e1b840ec81a900ce002c6dd82ef050626cc1738303068a0a4405c84930b360c4c7378443160d0a0e330810b0562248c488859b050519862cd8da485df17e42c288910cc20bbc4498f9111910bbe44886dd05dd19862fc888f117e198445a46dd86261bda29dc2db1e7a3c2432d8d4b0dbe2abc4528a0d02161b72173c9c90b720a642c28a1f05ce266a158c80b0e4a0ac429d89b88def1bdc44642ef85de231a37bc2fb0532226410682ed1b361bdc39183b111b51b765698aa3148a14ec3a38c2c85cf142c2cc8f24824b288c4868f3d142e22c4405871f0e521bac1738125031a33841818f3d0dba22c236fc2611752369236ec9d30dbe26f2092c125021626f22d4c5a905b6290c50c8a25146e243c2c2859b0dba22122d4c8f515ca16a443283430b3639d4134904d15cd21964328ae7972239c22d4c59b0b5239d24afcb631ce923d65728bd911ea26345e08baf12be202a572c6590c5a392c4ffc60f13fd2b561068a82959b12e4255897a87c70f8c60f834a95932ed42698872958302e480d4abb972e2c547688b9e931727942b2898a95670ab40248ed4952315341674a7786f2158c1558c6091e713446ee88651ced159652082db0cb208642b288f31e7a3c241308da31cea16844788ae502162ee251fcbdd17011986221836907e116ce23085b30cc1262e4f28a3f14811e064c58bad0bf22abc63b891f164e1e045e94a3f94ee28fa479c8f30cb20b6c79e82191e122bac67b8bbc94ef29dc32c82db1db6394410c862d0bca183c1308e7516c627fc542c5251ee6328c5484a7f9cda34c41d18e629217242c17d89d0891f160c2478a7894ef196416d8bf51ca23364316860f13fe29be16d86590c5a179476d84bd0d86148432349ff8092041c013839685df110c17746e186961b841a3495f8e421cf45c542ef86d2))) (q (q (ReplayFast.packedGroup 6 0x14dc10181d91aca155c06140d1811603440d1837106fe36bc28b856906b206f20f9c5791af106f61408ee6800b00d41168687000906e66a78df71ac1034601b8103011615a45b68f010502040415385708187030c26b853b1531030e259898e811700dc081808b01860b5407d86830e4a03f40dc85291622190454080d0837314342b640d181863bc40f4808b006e040c16a868301f61c9407e876503e61512061c08b006e06e43418f090e82295c01384fb0e4a03f406880c311ad06e6045803703460aac04cc52d012f14442878dbe811700dc140808b1de22e6c14d81e501f615c42b4408b806e022c0dc86410132025a0dcc0370502121404bc1bd012d016e6998e6b1bf638ac6c18e130452016a04bc0370206022c6788a81012e3c242ab8e651b4606e473588a105ce2afc30f88450ed6354c3908d830daa0fac5a341bd812e022c3964097812e190457c409983361e9a04bc0370502121401b8103011633c404b809881f313444f940c396b62b0c0618fb6812f15a4286803701160a042a48547012e2b84323852301f604041538dcb0a9e02e40fb81d4812f15a42a484090a8e150c28685330502191412e81e903da07941528f091b96153c2fa81d9017202b405b8417086603e414880970642215c0b6859f037a35aa045c0370116130432d868305aa0a046dd8ae10982069c06a408b806e114c2628591011507ce0178e728117114c0cd84270826022c22d40fd874a03f41cf83a11a8103f669e83a31d15030e5b48b51088a2d8204cc9fb13de27cc7d889ec806f1b1c10781f3006e026406180fd05b62f241be822b056b01144fd422b8eca04fa107c1f3006e030c16d80990aae06844fd88ff13de228456889f283e703f40f981e50186009400d81a3192907ce07e809901860b6c0f2814f006e253c2b487dd0eca155c4ca89fb11fe10544f7413f93d626544fd88ff0976144a01bc0c3055603f414e8037013200a409f8cfb0a2a11f4140855303aa0e4c05c8bc903ed04fe04c80c3006e0b6c2b48281041d010655281f304a2395201bc0fd004a006c06181a3192a030c16d825d0c8a026424080fd0052053c1ea8041003615a43ee809b0c82160c2ab82d5004a047c224850707260ad405c80ad016e10cc148813f06920c0c2fd894705c200dc30f862115be16ac3b48a5104561bac395836c8d732354467844511a503f604c81050132030c0d180ff01fa0d54015449992161e2a07ec0c30346026424c80ff01fa1a9a2f2c5e512191a9e0828c948bcb17dc5168d1513a503f604c84990186068c16d825d0c8a03f224cc2ab0185010619180411315030e36380c285c3137c15888e71d110ac638688ef08862362074cffb20a9030e04c80c3055a0a7477887411e6a0d540618099055a17cc24086450d4d00de68e8d191a76344c69c8d3f0d7224d4690849901d200da061c09905620a04061856919f6041415481e50bca0b8433b45e58ada3c1c2f28e9f1efe02c47b046778e823cd2061c099018607941b98f3501660e4a061c099020a03fc15481e50a1a030c2948f070c7a1bda061c0c30e6a079404c81050cee026c15480ff03363c9c2b846778cee130c74f47358186026439d873503ca1d1e1b98f348e6b0264061873b024a1cd408281e51d3e3c1a39ac099020a079415480ff0336001c2b840c3813207a415685ed0186196c394c4bd15c1030e04c81e90b26030a158c61d01320c8c158898a81870ab414e85e70bda17cc76080c3048a31a479b81ad0685030e15681050be2030c7cf470d8882111c46e46f78bca153a36fc6591a951ae669c8d1307d634f2351c58d193d19fe16d8659069519d66f38d41024636e21d2ce851d060e9469c46539f261c341a445b3809613d2283c3930a0e3bba2cbc8c51186223c2cb88b48b57393472745978602213a204c4091a49132e2fa850f038d1056180894c881338641d08e1a825304a44dd4099965e02620a0c5ab0c41026604c8323028239447788597081235044c588af137628845a781230d45102604c81411ca2165c1408323131610542048dbb12c229e4265440989ae1dcc172876b0e4222ec204897304ba15f42c1892d0a270c043c24415828239442b4850d050220cc28981411ca215a4286883301320c8c4c5859709ae1dac3b9872105ca102645d8367078225cc4708b9517162e8a0a0c0990812050404c82810646155c2d9856903d214646dd8415131629e44b084d70f0a1dac3b487210e5624b418088948c03132c3c08aec8b67050432d82db13fe18b20a0c0990282102665384090b2f011452044cb923e1e120a0c141050215a428c81ed0e51105616a86de82830b6c32c8f3f0092041c55780270d721b82090c4150425026659780990502048426581410a2736ec7654141824202642658141127d132e2968c611f7910be2ba8e9482430484022809908130aac73940d1808a39ca04cc121008a187428982d50bf6187c6288281085e36ec32d87470ad214346bd85f701a229e40ec809906ce148432384a7043a20042cd8674813329e4022861d0bf6187c3b886730ed6097432280d5067602646b286f70c6e132c39a890912363d4c3008c011265035632d85090a060bbc78c84291e560d22068c8330b26169476080d501a20304204442f8a26048430e85690e8e10bc02285970c3a) (ReplayFast.packedGroup 6 0x161a043c38f024a192c129405b806e016c30c829b1736001429c8087013e37e427a8ab31db9027e01b800500b62e6c0438619053613d45598a90810f0a6c43180ff1911016e002803700b6020632c821880bb11e400e8df9072a04f4248405b8102016c02e8005010e01240838aaf004e050a045cb431ce5021e2b48005055a1d042f880570a59016e04080370a1a016c02482a903ca07a439d80f080b700dc30a8081000a0ab42f981bd00ba0a742298ecb08f22abc0218a970e5a016a02ec0870ad202040028037020a03fc6e1873b0c92017415487190d4d01762b48dc30e76119c156805d1d7d021e01b808705522cc2043c005055a0a7401b838f0ced02060408005010e15a462784531d9603f45578358810f00dc30a8081000a3b2c55a850d0e8213d47618049008617d4062825d110231a41818d650341020600280811dde2b041a140818e820204154829d01fe00dc79a838f0ad20d543534081800a0ab407f8105006e119c3a08b4b099615a42f1839500bb0d54783405780963662027c5ab1a5901060d3814500622bc40bb84cf207500c60b2816702663df409d40058502015c01b8081000a021c020865b034e13142848503041e137401840418102015c00280870cb62bc4045865b034e13142848407006311c47a88762800b068c040803705aa0b6c02b8485067e03441b8837f1b5e0df419e8335064603ec1558dbf0b0e0ea43248d6d036e15a4299839f08be0354002815b07fa15243ea848b091a07540b681f7049a046c02780bf013e00c47008e031c1201c402e40318062077435f83251f5e1b9402082871c3e16f470d411b9a5a34746918d3b1a4a350c68f806d08422aa2002c4c5028e058408d85491f8202fc04f80051156229439f88b2800b2b7c00281b8813f39246cf8e0f1b5a027a06ac4c5080607ca068c2ab0af9020602b808106760cf4068803705b6068c02b80d508a603ec0818101054e3b24236856905ce09847768b431d29035601b82db0346015c04080fb02020aac1538afb192a19242b48eb301aa08b2068c4c1015f142428180e5014710a422b40818102034402b408180ae040c0d182db006e03ec08082ab054e32543248afb0a5e15a4322822d014633c402b8af1034e0202051c5690aae051c1918453024605742a480af01460db2057cfc1081202bc2d58d8d07a2380a091c6410ad20d247c480d58a920752040c0fb02023c5a02bc0570662103c02b81a305aa00dc040813f01aa09941528f110b0e16441bf8d7b053e08b409181e902910a961fd83f884cb10041ff420f880e101427c42019d0e10bc71d41bd84ca080209fc057034600dc06a813f054a07b40f281e9045a05261aa814383820e5209fc0d50102015c0d182d5006e048c28d8593054e3b2c598837317da3cd40ea8263052202b41ca41238a562bdc0de40d5810200dc16a82ab018b14b463081bc8103068c16d803701020a9406a408183460b6c01b82a7074a35ec107803705b6068c02b833d054e0e9476582d5067635ec3298557066215a412e86150fba1434116839f0b0619141778a9701de010c2848b5502860204246813f0812030c06282b10e8a165a062c123015e378a040cd1d1a6e34f46898d291a463484062814901010e965988568873f185477b40578556015a1b6c9ed13f627c441a89f286b327ec4fa89eb13f216e468642e7887a03f2170c1e5045b143407840d583da079428c80f10ad1015e02b80d51b76053c6bd8ef9000638e47b8422b8b72124c4df8a4313aa0c4c27340d5854e035402b865b03460b5401b822d0352043c2dd852d0a561c9c765863d0456346a116c03700ae035416a82a70cb6068c1a490330b7614b42958ecb0c7a325c115c373135237e20d0c99d133223dc4c785b90d16264206ac057006e0b540d082db0ad2143430a82a71d9614bc3ee863d0c8a17d406a81a90e4e122c34941a1806e06847e6405783460b6c01b8057029e35ec140820f8b2215f41b8837f1b5e00ac07585bb183613da0dec50f197a16ea09ec0b71f0102be0578441088e2822057ca350886280a02bc0af00ae3bbc1eb8d53035a04f46bd8ecb040607e46b28999133e265c3be8994827b02bc02b8eef06660a9c0d1803708ce03fc0828649023e0d5c1b98a8d0729047e24086450a5d02be15381a305b600dc320863b015e3b2c12e8530815f119c07f8105151a15a4324852a80af0d24819803700ae3b2c0578043013616ec41940af9d9640cc01b80af0b7614b2057c2db05023b2c6bd9033054e068c01b85bb106615a422980f1003a0f541088d65132e2664663899480af0d2416a80571ece34aa02bc10501fe00dc233834920660a9c0d182db0646031c546856904c2114c09e80570822157452140579a8236e46f38d8f1ba2048c02b40378d8e00da045c189015d00de01b808b05b6196476d8e511e7e18b43418f090bc2148c365815f1dc229a2061cdb50d123462045c0370116047c26280c30d060dc43a18a5681870aac01b811f098a030c0de868301f61d0c33541bd806e022c061811f034616443e5411f806e022c068c103020210f2061c08b006e034434180c3098a14941b88743124d030e06880370d06114c06188a1056239aa061c0d1006e022c292804b02063c045b68d6f1de2047c290868305020d9c422815f1aa6)) (q (ReplayFast.packedGroup 6 0xd4e67280050412041456283790c9214bc2c185b904d217dc2fd86210712187c3b58c511f1e126441c86b485cf114c173434783662b643c24341932616244f2430d80ee007c0398340837f11ac45740d78b2635ec18681bf01ad0c366bd8203068e0c34695434b8b2214342d9852e868f164c122434184463b5a143c591050e14aa152c8b1088a228a143cc0f0ad1031648180c5114a298c4ed421b96aa29e41438045043626844dc82f91d51086e152898f133226744d1829908c6086a152c5fd1e710a1e02289d1139e27144e689cb0a160d020aac99913fa0a9450b4051868e01444b584d70f0a1dac17d872112061db448240518b0a25ac26b876b0e4201444b6876d12ed0146390859100a205543b688ec82ab1c841a786350eda0a1c5e281e903220554760405197462e7402888e0868f272c26b876b0e421db44e343459642250422e88ca868316641e3844515f90cee18d8569165506ee22381ba86730ce44bd84ad12c90ce625d84af16fd0cde2b18f76866b2ae453641f99af607e2192c991139a274459e88fa862f274c4e689d1139e2d9c4e242ef88c633e2170c2b1148228f44df89d5144a2864521850b053211842fc8da685b30b7455742c985120cec757850883c30ab40f08f3485630ac456d860915d10ac6305860d17750a9617c8d0c850f2a243b6887684bb290c4d3825d143109c65f6820504e206b2140c97d095e12e4507424380ba090a134c05d134e28bc48784af145e29044878a25137e275438d8a0a835b06b41a44141904a29e402285b9028109960828b4a82cf16340b3425d8b1a17e411f82851bca2eec58c8c2d177d095e2198430849b319435242439646261c5dd8bcf15d22e2438d8a94845b17e447285f917422eb43308b73078e3112115cbe1171e2bbc5e08a9b131a0e245ea871b165108a63a786488433354c620850883e70a9c1ad416585621ae2051c1f319a2028c0b2420f84b2095c70b41f39e3e02dc7e541dd8086041a0e0c309109506e63b48ea703ba1da475387710ce606f425c81c1037107c668b8cb717d507063338d07130506e60dc81c1127a168462f41dd83aa12e44c4894112fe26120eac11b18da2c520e1ca61166906f608d8c5f037a293a0e0caf5097224c20decd0714f906e648984b9149d06ae2228782835306540dd41a3862e25543bb41a19ea61c120b6c2f7049e096c382830b1885059e17e8752827b37846f183a11a41048e09e812282cb301c0d585088293041405f414382860c4c1878af282872a841848ab0827f06c460f413d85f20bf45804125817230e2091ca5b05ee29aa090cbad15aa2c5a08dcba9174d043e5b88b6e81eb3e8412240e9959a2e84257897081ab3554184830f15450346408820d107903165ae8948817f3a7c16440af8cae18b204fce791a6e0e8c73e408b8be217cc38c811e80ff25c458b8a8316e62e84330807f025e3512043cbdd1ced02065438a8f148e183432a40579fd60d0a023c6031f6500ee5ee8858806f007c6d440158c860d040b040139e6e090a002c6c7000a004c3418281002a3bc40f48013002a03ec01b8619000a3bc47f6873b016202cc2d880470cb20b6433f803b0a46057c19c4047814e02cc22d80790e76186414d80870a3215a442e8549091a0b3a00ac013000a1a0c00a402d924e07846df4015802a196401b8005043100563a08013000a295c01380150b0e009c392801d002600140818037071e0b9c04540158e82004c0028a57006e0e3c2b44013800a004c2f682ad03d2001400985ed055a011c32d80e907e23be40034013808e196c0028015068a00dc009861905362e6c778802d059e070c6fe850d04a613d2016c0371de20a6c5598fcd0a3e218a00ac0370026186477880470cb6005419b81e90075005600980470cb6001401b80150c320a6c5cd8ef109ea2acc167854d0e71005625e8fcd013e34043234013802607a40028047005a196c1a28741002600dc15480491b76079417080571d960124560801480af1d1c7e6402d8382004c02482a90e82011c01b8dbb05c2005429386c51d9500567e68015020d004e0098005008e196c5708aaf08fe2cea009c005055a17c4023865b0e82004c1a2834b1eba06a402b8dbb0a5e14b477d85830aae2b0422b8047006e3f340028bf5010216e407987850455004e00280470cb610d40028c71055a0a7454b85e70be606f40e087410be2011c32d8037068e0384148805704d23f3427a801d005a0e541a98dbb0aae0bbc00282ad008e00dc32d8347021e3be43a080571f9a06340408fdd103a03d467e83df0a82004c71383a11a4d027e25e80ae8027095c0f88013045215d46c24081881a29e40028037008e2fd44b08600808f0014005804680b718fc31e800306ae0482023c005006e020401b804717363bc402d80050c320a6c04f8ab30b7613d204fc46701fe130c2654087803e01dc2088201111101764908ded1285011e043805b000a027c02386b7084e138c05f4047800a017435b80c506aa0e542c881e9015a011c3218500818b0124002840d03d21ffc07440bf87c6116c320864301b2104a04fc741013d01760028037055a17cc2f3805c813f016c0028037017e185404f40bf800a0ab402b857c813f0aa476184cb0bea03ac2dd408b8ad2022a043c05b006e1d04043856901fe) (ReplayFast.packedGroup 6 0xc2198be90c7618fc0c484e90a12099c6fa8331033a007c2f680a10bc20c8416780171e1a04ac1d78bf50a9215a20d9c63b0c7e137c284844f084a000c226844a835b16145f841a3895e1cba0b9c65b0d3505a680b816082ab119424e41418b421f6208dc1170fe1043e2c6858b14bd041e2c78b7c81e702e47a440d788ce0dcc20f838106e62542062c2a11f5502f672d8002814707ac28e409b86f202662b18c60810b13b42e2400f84be003a020c1830175006600c8051169a1d3c04b80411de220cc00283370bf60ed467881031e5a1dc4339876b0e420ddc1b3804516aa026c1e089b106260c5a020c019039e0a6c02881010e9e025c419861d169a040c04280410ac6185c42983828083187402880190e9e025c419804116990216080874f012e20cc07d84c5012235b41438eb1174a2c140b08263052a1fac05485ae80a3011430e8019010a2cec2c988330bde178c28685f10a2217a404c8ec100862bec06b8dbb01463bc42fd8f2d0ee60b943b5872101d61db405e84c70922014443940bd8dae06b41a286e3126e2baa051c0eb02361b5c263849111d102662c9826b05b2035c04c82d301d6041c0218afe810b00640428005063635ec2c9837b06ee03d47608173040d026e26b876b0e420f0408d8f5a810b187400c804b0b2602142f885e30a1a08a4288833b01d6073c13580d705a6026621f8e3908f601f2042c61d00321d3c7ba80850ac61b1c04c814f0e3211f40e78c790de2000c003843f1a56031a04cc6c705b235ec765861706962c0c35780031c72001c03e408580323dd430e8041875615a200cc01902060114020850d01323bc42788617010a14bc2c1863d0b22135c3b587210146026c0d940a3942a285c4ed8c99133102161b3801901320a6c07d80411de20a3c0808103008a028c22f86f10c7a3f5c363820502ee052c72d87011ade0f7409c81b70109028e1e18ad90145026600c8103008a135c3b586f50e4203ca020c61d00820064081804501323bc405e84c50b220a1c72f8096817b055404d8a7909ae1dc4339876b1f1e1c841e083b70f0a176c533810f14920fa452c409b9d6e12dc50389d90cce282204cc0190c3a026c04b82870082006404d80990206011426b876b0dea02f453c81cf000a031425583af19e2086c4ad40f3817a1db4062c9b51456267440789ca80830064020810101f63bc4147814101e60ddc062863d0a5631e41dc820482ab135c3b48ea70ee219cc3b58f8f038606f40ea40c581e60ddc1b380190082040c0228ef109e2135c3b587210b520a3c07d8101018a050628b830d0c91031626b87691d4e1dac39080c50c3221741a3845f0c6e028a062c5fb077a0312079c0411de20a3c00c80fb0c3a15a40b48019020618742b48b2503b2010407d81011ade0114363812b04c23bc42788d51058239f41008fc713c903164ed8a130f861b4c50b40bd936226644e3880f1429010600c81cf0206011404d800506de295c2fd861f0ed63e3c39080fb06ee0dec1b381a3017a196c06482b10416126c06280410c46000a062c1a71a0a148433a40bd96aa0f045098155138d028e1e189db13321f0c50b8cb90ce10066062850d0032185c05180bd02823f5a05ec0a300323bc4022861d017a15f407940bd86ce006477880a3008a02f426b876b0e420a041e041a3915e226445688b1185a2272079c91501e606fc3c240c5814600647788045018905a6186866a818b24542fb84d70ed61da475380c5049e06e44ed8f5311f9031674e834102d2341c2c289d0817b276c3e180c481470064778829b029e17ec05e81050382143463085630a5e1d2c032863d0c82191459880a3035e114c0d187150279070600c874b1de2053c02289150bf63bc426b87850ed222e475381c1058902f600c83791d5a053c778829b017a185c2868c79040a0d6a05ec379017906fe48a8341149608ac53181be817b011426b87691d4e1dac7c780191de224540a7861d051e1d2c2b482610f0a1ad445c850b0b4e1cc42bd8e0b017a39620e0c1c1127108ae073858f138a0c244ec420580060a4c34241ad8b3616844788bd71e86260a00cc09b0c3a011400c814f039e001461085fb050e17a46dd861f0ed617dc2dc896b064a1e1474e81690b1a1dfc4c7409b8e82073a00cc019039e026c1024141957218f427a409b800a119c1bc80ff07163f3408f808b0bc606b203fca790f09006604d807f0876017400c8271000a0cd417040ed86261d3203fc09b003201fc138409b8032073c102807f8be20a7c14e8005105217cc08f4019828208ac1a98ce50032026c0758c8d000a03b421d805d004e09742b18c6106ce0f5403f822d049901fe03f88e484bb10ec02e825c86a708ac10242b19e763b6433783f701561dea115c0ff028308ac0a0810719ca2ae4002427186320b741478c49155a38fa134c2dd04870c643748e5c84570504672800514ee0ab2102ca790bf601140f7c0f30db905060f7861b028206b60828ce50c9200141bc852f0c7a19042fa82711d3e2a9c0fb8eb31f1206b20f7c1ef0283050413441ef99ca196c00283531ef204145628379029219247aa8c930a5e123c0f78bed040a02d405c84e917e610e42dc800506b21594158833904562f74121850b0a7a0ec43af8d1686b317ec3108d6512390d4e1a98d7b03b1)))) (q (q (q (ReplayFast.packedGroup 6 0x27ac25b858f04b60c44163864c836307a44ca82b501f2040c16b82a703623bf413589f9000a275c09f86e7063d06c615a82d700c227d44d681e9132a00144eb8557037227e209fc0f90bf2040c4f640f9827e26b407c8e57056904fe00289d7061e0abc47f813f13e6064c17f82b500c20c5a09fc8a1000a23fc4eb89f1027e26b42ef89c2827f340c15a411b832632040d540f981f207a43b240f9800a23fc08d855705a20aac4eb89f911fe0bfc15a862f1dea376c4f789f3079204fc0d884e10c0a03e425a887b19b619f2168c005068a275a08dc00513ae23fc1a2800503d227e4168811a856b00144fd82ed056a26544fc82c705c90bb61d189fa85cb163465489f680c315841728f150c8201842b0860f05ca3c54320838885cb26b430389f905a200140f489d7058e26541878eaa85a3166c4fb422b805e135a0dcc60b0b420c3c11540c186ea11dc22781b906fe31d47ae80c083bb16546b681dd04950b1e4fc83cb13ad0aee19d8f20857315847bb42498b360ae2111c29f0c6607d2094c5670251003e2b0800e809b013429541d38a1e14ba0c5ca5b061229aa0a2c20d028a074a06fc0d9031503762c2859b0d55036e521890d17ea064c51a40998066337201ec4bf0d4100261c5803d0012002c024801f1ce500f66f8801902522e3401e8a411486282c4d3838b147a02642988645063a2864249882f0566275417c8358813304a46f88019071628f41bc8a19141612dc1b38a41148628bc2498463105e1d4439183b2807b04a46f8801915563dd42c9836706f60de42868a3d007a02640ce80f4813301ec5c682091482290c5058a19107212dc3aa82c709260fba01ec59317922bfa004c1290012006401e807700e602642c982488133007c03980770e76088c408403d875a037c00481290a5a02642f785e90be2178c28880db05ba00f43378459022e02ac7a0843f05a5036e00485310c8219bc05580a901ba036c1a48ef10641037e08880091be20064094866f01be282c1d68efb07c90026004803f00be029c11dc3851d7d00261d68008806716842cd8a3880130024155824d071600fc094805f00b2066405480ab156a00cc11d81cf17ba3124722423b86420d0a094c1291962018432c86e882530e2c03082610cb218bc77e82d7063208ec0948715035e0b446ef423b80c2196431786410c863bf4648823b06f60aac6e0423b8c5e0aac17242399132227c18f88b08317101c42886b282df109c1d78eea8297182c18785a115b905162cd86330c6e0bb43ac830b0baa1e5435e41398cb2159c20c40858c66166c042881282630b6c36f409784f201f201acebf00a1003e3078628800317a400081e91ee9000631f80970002149411d8ef90aed000604b908f00f22fe45fd85ed0bd217842f583dd0b2608841d5837706e20aec794814b029a014c098824b0272001c01a83f3044e00040c5819702de003a098d08f029a014c11084030472062c0bb8131042a065a098c5bd0e3a04c451640978bd21a3c03c859303d20924377807d0e0215cc00340318062051203cc0791b2e01d404b407980f207a45d2439f985e3d4203cc09700f2029c059876f0fea302c1bb845a812f02442c981e904063ac404b852f04c60ddc00284d5052a309c3c341ab8b1606aa11bc3c709cd07562548fb4838b181c1cf4057a11e0a6c16a8ef1038a08dc0ea8e390c32015a1d5c52f0c7a17d215cc4d118760ae212bcefd1822113c12b43a98c1e322a1d2ced31c850e8e0f4801887430b5c153439f901e0c4c529438f8b0a01146544389854e18aa093c127148d0e0e00282dc870327a418489d486ff19045e3437d866e00121b6c5f91c810b7e23082de86c712c415c88170f190d662fc8c5a86a7066c7b28cfb08150d2e18c8002845308a44584347880e14221a2c18f11410d067ed80fc854f0aac00282dd054e183c1a0800505ba15841534325851e13540728324868318a43208af6867702e45fb42a7800a0a9c3638319066b000c1df81b4864b02e4428431793f2275c1f089f4861b223425c88a4854f33ec00282dd05560a9c172c6410c4e14c2153c2ab054e001416e8c330c4a342a0b8c5911d69046e4fc89d702e22652043c26109be2e4404340d181a2222a024c04903ca046c65d4155947a2904285815485c322c444c827d113d0b7e25b8916823717bc2f4850f0c32368408d802a85b31a74797876c849b1864126410f821e0b7a0aaca25141628bc0aa8a40859f184c32b862a81af3f347a580d6815f184c05742c5984210b47dd41418ab60502158c50b0c710a8678d876c853f134414342939f7a33ec294428789e61b3c60a41f58b4207d2138ce9d0b1a16144d1426581fe0992102c617040909ae1358a110956289a135c4a90f2d099e7088f631ec20b3405a811c84bb35ec12e8dfd1692384212ec2cd05962184751424d8546388a123c5a70cf908b62d0867c84571d6c62f42298b421d82105c6090b42082a10dc19b0d92104a105c4d10cf9081662b80eb1c21080603b8073048d075671c908f0595070e0d3865b05561b820e0c65b034e1e7a0dfc641069106f626b87691d4e17ec35e8d1117bd06e622784bf06ea346c361850906c63d7420641b792b212d4637415589a605520b9c1730009031628a80c4833b07a45a640a190621aea00bcef91bfe) (ReplayFast.packedGroup 6 0x6c66a98f44835701b40358d5a833f01c40358d8a83131fdc3038d92830f30c41cf417997f22fea0b3c0930fe50596038806b00de0fb433d868c81473be40058f8d0005005e14d801710c6164c0f488b70fd1005e31f831d0bd207ac000863b0b260a6c233848106e631e4001816500c60afc15e83910f76005c5f4818904023eb410c819f0146085c0f18c9282cb000c0b2806380163b34031416580060afc7a641418cea00fa09cc46f054609340058552826f05e40c38502822b159c3544095875e38c2049c2db022901f6049807d012904b63a6824f1041045632c86310ace001203bc5eb06ae1b0a039c1e9055900e67398483007236e403b8e3b05860afc107807505d201cc6c782af0556387470383d30dfd00e60398d8f00ee38ec03a8dd11ce60abc08a86991ff200e415e8e7d05d2096437f82ab1c0d00e603a8dd1022a1a7c7ca80771c7600e470e412b8ace067208dc4b70b9503e60f48e56809b3ee4207404786262c6a01fc03f008e00145c3889e807f011c01f8051009a22cc1d1889906020bf4446889f034e196c4578045035901362b38047194e227c17f82fd111a067444c4047808e229c02688b30bfe01442fb8f2d18a203e44518e61115103e6023803f058a0134459805107460014170838f115d013602688a30b2200fc25f80d7008e03e42b0835281f300fc06b8657023603e46a5411b8b220a4a06bc56712ea37c40cc81c2809b00fc0288657008e229c2c5804d114a17e416f84b700c2093c66a85670f1a22b477a86290b42184c44d8c290259013601f80510b1618140508061088601340fa88ad00bf183c2b08f0e809b134c4544047807e01443cd804d09b6210403088a30886162c02f88b31dfa155c2b088ad008e227418980d71135017e01f8fcd06e621044518f6f09b6019403080510f3600642af85250a3e135c0958771167e19cc30a81411159013602688a500be046c45184b70ef222ca08dc8af009a22cc022803f00be01447ef8785071e32fc1868279060601e457882e080bf22cc028858d0361013645285f900a2017c0268585115d017e45284ab1151013601f8efd0ac222b4094806100a2013421c8443114612fc7df84c70c0608b2026c03f1dfa15844568557045100fe0288167009a229c01f805f026e22b403c8899037222ac0b288a50bf209ac0b382230416018417e8139113d017e01f81b91156059445285f904d6059c152805f0c1e15843148659033a08e201fc8ab02ce223401f88a300be183c2b086290cb2227c0d7811a80bf22ac1528165009a229c135829f115900fe455804d114e059c09b88ad035601842b383771be213ec04c826109a210ac749803f198a017a0d5c223115504de61083a1075101364558167025201842238165114a18442fc826b026e14342b086290c8219640268ff1113e06ac44681b9047201e41734239913e226411c82fd07b217220dcc58b0b1a228c03c88988357111c0a381931fa2198c0d785c11bcd04de0308447115a04dc143416582ce22ac0508249114e2104451845302ca014467f8103111a06ac0dc42499156040c44684b500a2059c05080611156111c12488ae8447111c30284d1044506e6667889e82cf22cc4558167054a2f9c45441b1874622620b3c8b3115601440d880611842059c45641b18abe111c06e88ae82cf302409bc4cd115104b616d889e81b706541d2405180a2279c06d8167137901460288a43199e288c16d80db137a22c47848cf681b701445218f3d00a2290c16b812d13ce06c451181b90206036c09b40498092143465d41b9942e279c0968a351162065416c8a2c836304b451a81b1121a064c17f81b9065a306438141b98612274a0d8c12d146a040c50b826b1162065436a87210e7a1322028c61d03720142096c12d036108ce2c8881a8387335412b418d85fa06320d2c33d059106362c6823281170aa4045410d8c1a0432096c12d1a060142096c18d13ce06940818a17116204b44de81b9015e290a0dcc103142e1b0451641a5834a06c64de818d13ce059e0b388b0834b06940818a1705ae290c502802f031a279c4d282fd04e21e120d2c2d70746290a0c6c18d0d060b540d28a43031a00641d181c2834b063416d8682831b014416d80050ace3bd2028ca430cbe01443b58e9b0bc9059e0968167142d04b60968195146a063c48684c1031a0c8c15781b90cae140c2638a2d17fa3f243c64167825a063c168412d825a28d40d88a1702ce0b92096c12d098e31ac17b89d2825b0bb47ec82ed145a0ad451185f9095604b452181a513a504b6260830f055e195c77e8ced1f7e3d5c09483bb025a109c350858310a2108c4d242ed945a0ad4511890d188e1c1439082ed0eda285a176c323055e325c32b81b885cb2adc168c10312190b1e3a485dd090d0ad64e98deb1e660c120dcc1cf148506c6187860708e628d4135819502ce1b420b6c71f0e5612220b3c4cd145903e616b8cd51dfa0a9a030c00513ae0ad40b38e5713f226b403089f501f22654163813f85fa052a07cc2b501f2059c72b89ad13f2040c4f6800513ae04fc03c859313d612dc2c5816d1385059e15a80f9020600144eb813f03d226540d881b90aae148c2b089f9058e0a3c6608d4d04d63bb40b341b98fa2079407c8dbf000a275c0f4899505fa040c4f6813f09f6)) (q (ReplayFast.packedGroup 6 0x12340e382ac806b2f8c01a866500ce02b41ca839300b6020c6518a9e81070a6c34a80870595016e0568ecd00b500d6005803501060e5c1ca80b30092395a041c3e700162f8c14d8ee90a7e15246e78b9318ae0614246811c806b0f9c0058be3053600142b4850d0de215240398dcf17260a3c602808314ae00d462440bd8c26151c2b440af8b26000405e409b824a15ba04accb31339021e2468552808310a402040718636040c03884c310221ef443e885f01a213f2038c0ff00e211a42338ebf071a026c5ee815480e30de43618071145e133451b407181fe0414324837900e208ec08f407186f2041432480711d7e047a038c3790d86137c081898106360e1c51e80710c06053c646826117ba343c02e867c80e30de436182ab010d01be0fb81d90156323a035c5f908e901a62c48c58802f005c0358323039e01a4115876b06a2061c1d1880880d3005c0358323039e01a400b806b0646073c115876b0dea044a036c585049d01ae00b806b00da187c022801680db17ec00b406b8f9a01c441d80170ed601b41a8806b00de0e8c77881d7101a0be411a8589110d01b600b83a30dea20ec03680950fed01b6036806f05f20bcc14c8826812b01b403782f480e31dac7c7807100de1a343f64069802e01c403785b70455005e0b387cd00d2005c04a82ff00da01ac3ce818f015e1fdc6238705069e05442578802815f005c03487f305ae032c05788048197005c034809500da01bc2da86ad20421a5c3fd4069812a01a40c7879880d3025417f806d00d601a40a884af0fbd01a615b870b00d21f14623809480d3025417f80170fe601a40b3806d00d601bc309805104fa063414780d30e120cac18182d70536371c2ce82cc812b01a43d2401781961fcc0b3806d00e2033c04a884710e212bc0a98a1101f21ac4356839d1e46129425084a317de21b426385d70bba184400b84911046042434840f9819602540678871095e059c42382ff00da01ac07c815082a721c40b3884705fe01b4038806b08c6068c07cc18f0f4502960c7803e812b033c3f98657014a1d5c175806902f2059c07c8843012a05c442a40f9819e1fcc32b80a50eaa0b8c07c828500d205e40b3806d00e212bc2d184a30ba21ca441f886905fe161411f40a58fe6195c038806f014a03e42c0800f0fcd03e6036807110ea12bc2d184a50942219c43784c7002e325a052c7370616059c036806f02a60292067c0cb00d201c403787b5019e1ccc15987b70d1a1ee2067c7f30cae01a43d8817900da01c42d187290f5d032e034816701961eb43d880cf0f5203e43f940cb82ce01b403880cb05fe210c3348733056621240a9c7f300e201bc2c082b90fcd032e25a816700da01c403580cb108619a439b82eb02a206443d040cb8fe601b403885b503261ab415b8f230e1619a407c80cb0659044e036806f10761a5c426409580da01ac17f84bb02a501a63f98167012a01a2067c30f00da01c433483291825032e187881e80d3032c16b806900da01c40358d7f02b63722065c069019601c4035806f0632033c08987fb102a0c3c7178d87107609f472382632119044e0658069019e0c64036807100d60c246e6815b1b0d033e03680710ffa20ac423881905f2412c37d82e30cd2210a034c0cb00da033c263806902261ff4415881905f2412c83b8ca0822701a406784c7019601b4035806f02261f2434b8d930df2181c069818d104d044e036806f03121fea034c0cf0b5a184c5fd806901f60a6c72b83651d7d033e03780cf02ba044c035815b1ae1033e065806d00de033c40287fd0ff61a5c37a87051bb21e72067c16500e201ac03780cf105620ec0c686db1d4e0a1463e8836819f032c067816500da01bc17c82f10dea1c1437c82b301a60c2c0c1817d030f01ac0378887031a21220c1c07100de13bc196884d0d1a21220bec07100de16242bf85cf04b505960ae811302b6060c0b2817c83070c3c857417d90320c2440a416580d601bc16b8d6882bb061c08941578b420142089c0cb02ae07dc0ec80b91849033e036806b00de211c4e688050d2e1be4069818d1105032e065806b00e2362c06580cf04aa3bec41690b12029033e1138c2f0cba061c08980cb00da01ac6ae80cf1abd044e0658cc9030605f43c48d971df5033e3278d568197032c048806d00e201bc089887110fe1a340678754822701c40898855052e216a065c88300da01c4037884d107621e40658696822701b4038806b07da059438b8e9110e9033e17185a302062842052c8370d2e212204ac07100de02540528d4d019e08f471a80a50cae1394260811282af01b40378dc4819f195c05284e50982055c06786570225055e0cf806d00d6061c6ad4113995a109427f40a580e201ac0378bfb014a308c0c38c2a814b2fec7198091022638e410380030172084a04ac65700e201ac037809517f6416c6118cb520ae3e5c1d38504812b059c6a68657012a05740d880a50f3e0fec0ab878882bb02546a686570a42149c77e83a11f4a18aa04ac1031a9a160c04a815d00c21f043e987d70f9a0bf425b832682bb353432b84c100e201ac05281ab02ae14241fa8d8a814b13040ae8346812b3534260865719aa077c0d8844f0f3e30440e18c0702ae029404a84330f120e141ed41b18cae130408080fb036206ac0ab886b0a05) (ReplayFast.packedGroup 6 0x7a43a7806504660ab4003800105720e0a000c04d00ca00042c98067007a09ac002800700c2012c4ef89b5144e1c5418781ba80cf0014003856914a90196026806700ca0184003800500f601ac03b8a0e80f7155c2ad8f77145101de2fc804b049e1e340268077057201ec5bc8ac7079e2cb203dc5f908860da408d828d04f201ec101407780b628ba032c05b00ca04a4517406580d60194507406b8b0a162c5bd4065809a019c02d804b0bf2087439180650ace25ec4428bb280cb164c2aa836705de0eca026c05b145e019402580a10252013461082c5151209ac03580770bf2283a03bca1b049e1e3403b8bc30cda2f2a03bc20b144d01ae1358b9f17622f445e682830bf21814123404d80ca04a4050804b00ee01ac4bc804d173e22145d84077825202842b382db0262196479e8ef512c61b84777839a80d701940508129009601ac087894b13b6221459c406b812a01940508067009601ac53a895d16d616340d0807680d70254032804b120a162c0508a0f00d60c4403bc0a1141e17e42b38fc518ce0cbc0c988c105ae0b3c475406797ca2dac25d896880cb012c031c005000e01444da89df012a09bc515405b80b60e8c0258051133a16343bc405b80b60e8c0db8281018200a202dc901009e012c3bc404f874629e2026c1071515012e48282fb1395010e02282f9109d00e62fc8a19006f01c40034035831e202c3838c46802f0c3c37687050f1a3c143b3810d06562ff4614825f019a136400b402b84fa3ae2014c005000e073a013c37303a5009600c80070556007200bc0170629008600b8134803f005c7bd401d89e214342b180210a5218f4009801f0c2e0e1c00e40218c2e13c41d6800b06de004c00f850d003b03bc75f40138ac639ca008c0fb04cd001e030801d0026001c1aa800500420044602804b005500460038355000a0a6c5f18013003a009c012839500423ab400882d3059a010c2a68cd30aa6094c2458029006e076a014c355072a012c3df402780420d54756801117c60a6c025854e80430d54756801117c60a6c00280210d0233ec07982d30a9a03ba010c35517c60a6c0028021004b02e407983910e1d00861aa8ead002200946c4401197c60a6c002800b009a0b4c0798010803b001c1aa8be305360014010801d022e03dc340819b0bea03cc001401d9d5a007424680a310b90086003802101d60072010c0070026045c0108355004b14341ca402186aa012c0e44013800e006c01080250c920094756835517c60a6c009801d091a028c2fa401d8d0202dc08e401380420d5414d801d0026040c0028d47092a06bc1ca83931a9201dc4d44013804a00841aa8be316da3afc01381dd06aa00840128ebf16da16440098d7b1eba057c10d8fa3072203147c48042804f0a6c7d480e105a635ec0fd80790521007601f835517c60a6c0028c830bea0d6c23e8d7b003a01e4147401d807e2114155835517c60a6c64185f508fa006416b835b004a001400e81dd189100766d6803e802700942c38b6c800f004c01480270536008c1af801d06ba001c00186fd06c205fc1cc80ad00ce3d9407e801305360d740038003017a14e2003c01306c20d7c00e8027004600a414d8065000e018c29c817f0dfa3d9405e83e6800f0d74014829b058214e40038e3905563dc2009c017006a004c01c821500b60afc15e82af00fa02d405480b702c605ec0338395027a102429980c3010e013c1288d1f060e020c1e64087800a0a52041cd3d083a350a03ec035002600e402d82d70d8e0aac00285691faa00648418c49009d016e5f1829b00b6066c1c98397165e000c05b83410a9214fc494405b802600d416b803900860e442b44043872a385402d40398d8e03f2009c03517c60a6c0028427089214d43f280130022010c03e805b007202c40ff8f87091a045c639856b005609dc22b8d8103ce023c6ac405b85363ba42a4848d1f0d00e6009842708b6112401a85350026001421387e500860b5c14d80390176046426e8f870aa2016a01cc01f007101f6002807d0162135203ec00500fa0a3a02dc09f00b636a203ec005008600d421385350fca11240088013053601f442e848d1f0e07fc14a407d800a0c9429a8449084e0a6c28a854d1f0e045c08c802b069a079c52e82ba80870014009847b006a004c0218005180a14d403e82ab1b7e031432e8def098a130422a407d806a0aac0098427000a301401a8043010614d43f2844900220b5c14d82651af601f401f408390a2092a03ec3030422359403e802f134d01f66b288f7134e2e144c94043884e001460285350fca1124008829b0106021c02182ab1b7e03c4136807c810f109c29a82d700362c7c06f8af8810714d42a5854316221c9a008c3db036a38540088fe5057e05dc09d8083026605ac81f903a8107415c0c080312075004e3f2842701b2039400980c71c29004e01a82ab0025016e01783808027016c3f2853508922f8c00280e501b202ac14d843f1f0e123442e816f00263af46b280e7013d016e07280e301b202ac05387e50a6a112401a82d7053600140fe85490a9a0af416180f104a60aac08085c303f2359404f818b005e050201ac03500b62f8c29a84490fca002c0418005180a04e414d81fd0a9a00ac12981010f8d016e5f1853508921f940058083000a301409c829b18ae))) (q (q (ReplayFast.packedGroup 6 0x71417c860500a619f416a8057195d00b630286d90da900ae014888500b10056010826b014600140e080388007005400f809700420254001804f0076000402c8a710065000e001803100a2111400a801f00660c4c00f860703aa000200ac02103d23bc2001c09700020144006859b002a0efc0018595004200140158055089e2fe421b83c502223b7a015c003012a00cc02c8019025e0bec02784cd093d005602880030072008404a8015001a00cc17d821f056620bc03e401580b2000e2ca8021000a014401d800309ca0244262802b002a00b4000836b18160efc0068297009d005603a8015040101e61508cf28057000c6d8833f067a0aac0454021803200ac02c8021012a254c382808705fe0294196402b804200ac17b8032805700ac0288031010e0004041800c805700cc028800d00f201ec01080250b3600aa053c59b0019028e01884b70031025602885850019022e0df824a801f003c011c0710009003e00780a304d1003e00788410142184404980a308ce041407f8095191217d414e808b00462a72007c841014218441d4800f0ac21434320863b03e614a2051c037013f0284003406d811201b400640978bf20062036c06d0561025677d834a811f134418782c68087010c0284061888e0182041c4ad046d01c60508070805700ac18485cd0bb20512034c00700d101f61be8088807300e40414017861e1c1400b832c80730e3403e400b801600e201bc00b006d01c60058070811b002c0934089801628f2043c00b0701021600580d08107002c19c40818016048203fc00b010101f600580e880f7002c091405d8016017203bc00b189101b60058bdc80d7002c112406980162ab2033c00b176d01960058b9880c7002c56d40598016243a029c00b15ad013e0058a36808b002c541404180162a3a019c00b13a900c60058a0a805f002c543402980162892012c00b134d008600589e8803f002c4df401b801624ba00cc00b14310036520800b80160e8c08185b9071a00342758103125601141d1807e8017006c32f87710ce6002c00c8029003e16442628c2106ee273c022805103e2274200fc00d138a0084028401b801600641d1801b05f2007c4cb8051001a00862228be70001007e32f87710ce60e8c0148591098a30841bb89a1008a01440f889a2803717ec1d1800d09d609ac02282710c4100661d1800d09d609ac2dc88f700321de2005c14700160e8c2dc400b801a13ac135800b07461de44c880198b1a0142005c051001a002c275826b0ef2013c610802880170034275826b0032002c2fd86a2803300342fe85591afa0e8c138400d801a00641d18051193a0e3c5194019839e00a4028801903ca07b41d185f704561dac7c7801b0f9e264c4e080bf0b1a0be44ed824f096e27647dd8c2113ca0efc41789e2803708ac3ba831100a20e8c00d8025001625144e7401b84561da475387710ce600bc68385a118be2642006c051001a0e8c2fd899f0b1a007c00d890712560c043bb401b80a200341d1899f0b1a040c00d401f933e16341c6801b84d6201c3bc400d8746003402280190052007c549801a803f196c0b8879f1842098404c8199032d006e2fd802909b629e40f7400d8cb600a4028800d003207945628149055606f43f7400d808a014432d800d133628342c6801b136628843ed85fb09ae1da4753865101ba2f7c6068175083609fc13d86f30041003626b87690e5600fc0068cf300010036028865b001a05cc53c801b136226bc47c82308037014401282d500661c4a006c4d70ed23a9c0148563000200cc643400b87462682001c0410c7a006c1258111008218f400d8245211e092c0468d6d0c7608841918177001605340298251000600c41a48b412076003400f400386460ccc0ac80030266084c656901f045e105c00f401b8c7a0104044806315fe016400d8c3c80c70244088800b06623fa202cc63f0c7a2bfc71981608083010402c863f0c7606641a4811102d10106005833506660cc4018817720760b54267403b800a13040e68593012601047eb8019007602ba020c041055636da020c00500821dbc0d384c10d0603240d284dd03650106144828b0ede069c26085a50482058467880410191016e24b8766807b335450f402785360b5410240138c2618aa000c0130002024c4ef40018002004c01382b9133a0bf403140018002004c081805b061e181c013805f0a1a158415c8129186e267401e8a0f140229e417e836c80b7016c4da402780b626d41918a2900a20f3c2d087910ce60194013813f13390196009800100f206740958a010aae1f64030405b80260b5c00387110002004c07d82d7000e0a6c72b804d8c26007413340438ab60182009ca2f074628bc0288013008a009c5ef8a2a8027272c0218a2f008a135c3b58f8f0dea01340228a8b17a20834407800500d22b8c0098bcc808728bc022800100b628ac517804509ae1da475387710ce60134513899d010a010a009c2d50025016e32d81a7035a28aa026c3a3145d012e00382a6807b358c5134027812a28b2000c04d03d2164c3a7800116560c6c59d814f004e001c00281050e321d1c23e81e107aa03d41c1834b0c4a0742000c051009a07a402d804b00ca000419b8df10aae159c0748ba1147a2f745e985f900da1614158875d0412025c2e34001809a) (ReplayFast.packedGroup 5 0x16c2e9831f094e09ac020804d026e0062000c00f0042003400580008033003c019810b1b3a006402284b71bc9003e00780710039001e003803d0095000e02f8002809f0ae4001404d81ae000a00cc019028501267878002808f3bf4001404580320352020c657000500f63088002807700644ee40398032276a01bc01913b100ce00c8318806300644f2402f8ac2000a016c019051d00ae00c89e0805300644f140278ace000a012c0191325008e00c89c0804304a4001401f80063bf401e401d8096001a00dc0191355004e00185930cae001c02581e90229003600182d7000d002603081a8800f000c004800702520032008c19505b20002006c00300120a6c0068e5701f60134003400d8006003400480070536184c008871104b900461d48002801b000c04f80098006002466782428013000c0498011001a004c0068001001239c2009c09b1cb9001600283188023000c04980030dd20a6c1818613059a000c003829b0c26007438885670142004c32087f900222aca00ac0190dd1003600a8019001a1ba200ac0150033024c0014015801a0c6472e400d9a06000a005c99b133201e44c7400989a6133450e40038006003c004874f00e22cec38c804b00e500260018071006e002403b828f05ba3a3c03480098046000e00d800b0012014400d8021000a0b5400e80890b42180c14d8b9b0006003402e8015012a1d3433e812d0606196c76a86950051002600d8021000a0b54001800d00ba02542ab8019001200aa00dc051014e00cc00d83130042000c00f8089007e00141c58ce3001a017400a8095008e1d343c785f9073a16fc032401b8042000c00f8089000a0e2c006805d012a006c029888500c5007e02885a1003d00360138051001a166c012802100ae0b547788005000600741308e2d19be0214024402580a200342cd80270042001400f838b0111007e3018033002a000c04a80250032007c17c85f901d9009e013800c8053019c0004027805200b401c8027016a3cc2016c02900a2166c01980150042001404a802d05f2083461082611a1201b2016c003008201141b1802e804f01442cd8029028e00cc0018021064600c401c8027005a3a8403781cb1d663e246f98d911c3e0f4472a402780a2166c01980030042027413a826104e6009c01d806b038a007a01dce371cf60834046403980520084001803300a2166c00281f7005a2d14130402d800600b471e820d00d500c60018439147607dc33c802d802a000c0108e751c7a0b54106808d00fd00a6010865b0982069c0068ce900a200542cd8031005a00a2018c0510b3600cc00a800300420254022808100ca)) (q (ReplayFast.packedGroup 3 0x1b54390801680070044010800f001a000c551808f1619000e00780db141900060078051001a00b4000801d000a011c1358015000611440058009133d002e13e8cc3063d000e00780390036008c012802b0f2600c2000c001001a006c00780210076181401c84610216000c0b686d48007003c01c826b096e013401b4001801e0084006805108a200042c6827d0006002c673814b003e09ac63385f91729002e01089b28007003c028800104fa1634228802d001a002c0018de51361000e007826b009a000c130801902ae395200cc00f04d6000c2758019096e2b2a00cc00f1422000c569400b801e09f42c68021061e) (q (ReplayFast.packedGroup 2 0x4017800d002a001400180991cfd000e000802f04c1000601f8001009e01440068003000e01240048033002a39f2004c00f04d6010c00a89cf005228c417b80088007000c00080470025000e0078003007200ac00680150d9a008401d400380062734010800d001e0bdc508826b136e1f8c50e8299006a) (ReplayFast.packedGroup 0 0x1004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30264 : (runProg 6 (evenMask 217) (s30264,get4 s30264 0) p30264).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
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
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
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
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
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
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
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
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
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
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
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
  have Z6453 := (m.poolC false [20, 27] [57] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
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
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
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
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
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
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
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
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s30264 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4221 u109 109),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z964 u67 67) u84 84),(R (R (R Z5140 u20 20) u84 84) u109 109),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1962,Z5976,Z1962,Z1962⟩,⟨(R u57 Z3022 57),(R (R Z7553 u44 44) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z268,(R Z4660 u117 117),Z268,Z268⟩,⟨(R Z1203 u20 20),(R Z5274 u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R Z6333 u44 44) u108 108),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3357,(R (R Z7804 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R (R Z4910 u20 20) u84 84),(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨(R u62 Z1520 62),(R Z5519 u93 93),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2502 u108 108),(R (R Z6676 u44 44) u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3610⟩,⟨⟨(R u71 Z745 71),Z5040,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u114 Z1758 114),(R Z5735 u120 120),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R Z2745 u61 61),(R Z6996 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4340 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1076,(R (R (R Z5161 u20 20) u84 84) u117 117),Z1076,Z1076⟩,⟨(R u7 Z1993 7),Z6052,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7634,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1276 121),(R Z5420 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2319 u61 61),Z6428,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3434⟩,⟨⟨(R (R Z544 u67 67) u76 76),Z4935,(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5569 u93 93) u120 120),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u114 Z2598 114),(R (R Z6789 u44 44) u108 108),(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3708⟩,⟨⟨Z794,(R (R Z5068 u20 20) u84 84),Z794,Z794⟩,⟨Z1831,(R Z5766 u109 109),Z1831,Z1831⟩,⟨(R u63 Z2830 63),(R Z7251 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R Z3999 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4432,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1118,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1118,Z1118⟩,⟨Z2041,(R Z6196 u28 28),Z2041,Z2041⟩,⟨(R u126 Z3201 126),(R Z7689 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4805 u76 76) u109 109),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1374,(R Z5451 u120 120),Z1374,Z1374⟩,⟨(R u126 Z2390 126),(R Z6496 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3489⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z4976 u93 93) u120 120),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1652,(R Z5644 u120 120),Z1652,Z1652⟩,⟨Z2644,(R (R Z6879 u44 44) u108 108),Z2644,Z2644⟩,Z3762⟩,⟨⟨(R u1 Z830 1),(R (R (R Z5102 u20 20) u84 84) u93 93),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1873,(R Z5814 u120 120),Z1873,Z1873⟩,⟨Z2891,Z7309,Z2891,Z2891⟩,(R (R Z4123 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R Z4560 u109 109),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R u7 Z1149 7),Z5237,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2086 57),Z6260,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3320,(R Z7742 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4864 u76 76) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1450,(R (R Z5484 u109 109) u117 117),Z1450,Z1450⟩,⟨(R Z2449 u109 109),Z6572,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3545⟩,⟨⟨(R Z702 u94 94),(R Z5008 u117 117),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5691,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u114 Z2694 114),(R (R Z6942 u44 44) u108 108),(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3829⟩,⟨⟨(R u90 Z895 90),(R (R Z5120 u20 20) u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1926,(R (R Z5869 u117 117) u120 120),Z1926,Z1926⟩,⟨(R u121 Z2954 121),(R (R Z7464 u44 44) u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R (R Z4160 u20 20) u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4239 u117 117),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1023,(R (R (R Z5145 u20 20) u84 84) u120 120),Z1023,Z1023⟩,⟨Z1968,(R Z5992 u28 28),Z1968,Z1968⟩,⟨(R u57 Z3032 57),(R (R Z7563 u44 44) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z287,(R (R Z4712 u117 117) u120 120),Z287,Z287⟩,⟨Z1210,(R (R Z5288 u109 109) u117 117),Z1210,Z1210⟩,⟨(R (R Z2213 u35 35) u44 44),Z6352,(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,⟨Z3376,(R (R Z7843 u44 44) u108 108),Z3376,Z3376⟩⟩,⟨⟨Z493,(R (R Z4916 u20 20) u84 84),Z493,Z493⟩,⟨(R u63 Z1557 63),(R (R Z5534 u93 93) u109 109),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2506 u108 108),(R (R Z6697 u44 44) u108 108),(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3617⟩,⟨⟨(R u71 Z751 71),(R (R Z5051 u117 117) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u99 Z1797 99),Z5745,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u62 Z2781 62),(R (R Z7012 u44 44) u108 108),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4369 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1082,(R (R (R Z5167 u20 20) u84 84) u109 109),Z1082,Z1082⟩,⟨(R u71 Z2012 71),Z6068,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z7647 u28 28),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u90 (R u74 Z1322 74) 90),(R (R Z5427 u93 93) u117 117),(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨(R u62 Z2351 62),Z6444,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3445⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),(R Z4958 u109 109),(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,⟨Z1620,(R (R Z5584 u93 93) u120 120),Z1620,Z1620⟩,⟨(R (R u114 Z2607 114) u122 122),(R (R Z6825 u44 44) u108 108),(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,Z3715⟩,⟨⟨Z804,(R (R (R Z5088 u20 20) u84 84) u93 93),Z804,Z804⟩,⟨(R u99 Z1845 99),(R Z5780 u120 120),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2837,Z7262,Z2837,Z2837⟩,Z4063⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4455 u117 117),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R Z1127 u94 94),(R Z5222 u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2052,Z6216,Z2052,Z2052⟩,⟨(R u63 Z3228 63),(R (R Z7701 u44 44) u108 108),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4817 u76 76) u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1388,Z5457,Z1388,Z1388⟩,⟨Z2402,Z6512,Z2402,Z2402⟩,Z3500⟩,⟨⟨Z654,Z4981,Z654,Z654⟩,⟨(R Z1656 u94 94),(R Z5655 u109 109),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u99 Z2649 99),Z6909,(R u99 Z2649 99),(R u99 Z2649 99)⟩,Z3787⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5106 u20 20) u84 84) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1885,(R Z5821 u109 109),Z1885,Z1885⟩,⟨(R Z2902 u64 64),(R Z7356 u28 28),(R Z2902 u64 64),(R Z2902 u64 64)⟩,(R (R (R Z4135 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨Z194,(R Z4579 u120 120),Z194,Z194⟩,⟨(R u71 Z1165 71),(R Z5244 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2117 121),(R (R Z6280 u44 44) u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3324,(R Z7754 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u1 Z398 1),(R Z4869 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1461,Z5501,Z1461,Z1461⟩,⟨(R (R Z2453 u109 109) u127 127),Z6592,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3550⟩,⟨⟨(R u7 Z713 7),(R Z5013 u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1723,(R Z5705 u120 120),Z1723,Z1723⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6972 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3858⟩,⟨⟨(R u114 (R u90 Z908 90) 114),(R (R Z5125 u20 20) u84 84),(R u114 (R u90 Z908 90) 114),(R u114 (R u90 Z908 90) 114)⟩,⟨Z1936,Z5894,Z1936,Z1936⟩,⟨(R u121 Z2958 121),(R (R Z7485 u44 44) u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4172 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4248,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1046,(R (R Z5150 u20 20) u84 84),Z1046,Z1046⟩,⟨Z1974,(R (R Z6016 u44 44) u108 108),Z1974,Z1974⟩,⟨(R u121 Z3047 121),(R Z7591 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z293,(R Z4740 u76 76),Z293,Z293⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5303 u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2238 u108 108),Z6380,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3385,(R (R Z7849 u44 44) u108 108),Z3385,Z3385⟩⟩,⟨⟨Z515,Z4922,Z515,Z515⟩,⟨Z1564,(R Z5544 u93 93),Z1564,Z1564⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6708,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3653⟩,⟨⟨Z771,(R (R (R Z5059 u20 20) u84 84) u93 93),Z771,Z771⟩,⟨(R u99 Z1808 99),(R Z5753 u109 109),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u126 (R u114 Z2815 114) 126),(R (R Z7033 u44 44) u108 108),(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4384 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1098,(R (R Z5173 u20 20) u84 84),Z1098,Z1098⟩,⟨(R u71 Z2019 71),Z6092,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3123 u108 108) u122 122),(R (R Z7656 u44 44) u108 108),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1352,Z5432,Z1352,Z1352⟩,⟨(R u62 Z2360 62),(R Z6456 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3454⟩,⟨⟨Z615,(R Z4966 u93 93),Z615,Z615⟩,⟨Z1637,(R Z5605 u120 120),Z1637,Z1637⟩,⟨(R (R u114 Z2612 114) u122 122),(R Z6843 u28 28),(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,Z3735⟩,⟨⟨Z808,(R (R Z5092 u20 20) u84 84),Z808,Z808⟩,⟨(R u99 Z1851 99),(R (R Z5793 u109 109) u120 120),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7278,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R Z4091 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4484 u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5226 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2074,Z6228,Z2074,Z2074⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7724,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4839 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1392,Z5466,Z1392,Z1392⟩,⟨(R u63 Z2407 63),Z6532,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3517⟩,⟨⟨Z676,Z4992,Z676,Z676⟩,⟨(R u1 Z1677 1),Z5661,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u99 Z2658 99),Z6918,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3805⟩,⟨⟨(R u65 Z854 65),(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1895,(R (R (R Z5832 u109 109) u117 117) u120 120),Z1895,Z1895⟩,⟨(R u57 Z2936 57),(R (R Z7393 u44 44) u108 108),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R Z4144 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4623 u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5255 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2131 u109 109),Z6300,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3333,(R (R (R Z7763 u28 28) u44 44) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z4894 u76 76) u117 117),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R Z1471 u61 61),(R Z5509 u93 93),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2463,Z6620,Z2463,Z2463⟩,Z3579⟩,⟨⟨(R u7 Z722 7),Z5019,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u114 Z1744 114),(R Z5714 u120 120),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2731,Z6979,Z2731,Z2731⟩,Z3862⟩,⟨⟨(R Z938 u20 20),(R (R (R Z5130 u20 20) u84 84) u109 109),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1950,Z5918,Z1950,Z1950⟩,⟨(R u121 Z2962 121),Z7510,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R (R Z4180 u20 20) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4319,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1072 u117 117),(R (R Z5155 u20 20) u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1981 7),Z6036,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3060 121),(R (R Z7608 u44 44) u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z297,(R (R (R Z4751 u20 20) u76 76) u84 84),Z297,Z297⟩,⟨(R u57 Z1248 57),(R Z5308 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2310,Z6404,Z2310,Z2310⟩,Z3424⟩,⟨⟨Z538,Z4926,Z538,Z538⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5557 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u114 Z2590 114),(R (R Z6760 u44 44) u108 108),(R u114 Z2590 114),(R u114 Z2590 114)⟩,Z3675⟩,⟨⟨Z780,(R (R Z5063 u20 20) u84 84),Z780,Z780⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5759,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨Z2826,(R (R Z7211 u44 44) u108 108),Z2826,Z2826⟩,(R (R (R Z3979 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4408 u93 93) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1105,(R (R (R Z5183 u20 20) u84 84) u117 117),Z1105,Z1105⟩,⟨Z2030,Z6180,Z2030,Z2030⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z7682 u44 44) u108 108),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4774 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1363 u28 28),Z5441,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2367 62),(R (R Z6480 u44 44) u108 108),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3470⟩,⟨⟨Z623,(R (R Z4971 u93 93) u109 109),Z623,Z623⟩,⟨Z1642,(R Z5617 u109 109),Z1642,Z1642⟩,⟨Z2631,(R (R Z6859 u44 44) u108 108),Z2631,Z2631⟩,Z3754⟩,⟨⟨(R u1 Z814 1),(R (R Z5097 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1860,(R Z5807 u117 117),Z1860,Z1860⟩,⟨Z2884,(R (R Z7288 u44 44) u108 108),Z2884,Z2884⟩,(R Z4111 u120 120)⟩⟩,⟨⟨⟨Z163,Z4528,Z163,Z163⟩,⟨(R u7 Z1143 7),(R (R Z5232 u93 93) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2080 u120 120),Z6244,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3303 126),Z7732,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4852 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1427,Z5476,Z1427,Z1427⟩,⟨(R u63 Z2418 63),(R (R (R Z6556 u28 28) u44 44) u108 108),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3524⟩,⟨⟨Z680,Z5002,Z680,Z680⟩,⟨(R u65 Z1694 65),(R Z5677 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2671,Z6926,Z2671,Z2671⟩,Z3823⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R Z5116 u20 20) u84 84),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5850 u120 120),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u57 Z2941 57),Z7443,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4152 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4639 u109 109) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1182,(R Z5265 u120 120),Z1182,Z1182⟩,⟨(R (R Z2160 u10 10) u44 44),Z6316,(R (R Z2160 u10 10) u44 44),(R (R Z2160 u10 10) u44 44)⟩,⟨Z3341,(R (R Z7772 u44 44) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4906 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 Z1509 62),(R Z5514 u93 93),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2489,Z6664,Z2489,Z2489⟩,Z3594⟩,⟨⟨(R u71 Z736 71),(R (R Z5033 u109 109) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u114 Z1752 114),(R Z5727 u109 109),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R Z2740 u61 61),(R (R Z6988 u44 44) u108 108),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3868⟩,⟨⟨Z943,(R (R (R Z5135 u20 20) u84 84) u120 120),Z943,Z943⟩,⟨Z1955,Z5956,Z1955,Z1955⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7525 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4197 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4223 u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R Z5141 u20 20) u84 84),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1963,Z5980,Z1963,Z1963⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7557 u44 44) u108 108),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z269,(R Z4663 u120 120),Z269,Z269⟩,⟨(R Z1205 u20 20),Z5275,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2189,(R (R Z6336 u44 44) u108 108),Z2189,Z2189⟩,⟨Z3372,(R (R Z7808 u44 44) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R (R Z4911 u20 20) u84 84),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨Z1553,(R Z5521 u93 93),Z1553,Z1553⟩,⟨(R Z2503 u108 108),Z6680,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3614⟩,⟨⟨(R u71 Z746 71),(R Z5047 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1760,Z5736,Z1760,Z1760⟩,⟨Z2772,(R (R (R Z6997 u28 28) u44 44) u108 108),Z2772,Z2772⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4343,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1077,(R (R (R Z5162 u20 20) u84 84) u120 120),Z1077,Z1077⟩,⟨(R u7 Z1997 7),Z6056,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z7639 u44 44) u108 108),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1277 121),(R Z5421 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2320 u61 61),Z6432,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3437⟩,⟨⟨Z551,(R Z4952 u93 93),Z551,Z551⟩,⟨Z1606,(R Z5579 u93 93),Z1606,Z1606⟩,⟨(R u114 Z2599 114),(R (R Z6802 u44 44) u108 108),(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3710⟩,⟨⟨Z798,(R (R (R Z5069 u20 20) u84 84) u117 117),Z798,Z798⟩,⟨Z1834,(R Z5770 u117 117),Z1834,Z1834⟩,⟨Z2831,(R (R (R Z7253 u28 28) u44 44) u108 108),Z2831,Z2831⟩,(R Z4023 u76 76)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4439 u109 109),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z1123 u94 94),(R (R (R Z5190 u20 20) u84 84) u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2042,Z6200,Z2042,Z2042⟩,⟨(R u126 Z3202 126),(R Z7692 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4809 u76 76) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1375,Z5452,Z1375,Z1375⟩,⟨(R u126 Z2391 126),Z6497,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3491⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4977 u93 93),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R Z1653 u94 94),(R (R Z5647 u117 117) u120 120),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u99 Z2645 99),(R (R Z6880 u44 44) u108 108),(R u99 Z2645 99),(R u99 Z2645 99)⟩,Z3763⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5103 u20 20) u84 84) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1874,(R Z5818 u109 109),Z1874,Z1874⟩,⟨Z2897,Z7332,Z2897,Z2897⟩,(R (R Z4124 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4564,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u71 Z1158 71),(R Z5239 u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2089 57),Z6264,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3321,(R Z7743 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4865 u76 76) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1455,(R (R Z5485 u109 109) u120 120),Z1455,Z1455⟩,⟨(R (R Z2450 u109 109) u127 127),Z6580,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3546⟩,⟨⟨Z705,(R Z5009 u120 120),Z705,Z705⟩,⟨(R u65 Z1703 65),(R Z5698 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u114 Z2695 114),Z6950,(R u114 Z2695 114),(R u114 Z2695 114)⟩,Z3830⟩,⟨⟨(R u114 Z897 114),(R (R Z5122 u20 20) u84 84),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1927,Z5874,Z1927,Z1927⟩,⟨(R u121 Z2955 121),(R (R Z7479 u44 44) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4161 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4240 u117 117),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1027,(R (R Z5146 u20 20) u84 84),Z1027,Z1027⟩,⟨Z1971,Z5996,Z1971,Z1971⟩,⟨(R u57 Z3033 57),Z7566,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z288,(R Z4716 u117 117),Z288,Z288⟩,⟨Z1222,(R (R Z5289 u109 109) u120 120),Z1222,Z1222⟩,⟨(R u99 Z2226 99),Z6356,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3378,(R (R Z7844 u44 44) u108 108),Z3378,Z3378⟩⟩,⟨⟨Z503,(R (R (R Z4917 u20 20) u84 84) u117 117),Z503,Z503⟩,⟨Z1558,(R (R Z5538 u93 93) u117 117),Z1558,Z1558⟩,⟨(R u57 Z2518 57),(R (R Z6700 u44 44) u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3618⟩,⟨⟨Z754,(R Z5052 u117 117),Z754,Z754⟩,⟨(R u99 Z1799 99),(R (R Z5747 u117 117) u120 120),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u62 Z2786 62),(R (R Z7023 u44 44) u108 108),(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3881⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4371 u93 93),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1087,(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),Z1087,Z1087⟩,⟨(R u71 Z2013 71),Z6080,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z3119 u122 122),(R (R (R Z7648 u28 28) u44 44) u108 108),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u90 (R u74 Z1328 74) 90),(R (R Z5428 u93 93) u120 120),(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨(R u62 Z2354 62),Z6448,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3446⟩,⟨⟨Z599,Z4959,Z599,Z599⟩,⟨(R (R Z1628 u28 28) u64 64),Z5587,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R (R u114 Z2608 114) u122 122),(R Z6829 u28 28),(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,Z3716⟩,⟨⟨(R Z805 u76 76),(R (R Z5089 u20 20) u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u99 Z1847 99),(R (R Z5783 u117 117) u120 120),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u63 Z2839 63),Z7266,(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4069⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4456 u117 117),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1128 u94 94),(R Z5223 u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2053,(R (R Z6217 u44 44) u108 108),Z2053,Z2053⟩,⟨(R u63 Z3229 63),Z7702,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4823 u76 76) u93 93) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1389,Z5459,Z1389,Z1389⟩,⟨Z2403,Z6516,Z2403,Z2403⟩,Z3501⟩,⟨⟨Z655,(R Z4983 u109 109),Z655,Z655⟩,⟨(R Z1658 u94 94),Z5656,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u99 Z2651 99),Z6911,(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3789⟩,⟨⟨(R u65 Z849 65),(R (R (R (R Z5107 u20 20) u84 84) u93 93) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1888,(R (R Z5828 u109 109) u117 117),Z1888,Z1888⟩,⟨(R Z2904 u64 64),(R (R (R Z7358 u28 28) u44 44) u108 108),(R Z2904 u64 64),(R Z2904 u64 64)⟩,(R (R (R Z4136 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4580 u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1167 71),Z5245,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2119 121),Z6284,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3325,(R (R (R Z7759 u28 28) u44 44) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z4876 u76 76) u109 109),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1464,(R (R Z5503 u117 117) u120 120),Z1464,Z1464⟩,⟨Z2454,Z6596,Z2454,Z2454⟩,Z3572⟩,⟨⟨(R u7 Z716 7),Z5014,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1739,(R Z5709 u109 109),Z1739,Z1739⟩,⟨Z2722,Z6973,Z2722,Z2722⟩,Z3859⟩,⟨⟨(R u114 Z909 114),(R (R Z5127 u20 20) u84 84),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1937,Z5898,Z1937,Z1937⟩,⟨(R u121 Z2959 121),(R Z7502 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R (R Z4173 u20 20) u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4313 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1047,(R (R Z5152 u20 20) u84 84),Z1047,Z1047⟩,⟨Z1975,Z6020,Z1975,Z1975⟩,⟨(R u121 Z3048 121),(R (R (R Z7593 u28 28) u44 44) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z294,(R Z4742 u76 76),Z294,Z294⟩,⟨(R Z1232 u120 120),(R Z5304 u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2297,Z6384,Z2297,Z2297⟩,⟨Z3386,(R (R Z7850 u44 44) u108 108),Z3386,Z3386⟩⟩,⟨⟨Z518,(R Z4923 u93 93),Z518,Z518⟩,⟨(R u63 Z1566 63),(R (R Z5547 u93 93) u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u121 Z2547 121),(R (R Z6727 u44 44) u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3663⟩,⟨⟨Z774,(R (R Z5060 u20 20) u84 84),Z774,Z774⟩,⟨(R u99 (R Z1813 u67 67) 99),Z5754,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R u126 (R u114 Z2816 114) 126),Z7179,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4392 u93 93) u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1100,(R (R (R Z5174 u20 20) u84 84) u117 117),Z1100,Z1100⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6100,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u62 Z3191 62),Z7659,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1353,Z5433,Z1353,Z1353⟩,⟨(R u62 Z2362 62),Z6460,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3456⟩,⟨⟨Z618,(R Z4968 u93 93),Z618,Z618⟩,⟨Z1638,Z5612,Z1638,Z1638⟩,⟨Z2613,(R (R (R Z6844 u28 28) u44 44) u108 108),Z2613,Z2613⟩,Z3738⟩,⟨⟨(R Z809 u76 76),(R (R Z5093 u20 20) u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u99 Z1854 99),(R Z5794 u109 109),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z7279 u44 44) u108 108),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R Z4092 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4516,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5227 u93 93) u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2077 u120 120),Z6232,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7728 u44 44) u108 108),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4842 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1393,Z5468,Z1393,Z1393⟩,⟨(R u63 Z2413 63),(R Z6548 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3519⟩,⟨⟨(R Z677 u10 10),(R Z4994 u109 109),(R Z677 u10 10),(R Z677 u10 10)⟩,⟨(R u1 Z1678 1),Z5663,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u99 Z2659 99),Z6920,(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3806⟩,⟨⟨(R u65 Z856 65),(R (R (R (R Z5112 u20 20) u84 84) u93 93) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1897,(R (R Z5833 u109 109) u117 117),Z1897,Z1897⟩,⟨(R u57 Z2937 57),(R (R Z7407 u44 44) u108 108),(R u57 Z2937 57),(R u57 Z2937 57)⟩,(R (R Z4147 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4632 u109 109),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1174 71),Z5258,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2136,Z6304,Z2136,Z2136⟩,⟨Z3335,(R (R (R Z7764 u28 28) u44 44) u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4898 u76 76) u117 117) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1472 u61 61),(R Z5510 u93 93),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2475 u44 44) u64 64),Z6628,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3589⟩,⟨⟨(R u7 Z723 7),(R Z5025 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u114 Z1746 114),Z5715,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2732,Z6980,Z2732,Z2732⟩,Z3863⟩,⟨⟨(R Z940 u20 20),(R (R Z5131 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1951,Z5930,Z1951,Z1951⟩,⟨(R u121 Z2963 121),Z7513,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4183 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4320,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z5157 u20 20) u84 84) u109 109),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1986 7),Z6040,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z3069 u127 127),(R (R Z7623 u44 44) u108 108),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z298,(R (R (R Z4753 u20 20) u76 76) u84 84),Z298,Z298⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5310 u120 120),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2313,Z6408,Z2313,Z2313⟩,Z3425⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z4927,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5559 u93 93) u109 109),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u114 Z2592 114),Z6764,(R u114 Z2592 114),(R u114 Z2592 114)⟩,Z3677⟩,⟨⟨Z782,(R (R Z5064 u20 20) u84 84),Z782,Z782⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z5761 u109 109),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u63 Z2827 63),(R Z7228 u28 28),(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R (R (R Z3980 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4411 u93 93) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1108,(R (R (R Z5184 u20 20) u84 84) u120 120),Z1108,Z1108⟩,⟨Z2031,Z6184,Z2031,Z2031⟩,⟨(R u126 Z3195 126),(R (R Z7683 u44 44) u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4780 u76 76) u117 117),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1364 u28 28),Z5443,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2368 62),Z6484,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3471⟩,⟨⟨Z625,(R Z4972 u93 93),Z625,Z625⟩,⟨Z1649,(R Z5625 u109 109),Z1649,Z1649⟩,⟨(R Z2634 u35 35),(R (R Z6870 u44 44) u108 108),(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3756⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1863,Z5809,Z1863,Z1863⟩,⟨Z2885,(R (R Z7289 u44 44) u108 108),Z2885,Z2885⟩,(R Z4112 u120 120)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4539 u117 117),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1145 7),(R Z5233 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2081 u120 120),Z6248,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3306 126),(R Z7735 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4854 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u90 Z1433 90),Z5479,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2423,(R Z6557 u28 28),Z2423,Z2423⟩,Z3527⟩,⟨⟨(R u74 Z683 74),Z5003,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R u65 Z1695 65),Z5678,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2672,(R (R Z6928 u44 44) u108 108),Z2672,Z2672⟩,Z3826⟩,⟨⟨(R (R Z887 u20 20) u50 50),(R (R Z5117 u20 20) u84 84),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5863 u117 117) u120 120),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z2945 57),(R (R (R Z7449 u28 28) u44 44) u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4153 u20 20) u84 84)⟩⟩,⟨⟨⟨Z247,(R (R Z4640 u109 109) u120 120),Z247,Z247⟩,⟨Z1186,Z5266,Z1186,Z1186⟩,⟨(R (R Z2162 u10 10) u44 44),Z6320,(R (R Z2162 u10 10) u44 44),(R (R Z2162 u10 10) u44 44)⟩,⟨Z3351,(R (R Z7787 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R (R (R Z4907 u20 20) u84 84) u93 93),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨(R u62 Z1510 62),(R Z5516 u93 93),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2495,Z6668,Z2495,Z2495⟩,Z3595⟩,⟨⟨(R u71 Z739 71),(R Z5034 u109 109),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u114 Z1754 114),(R (R Z5728 u109 109) u117 117),(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨(R Z2741 u61 61),Z6990,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3873⟩,⟨⟨Z954,(R (R Z5136 u20 20) u84 84),Z954,Z954⟩,⟨Z1956,Z5964,Z1956,Z1956⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R (R Z7527 u28 28) u44 44) u108 108),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4199 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4227,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z968 u67 67) u84 84),(R (R Z5143 u20 20) u84 84),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1965,Z5984,Z1965,Z1965⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z7561 u44 44) u108 108),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z270,(R Z4664 u120 120),Z270,Z270⟩,⟨Z1206,(R Z5281 u117 117),Z1206,Z1206⟩,⟨(R (R Z2210 u35 35) u44 44),Z6340,(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,⟨Z3373,(R (R Z7813 u44 44) u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R (R (R Z4913 u20 20) u84 84) u109 109),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨Z1554,(R (R Z5529 u93 93) u120 120),Z1554,Z1554⟩,⟨Z2504,Z6688,Z2504,Z2504⟩,Z3615⟩,⟨⟨(R u71 Z748 71),(R Z5048 u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u99 Z1793 99),(R Z5743 u117 117),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R u62 Z2774 62),(R Z7000 u28 28),(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4356 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1079,(R (R Z5163 u20 20) u84 84),Z1079,Z1079⟩,⟨(R u71 Z2007 71),Z6060,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3106,Z7641,Z3106,Z3106⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4758 u20 20) u76 76) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u90 Z1316 90),(R Z5422 u93 93),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2321 u61 61),(R (R Z6436 u44 44) u108 108),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3439⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),Z4955,(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,⟨Z1608,(R (R (R Z5581 u93 93) u117 117) u120 120),Z1608,Z1608⟩,⟨(R u114 Z2602 114),(R (R Z6814 u44 44) u108 108),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3712⟩,⟨⟨Z799,(R (R (R Z5070 u20 20) u84 84) u120 120),Z799,Z799⟩,⟨Z1837,(R Z5771 u120 120),Z1837,Z1837⟩,⟨(R u63 Z2833 63),(R Z7256 u28 28),(R u63 Z2833 63),(R u63 Z2833 63)⟩,(R (R Z4051 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4440 u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1124 u94 94),Z5212,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2044,Z6209,Z2044,Z2044⟩,⟨(R u126 Z3207 126),(R Z7696 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4811 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1376,Z5454,Z1376,Z1376⟩,⟨(R u126 Z2394 126),Z6500,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3495⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z4979,(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R Z1654 u94 94),Z5653,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2646,Z6901,Z2646,Z2646⟩,Z3764⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5104 u20 20) u84 84) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1876,(R (R Z5819 u109 109) u117 117),Z1876,Z1876⟩,⟨(R Z2899 u64 64),(R (R Z7339 u44 44) u108 108),(R Z2899 u64 64),(R Z2899 u64 64)⟩,(R (R Z4131 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z4572,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u71 Z1161 71),Z5242,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2095 57),Z6272,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3322,(R (R (R Z7744 u28 28) u44 44) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z370 71),(R Z4866 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1458,(R Z5499 u117 117),Z1458,Z1458⟩,⟨(R (R Z2451 u109 109) u127 127),Z6584,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3547⟩,⟨⟨(R u7 Z707 7),Z5010,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1704 65),(R Z5699 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2700,(R (R Z6955 u44 44) u108 108),Z2700,Z2700⟩,Z3833⟩,⟨⟨(R u114 (R u90 Z899 90) 114),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u114 (R u90 Z899 90) 114),(R u114 (R u90 Z899 90) 114)⟩,⟨Z1928,Z5878,Z1928,Z1928⟩,⟨(R u121 Z2956 121),Z7482,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4164 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4243 u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1032,(R (R Z5148 u20 20) u84 84),Z1032,Z1032⟩,⟨Z1972,Z6008,Z1972,Z1972⟩,⟨(R u57 Z3034 57),(R Z7568 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z290,(R (R (R Z4733 u20 20) u76 76) u84 84),Z290,Z290⟩,⟨(R Z1229 u84 84),(R Z5295 u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u99 Z2230 99),Z6360,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3382,(R (R Z7845 u44 44) u108 108),Z3382,Z3382⟩⟩,⟨⟨Z512,(R (R (R Z4918 u20 20) u84 84) u120 120),Z512,Z512⟩,⟨Z1559,(R Z5542 u93 93),Z1559,Z1559⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6704,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3619⟩,⟨⟨Z758,(R Z5054 u120 120),Z758,Z758⟩,⟨(R u99 Z1803 99),(R Z5748 u117 117),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R u62 Z2787 62),(R (R Z7027 u44 44) u108 108),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3882⟩⟩,⟨⟨⟨Z35,(R Z4372 u93 93),Z35,Z35⟩,⟨Z1088,(R (R (R (R Z5169 u20 20) u84 84) u109 109) u120 120),Z1088,Z1088⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6084,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7651 u28 28),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5429 u93 93),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u62 Z2356 62),Z6452,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3451⟩,⟨⟨Z606,(R Z4962 u117 117),Z606,Z606⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5600 u109 109),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R (R u114 Z2610 114) u122 122),(R (R Z6835 u44 44) u108 108),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,Z3722⟩,⟨⟨(R Z806 u76 76),(R (R Z5090 u20 20) u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u99 Z1848 99),(R Z5784 u117 117),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7267,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,Z4071⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4459 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1129,(R Z5224 u93 93),Z1129,Z1129⟩,⟨Z2061,(R (R Z6220 u44 44) u108 108),Z2061,Z2061⟩,⟨(R u63 Z3230 63),(R (R Z7708 u44 44) u108 108),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4824 u76 76) u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1390,(R Z5461 u120 120),Z1390,Z1390⟩,⟨(R u63 Z2404 63),(R (R Z6520 u44 44) u108 108),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3503⟩,⟨⟨Z656,(R Z4987 u117 117),Z656,Z656⟩,⟨Z1659,(R Z5659 u117 117),Z1659,Z1659⟩,⟨(R u99 Z2655 99),Z6912,(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3801⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5108 u20 20) u84 84) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1893,(R (R Z5829 u109 109) u120 120),Z1893,Z1893⟩,⟨(R u57 Z2933 57),Z7364,(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R (R Z4139 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4595,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1169 71),Z5247,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2123 121),Z6292,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3326,(R Z7761 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R (R Z4879 u76 76) u109 109) u117 117),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R Z1469 u61 61),(R Z5504 u117 117),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2456,Z6600,Z2456,Z2456⟩,Z3574⟩,⟨⟨(R u7 Z719 7),(R Z5017 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1740,Z5710,Z1740,Z1740⟩,⟨Z2723,Z6976,Z2723,Z2723⟩,Z3860⟩,⟨⟨(R u114 (R u90 Z910 90) 114),(R (R Z5128 u20 20) u84 84),(R u114 (R u90 Z910 90) 114),(R u114 (R u90 Z910 90) 114)⟩,⟨Z1948,Z5906,Z1948,Z1948⟩,⟨(R u121 Z2960 121),Z7503,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R (R Z4175 u20 20) u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4315 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1049,(R (R (R Z5153 u20 20) u84 84) u117 117),Z1049,Z1049⟩,⟨Z1976,Z6024,Z1976,Z1976⟩,⟨(R u121 Z3058 121),(R Z7596 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z295,(R (R Z4747 u76 76) u117 117),Z295,Z295⟩,⟨(R (R Z1233 u84 84) u120 120),Z5305,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2304,Z6392,Z2304,Z2304⟩,⟨Z3388,(R (R Z7851 u44 44) u108 108),Z3388,Z3388⟩⟩,⟨⟨Z519,Z4924,Z519,Z519⟩,⟨Z1574,(R (R Z5548 u93 93) u120 120),Z1574,Z1574⟩,⟨(R u121 Z2548 121),Z6748,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3666⟩,⟨⟨Z777,(R (R Z5061 u20 20) u84 84),Z777,Z777⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5757 u117 117),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u126 Z2818 126),Z7185,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4405 u93 93) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1101,(R (R (R Z5175 u20 20) u84 84) u120 120),Z1101,Z1101⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6172,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u62 Z3192 62),(R (R Z7674 u44 44) u108 108),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4769 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1358,(R Z5435 u109 109),Z1358,Z1358⟩,⟨(R u62 Z2364 62),Z6472,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3458⟩,⟨⟨Z620,(R Z4969 u93 93),Z620,Z620⟩,⟨Z1639,(R Z5613 u117 117),Z1639,Z1639⟩,⟨Z2620,(R Z6846 u28 28),Z2620,Z2620⟩,Z3739⟩,⟨⟨(R Z810 u76 76),(R (R (R Z5094 u20 20) u84 84) u109 109),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1856,(R Z5799 u120 120),Z1856,Z1856⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z7283 u44 44) u108 108),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4095⟩⟩,⟨⟨⟨Z141,(R Z4523 u109 109),Z141,Z141⟩,⟨(R u7 Z1139 7),(R Z5230 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2078,Z6236,Z2078,Z2078⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7729 u44 44) u108 108),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4846 u76 76) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u90 Z1421 90),(R Z5470 u120 120),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u63 Z2415 63),(R Z6552 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3521⟩,⟨⟨(R Z678 u10 10),Z4995,(R Z678 u10 10),(R Z678 u10 10)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5665,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2661,Z6921,Z2661,Z2661⟩,Z3808⟩,⟨⟨Z859,(R (R (R Z5113 u20 20) u84 84) u93 93),Z859,Z859⟩,⟨(R Z1919 u109 109),(R (R Z5835 u109 109) u120 120),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2939 57),Z7439,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4148 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4635 u109 109) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5260 u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2157 u44 44),Z6308,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3337,(R (R (R Z7765 u28 28) u44 44) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4901 u76 76) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1473 u61 61),(R Z5511 u93 93),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2477 u44 44) u64 64),Z6656,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3591⟩,⟨⟨(R u7 Z725 7),(R Z5029 u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1749,Z5723,Z1749,Z1749⟩,⟨Z2735,Z6983,Z2735,Z2735⟩,Z3864⟩,⟨⟨(R Z941 u20 20),(R (R Z5133 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1953,Z5942,Z1953,Z1953⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R Z7518 u44 44) u108 108),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R (R Z4184 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4328,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5158 u20 20) u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1987 7),Z6044,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3071,(R (R Z7628 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5418 u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2316 u61 61),(R Z6412 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3427⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R Z4929 u109 109),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R (R Z5562 u93 93) u109 109) u117 117),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u114 Z2593 114),(R (R Z6775 u44 44) u108 108),(R u114 Z2593 114),(R u114 Z2593 114)⟩,Z3689⟩,⟨⟨Z783,(R (R (R Z5065 u20 20) u84 84) u109 109),Z783,Z783⟩,⟨Z1818,(R (R Z5764 u109 109) u117 117),Z1818,Z1818⟩,⟨Z2828,Z7239,Z2828,Z2828⟩,(R Z3983 u76 76)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4416 u93 93),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1112,(R (R Z5185 u20 20) u84 84),Z1112,Z1112⟩,⟨Z2035,Z6188,Z2035,Z2035⟩,⟨(R u126 Z3197 126),(R (R Z7684 u44 44) u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z334,(R Z4782 u76 76),Z334,Z334⟩,⟨Z1372,Z5444,Z1372,Z1372⟩,⟨(R u126 Z2386 126),Z6488,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3472⟩,⟨⟨(R Z646 u93 93),(R Z4974 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1650,(R (R Z5629 u109 109) u120 120),Z1650,Z1650⟩,⟨Z2635,(R (R Z6874 u44 44) u108 108),Z2635,Z2635⟩,Z3759⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5099 u20 20) u84 84) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1870 u108 108),(R (R Z5811 u117 117) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2888,Z7292,Z2888,Z2888⟩,Z4116⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4540 u117 117),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1146 7),Z5235,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2082 u120 120),Z6252,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3318,(R (R (R Z7737 u28 28) u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4856 u76 76) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5481 u109 109),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2434,(R Z6560 u28 28),Z2434,Z2434⟩,Z3528⟩,⟨⟨(R u74 Z689 74),(R Z5004 u109 109),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z5684 u109 109) u120 120),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2674,Z6929,Z2674,Z2674⟩,Z3827⟩,⟨⟨(R (R (R Z888 u20 20) u26 26) u50 50),(R (R Z5118 u20 20) u84 84),(R (R (R Z888 u20 20) u26 26) u50 50),(R (R (R Z888 u20 20) u26 26) u50 50)⟩,⟨Z1924,(R Z5864 u117 117),Z1924,Z1924⟩,⟨(R u57 Z2947 57),(R Z7452 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4156 u20 20) u84 84)⟩⟩,⟨⟨⟨Z259,(R Z4644 u109 109),Z259,Z259⟩,⟨Z1197,Z5272,Z1197,Z1197⟩,⟨(R u74 Z2171 74),Z6328,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3352,(R (R Z7792 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u74 Z473 74),(R (R Z4908 u20 20) u84 84),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R u62 Z1515 62),(R (R Z5517 u93 93) u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2500,Z6672,Z2500,Z2500⟩,Z3596⟩,⟨⟨(R u71 Z740 71),(R Z5038 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u114 Z1755 114),(R (R Z5729 u109 109) u120 120),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R Z2743 u61 61),(R Z6993 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3874⟩,⟨⟨Z958,(R (R Z5138 u20 20) u84 84),Z958,Z958⟩,⟨Z1957,Z5968,Z1957,Z1957⟩,⟨(R u57 Z3020 57),(R Z7530 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4203⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4236,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z969 u67 67),(R (R (R Z5144 u20 20) u84 84) u117 117),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1966,Z5988,Z1966,Z1966⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7562 u44 44) u108 108),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z271,(R (R Z4711 u117 117) u120 120),Z271,Z271⟩,⟨(R Z1207 u20 20),Z5283,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2212 u44 44),Z6348,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3375,(R (R Z7838 u44 44) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R (R Z4914 u20 20) u84 84),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨Z1555,(R Z5533 u93 93),Z1555,Z1555⟩,⟨(R Z2505 u108 108),(R (R Z6692 u44 44) u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3616⟩,⟨⟨(R u71 Z749 71),Z5049,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u99 Z1794 99),(R Z5744 u120 120),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u62 Z2780 62),Z7003,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4359 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1080,(R (R (R Z5165 u20 20) u84 84) u109 109),Z1080,Z1080⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z6064 u28 28),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨Z3115,(R Z7644 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4759 u20 20) u76 76) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u90 (R u74 Z1317 74) 90),(R (R Z5423 u93 93) u109 109),(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨Z2348,Z6440,Z2348,Z2348⟩,Z3443⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4956,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1614,(R (R Z5582 u93 93) u117 117),Z1614,Z1614⟩,⟨(R u114 Z2605 114),(R Z6819 u28 28),(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3713⟩,⟨⟨Z800,(R (R Z5071 u20 20) u84 84),Z800,Z800⟩,⟨(R (R Z1839 u35 35) u44 44),(R Z5779 u117 117),(R (R Z1839 u35 35) u44 44),(R (R Z1839 u35 35) u44 44)⟩,⟨(R u63 Z2836 63),(R (R Z7261 u44 44) u108 108),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R (R Z4052 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4443,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1126 u94 94),Z5220,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2047,Z6212,Z2047,Z2047⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7699,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4815 u76 76) u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1384,(R Z5456 u109 109),Z1384,Z1384⟩,⟨Z2401,Z6504,Z2401,Z2401⟩,Z3498⟩,⟨⟨Z652,Z4980,Z652,Z652⟩,⟨(R Z1655 u94 94),Z5654,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u99 Z2647 99),(R Z6907 u28 28),(R u99 Z2647 99),(R u99 Z2647 99)⟩,Z3786⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5105 u20 20) u84 84) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1879,(R (R Z5820 u109 109) u120 120),Z1879,Z1879⟩,⟨(R Z2900 u64 64),(R Z7343 u28 28),(R Z2900 u64 64),(R Z2900 u64 64)⟩,(R (R Z4132 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R Z4575 u117 117),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u71 Z1163 71),(R Z5243 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2112 121),Z6276,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3323,(R Z7746 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z387,(R (R Z4868 u76 76) u109 109),Z387,Z387⟩,⟨Z1459,(R Z5500 u120 120),Z1459,Z1459⟩,⟨(R Z2452 u127 127),(R (R Z6588 u44 44) u108 108),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3548⟩,⟨⟨(R u7 Z710 7),Z5012,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1712,(R (R Z5702 u117 117) u120 120),Z1712,Z1712⟩,⟨(R u114 Z2706 114),Z6957,(R u114 Z2706 114),(R u114 Z2706 114)⟩,Z3854⟩,⟨⟨(R u90 Z907 90),(R (R (R Z5124 u20 20) u84 84) u120 120),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1931,Z5886,Z1931,Z1931⟩,⟨(R u121 Z2957 121),(R (R Z7484 u44 44) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4171 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4244 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1044,(R (R (R Z5149 u20 20) u84 84) u109 109),Z1044,Z1044⟩,⟨Z1973,Z6012,Z1973,Z1973⟩,⟨(R u121 Z3046 121),(R (R Z7584 u44 44) u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z292,(R Z4736 u76 76),Z292,Z292⟩,⟨(R (R Z1230 u84 84) u120 120),Z5296,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u99 Z2233 99),(R Z6364 u28 28),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3384,Z7846,Z3384,Z3384⟩⟩,⟨⟨Z514,(R (R Z4919 u20 20) u84 84),Z514,Z514⟩,⟨(R u63 Z1560 63),(R (R Z5543 u93 93) u109 109),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6705,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3620⟩,⟨⟨Z770,(R (R Z5058 u20 20) u84 84),Z770,Z770⟩,⟨(R u99 Z1805 99),(R Z5750 u120 120),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u62 Z2792 62),(R (R Z7032 u44 44) u108 108),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4380 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1089,(R (R (R Z5170 u20 20) u84 84) u109 109),Z1089,Z1089⟩,⟨(R u71 Z2018 71),(R (R Z6088 u44 44) u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3121 u108 108) u122 122),Z7654,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1341,Z5431,Z1341,Z1341⟩,⟨(R u62 Z2358 62),(R Z6453 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3452⟩,⟨⟨Z609,Z4964,Z609,Z609⟩,⟨(R (R Z1632 u28 28) u64 64),Z5601,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R (R u114 Z2611 114) u122 122),(R Z6840 u28 28),(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,Z3733⟩,⟨⟨(R Z807 u76 76),(R (R Z5091 u20 20) u84 84),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u99 Z1850 99),(R Z5786 u120 120),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z7268 u44 44) u108 108),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,Z4083⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4460 u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5225 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2067,Z6224,Z2067,Z2067⟩,⟨(R u63 Z3231 63),(R (R Z7723 u44 44) u108 108),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4838 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1391,Z5462,Z1391,Z1391⟩,⟨Z2405,Z6524,Z2405,Z2405⟩,Z3505⟩,⟨⟨(R Z675 u10 10),Z4991,(R Z675 u10 10),(R Z675 u10 10)⟩,⟨(R u1 Z1666 1),(R Z5660 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u99 Z2656 99),(R (R Z6913 u44 44) u108 108),(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3803⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5110 u20 20) u84 84) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1894,(R Z5830 u109 109),Z1894,Z1894⟩,⟨(R u57 Z2935 57),Z7367,(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R (R Z4140 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4607 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5254 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2125 121),Z6296,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3331,(R Z7762 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R Z4886 u76 76) u120 120),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R Z1470 u61 61),(R Z5506 u120 120),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2458,Z6608,Z2458,Z2458⟩,Z3575⟩,⟨⟨(R u7 Z720 7),(R Z5018 u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u114 Z1741 114),(R Z5713 u117 117),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨Z2729,(R (R Z6978 u44 44) u108 108),Z2729,Z2729⟩,Z3861⟩,⟨⟨Z917,(R (R Z5129 u20 20) u84 84),Z917,Z917⟩,⟨Z1949,Z5910,Z1949,Z1949⟩,⟨(R u121 Z2961 121),(R (R Z7508 u44 44) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R (R Z4176 u20 20) u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4316 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1050,(R (R (R Z5154 u20 20) u84 84) u120 120),Z1050,Z1050⟩,⟨Z1977,Z6028,Z1977,Z1977⟩,⟨(R u121 Z3059 121),(R (R Z7601 u44 44) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z296,(R Z4749 u76 76),Z296,Z296⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5307 u117 117) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2306,Z6400,Z2306,Z2306⟩,Z3422⟩,⟨⟨Z535,Z4925,Z535,Z535⟩,⟨(R Z1600 u93 93),(R Z5549 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u114 Z2589 114),Z6749,(R u114 Z2589 114),(R u114 Z2589 114)⟩,Z3671⟩,⟨⟨Z779,(R (R Z5062 u20 20) u84 84),Z779,Z779⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5758 u120 120),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2825,(R Z7205 u28 28),Z2825,Z2825⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4407 u93 93) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1103,(R (R Z5176 u20 20) u84 84),Z1103,Z1103⟩,⟨(R u71 Z2023 71),Z6176,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z3193 62),(R (R Z7678 u44 44) u108 108),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4773 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1360,(R Z5439 u117 117),Z1360,Z1360⟩,⟨(R u62 Z2365 62),Z6476,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3469⟩,⟨⟨Z621,(R Z4970 u93 93),Z621,Z621⟩,⟨Z1640,(R Z5614 u120 120),Z1640,Z1640⟩,⟨Z2626,(R (R Z6852 u44 44) u108 108),Z2626,Z2626⟩,Z3741⟩,⟨⟨Z811,(R (R Z5095 u20 20) u84 84),Z811,Z811⟩,⟨Z1857,Z5800,Z1857,Z1857⟩,⟨Z2882,(R (R Z7287 u44 44) u108 108),Z2882,Z2882⟩,(R Z4107 u117 117)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4524 u109 109),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1141 7),(R (R Z5231 u93 93) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2079 u120 120),Z6240,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3302 126),Z7730,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4847 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u90 Z1424 90),Z5471,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u63 Z2417 63),(R (R (R Z6553 u28 28) u44 44) u108 108),(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3522⟩,⟨⟨(R u74 Z679 74),(R Z4999 u120 120),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R u65 Z1692 65),Z5670,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2666,Z6923,Z2666,Z2666⟩,Z3809⟩,⟨⟨Z864,(R (R Z5115 u20 20) u84 84),Z864,Z864⟩,⟨(R Z1920 u117 117),(R Z5843 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2940 57),(R (R Z7440 u44 44) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4151 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4636 u109 109) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1177,(R Z5264 u117 117),Z1177,Z1177⟩,⟨(R (R Z2159 u10 10) u44 44),(R Z6312 u28 28),(R (R Z2159 u10 10) u44 44),(R (R Z2159 u10 10) u44 44)⟩,⟨Z3339,(R Z7767 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4904 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 Z1504 62),(R (R Z5513 u93 93) u109 109),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R (R Z2480 u44 44) u64 64),(R (R Z6660 u44 44) u108 108),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3593⟩,⟨⟨(R u71 Z733 71),(R (R Z5032 u109 109) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u114 Z1750 114),(R Z5725 u109 109),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2738,Z6987,Z2738,Z2738⟩,Z3866⟩,⟨⟨(R Z942 u20 20),(R (R (R Z5134 u20 20) u84 84) u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1954,Z5950,Z1954,Z1954⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7520,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4195⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4339 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5160 u20 20) u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1992 7),Z6048,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3092 u44 44) u64 64),(R (R Z7629 u44 44) u108 108),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4755 u20 20) u76 76) u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5419 u93 93),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2318 u61 61),Z6416,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3428⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z4933 u117 117),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R Z1604 u127 127),(R (R (R Z5563 u93 93) u109 109) u120 120),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u114 Z2596 114),Z6788,(R u114 Z2596 114),(R u114 Z2596 114)⟩,Z3707⟩,⟨⟨Z788,(R (R Z5066 u20 20) u84 84),Z788,Z788⟩,⟨Z1830,(R (R Z5765 u109 109) u120 120),Z1830,Z1830⟩,⟨Z2829,(R (R Z7244 u44 44) u108 108),Z2829,Z2829⟩,(R (R Z3996 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4431,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1114,(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120),Z1114,Z1114⟩,⟨Z2036,Z6192,Z2036,Z2036⟩,⟨(R u126 Z3198 126),(R Z7688 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4802 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1373,Z5445,Z1373,Z1373⟩,⟨(R u126 Z2388 126),Z6492,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3488⟩,⟨⟨(R Z647 u109 109),(R (R Z4975 u93 93) u117 117),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1651,(R Z5643 u117 117),Z1651,Z1651⟩,⟨(R u99 Z2642 99),(R (R Z6878 u44 44) u108 108),(R u99 Z2642 99),(R u99 Z2642 99)⟩,Z3760⟩,⟨⟨(R u1 Z828 1),(R (R Z5100 u20 20) u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1871,(R Z5812 u117 117),Z1871,Z1871⟩,⟨Z2890,Z7308,Z2890,Z2890⟩,(R (R Z4121 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z4548,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1148 7),Z5236,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,(R Z6256 u28 28),Z2083,Z2083⟩,⟨Z3319,(R Z7738 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z367 71),(R Z4857 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1449,(R Z5483 u109 109),Z1449,Z1449⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z6568 u28 28),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3531⟩,⟨⟨(R u74 Z691 74),Z5005,(R u74 Z691 74),(R u74 Z691 74)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5690 u120 120),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2683,Z6931,Z2683,Z2683⟩,Z3828⟩,⟨⟨(R (R (R Z890 u20 20) u26 26) u50 50),(R (R (R Z5119 u20 20) u84 84) u109 109),(R (R (R Z890 u20 20) u26 26) u50 50),(R (R (R Z890 u20 20) u26 26) u50 50)⟩,⟨Z1925,(R Z5866 u120 120),Z1925,Z1925⟩,⟨(R (R u57 Z2948 57) u61 61),Z7460,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R (R (R Z4159 u20 20) u84 84) u109 109)⟩⟩,⟨⟨⟨Z267,(R Z4659 u117 117),Z267,Z267⟩,⟨Z1198,(R Z5273 u117 117),Z1198,Z1198⟩,⟨(R u74 Z2180 74),Z6332,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3353,(R (R Z7793 u44 44) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R (R Z4909 u20 20) u84 84),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨(R u62 Z1516 62),(R (R Z5518 u93 93) u120 120),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2501 u108 108),(R (R Z6673 u44 44) u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3609⟩,⟨⟨(R u71 Z742 71),(R Z5039 u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u114 Z1757 114),(R Z5730 u109 109),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R Z2744 u61 61),(R Z6995 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3875⟩,⟨⟨Z961,(R (R Z5139 u20 20) u84 84),Z961,Z961⟩,⟨Z1961,Z5972,Z1961,Z1961⟩,⟨(R u57 Z3021 57),(R (R Z7535 u44 44) u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4204⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30264 ok30264)
