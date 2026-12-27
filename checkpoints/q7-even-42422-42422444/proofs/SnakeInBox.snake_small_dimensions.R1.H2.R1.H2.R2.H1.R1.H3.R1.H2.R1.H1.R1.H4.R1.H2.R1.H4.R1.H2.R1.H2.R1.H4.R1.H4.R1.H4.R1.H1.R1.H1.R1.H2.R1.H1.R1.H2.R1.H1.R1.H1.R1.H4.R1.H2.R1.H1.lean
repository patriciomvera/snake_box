import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s36022 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441003) (lf 999913478834339920) (lf 57349)) (node (lf 123708011454621) (lf 117654589980696) (lf 123708011454621) (lf 123708011454621)) (node (lf 8412634141899923931268) (lf 7822320307239519846454) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307497435301) (lf 882806691161735176) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1155211) (lf 12214951990) (lf 1155211) (lf 1155211)) (node (lf 33538393350181) (lf 8412580074508629049372) (lf 33538393350181) (lf 33538393350181)) (node (lf 121510062301381) (lf 1026922977138868282) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129856946281) (lf 936849886958714892) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14027071633) (lf 109958276907019) (lf 14027071633) (lf 14027071633)) (node (lf 34638307581975) (lf 12214730806) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241820755) (lf 109958277152840) (lf 6241820755) (lf 6241820755)) (node (lf 210014103650366) (lf 828759098526138390) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 12550627475) (lf 864785690750451736) (lf 12550627475) (lf 12550627475)) (node (lf 864796144299262110) (lf 16643981414) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1810589) (lf 123152819372128) (lf 1810589) (lf 1810589)) (node (lf 3457325) (lf 8781505950983259668512) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335435) (lf 3375481) (lf 8781695125257353756746) (lf 1335435)) (node (lf 15235080355) (lf 94568469331996) (lf 15235080355) (lf 15235080355)) (node (lf 44535120437257) (lf 954863184077553718) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642341) (lf 6493920523659648335884) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 95118293049477) (lf 1138794) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062946280693907620) (lf 918820093004709916) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6375989323) (lf 8412634137495366893632) (lf 6375989323) (lf 6375989323)) (node (lf 13651122103079349665842) (lf 6493929535256949604372) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 83418980732527781374738436) (lf 1117009265149542484) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1107989974220062870) (lf 117660629778496) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14430134423) (lf 1008918473831350348) (lf 14430134423) (lf 14430134423)) (node (lf 3326217) (lf 8560226081394077073430) (lf 3326217) (lf 3326217))) (node (node (lf 86322065875085) (lf 1008906378532012056) (lf 86322065875085) (lf 86322065875085)) (node (lf 141300197695665) (lf 7822284272944942678060) (lf 141300197695665) (lf 141300197695665)) (node (lf 14967038159) (lf 1071944680097038368) (lf 14967038159) (lf 14967038159)) (node (lf 3309887) (lf 828759099599880230) (lf 3309887) (lf 3309887)))) (node (node (node (lf 9463472261) (lf 3383707) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 7084324429206577840156) (lf 1368103) (lf 1368103)) (node (lf 128106595131529) (lf 7527136375461634375738) (lf 128106595131529) (lf 128106595131529)) (node (lf 13355929156955920744490) (lf 7453160222693544607756) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 647215) (lf 1008900883859898412) (lf 647215) (lf 647215)) (node (lf 11879702695) (lf 1008892085552283676) (lf 11879702695) (lf 11879702695)) (node (lf 53331750395977) (lf 8412724209487914467392) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986798679) (lf 828755799856988180) (lf 7986798679) (lf 7986798679))) (node (node (lf 84023517438318590189256710) (lf 136348770959472) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12752216218) (lf 116561923440716) (lf 12752216218) (lf 12752216218)) (node (lf 6510256201) (lf 963886875604074580) (lf 6510256201) (lf 6510256201)) (node (lf 3211543) (lf 855785094605422618) (lf 3211543) (lf 3211543))) (node (node (lf 4228112411) (lf 1008911876090232856) (lf 4228112411) (lf 4228112411)) (node (lf 1859779) (lf 918828889500385324) (lf 1859779) (lf 1859779)) (node (lf 141302345490641) (lf 5903624711100845686792) (lf 141302345490641) (lf 141302345490641)) (node (lf 3375437) (lf 7231979454286396899370) (lf 3375437) (lf 3375437)))) (node (node (node (lf 79791760533807327459983364) (lf 9329000472) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90068884532267569981440010) (lf 819740900933943324) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 42336231399437) (lf 8412634134196832010298) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307430383788) (lf 828753600296828940) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 3288473613) (lf 100064887128118) (lf 3288473613) (lf 3288473613)) (node (lf 106114751783085) (lf 123156845821996) (lf 106114751783085) (lf 106114751783085)) (node (lf 941365585509941392) (lf 8265096218100487585864) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 140754200363192) (lf 6493974572352735019030) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 2214797335) (lf 11543085080) (lf 2214797335) (lf 2214797335)) (node (lf 34638576148527) (lf 125358687682646) (lf 34638576148527) (lf 34638576148527)) (node (lf 14161633435) (lf 1117009263874408532) (lf 14161633435) (lf 14161633435)) (node (lf 3244321) (lf 8191120068630932701216) (lf 3244321) (lf 3244321))) (node (node (lf 35736342749213) (lf 963882476215304216) (lf 35736342749213) (lf 35736342749213)) (node (lf 125907571876035) (lf 1026915280557473836) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789603) (lf 828750301493461000) (lf 15369789603) (lf 15369789603)) (node (lf 3342687) (lf 8560145030894435418160) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 548869) (lf 3285391) (lf 1071984267011932264) (lf 548869)) (node (lf 1008911880453079196) (lf 123152148201496) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 13893181635) (lf 900819988146356278) (lf 13893181635) (lf 13893181635)) (node (lf 1062975421309026468) (lf 8560145008904202862600) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1155085) (lf 12885426183) (lf 1155085) (lf 1155085)) (node (lf 90673421238057828838834188) (lf 7527172387765978988572) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306155323533) (lf 1116994970223247418) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129454063665) (lf 7674701295563557027852) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1543675923) (lf 112157702848523) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091735) (lf 112162668904506) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762974726246480931749908) (lf 1117002666804592712) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 141303889002688) (lf 855785094336987158) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 18143888236557) (lf 963864884028997656) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356162593) (lf 6863008545114027376684) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832804045) (lf 125351842627684) (lf 14832804045) (lf 14832804045)) (node (lf 3260721) (lf 8560226086891635212320) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1597603) (lf 3473785) (lf 1597603) (lf 1597603)) (node (lf 1315075282931302404) (lf 109961632350236) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 7047094345) (lf 963870382929657910) (lf 7047094345) (lf 7047094345)) (node (lf 13282160193960349040712) (lf 7453151215494289850380) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 6346382602072256233604) (lf 16643981319) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1433647) (lf 8265096193911231774748) (lf 1433647) (lf 1433647)) (node (lf 1712335) (lf 7896161332227578953792) (lf 1712335) (lf 1712335)) (node (lf 16510632146) (lf 8781325800401094754324) (lf 16510632146) (lf 16510632146))) (node (node (lf 14295408787) (lf 123152416636939) (lf 14295408787) (lf 14295408787)) (node (lf 16711688377) (lf 12885770304) (lf 16711688377) (lf 16711688377)) (node (lf 16577650839) (lf 1026932872340865100) (lf 16577650839) (lf 16577650839)) (node (lf 3260685) (lf 7010483408616565243930) (lf 3260685) (lf 3260685))) (node (node (lf 121506572181645) (lf 1116992771199516696) (lf 121506572181645) (lf 121506572181645)) (node (lf 1153027620231119024) (lf 864785693300752428) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6510338141) (lf 104465953628222) (lf 6510338141) (lf 6510338141)) (node (lf 3440961) (lf 936849888703545382) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000375941) (lf 3539327) (lf 10000375941) (lf 10000375941)) (node (lf 10847144912193109417990) (lf 8264916049926136627228) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12175202411205714526218) (lf 864793390150582330) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 7315742821) (lf 828747003226963980) (lf 7315742821) (lf 7315742821))) (node (node (lf 1433745) (lf 94565516541959) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 1026906484464451612) (lf 12819226795) (lf 12819226795)) (node (lf 101553310987325458780586000) (lf 1026926275002662976) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712130743) (lf 855785094202769428) (lf 16712130743) (lf 16712130743))) (node (node (lf 118208171532435) (lf 837755296490422296) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094124077) (lf 13691043916) (lf 4094124077) (lf 4094124077)) (node (lf 5704851481) (lf 1008922871609426004) (lf 5704851481) (lf 5704851481)) (node (lf 3326231) (lf 7453340374375221149722) (lf 3326231) (lf 3326231))) (node (node (lf 6375858207) (lf 105560632983576) (lf 6375858207) (lf 6375858207)) (node (lf 55531042021443) (lf 954857686116761644) (lf 55531042021443) (lf 55531042021443)) (node (lf 141302345375905) (lf 8559955857719852957704) (lf 141302345375905) (lf 141302345375905)) (node (lf 3178833) (lf 8781505956480817807402) (lf 3178833) (lf 3178833)))) (node (node (node (lf 110510650499205) (lf 10470121500) (lf 110510650499205) (lf 110510650499205)) (node (lf 6862972516324592599178) (lf 7527109337371195686940) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51132727140365) (lf 7896161328929044070458) (lf 51132727140365) (lf 51132727140365)) (node (lf 62129856929871) (lf 7010528436916257636364) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 5435957257) (lf 918836583665713163) (lf 5435957257) (lf 5435957257)) (node (lf 97318457409680) (lf 11543642156) (lf 97318457409680) (lf 97318457409680)) (node (lf 1728595) (lf 9150539933640156676168) (lf 1728595) (lf 1728595)) (node (lf 892989) (lf 8560009908611962896406) (lf 892989) (lf 892989))) (node (node (lf 1677893641) (lf 13422362648) (lf 1677893641) (lf 1677893641)) (node (lf 4228309039) (lf 136353804124246) (lf 4228309039) (lf 4228309039)) (node (lf 120960373571738) (lf 1026938370301657174) (lf 120960373571738) (lf 120960373571738)) (node (lf 3162407) (lf 8560081971703559094304) (lf 3162407) (lf 3162407))) (node (node (lf 53330676293661) (lf 112157300195352) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111747322053) (lf 94565517049900) (lf 117111747322053) (lf 117111747322053)) (node (lf 107598678076773038304280644) (lf 8781370829800298774536) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3539297) (lf 8781695110963702595632) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 286739) (lf 3441009) (lf 8191291221909447508030) (lf 286739)) (node (lf 1335331) (lf 125351171489816) (lf 1335331) (lf 1335331)) (node (lf 117661570236610) (lf 8265060179407863906358) (lf 117661570236610) (lf 117661570236610)) (node (lf 108203214782563847118798886) (lf 8560226073697495678984) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 81000833945388945089052676) (lf 13690830855) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 95119232770189) (lf 8412616103305648078876) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707800064226900869260) (lf 8265042170506912530496) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577312604388730732592) (lf 7674755338759085572108) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10403094675) (lf 1026937269984591883) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669463) (lf 125356808634426) (lf 135802102669463) (lf 135802102669463)) (node (lf 120960574963860) (lf 954875278302806092) (lf 120960574963860) (lf 120960574963860)) (node (lf 3482023) (lf 1071957876451164182) (lf 3482023) (lf 3482023))) (node (node (lf 18143888187405) (lf 94565516541976) (lf 18143888187405) (lf 18143888187405)) (node (lf 1441187619047604256) (lf 8264961094718503436332) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6510338135) (lf 136347495776358) (lf 6510338135) (lf 6510338135)) (node (lf 3424567) (lf 7010528450110397169700) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409359877) (lf 3375485) (lf 1409359877) (lf 1409359877)) (node (lf 11611185315) (lf 123155772080156) (lf 11611185315) (lf 11611185315)) (node (lf 14027399365) (lf 1008906379203444790) (lf 14027399365) (lf 14027399365)) (node (lf 15638233288) (lf 8781316788803793485836) (lf 15638233288) (lf 15638233288))) (node (node (lf 7527046286980775231620) (lf 837764092583575559) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449485359) (lf 954848890426392604) (lf 7449485359) (lf 7449485359)) (node (lf 14966972619) (lf 954868681233039424) (lf 14966972619) (lf 14966972619)) (node (lf 2023543) (lf 7453178241490100633620) (lf 2023543) (lf 2023543))) (node (node (lf 14295408773) (lf 1117015862219309152) (lf 14295408773) (lf 14295408773)) (node (lf 34638576050203) (lf 116561655005256) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120885333) (lf 112157703061580) (lf 8120885333) (lf 8120885333)) (node (lf 3244303) (lf 828755800259641370) (lf 3244303) (lf 3244303))) (node (node (lf 990878240020267148) (lf 963872580610506776) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1597507) (lf 7822320301741961707564) (lf 1597507) (lf 1597507)) (node (lf 6510338081) (lf 5460866824533992112136) (lf 6510338081) (lf 6510338081)) (node (lf 3547567) (lf 7231979452087373643814) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 1138712) (lf 13221666949) (lf 13221666949)) (node (lf 11678310562) (lf 774704905331245084) (lf 11678310562) (lf 11678310562)) (node (lf 13893214411) (lf 8265042167208377647162) (lf 13893214411) (lf 13893214411)) (node (lf 7584194637) (lf 6272613637970259607564) (lf 7584194637) (lf 7584194637))) (node (node (lf 1695883) (lf 837769590141796363) (lf 1695883) (lf 1695883)) (node (lf 16040583343) (lf 1116978477548830748) (lf 16040583343) (lf 16040583343)) (node (lf 114912858317001) (lf 105560633327680) (lf 114912858317001) (lf 114912858317001)) (node (lf 1693419988264583272) (lf 8781505944386189901844) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 117658348609682) (lf 954848888546885656) (lf 117658348609682) (lf 117658348609682)) (node (lf 4094009373) (lf 117661971955796) (lf 4094009373) (lf 4094009373)) (node (lf 8120967193) (lf 1026937270118940756) (lf 8120967193) (lf 8120967193)) (node (lf 3277083) (lf 8560226083593100328986) (lf 3277083) (lf 3277083))) (node (node (lf 14966595743) (lf 963880277192015896) (lf 14966595743) (lf 14966595743)) (node (lf 55531042086981) (lf 8412679162496524402732) (lf 55531042086981) (lf 55531042086981)) (node (lf 9445746397716005126304) (lf 828744803935240200) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3342673) (lf 855785096081817648) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13422895236) (lf 963856087935844363) (lf 13422895236) (lf 13422895236)) (node (lf 837765199679471754) (lf 837755299443458076) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 114912724082885) (lf 9150539925943575281722) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449960551) (lf 8560054939110678544396) (lf 7449960551) (lf 7449960551))) (node (node (lf 9731940489) (lf 1116994971498381370) (lf 9731940489) (lf 9731940489)) (node (lf 3959840787) (lf 109963377180726) (lf 3959840787) (lf 3959840787)) (node (lf 14295916739) (lf 963880278936961096) (lf 14295916739) (lf 14295916739)) (node (lf 2105565) (lf 7010501420816051503126) (lf 2105565) (lf 2105565))) (node (node (lf 10404098780955983101962) (lf 15033171992) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115691405471) (lf 15033303136) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510321741) (lf 117655261233238) (lf 6510321741) (lf 6510321741)) (node (lf 3309863) (lf 909828290536620064) (lf 3309863) (lf 3309863))) (node (node (lf 87046200935750735069642768) (lf 1008922871206674456) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 117111478853765) (lf 7822257256844736544822) (lf 117111478853765) (lf 117111478853765)) (node (lf 107598678076773038304034852) (lf 8560027915313891016712) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3457381) (lf 999903583229689918) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1204357) (lf 3391859) (lf 8560199085085080240196) (lf 1204357)) (node (lf 11208532131) (lf 7517028376) (lf 11208532131) (lf 11208532131)) (node (lf 14362984642) (lf 7896161326730020814902) (lf 14362984642) (lf 14362984642)) (node (lf 57731273498697) (lf 5903624713299868942348) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 112709673787525) (lf 15033171975) (lf 112709673787525) (lf 112709673787525)) (node (lf 130304007577765) (lf 7822338307344378200092) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695823) (lf 9150485886046581620800) (lf 1695823) (lf 1695823)) (node (lf 974947) (lf 8781587004781436207116) (lf 974947) (lf 974947))) (node (node (lf 14161240211) (lf 116555346771979) (lf 14161240211) (lf 14161240211)) (node (lf 855785096552431766) (lf 136351925076026) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1761367) (lf 8412679180088710447180) (lf 1761367) (lf 1761367)) (node (lf 3211529) (lf 7453367393773962166294) (lf 3211529) (lf 3211529))) (node (node (lf 85837127663780156267462668) (lf 900819985864507416) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 141300197744825) (lf 8264979109117012951084) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101321423) (lf 765696606900404250) (lf 15101321423) (lf 15101321423)) (node (lf 3440955) (lf 7231979450987862016036) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483134469) (lf 3473789) (lf 2483134469) (lf 2483134469)) (node (lf 15369347237) (lf 10469900316) (lf 15369347237) (lf 15369347237)) (node (lf 14027399305) (lf 1026920777712959542) (lf 14027399305) (lf 14027399305)) (node (lf 61030076604459) (lf 6493929530858903093260) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 253963) (lf 954857688331354156) (lf 253963) (lf 253963)) (node (lf 4228243495) (lf 963856089278496796) (lf 4228243495) (lf 4228243495)) (node (lf 16040845519) (lf 8412679173491640680512) (lf 16040845519) (lf 16040845519)) (node (lf 8121147447) (lf 8560009907512451268628) (lf 8121147447) (lf 8121147447))) (node (node (lf 47832447000599) (lf 125353654616164) (lf 47832447000599) (lf 47832447000599)) (node (lf 11584825526706189451290) (lf 13422608456) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6510272537) (lf 1117004865827897420) (lf 6510272537) (lf 6510272537)) (node (lf 3195157) (lf 7674611231267590848538) (lf 3195157) (lf 3195157))) (node (node (lf 2214846487) (lf 1116994970222805016) (lf 2214846487) (lf 2214846487)) (node (lf 14161584323) (lf 900814490990870572) (lf 14161584323) (lf 14161584323)) (node (lf 6510223393) (lf 6493884492663606050824) (lf 6510223393) (lf 6510223393)) (node (lf 3162443) (lf 855785095679164458) (lf 3162443) (lf 3162443)))) (node (node (node (lf 188423) (lf 116557561364504) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 7822239228152575868956) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 900822187572265018) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 8560009903114404757516) (lf 7315497005) (lf 7315497005))) (node (node (lf 927837191354318986) (lf 963870381587218443) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 62126769446929) (lf 109962706092076) (lf 62126769446929) (lf 62126769446929)) (node (lf 114912724066449) (lf 8265060189303468556360) (lf 114912724066449) (lf 114912724066449)) (node (lf 141303956185273) (lf 8560226080294565445652) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 18143619768341) (lf 85768752300056) (lf 18143619768341) (lf 18143619768341)) (node (lf 4362592315) (lf 14227947604) (lf 4362592315) (lf 4362592315)) (node (lf 14967087259) (lf 116555749572692) (lf 14967087259) (lf 14967087259)) (node (lf 3490077) (lf 828753601639006240) (lf 3490077) (lf 3490077))) (node (node (lf 12819095703) (lf 109958276907032) (lf 12819095703) (lf 12819095703)) (node (lf 97926681115941660810297348) (lf 1008900882047959084) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6913040483) (lf 8781325793804024987656) (lf 6913040483) (lf 6913040483)) (node (lf 3342681) (lf 1071957878195994672) (lf 3342681) (lf 3342681)))) (node (node (node (lf 106507) (lf 85769423388683) (lf 106507) (lf 106507)) (node (lf 26941055131661) (lf 7527136358968959959068) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793849541) (lf 9150548933142830039098) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040706222) (lf 8781442889593360089100) (lf 16040706222) (lf 16040706222))) (node (node (lf 10805715081) (lf 1008911876090232843) (lf 10805715081) (lf 10805715081)) (node (lf 12349374612) (lf 123157516910646) (lf 12349374612) (lf 12349374612)) (node (lf 14430134419) (lf 1026930673049174088) (lf 14430134419) (lf 14430134419)) (node (lf 7449862207) (lf 7674593214670058078230) (lf 7449862207) (lf 7449862207))) (node (node (lf 102814874558611) (lf 917528) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911309471) (lf 15301738596) (lf 105015911309471) (lf 105015911309471)) (node (lf 6241755165) (lf 1026943867859796064) (lf 6241755165) (lf 6241755165)) (node (lf 3260715) (lf 7231979448788838760480) (lf 3260715) (lf 3260715))) (node (node (lf 123705863954589) (lf 116555749425176) (lf 123705863954589) (lf 123705863954589)) (node (lf 125907840311429) (lf 7896071254737473241142) (lf 125907840311429) (lf 125907840311429)) (node (lf 125909316706469) (lf 7453250292487068925960) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457383) (lf 936856486981271620) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 90117) (lf 3457387) (lf 1044949475108126800) (lf 90117)) (node (lf 123708011454609) (lf 117654858416152) (lf 123708011454609) (lf 123708011454609)) (node (lf 8412670170696942895236) (lf 7896107283534492270646) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1062977070778040516) (lf 936849886690279432) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 1269899) (lf 12482723847) (lf 1269899) (lf 1269899)) (node (lf 26941055082509) (lf 864776897207730204) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323589) (lf 102261695758394) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856913489) (lf 1044936278015803404) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14027202705) (lf 1008918473160097803) (lf 14027202705) (lf 14027202705)) (node (lf 11437512784544503578662) (lf 136351656640566) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 51132995625029) (lf 109958679806024) (lf 51132995625029) (lf 51132995625029)) (node (lf 17249018081) (lf 7010555464011580047382) (lf 17249018081) (lf 17249018081))) (node (node (lf 6862900449933387776138) (lf 900814488306286616) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 864796144030826654) (lf 917610) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101305045) (lf 1117015860944126048) (lf 15101305045) (lf 15101305045)) (node (lf 3178801) (lf 8560172043696106668064) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597579) (lf 3408249) (lf 8560289163674697580624) (lf 1597579)) (node (lf 15235113123) (lf 100066027552796) (lf 15235113123) (lf 15235113123)) (node (lf 7047028805) (lf 9150539923744552026166) (lf 7047028805) (lf 7047028805)) (node (lf 62129454227529) (lf 828743704692031500) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 112710479093893) (lf 917511) (lf 112710479093893) (lf 112710479093893)) (node (lf 1062946280693907596) (lf 918820093407363100) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449731147) (lf 918839884214009920) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 7010438369321756573716) (lf 2023651) (lf 2023651))) (node (node (lf 10182981044251920580612) (lf 117654858416139) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12953526455) (lf 123158187999296) (lf 12953526455) (lf 12953526455)) (node (lf 16577716439) (lf 1008918474234003532) (lf 16577716439) (lf 16577716439)) (node (lf 3178765) (lf 8781695096670051434518) (lf 3178765) (lf 3178765))) (node (node (lf 121506572230805) (lf 1026920777309929496) (lf 121506572230805) (lf 121506572230805)) (node (lf 141300197695649) (lf 7896071249239915102252) (lf 141300197695649) (lf 141300197695649)) (node (lf 14967038111) (lf 101166479220778) (lf 14967038111) (lf 14967038111)) (node (lf 3350935) (lf 855785095410728998) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3408255) (lf 10000343173) (lf 10000343173)) (node (lf 56628540203047) (lf 7379472334386467536924) (lf 56628540203047) (lf 56628540203047)) (node (lf 128107132035209) (lf 7822284280641524072506) (lf 128107132035209) (lf 128107132035209)) (node (lf 13355938164155175485482) (lf 7674521151578461880332) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 81605370723245044590002182) (lf 94567328956460) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 9150593952646429409308) (lf 12819243183) (lf 12819243183)) (node (lf 62127843418185) (lf 1008911876493148224) (lf 62127843418185) (lf 62127843418185)) (node (lf 7986798647) (lf 7453250299084138692628) (lf 7986798647) (lf 7986798647))) (node (node (lf 84023517546404981246148614) (lf 10469212184) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 104466155389082) (lf 117661435084876) (lf 104466155389082) (lf 104466155389082)) (node (lf 8120967253) (lf 963886876006727764) (lf 8120967253) (lf 8120967253)) (node (lf 3227927) (lf 909828290133966874) (lf 3227927) (lf 3227927))) (node (node (lf 6375596059) (lf 1026926274868150296) (lf 6375596059) (lf 6375596059)) (node (lf 14161633475) (lf 9150503889449974857772) (lf 14161633475) (lf 14161633475)) (node (lf 123710025113761) (lf 6493920521460625080328) (lf 123710025113761) (lf 123710025113761)) (node (lf 3391821) (lf 7453340383171314171946) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9740205138888510980100) (lf 7516389387) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 102816082665643) (lf 9150404801462079504412) (lf 102816082665643) (lf 102816082665643)) (node (lf 51132727140421) (lf 918836585410691130) (lf 51132727140421) (lf 51132727140421)) (node (lf 1957999) (lf 7453232280287582666764) (lf 1957999) (lf 1957999))) (node (node (lf 5435957261) (lf 100063074762763) (lf 5435957261) (lf 5435957261)) (node (lf 106114751766673) (lf 125355869110316) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008921229322190992) (lf 8412670170690432434248) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 958557) (lf 828750302432985110) (lf 958557) (lf 958557))) (node (node (lf 1677910025) (lf 12214255640) (lf 1677910025) (lf 1677910025)) (node (lf 34638576148511) (lf 14362132566) (lf 34638576148511) (lf 34638576148511)) (node (lf 122060556353738) (lf 8412724221582542372950) (lf 122060556353738) (lf 122060556353738)) (node (lf 3277089) (lf 828759099197227040) (lf 3277089) (lf 3277089))) (node (node (lf 35736342749209) (lf 1008918473160097816) (lf 35736342749209) (lf 35736342749209)) (node (lf 117111747289283) (lf 9150611975841031946284) (lf 117111747289283) (lf 117111747289283)) (node (lf 125359560868002) (lf 7010483398720960593928) (lf 125359560868002) (lf 125359560868002)) (node (lf 3408225) (lf 8781505959779352690736) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 155659) (lf 3342703) (lf 8560172060188781084734) (lf 155659)) (node (lf 8265006124671624773776) (lf 123152416636952) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14430052547) (lf 900819988549009462) (lf 14430052547) (lf 14430052547)) (node (lf 1062977070777794724) (lf 8781505937789120135176) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 24740957921293) (lf 12885426187) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318390292645) (lf 7822320292945868685340) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886822541) (lf 7527172407557188288576) (lf 130305886822541) (lf 130305886822541)) (node (lf 13577312605488510992464) (lf 8560145011103226118156) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1812111379) (lf 1117004867103031372) (lf 1812111379) (lf 1812111379)) (node (lf 135802505339063) (lf 116560715481146) (lf 135802505339063) (lf 135802505339063)) (node (lf 117112149942421) (lf 1117002666804641864) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195139) (lf 936849887629803542) (lf 3195139) (lf 3195139))) (node (node (lf 33537319477275) (lf 1008900880973791256) (lf 33537319477275) (lf 33537319477275)) (node (lf 35738221944865) (lf 7084369473998944649260) (lf 35738221944865) (lf 35738221944865)) (node (lf 14832803997) (lf 1117018059967381604) (lf 14832803997) (lf 14832803997)) (node (lf 3309873) (lf 8781587015776552484896) (lf 3309873) (lf 3309873)))) (node (node (node (lf 873787397950750852) (lf 3539321) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 10773348923200854310916) (lf 112160655638556) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5436416009) (lf 9150548930943806783542) (lf 5436416009) (lf 5436416009)) (node (lf 13282196226605860044872) (lf 7674512144379207122956) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 7526974222789667537028) (lf 16643981323) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288719403) (lf 8412670146501176623132) (lf 3288719403) (lf 3288719403)) (node (lf 14966989007) (lf 8265096213702441074752) (lf 14966989007) (lf 14966989007)) (node (lf 991349) (lf 6125012668180596998164) (lf 991349) (lf 991349))) (node (node (lf 10537312389) (lf 123154631311456) (lf 10537312389) (lf 10537312389)) (node (lf 136352328261814) (lf 12885819456) (lf 136352328261814) (lf 136352328261814)) (node (lf 1108007568553951382) (lf 1026932872743518284) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3326221) (lf 8560009910810986151962) (lf 3326221) (lf 3326221))) (node (node (lf 720662262378037388) (lf 864793387331960856) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1153027620231119008) (lf 864785693569187884) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 53332690051153) (lf 122058139672670) (lf 53332690051153) (lf 53332690051153)) (node (lf 3473729) (lf 999900283486847014) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11074117765) (lf 85771235328024) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 8412490002516081475612) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291179273090748661770) (lf 9150449853951027707962) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742797) (lf 7010456379322219577356) (lf 7315742797) (lf 7315742797))) (node (node (lf 1695889) (lf 94565516541963) (lf 1695889) (lf 1695889)) (node (lf 16040452267) (lf 85769021341724) (lf 16040452267) (lf 16040452267)) (node (lf 101553901283135817486237712) (lf 1026926275271098432) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16577650871) (lf 7453340371076686266388) (lf 16577650871) (lf 16577650871))) (node (node (lf 118209782145171) (lf 864776894657298456) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094124061) (lf 13691076684) (lf 4094124061) (lf 4094124061)) (node (lf 8120868889) (lf 1008922871877861460) (lf 8120868889) (lf 8120868889)) (node (lf 3162395) (lf 7674701303260138422298) (lf 3162395) (lf 3162395))) (node (node (lf 10805829787) (lf 1116998268757737496) (lf 10805829787) (lf 10805829787)) (node (lf 46734412161093) (lf 954857686519414828) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214564942032) (lf 8781316786604770230280) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3211601) (lf 7453367404769078444074) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9664798852) (lf 837755296490422283) (lf 9664798852) (lf 9664798852)) (node (lf 783720904639398026) (lf 7822257242551085383708) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 100344827939109294114947084) (lf 8265096210403906191418) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584211047) (lf 7231889365801174908940) (lf 7584211047) (lf 7584211047))) (node (node (lf 3288604689) (lf 918836587893719098) (lf 3288604689) (lf 3288604689)) (node (lf 105564995960976) (lf 136350985551916) (lf 105564995960976) (lf 105564995960976)) (node (lf 5839167571) (lf 8265105225299742343240) (lf 5839167571) (lf 5839167571)) (node (lf 761917) (lf 8781370837496880168982) (lf 761917) (lf 761917))) (node (node (lf 2214797321) (lf 13690830872) (lf 2214797321) (lf 2214797321)) (node (lf 96111964126363120197550110) (lf 125359358771296) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122059885199514) (lf 117654858547286) (lf 122059885199514) (lf 122059885199514)) (node (lf 3211559) (lf 8781442900588476366880) (lf 3211559) (lf 3211559))) (node (node (lf 35736342700049) (lf 112157702848536) (lf 35736342700049) (lf 35736342700049)) (node (lf 125907840344261) (lf 1116987273641803820) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598678076773038304280612) (lf 6272631650169745866760) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375461) (lf 882809992917844030) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 548899) (lf 3457393) (lf 8560226103384309628990) (lf 548899)) (node (lf 2617548835) (lf 125351439925272) (lf 2617548835) (lf 2617548835)) (node (lf 13826064578) (lf 8412634131997808754742) (lf 13826064578) (lf 13826064578)) (node (lf 1908841) (lf 8781695088973470040072) (lf 1908841) (lf 1908841))) (node (node (lf 81000834017446539126980612) (lf 14227767307) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739125925) (lf 900805694495195164) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898132620) (lf 8412616123096857378880) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974965) (lf 8560199054298754662412) (lf 974965) (lf 974965))) (node (node (lf 14161191059) (lf 1026937272601968724) (lf 14161191059) (lf 14161191059)) (node (lf 105015642742935) (lf 12483084346) (lf 105015642742935) (lf 105015642742935)) (node (lf 117112082825364) (lf 954875278705459276) (lf 117112082825364) (lf 117112082825364)) (node (lf 3547567) (lf 7674701301061115166742) (lf 3547567) (lf 3547567))) (node (node (lf 85835946946058649289785356) (lf 1116987273641295896) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1441187618913386528) (lf 7084387488397454164012) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6510338079) (lf 136347495825510) (lf 6510338079) (lf 6510338079)) (node (lf 3522871) (lf 8560054952304818077732) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483101701) (lf 3391869) (lf 2483101701) (lf 2483101701)) (node (lf 125905692565667) (lf 125354795368476) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638012101) (lf 1008906379606097974) (lf 15638012101) (lf 15638012101)) (node (lf 136355080077512) (lf 5682272791614206427148) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 139275) (lf 837764092583575563) (lf 139275) (lf 139275)) (node (lf 3154468903) (lf 9150539909450900865052) (lf 3154468903) (lf 3154468903)) (node (lf 16040714443) (lf 954868681635692608) (lf 16040714443) (lf 16040714443)) (node (lf 991351) (lf 6272613642368306118676) (lf 991351) (lf 991351))) (node (node (lf 954848892909928580) (lf 125351439925259) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11584834534455804051498) (lf 117661166649416) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 5839167513) (lf 1117004865827815500) (lf 5839167513) (lf 5839167513)) (node (lf 3260687) (lf 7010528444612839030810) (lf 3260687) (lf 3260687))) (node (node (lf 990879889489035404) (lf 1008908577555300376) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 5033730115) (lf 7896107278036934131756) (lf 5033730115) (lf 5033730115)) (node (lf 53332689952801) (lf 5682227753418909384712) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195205) (lf 8781695105466144456742) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221798021) (lf 94560952975371) (lf 13221798021) (lf 13221798021)) (node (lf 12215181474) (lf 9150359765465805717532) (lf 12215181474) (lf 12215181474)) (node (lf 13758980291) (lf 8412616119798322495546) (lf 13758980291) (lf 13758980291)) (node (lf 7584194605) (lf 828750301761896460) (lf 7584194605) (lf 7584194605))) (node (node (lf 1433759) (lf 864791188308672523) (lf 1433759) (lf 1433759)) (node (lf 8781505959783715651750) (lf 100067101294636) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709085573325) (lf 1116998268758130752) (lf 123709085573325) (lf 123709085573325)) (node (lf 141303956300009) (lf 7453367392674450538516) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 117659959222418) (lf 963856087935844376) (lf 117659959222418) (lf 117659959222418)) (node (lf 1564735) (lf 123159530176596) (lf 1564735) (lf 1564735)) (node (lf 8120770585) (lf 1026937270790029396) (lf 8120770585) (lf 8120770585)) (node (lf 3375389) (lf 8781587012478017601562) (lf 3375389) (lf 3375389))) (node (node (lf 10671579287) (lf 1008916274136809496) (lf 10671579287) (lf 10671579287)) (node (lf 55531042021381) (lf 9150548925446248644652) (lf 55531042021381) (lf 55531042021381)) (node (lf 1153045214564843680) (lf 7010438362724686807048) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3391829) (lf 936849889374634032) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13422952585) (lf 1008892084880637963) (lf 13422952585) (lf 13422952585)) (node (lf 1417261) (lf 837755299711893532) (lf 1417261) (lf 1417261)) (node (lf 121510062301387) (lf 8265105217603160948794) (lf 121510062301387) (lf 121510062301387)) (node (lf 110620845065368920025317422) (lf 7010555458514021908492) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10805715085) (lf 918839882200645643) (lf 10805715085) (lf 10805715085)) (node (lf 12416491669) (lf 112162400469046) (lf 12416491669) (lf 12416491669)) (node (lf 14295916691) (lf 9150548940839411433544) (lf 14295916691) (lf 14295916691)) (node (lf 1941725) (lf 7674584207470803320854) (lf 1941725) (lf 1941725))) (node (node (lf 10404224882845061103626) (lf 15301640216) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 106115691372719) (lf 136354475212896) (lf 106115691372719) (lf 106115691372719)) (node (lf 6510321693) (lf 1117010363385987158) (lf 6510321693) (lf 6510321693)) (node (lf 3326247) (lf 936849888300892192) (lf 3326247) (lf 3326247))) (node (node (lf 87046201075363972919820304) (lf 1026937269984591896) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125907571875973) (lf 9150422830154240180278) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108474425541) (lf 828753600028393480) (lf 128108474425541) (lf 128108474425541)) (node (lf 3506533) (lf 1044939579503476798) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1335429) (lf 3424627) (lf 8560226106682844512324) (lf 1335429)) (node (lf 11476967587) (lf 136347495743512) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 8265096208204882935862) (lf 1646665) (lf 1646665)) (node (lf 66528037642343) (lf 6051198665889813790732) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 95118293082253) (lf 15301959780) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304007577741) (lf 8265060165114212745244) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465227) (lf 7822338327135587500096) (lf 5436465227) (lf 5436465227)) (node (lf 974931) (lf 8781695091172493295628) (lf 974931) (lf 974931))) (node (node (lf 945840594210685075) (lf 116557561544788) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1107989974287311014) (lf 109964048269376) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 6376054807) (lf 963882477557563468) (lf 6376054807) (lf 6376054807)) (node (lf 3227913) (lf 7674728322658879438870) (lf 3227913) (lf 3227913))) (node (node (lf 85837127663781805736230924) (lf 918834384642424856) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 106115691323553) (lf 837764095536480300) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101321375) (lf 909811794976522266) (lf 15101321375) (lf 15101321375)) (node (lf 3473723) (lf 8560145024297365651492) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630618117) (lf 3506557) (lf 4630618117) (lf 4630618117)) (node (lf 125905692565637) (lf 136349911810076) (lf 125905692565637) (lf 125905692565637)) (node (lf 15638012041) (lf 100062672502838) (lf 15638012041) (lf 15638012041)) (node (lf 13355938164705535475786) (lf 828744804203675660) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 385035) (lf 963864884028997643) (lf 385035) (lf 385035)) (node (lf 7449468967) (lf 9150548916650155622428) (lf 7449468967) (lf 7449468967)) (node (lf 1712209) (lf 963875880487796800) (lf 1712209) (lf 1712209)) (node (lf 974951) (lf 7010501419716539875348) (lf 974951) (lf 974951))) (node (node (lf 30238650327059) (lf 7517061131) (lf 30238650327059) (lf 30238650327059)) (node (lf 11584834533905444192282) (lf 13422641224) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 8120885321) (lf 8265105231896812109908) (lf 8120885321) (lf 8120885321)) (node (lf 3227925) (lf 8191120065332397817882) (lf 3227925) (lf 3227925))) (node (node (lf 4228128799) (lf 900825483422728216) (lf 4228128799) (lf 4228128799)) (node (lf 15235326147) (lf 8265060173910305767468) (lf 15235326147) (lf 15235326147)) (node (lf 12986944728738600452128) (lf 7453115184498247565320) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3195211) (lf 909828291207708714) (lf 3195211) (lf 3195211)))) (node (node (node (lf 319495) (lf 117657073008664) (lf 319495) (lf 319495)) (node (lf 58827831877675) (lf 7896026204447548293148) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921925) (lf 9150485882748046737466) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906676941) (lf 8781370831999322030092) (lf 15906676941) (lf 15906676941))) (node (node (lf 1187857) (lf 963870385144250422) (lf 1187857) (lf 1187857)) (node (lf 11215908654132681342992) (lf 112161729380396) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123709085524113) (lf 918844282260521032) (lf 123709085524113) (lf 123709085524113)) (node (lf 140754200477928) (lf 8781695095570539806740) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 13745439023113) (lf 85769020735512) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356211743) (lf 14227996756) (lf 35738356211743) (lf 35738356211743)) (node (lf 14967005387) (lf 1117009263874326612) (lf 14967005387) (lf 14967005387)) (node (lf 3522845) (lf 7674593220167616217120) (lf 3522845) (lf 3522845))) (node (node (lf 14966579351) (lf 109958679560216) (lf 14966579351) (lf 14966579351)) (node (lf 97926681115943860034904068) (lf 9150593961442522431532) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 7181475939) (lf 6272586614173472079880) (lf 7181475939) (lf 7181475939)) (node (lf 3162463) (lf 7231979457584931782704) (lf 3162463) (lf 3162463)))) (node (node (node (lf 221195) (lf 85771236016156) (lf 221195) (lf 221195)) (node (lf 59926672416811) (lf 7822284264148849655836) (lf 59926672416811) (lf 59926672416811)) (node (lf 130305886871749) (lf 8412724206189379584058) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040706222) (lf 855785093665898508) (lf 16040706222) (lf 16040706222))) (node (node (lf 11879456905) (lf 1026926274868150283) (lf 11879456905) (lf 11879456905)) (node (lf 1343636) (lf 125356540198966) (lf 1343636) (lf 1343636)) (node (lf 1728707) (lf 1026930673317609544) (lf 1728707) (lf 1728707)) (node (lf 210014640652382) (lf 8560036930209727168534) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10537361555) (lf 16643981336) (lf 10537361555) (lf 10537361555)) (node (lf 7084410014100092207262) (lf 136354743648356) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1843421) (lf 9150612004428334268512) (lf 1843421) (lf 1843421)) (node (lf 3309867) (lf 7453340377673756033056) (lf 3309867) (lf 3309867))) (node (node (lf 123708011454623) (lf 1117009263874179096) (lf 123708011454623) (lf 123708011454623)) (node (lf 125908377182341) (lf 8265006136212335362102) (lf 125908377182341) (lf 125908377182341)) (node (lf 130307766132933) (lf 7010555456314998652936) (lf 130307766132933) (lf 130307766132933)) (node (lf 3342697) (lf 1044942878038360132) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 155653) (lf 3506539) (lf 1044957171689521246) (lf 155653)) (node (lf 864779649745649808) (lf 1117010363385823256) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 8412670172895966150788) (lf 8265042165009354391606) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1062977070778040484) (lf 1044936277747367944) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1400971) (lf 12482723851) (lf 1400971) (lf 1400971)) (node (lf 90673421238059478307651620) (lf 864776897476165660) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724033677) (lf 102262098444346) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856913457) (lf 7231979437793722482700) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7674638256168252833928) (lf 112157300195339) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11437512784544503578646) (lf 105565599039546) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6241820741) (lf 1117002666804559944) (lf 6241820741) (lf 6241820741)) (node (lf 17249018049) (lf 7674638250666331865110) (lf 17249018049) (lf 17249018049))) (node (node (lf 1286173) (lf 918828887084204056) (lf 1286173) (lf 1286173)) (node (lf 860289795624386718) (lf 16643981418) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101305037) (lf 1117015860944175200) (lf 15101305037) (lf 15101305037)) (node (lf 3211569) (lf 8781532972581023940640) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335443) (lf 3424633) (lf 8781695136252470034526) (lf 1335443)) (node (lf 1017906985415508131) (lf 102265050841116) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 4899512329) (lf 8265105215404137693238) (lf 4899512329) (lf 4899512329)) (node (lf 66527500738633) (lf 7010429357724455305228) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 112711552835717) (lf 917515) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062944631225090188) (lf 9150503880653881835548) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449862223) (lf 918839884616663104) (lf 7449862223) (lf 7449862223)) (node (lf 2023635) (lf 7674521155976508391444) (lf 2023635) (lf 2023635))) (node (node (lf 10537312403) (lf 117657073172566) (lf 10537312403) (lf 10537312403)) (node (lf 16711622839) (lf 125357211287616) (lf 16711622839) (lf 16711622839)) (node (lf 14967038103) (lf 9150593979034708475980) (lf 14967038103) (lf 14967038103)) (node (lf 3195149) (lf 6125039693076896153626) (lf 3195149) (lf 3195149))) (node (node (lf 88521223348365) (lf 100062672109592) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197630113) (lf 8265006130714777223212) (lf 141300197630113) (lf 141300197630113)) (node (lf 1008928926440472734) (lf 101166881873968) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3375425) (lf 882806693175001126) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074084997) (lf 3441023) (lf 11074084997) (lf 11074084997)) (node (lf 10846928735012479320070) (lf 7822194192156302082076) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1044949476249731208) (lf 7896071256936496496698) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1941613) (lf 6125012663782550487052) (lf 1941613) (lf 1941613))) (node (node (lf 1187979) (lf 94565113888779) (lf 1187979) (lf 1187979)) (node (lf 16040468655) (lf 1026906483793362972) (lf 16040468655) (lf 16040468655)) (node (lf 62128917192781) (lf 1008911876761583680) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986667575) (lf 7010555462912068419604) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517546408279848181766) (lf 774704900767711256) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12550750362) (lf 123158993305676) (lf 12550750362) (lf 12550750362)) (node (lf 6510256153) (lf 9150548947436481200212) (lf 6510256153) (lf 6510256153)) (node (lf 3277079) (lf 936849887898239002) (lf 3277079) (lf 3277079))) (node (node (lf 4228112407) (lf 105559961894936) (lf 4228112407) (lf 4228112407)) (node (lf 15235375299) (lf 7896161321232462676012) (lf 15235375299) (lf 15235375299)) (node (lf 141302345490593) (lf 7010429355525432049672) (lf 141302345490593) (lf 141302345490593)) (node (lf 3457357) (lf 8191210146121038413866) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9740205143286557491204) (lf 136348770959384) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 102815948431523) (lf 7084387479601361141788) (lf 102815948431523) (lf 102815948431523)) (node (lf 59928820162629) (lf 918836586081779770) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129856929895) (lf 8560036924712169029644) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 2214731785) (lf 1116992772475125814) (lf 2214731785) (lf 2214731785)) (node (lf 864788446912544912) (lf 11543560236) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008921229322158224) (lf 954873079279550536) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 958525) (lf 7010483406417541988374) (lf 958525) (lf 958525))) (node (node (lf 18143619751945) (lf 12482723864) (lf 18143619751945) (lf 18143619751945)) (node (lf 4228341815) (lf 14362165334) (lf 4228341815) (lf 4228341815)) (node (lf 122060556353690) (lf 9150593984532266614870) (lf 122060556353690) (lf 122060556353690)) (node (lf 3195173) (lf 7010555469509138186272) (lf 3195173) (lf 3195173))) (node (node (lf 35736342732825) (lf 1026932871938015256) (lf 35736342732825) (lf 35736342732825)) (node (lf 125907840311491) (lf 94565114363948) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876069) (lf 7674566185375712411656) (lf 1876069) (lf 1876069)) (node (lf 3490145) (lf 8191291214212866113584) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 286731) (lf 3375473) (lf 8781532989073698357310) (lf 286731)) (node (lf 1008911880453079184) (lf 123152819290136) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14430101705) (lf 9150485880549023481910) (lf 14430101705) (lf 14430101705)) (node (lf 61029942616103) (lf 7674728314962298044424) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 42334217805837) (lf 12886040640) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390292621) (lf 7896107269240841109532) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132676) (lf 7822320312737077985344) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13577312605488510992432) (lf 7453367388276404027404) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1812127763) (lf 963886877818667092) (lf 1812127763) (lf 1812127763)) (node (lf 101717107859607) (lf 117660227125306) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510330671253) (lf 8265096220299510841420) (lf 121510330671253) (lf 121510330671253)) (node (lf 3318163) (lf 999900282413105174) (lf 3318163) (lf 3318163))) (node (node (lf 51129505521691) (lf 94564845453336) (lf 51129505521691) (lf 51129505521691)) (node (lf 1441187619047702576) (lf 7822239236948668891180) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14832738461) (lf 1117018059967430756) (lf 14832738461) (lf 14832738461)) (node (lf 3359031) (lf 8781695102167609573408) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 1315106069256880132) (lf 116558702215196) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 57729796874249) (lf 8412724203990356328502) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835899593) (lf 8191020978444014092300) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7527046280383705464964) (lf 16644137080) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719399) (lf 954848889755303964) (lf 3288719399) (lf 3288719399)) (node (lf 16040730831) (lf 8412670166292385923136) (lf 16040730831) (lf 16040730831)) (node (lf 958565) (lf 6272586620770541846548) (lf 958565) (lf 958565))) (node (node (lf 117108525670533) (lf 123152819290123) (lf 117108525670533) (lf 117108525670533)) (node (lf 1531963) (lf 136352327729216) (lf 1531963) (lf 1531963)) (node (lf 6510272597) (lf 9150611993433217990732) (lf 6510272597) (lf 6510272597)) (node (lf 3162383) (lf 6272640667264605274138) (lf 3162383) (lf 3162383))) (node (node (lf 990879889489084564) (lf 900822184887795736) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1153027620231053472) (lf 864785693971841068) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 53332690051105) (lf 909831586185822270) (lf 53332690051105) (lf 53332690051105)) (node (lf 3506497) (lf 1044936279760633894) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221601413) (lf 196615) (lf 13221601413) (lf 13221601413)) (node (lf 100617059360931) (lf 774704904660156444) (lf 100617059360931) (lf 100617059360931)) (node (lf 12175328513094859710474) (lf 7822320309438543102010) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 7315742765) (lf 7231817308207136849932) (lf 7315742765) (lf 7315742765))) (node (node (lf 1302667) (lf 94567329038380) (lf 1302667) (lf 1302667)) (node (lf 12819226791) (lf 85769423994908) (lf 12819226791) (lf 12819226791)) (node (lf 101553901350691461298454544) (lf 1026926275673751616) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 136356019486902) (lf 7674701299961603538964) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 118209782210711) (lf 900805692213133336) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575917) (lf 13691125836) (lf 4362575917) (lf 4362575917)) (node (lf 8120967241) (lf 1008922872280514644) (lf 8120967241) (lf 8120967241)) (node (lf 3195163) (lf 7453367395972985421850) (lf 3195163) (lf 3195163))) (node (node (lf 10805829783) (lf 918844280247222296) (lf 10805829783) (lf 10805829783)) (node (lf 55530505183301) (lf 9150539918246993887276) (lf 55530505183301) (lf 55530505183301)) (node (lf 1013431976714698912) (lf 5903633718300100444168) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3244369) (lf 8781559999676346351658) (lf 3244369) (lf 3244369)))) (node (node (node (lf 109960827576452) (lf 864776894657298443) (lf 109960827576452) (lf 109960827576452)) (node (lf 837765199746654346) (lf 7896044218846057807900) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 100344827939107644646129676) (lf 954865382698156090) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584211023) (lf 7453250294686092181516) (lf 7584211023) (lf 7584211023))) (node (node (lf 5436088337) (lf 102261695397899) (lf 5436088337) (lf 5436088337)) (node (lf 105564995944592) (lf 102266795671606) (lf 105564995944592) (lf 105564995944592)) (node (lf 14430150867) (lf 8412679177889687191624) (lf 14430150867) (lf 14430150867)) (node (lf 1711431637323710524) (lf 6272631657866327261206) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1269787) (lf 14227767320) (lf 1269787) (lf 1269787)) (node (lf 106115691405495) (lf 15033221216) (lf 106115691405495) (lf 106115691405495)) (node (lf 1810525) (lf 117655261200470) (lf 1810525) (lf 1810525)) (node (lf 3227943) (lf 855785095008075808) (lf 3227943) (lf 3227943))) (node (node (lf 53330676293657) (lf 1117004865827602456) (lf 53330676293657) (lf 53330676293657)) (node (lf 112713432342661) (lf 1116987273641852972) (lf 112713432342661) (lf 112713432342661)) (node (lf 107598678058756990325784612) (lf 6493992579054663139336) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3391845) (lf 909831590682116158) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 8781587032269226901566) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 125351842578456) (lf 2885984291) (lf 2885984291)) (node (lf 14362935490) (lf 918834386387435574) (lf 14362935490) (lf 14362935490)) (node (lf 62129454243941) (lf 5534689831825006821388) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 81000834017453136196747268) (lf 14228217940) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 130303739125901) (lf 900805694897848348) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854107422429315212) (lf 900825485436059712) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958563) (lf 8781559983183671934988) (lf 958563) (lf 958563))) (node (node (lf 10403111059) (lf 116555078336519) (lf 10403111059) (lf 10403111059)) (node (lf 135802505322647) (lf 12483117114) (lf 135802505322647) (lf 135802505322647)) (node (lf 990909030104334484) (lf 9150539935839179931724) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3383707) (lf 8560145016600784257046) (lf 3383707) (lf 3383707))) (node (node (lf 85837127663781805736280084) (lf 837769590141796376) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 106115691389105) (lf 7822257251347178405932) (lf 106115691389105) (lf 106115691389105)) (node (lf 12913153249393488019486) (lf 136347495825514) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3359035) (lf 7010555471708161441828) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (node (lf 15369281699) (lf 10469818396) (lf 15369281699) (lf 15369281699)) (node (lf 13490495625) (lf 9150593966940080570422) (lf 13490495625) (lf 13490495625)) (node (lf 16644907208) (lf 6051207673089068548108) (lf 16644907208) (lf 16644907208))) (node (node (lf 253969) (lf 864785690750451723) (lf 253969) (lf 253969)) (node (lf 4228243499) (lf 8265105201110486532124) (lf 4228243499) (lf 4228243499)) (node (lf 1827023) (lf 9150539929242110165056) (lf 1827023) (lf 1827023)) (node (lf 8121147495) (lf 7010483405318030360596) (lf 8121147495) (lf 8121147495))) (node (node (lf 1237015) (lf 125353654567012) (lf 1237015) (lf 1237015)) (node (lf 11584834534455804051482) (lf 123158724870216) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6510272585) (lf 112157703094348) (lf 6510272585) (lf 6510272585)) (node (lf 3293455) (lf 7231889373497756303386) (lf 3293455) (lf 3293455))) (node (node (lf 1302559) (lf 102261695397912) (lf 1302559) (lf 1302559)) (node (lf 1614019) (lf 8265042159511796252716) (lf 1614019) (lf 1614019)) (node (lf 6510321745) (lf 6051162634893771505672) (lf 6510321745) (lf 6510321745)) (node (lf 3227973) (lf 7010555475006696325162) (lf 3227973) (lf 3227973)))) (node (node (node (lf 7231862348606289805445) (lf 102258473893899) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12215238823) (lf 7379517370382741323804) (lf 12215238823) (lf 12215238823)) (node (lf 13893198019) (lf 900822186901176378) (lf 13893198019) (lf 13893198019)) (node (lf 7315693645) (lf 7010483400919983849484) (lf 7315693645) (lf 7315693645))) (node (node (lf 1695903) (lf 918834384642424843) (lf 1695903) (lf 1695903)) (node (lf 1450033) (lf 102266124582956) (lf 1450033) (lf 1450033)) (node (lf 123709085573321) (lf 7822338331533634011208) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303956299961) (lf 7674728321559367811092) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 117659959279767) (lf 1008892084880637976) (lf 117659959279767) (lf 117659959279767)) (node (lf 35738356244535) (lf 125358553464916) (lf 35738356244535) (lf 35738356244535)) (node (lf 12691792315561036808216) (lf 9150611997831264501844) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3391773) (lf 8781695098869074690074) (lf 3391773) (lf 3391773))) (node (node (lf 12819095707) (lf 1026930672914726936) (lf 12819095707) (lf 12819095707)) (node (lf 97926090784102505085681668) (lf 8412724198492798189612) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153045214430625952) (lf 7674521149379438624776) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3490133) (lf 999900284157935664) (lf 3490133) (lf 3490133)))) (node (node (node (lf 109960827576452) (lf 85769020735499) (lf 109960827576452) (lf 109960827576452)) (node (lf 26941055131685) (lf 9150422815860589019164) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323595) (lf 963872581952913466) (lf 130306155323595) (lf 130306155323595)) (node (lf 1958094) (lf 7453277316283856453644) (lf 1958094) (lf 1958094))) (node (node (lf 11879456909) (lf 963875879145439243) (lf 11879456909) (lf 11879456909)) (node (lf 1507492) (lf 116560447045686) (lf 1507492) (lf 1507492)) (node (lf 1761491) (lf 1008916274808094792) (lf 1761491) (lf 1761491)) (node (lf 17181802716) (lf 8560027923010472411158) (lf 17181802716) (lf 17181802716))) (node (node (lf 102815008792731) (lf 835608) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691372703) (lf 15301656676) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241820749) (lf 1117010363386036310) (lf 6241820749) (lf 6241820749)) (node (lf 3162411) (lf 1044936279357980704) (lf 3162411) (lf 3162411))) (node (node (lf 87046201075363972919787536) (lf 116555078336536) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125908377247941) (lf 7379562420672666271798) (lf 125908377247941) (lf 125908377247941)) (node (lf 130307497681093) (lf 7674593206973476683784) (lf 130307497681093) (lf 130307497681093)) (node (lf 3359079) (lf 1071961177267748926) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1597573) (lf 3473779) (lf 8781695121958818873412) (lf 1597573)) (node (lf 15235063971) (lf 7517061144) (lf 15235063971) (lf 15235063971)) (node (lf 5436416069) (lf 954863183406465078) (lf 5436416069) (lf 5436416069)) (node (lf 62129454243913) (lf 6124985642184786214924) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 112710479126669) (lf 835595) (lf 112710479126669) (lf 112710479126669)) (node (lf 130303739076749) (lf 8412634117704157593628) (lf 130303739076749) (lf 130303739076749)) (node (lf 6376005711) (lf 7896125303430559924288) (lf 6376005711) (lf 6376005711)) (node (lf 974899) (lf 5682272796012252938260) (lf 974899) (lf 974899))) (node (node (lf 1220629) (lf 116555749425163) (lf 1220629) (lf 1220629)) (node (lf 1107989974287310998) (lf 112163071557696) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 14967038163) (lf 963882477960216652) (lf 14967038163) (lf 14967038163)) (node (lf 3260681) (lf 8560172038198548529174) (lf 3260681) (lf 3260681))) (node (node (lf 88521223397525) (lf 954863182198259736) (lf 88521223397525) (lf 88521223397525)) (node (lf 141300197744801) (lf 9150422824656682041388) (lf 141300197744801) (lf 141300197744801)) (node (lf 123710025162959) (lf 101165808132128) (lf 123710025162959) (lf 123710025162959)) (node (lf 3522875) (lf 8781695104366632828964) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630683653) (lf 3539325) (lf 4630683653) (lf 4630683653)) (node (lf 15369281669) (lf 6715389547731715719196) (lf 15369281669) (lf 15369281669)) (node (lf 128107132035269) (lf 100063075156022) (lf 128107132035269) (lf 128107132035269)) (node (lf 13355938164705535475754) (lf 7010438364923710062604) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 385055) (lf 963864887586111532) (lf 385055) (lf 385055)) (node (lf 7449600047) (lf 8412724189696705167388) (lf 7449600047) (lf 7449600047)) (node (lf 53331750412365) (lf 963875880890449984) (lf 53331750412365) (lf 53331750412365)) (node (lf 974935) (lf 828753600833699860) (lf 974935) (lf 974935))) (node (node (lf 47832447049751) (lf 9329049706) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015911211163) (lf 13422690376) (lf 105015911211163) (lf 105015911211163)) (node (lf 5839069209) (lf 8412679184486756958292) (lf 5839069209) (lf 5839069209)) (node (lf 3277077) (lf 828759098794573850) (lf 3277077) (lf 3277077))) (node (node (lf 6375612447) (lf 954868679756480536) (lf 6375612447) (lf 6375612447)) (node (lf 1663171) (lf 8412634126500250615852) (lf 1663171) (lf 1663171)) (node (lf 123710025212113) (lf 8559919828922833928200) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244363) (lf 1044936280029069354) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1122313) (lf 123154631229464) (lf 1122313) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 8264961085922410414108) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921869) (lf 7822338323837052616762) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906676909) (lf 7010501415318493364236) (lf 15906676909) (lf 15906676909))) (node (node (lf 1140957193) (lf 1008906378532012043) (lf 1140957193) (lf 1140957193)) (node (lf 11216124826914795126800) (lf 116559775957036) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1008921229322191048) (lf 9150503904843137646664) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 140754200477880) (lf 5903651740395191353366) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1677910037) (lf 85769423388696) (lf 1677910037) (lf 1677910037)) (node (lf 4362592311) (lf 136353669906516) (lf 4362592311) (lf 4362592311)) (node (lf 14967005339) (lf 116555749605460) (lf 14967005339) (lf 14967005339)) (node (lf 3178785) (lf 8560036935707285307424) (lf 3178785) (lf 3178785))) (node (node (lf 14966841503) (lf 1117002666804314136) (lf 14966841503) (lf 14966841503)) (node (lf 112713432342723) (lf 1026915279886385196) (lf 112713432342723) (lf 112713432342723)) (node (lf 7181492323) (lf 7453178234893030866952) (lf 7181492323) (lf 7181492323)) (node (lf 3277151) (lf 7453340386469849055280) (lf 3277151) (lf 3277151)))) (node (node (node (lf 352267) (lf 11543863340) (lf 352267) (lf 352267)) (node (lf 33538124898341) (lf 7896071240443822080028) (lf 33538124898341) (lf 33538124898341)) (node (lf 112713566560397) (lf 1008908578226700346) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040706222) (lf 882806691430170636) (lf 16040706222) (lf 16040706222))) (node (node (lf 14026940553) (lf 105560230330379) (lf 14026940553) (lf 14026940553)) (node (lf 12349374612) (lf 12214648886) (lf 12349374612) (lf 12349374612)) (node (lf 1728659) (lf 1026930673720262728) (lf 1728659) (lf 1728659)) (node (lf 210014640652350) (lf 6494019608349008805910) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 12550643867) (lf 819749693805658136) (lf 12550643867) (lf 12550643867)) (node (lf 864796144299327662) (lf 868454) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1810645) (lf 123152416686176) (lf 1810645) (lf 1810645)) (node (lf 3375405) (lf 7674701306558673305632) (lf 3375405) (lf 3375405))) (node (node (lf 106113677893777) (lf 1008923970718318616) (lf 106113677893777) (lf 106113677893777)) (node (lf 8412670172896167502018) (lf 9150449851752004452406) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 130307766132901) (lf 8560081958509419560968) (lf 130307766132901) (lf 130307766132901)) (node (lf 3359083) (lf 936859785516154954) (lf 3359083) (lf 3359083)))))) (node (node (node (node (node (lf 286725) (lf 3539307) (lf 1071978769453793374) (lf 286725)) (node (lf 1008894837821505680) (lf 1026943867054456856) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8412670172896167501956) (lf 8412616117599299239990) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1044961022799544484) (lf 7674701293364533772296) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 1663115) (lf 12483387450) (lf 1663115) (lf 1663115)) (node (lf 90673421238059478307651596) (lf 9150449837458353291292) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121510062301325) (lf 1116994970223198266) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129856716849) (lf 7453340366678639755276) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1204243) (lf 112159515033676) (lf 1204243) (lf 1204243)) (node (lf 105015777091751) (lf 109963645616186) (lf 105015777091751) (lf 105015777091751)) (node (lf 5704818709) (lf 109958679838792) (lf 5704818709) (lf 5704818709)) (node (lf 17248821441) (lf 8560081966206000955414) (lf 17248821441) (lf 17248821441))) (node (node (lf 18143888236565) (lf 954857684640038936) (lf 18143888236565) (lf 18143888236565)) (node (lf 1581121) (lf 16643981424) (lf 1581121) (lf 1581121)) (node (lf 15101304989) (lf 125351842594916) (lf 15101304989) (lf 15101304989)) (node (lf 3244337) (lf 8781559994178788212768) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 105563585773596) (lf 1351717) (lf 1351717)) (node (lf 57729259970569) (lf 8412679167994082541622) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642313) (lf 7231790286609372577804) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112711552966797) (lf 1138800) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062946280693858444) (lf 7896161312436369653788) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027448523) (lf 9150503900445091135552) (lf 14027448523) (lf 14027448523)) (node (lf 1859795) (lf 8559964871516177481748) (lf 1859795) (lf 1859795))) (node (node (lf 117108525670547) (lf 117655261069323) (lf 117108525670547) (lf 117108525670547)) (node (lf 136902151184567) (lf 12885737536) (lf 136902151184567) (lf 136902151184567)) (node (lf 135804653068439) (lf 1026932872072429644) (lf 135804653068439) (lf 135804653068439)) (node (lf 3244301) (lf 6272613645666841002010) (lf 3244301) (lf 3244301))) (node (node (lf 121506840682645) (lf 100063074762776) (lf 121506840682645) (lf 121506840682645)) (node (lf 869299194036617376) (lf 8412580083304722071596) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1843297) (lf 855780694075883568) (lf 1843297) (lf 1843297)) (node (lf 3408193) (lf 909828290939273254) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221568645) (lf 3473791) (lf 13221568645) (lf 13221568645)) (node (lf 10847144907794593103878) (lf 7895981168451274506268) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663051) (lf 8412580091001303466042) (lf 1663051) (lf 1663051)) (node (lf 7584194667) (lf 6272586616372495335436) (lf 7584194667) (lf 7584194667))) (node (node (lf 1302673) (lf 94567328989228) (lf 1302673) (lf 1302673)) (node (lf 11745452199) (lf 1026906484061798428) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192777) (lf 9150593972437638709312) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712130775) (lf 8560081965106489327636) (lf 16712130775) (lf 16712130775))) (node (node (lf 84023517546408279781031942) (lf 819740897712504856) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362575931) (lf 125358016593996) (lf 4362575931) (lf 4362575931)) (node (lf 8120868937) (lf 8412724220483030745172) (lf 8120868937) (lf 8120868937)) (node (lf 3293463) (lf 1044936278955327514) (lf 3293463) (lf 3293463))) (node (node (lf 6375596055) (lf 105560230330392) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 8265096202707324796972) (lf 1613893) (lf 1613893)) (node (lf 123709890896033) (lf 7674512142180183867400) (lf 123709890896033) (lf 123709890896033)) (node (lf 3490125) (lf 8560145027595900534826) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9740205143287027277830) (lf 10469212171) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 102816082649251) (lf 7379535384781250838556) (lf 102816082649251) (lf 102816082649251)) (node (lf 44535388872717) (lf 9150503897146556252218) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211051) (lf 828755799320117260) (lf 7584211051) (lf 7584211051))) (node (node (lf 3288473609) (lf 864793387331960843) (lf 3288473609) (lf 3288473609)) (node (lf 105564995961004) (lf 11543593004) (lf 105564995961004) (lf 105564995961004)) (node (lf 1008921229187940496) (lf 954873079682203720) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 893021) (lf 7674566193072293806102) (lf 893021) (lf 893021))) (node (node (lf 2214797333) (lf 12885426200) (lf 2214797333) (lf 2214797333)) (node (lf 4228341791) (lf 14362214486) (lf 4228341791) (lf 4228341791)) (node (lf 122060556288154) (lf 1026938369899003990) (lf 122060556288154) (lf 122060556288154)) (node (lf 3227941) (lf 7674638256163890004000) (lf 3227941) (lf 3227941))) (node (node (lf 53328528777241) (lf 112157031759896) (lf 53328528777241) (lf 53328528777241)) (node (lf 125908377182403) (lf 94565517017132) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731139018789) (lf 8560009900915381501960) (lf 57731139018789) (lf 57731139018789)) (node (lf 3514795) (lf 8560289146082511536176) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548875) (lf 3408241) (lf 7674755366246876266558) (lf 548875)) (node (lf 1008911880453062800) (lf 1117015860944044056) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14430101699) (lf 7896125297933001785398) (lf 14430101699) (lf 14430101699)) (node (lf 13208400242012188368994) (lf 8560172030501967134728) (lf 13208400242012188368994) (lf 13208400242012188368994))) (node (node (lf 80999653353768227677749252) (lf 13422911560) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577771) (lf 8265042150715703230492) (lf 130304007577771) (lf 130304007577771)) (node (lf 8117504253868195217548) (lf 7896107289032050409536) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13577312605488510795824) (lf 8560172032700990390284) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10134659219) (lf 1008922874092453972) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669479) (lf 123157785346106) (lf 135802102669479) (lf 135802102669479)) (node (lf 120960574963908) (lf 954875278034370636) (lf 120960574963908) (lf 120960574963908)) (node (lf 3449251) (lf 1044936278686892054) (lf 3449251) (lf 3449251))) (node (node (lf 15944730714125) (lf 94565113888792) (lf 15944730714125) (lf 15944730714125)) (node (lf 1441187619047702560) (lf 7896026213243641315372) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1826911) (lf 7517061222) (lf 1826911) (lf 1826911)) (node (lf 3408183) (lf 828753601907441700) (lf 3408183) (lf 3408183)))) (node (node (node (lf 872488965) (lf 3219847) (lf 872488965) (lf 872488965)) (node (lf 1315106069726666756) (lf 117658213859356) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 7047028745) (lf 1008906378935009334) (lf 7047028745) (lf 7047028745)) (node (lf 16644907236) (lf 8559955859918876213260) (lf 16644907236) (lf 16644907236))) (node (node (lf 7527046286980976582794) (lf 819749693805658123) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228259887) (lf 954848890023739420) (lf 4228259887) (lf 4228259887)) (node (lf 1695947) (lf 954868680964603968) (lf 1695947) (lf 1695947)) (node (lf 958549) (lf 7010456383720266088468) (lf 958549) (lf 958549))) (node (node (lf 14295474325) (lf 1117015860944044043) (lf 14295474325) (lf 14295474325)) (node (lf 34638710399019) (lf 112163608428616) (lf 34638710399019) (lf 34638710399019)) (node (lf 5839167561) (lf 112157300408396) (lf 5839167561) (lf 5839167561)) (node (lf 3211535) (lf 828753601236353050) (lf 3211535) (lf 3211535))) (node (node (lf 990879889489084556) (lf 954865381221548056) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1153027619828400288) (lf 9150449846254446313516) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 6510338129) (lf 1071961172771455038) (lf 6510338129) (lf 6510338129)) (node (lf 3522881) (lf 1071957877524906022) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074183301) (lf 196619) (lf 11074183301) (lf 11074183301)) (node (lf 100067236438178) (lf 774704904928591900) (lf 100067236438178) (lf 100067236438178)) (node (lf 12175328513094792527882) (lf 7896107285733515526202) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584194661) (lf 7453178237092054122508) (lf 7584194661) (lf 7584194661))) (node (node (lf 1433739) (lf 1116987274916986924) (lf 1433739) (lf 1433739)) (node (lf 16040452263) (lf 85769424027676) (lf 16040452263) (lf 16040452263)) (node (lf 101553901350691461164236816) (lf 105560230641728) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2039929) (lf 8560145015501272629268) (lf 2039929) (lf 2039929))) (node (node (lf 100066162565266) (lf 918820090991050776) (lf 100066162565266) (lf 100066162565266)) (node (lf 4362575901) (lf 136353133035596) (lf 4362575901) (lf 4362575901)) (node (lf 6510157849) (lf 9150593983432754987092) (lf 6510157849) (lf 6510157849)) (node (lf 3244315) (lf 7674755346455666966554) (lf 3244315) (lf 3244315))) (node (node (lf 12819112095) (lf 954873077803057176) (lf 12819112095) (lf 12819112095)) (node (lf 55531042054213) (lf 8265105209906579554348) (lf 55531042054213) (lf 55531042054213)) (node (lf 1153045214564941984) (lf 6493929528659879837704) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3293521) (lf 8781695107665167712298) (lf 3293521) (lf 3293521)))) (node (node (node (lf 109960827576452) (lf 918820090991050763) (lf 109960827576452) (lf 109960827576452)) (node (lf 837764100167843978) (lf 8412553052910864777244) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 100344827939109294114897932) (lf 954865383100809274) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584210991) (lf 8191120057635816423436) (lf 7584210991) (lf 7584210991))) (node (node (lf 5436219409) (lf 102262098051083) (lf 5436219409) (lf 5436219409)) (node (lf 3959873587) (lf 105565330604086) (lf 3959873587) (lf 3959873587)) (node (lf 1745107) (lf 963880278534307912) (lf 1745107) (lf 1745107)) (node (lf 2105581) (lf 6493992586751244533782) (lf 2105581) (lf 2105581))) (node (node (lf 85231410240267290920763402) (lf 14362001432) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691405487) (lf 15033253984) (lf 106115691405487) (lf 106115691405487)) (node (lf 6510321749) (lf 1117010363385954390) (lf 6510321749) (lf 6510321749)) (node (lf 3260711) (lf 882806692772347936) (lf 3260711) (lf 3260711))) (node (node (lf 87045020344130017658339344) (lf 963886874261880856) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 125908377215173) (lf 7379535399074901999670) (lf 125908377215173) (lf 125908377215173)) (node (lf 107598678076771388835266596) (lf 7010501413119470108680) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3424613) (lf 936853188446388286) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1138821) (lf 3359091) (lf 8781695118660283990078) (lf 1138821)) (node (lf 2886000675) (lf 7114375192) (lf 2886000675) (lf 2886000675)) (node (lf 14362984648) (lf 918834386655871030) (lf 14362984648) (lf 14362984648)) (node (lf 66527500755045) (lf 5682263784414951669772) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 95117487743109) (lf 14362435670) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318390243469) (lf 9150485866255372320796) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898083468) (lf 900825485704495168) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 958515) (lf 8560226075896518934540) (lf 958515) (lf 958515))) (node (node (lf 14161207443) (lf 116555346771975) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 12483166266) (lf 135801968320663) (lf 135801968320663)) (node (lf 120960574849172) (lf 8265105227498765598796) (lf 120960574849172) (lf 120960574849172)) (node (lf 3178761) (lf 8781505945485701529622) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663781805736280076) (lf 864791188308672536) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 106115691389089) (lf 7896044227642150830124) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101321431) (lf 666609718516678668) (lf 15101321431) (lf 15101321431)) (node (lf 3391803) (lf 8560081973902582349860) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409392645) (lf 3441021) (lf 1409392645) (lf 1409392645)) (node (lf 11611185285) (lf 10469851164) (lf 11611185285) (lf 11611185285)) (node (lf 15638077641) (lf 1026920777444524086) (lf 15638077641) (lf 15638077641)) (node (lf 136355080077512) (lf 6272568601973985820684) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 647185) (lf 954857684640038923) (lf 647185) (lf 647185)) (node (lf 7449468971) (lf 8412679153700431380508) (lf 7449468971) (lf 7449468971)) (node (lf 1958095) (lf 8265105220901695832128) (lf 1958095) (lf 1958095)) (node (lf 8121147479) (lf 7674566191972782178324) (lf 8121147479) (lf 8121147479))) (node (node (lf 30238650343447) (lf 125351842578443) (lf 30238650343447) (lf 30238650343447)) (node (lf 11584834534455803985946) (lf 125357748158536) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 8120967255) (lf 1117004865827848268) (lf 8120967255) (lf 8120967255)) (node (lf 3326223) (lf 7453250302382673575962) (lf 3326223) (lf 3326223))) (node (node (lf 2214846491) (lf 102262098051096) (lf 2214846491) (lf 2214846491)) (node (lf 13624713411) (lf 900814490588217388) (lf 13624713411) (lf 13624713411)) (node (lf 6510321697) (lf 6272523563778688778248) (lf 6510321697) (lf 6510321697)) (node (lf 3260741) (lf 8560081977201117233194) (lf 3260741) (lf 3260741)))) (node (node (node (lf 73735) (lf 105562444922904) (lf 73735) (lf 73735)) (node (lf 100067236438178) (lf 7527091322972686172188) (lf 100067236438178) (lf 100067236438178)) (node (lf 927853687049044106) (lf 900822187169611834) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315693613) (lf 7453205258689818394636) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695919) (lf 954863185889493046) (lf 1695919) (lf 1695919)) (node (lf 62126769446957) (lf 105564659515436) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085556937) (lf 7896125307828606435400) (lf 123709085556937) (lf 123709085556937)) (node (lf 136905775456441) (lf 7674755343157132083220) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 963870386419851410) (lf 1026906483658555416) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 35738356244511) (lf 14227914836) (lf 35738356244511) (lf 35738356244511)) (node (lf 12691900407449786056728) (lf 116555346919508) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 3473693) (lf 8560027928508030550048) (lf 3473693) (lf 3473693))) (node (node (lf 14966579355) (lf 109958008471576) (lf 14966579355) (lf 14966579355)) (node (lf 97926681079912863791333380) (lf 1008900881645305900) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859683) (lf 8559964864919107715080) (lf 1859683) (lf 1859683)) (node (lf 3277145) (lf 1044936280431722544) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1138699) (lf 85771235967004) (lf 1138699) (lf 1138699)) (node (lf 33538393350187) (lf 7379562406379015110684) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912724082829) (lf 963872582355566650) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958062) (lf 8560081960708442816524) (lf 1958062) (lf 1958062))) (node (node (lf 14026940557) (lf 963875882702389312) (lf 14026940557) (lf 14026940557)) (node (lf 1507476) (lf 117659958689846) (lf 1507476) (lf 1507476)) (node (lf 14430134467) (lf 9150593976835685220424) (lf 14430134467) (lf 14430134467)) (node (lf 7986864191) (lf 828753600967917590) (lf 7986864191) (lf 7986864191))) (node (node (lf 10671595675) (lf 868376) (lf 10671595675) (lf 10671595675)) (node (lf 105015911309487) (lf 15301689444) (lf 105015911309487) (lf 105015911309487)) (node (lf 6241820701) (lf 1026943867457142880) (lf 6241820701) (lf 6241820701)) (node (lf 3195179) (lf 1071957877122252832) (lf 3195179) (lf 3195179))) (node (node (lf 106113677910173) (lf 116555346771992) (lf 106113677910173) (lf 106113677910173)) (node (lf 117111747289221) (lf 7822284278442500816950) (lf 117111747289221) (lf 117111747289221)) (node (lf 130307497681061) (lf 6494019600652427411464) (lf 130307497681061) (lf 130307497681061)) (node (lf 3424615) (lf 909834889216999492) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1204363) (lf 3252619) (lf 8191291228506517274698) (lf 1204363)) (node (lf 11476983971) (lf 136347495825432) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874309) (lf 954863183674900534) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500755017) (lf 6272559594774731063308) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 112711552868493) (lf 868363) (lf 112711552868493) (lf 112711552868493)) (node (lf 792728653582860428) (lf 918820092736274460) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449747535) (lf 8265060184905422045248) (lf 7449747535) (lf 7449747535)) (node (lf 811091) (lf 5903633724897170210836) (lf 811091) (lf 811091))) (node (node (lf 46731190542357) (lf 116557561593940) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107986675685179542) (lf 116561118134336) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 122609976631447) (lf 8412724216084984234060) (lf 122609976631447) (lf 122609976631447)) (node (lf 3293449) (lf 7674755344256643710998) (lf 3293449) (lf 3293449))) (node (node (lf 88521223397517) (lf 963870381587218456) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115288670369) (lf 7379562415175108132908) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025162911) (lf 936836691275677728) (lf 123710025162911) (lf 123710025162911)) (node (lf 3244351) (lf 828755801064947750) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630814725) (lf 3359103) (lf 4630814725) (lf 4630814725)) (node (lf 1026915284114751620) (lf 6862963500321660567580) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912455598217) (lf 7379562422871689527354) (lf 114912455598217) (lf 114912455598217)) (node (lf 13355938164705535279146) (lf 7231799293808627335180) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 647199) (lf 1008900880973791243) (lf 647199) (lf 647199)) (node (lf 11879702699) (lf 1008892085283848220) (lf 11879702699) (lf 11879702699)) (node (lf 62128917192783) (lf 9150548936441364922432) (lf 62128917192783) (lf 62128917192783)) (node (lf 974903) (lf 7010510426915794632724) (lf 974903) (lf 974903))) (node (node (lf 84022336846697872777953286) (lf 136348770959466) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12752216234) (lf 136352864600136) (lf 12752216234) (lf 12752216234)) (node (lf 8120885273) (lf 963886875335639124) (lf 8120885273) (lf 8120885273)) (node (lf 3162391) (lf 7674638252865355120666) (lf 3162391) (lf 3162391))) (node (node (lf 2080595991) (lf 963875879145439256) (lf 2080595991) (lf 2080595991)) (node (lf 1728707) (lf 918828889097732140) (lf 1728707) (lf 1728707)) (node (lf 123710025212065) (lf 5534689829625983565832) (lf 123710025212065) (lf 123710025212065)) (node (lf 3342667) (lf 1071957877793341482) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9739988966106397196292) (lf 7113736203) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90068884478223274941366282) (lf 8412535038512355262492) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132458688581) (lf 8265060181606887161914) (lf 51132458688581) (lf 51132458688581)) (node (lf 15906480301) (lf 8560027917512914272268) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214731789) (lf 1008906381418037302) (lf 2214731789) (lf 2214731789)) (node (lf 11216124835161333678096) (lf 117659287601196) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 8265082710607389065360) (lf 7896161336625625464904) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 136905708339384) (lf 6272586621870053474326) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 18143619768329) (lf 1116978477548142616) (lf 18143619768329) (lf 18143619768329)) (node (lf 4362592287) (lf 123159664394326) (lf 4362592287) (lf 4362592287)) (node (lf 14966939803) (lf 1117009263874359380) (lf 14966939803) (lf 14966939803)) (node (lf 3211553) (lf 7453250305681208459296) (lf 3211553) (lf 3211553))) (node (node (lf 1318945) (lf 954875276826345496) (lf 1318945) (lf 1318945)) (node (lf 117111478853827) (lf 1026915280154820652) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369789635) (lf 6493974564656153624584) (lf 15369789635) (lf 15369789635)) (node (lf 3318163) (lf 7674701315354766327856) (lf 3318163) (lf 3318163)))) (node (node (node (lf 614411) (lf 12214255627) (lf 614411) (lf 614411)) (node (lf 24741897609229) (lf 8265006121918684200988) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871693) (lf 9150593969139103825978) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040706222) (lf 909828289194442764) (lf 16040706222) (lf 16040706222))) (node (node (lf 11879587985) (lf 105560632983563) (lf 11879587985) (lf 11879587985)) (node (lf 1499191) (lf 12214681654) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 9150611991234194735176) (lf 1744981) (lf 1744981)) (node (lf 210014640521278) (lf 828755799991205910) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 12550660251) (lf 837764092583575576) (lf 12550660251) (lf 12550660251)) (node (lf 864796144299327646) (lf 917606) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1810637) (lf 123152819339360) (lf 1810637) (lf 1810637)) (node (lf 3391789) (lf 8191210140623480274976) (lf 3391789) (lf 3391789))) (node (node (lf 123705863938193) (lf 1026938369496236056) (lf 123705863938193) (lf 123705863938193)) (node (lf 7822338331541218279556) (lf 7527172402059630149686) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108474179749) (lf 855785093397463048) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391851) (lf 1044946176573243466) (lf 3391851) (lf 3391851)))))))
set_option maxRecDepth 524288 in
private def p36022 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26b28dec437082d46ee22c84e0a373456c0fa51b78d560dfa87dd0fb018546d615990d28f7720bc3dd51b3810a0afc06c51b180ae030c396882d0e2e018c00390d6a35f12ac06c50fd818643f40a051ad96fe19c45c151ab858203628d4c4210991469e06580d705d11ffe3ff8835234b210c37d51a386021dc28d0c0cb05d5467e04384a7020603628cec02f01251cc639880c2a33712dc33f5199896619ea8cbc2cb0cf51cc6398871b00c51cde39b80c2a32b015c0af8140a327031c8c8c0d305d1113e31c844ea31f16cc8b6518d8e361f328c5c72d0185435e86b8246903320d440c86a0a3130d64576517f80ae45fa8c3c33106d5461638d8786a3070ed4208518181ca019e02b8066a2ff00cc02f517d82be03941568770a2f7015c01a842700c145e61c482dea2ef16cc26650e981aa034c33f477180ae441c3ef8771048a004400390e8a20f015c38f8747220d43ee87d8248a2eb031c06982eaa2e70d94473474f8e861d3a876c015018643b43855171821e0bda3bdc7df0ef51ed640f87b4a2df043c86c5111a222030a397c72f0185415e0619057099145b606184cd20af415c396516b81ea0b928b4d12d03dd43d610c90f4a2cf1c6c3935165821a04fa8b1c2c30701097603e825ca2c3075419051498d5645228afc34706b20e328aec8430f2f20d43cb515b8e861d828acc04320c9455e07f82eaa2ab1f443d1872aa237020407a82972235454e41287a8a2a3089c17d514f8da21bb441188351065453602282faa297031c88250c78582431a8a4c6b30da11e9621b84e08f2b44ec3ca88410f49209641388248e6b1cd40615147823a0bda3e9c8350fa5451607d9104a28708041d651418d7a164437f513f8c2e410289ed0cb075d44ee17783650669432e07990ca8e731ce44178718a27312b406c513785a219ea86cc1d921b11dd64168774a26b16e4266513381fa10e40395035808240d2898c38705bd44be40f876ca25b1d8438dc81f0e3544ae078806aa253057c0f7512780b2030c87e8146a24b21043ca51238eee1e1416e5079808641e2392c82f0e49433e86782dca0871a843769043102d448641f86fea23f1aac85c883f8dda410c41f511da0661faa870c5eb0d4243843f5511b809602a2886c07d00b6085c886825f22331dac88bc82f0eed01b621c806ca1f743ec3b6511584020eba889c05b22194446396882d0e45443e39880c2a21b085c123510b834a0812884ca190ce22872883c05f000a04fa3c2c82f0f094416021806aa207021c25380d88f171e2c0614743903e1d0a880c97721ff199c4bc50fd8e8643ee40f87308f171ccc83b813e8e1b1c343c550cb81020694865473f905a1cfa87cc059006603940af90f780be433606190cd0e2d43d61668307049d1d464048750a1cb10c42004769a1ca1da2879c1bf027d43c641687688e9b20bc3a650ef81861d34876c82f0e5d43ae087814e8e8b1d14404876ea1d304fc02f90e78e7e43964168716a1c71d7c4178738a1c3210440b50d5810a435286fc70d0ee1437642190db906a1ffa86cc309029d435e3b880c30e1a1cd286ac2c904d9434e10b8244a1a30b6c867c0c30f064336416872ca197012405450c9818e03241c250c78432093a862c2cd2187086412850c1908e204e34687118e22204a827c047209d40d6078806e86ff1acc81a437d86fe034c1be50bf81aa0e0285ec3e90f27162428747138e261e4a85dc2210d511e963d2838e813b027424b471590421c5441f90b98d661bfa85bc2d507191f8e37685bb0fc620ca85ac6c9064a1b72193c6c90e0a0c9c36e50b3a0de00aa858c7a50e2a20fc85650af8436012c11f50a989da42a2856c6bf0dfd42ae276858b215304bc28850a78f4a1e36420878ca14b07741c147e3906a1f8a851c57f0de9428609c83049037206c350509f809e08fa387c70f0f220c1284ec025004e178a84dc58d013a07fc0d742d9859209a20f5c2d903d60e4a84cc2c704d5425e2c4865b07ea123284ac7030db5424e37d868b09cf20fc420880c89bb137406584e6a123180c847c6f30a1d423600c802707fd422e10d8344a1130d041a29087810a086c164826aa10b149428e811aa10703ec03550818de2160c1048207039e0ea2699d0810c2a188469950819a72185c698507f8e061b8283ec2dd0ed220b43c1507b81960354103507981f201b283bc8090e8941d6068802aa0e71ab42f890718dda1fbc4138836a0df0874354506d895e104a835c4af082141a625c80d8a0cf1a8c353852aa0cb03e403547db905a1f6a831c10f0265083e2c284968413083c0638208a0c3110c037505f8cbe1bd282ec4ab09c9416e17580d304151106220806ea0b303fc1cf82eaa0af20b43e45055858a19f22e0c5c90b8e1bd22dec5c10b7a1bd22dfc1d1040a081c38385bf0de9414e254843120a30ed4209504f81fa10fc036504d895210e4208504ba08e0bd2824c6ed071a20cc41a87a6a08f08f411a802a9c7b058471e50458b1a1bd2821c8411061410635586d10bd640fe41187ed906a1fb2142c285207b1bb43c08815107140ee32f90398b0a1bd281bc4d509b6036281ac6d10dfa2084819c841107d40c627884f3005540be3268b82a05b194c16b8690a0570bbc1aa83470665095e10f82c704ad40a616b86530509409e26184c71a49) (ReplayFast.packedGroup 6 0x36295ec57f0ad14aee02680aaa4a3040492852b983a204048d7482d806e016406f92b7105a1cfc39152b78322023a1b5c2af07120daa95ac03501ce109c03152b3855e0e2439a87a106d54ac607084610076024a957c58703654ab602080aaa5570b1433cc4ad0cf14aa62d084f50ac54a9e0e9811503054a9632f84948ba7032c8c345cd8ba61bc42e64441808e1102951c1d3029d4a860e28301027d4a7e27a857b0b2e158a94ec111039606740c1522d876a1494916529b81c600ec2338092a533060c08c8562a24709d410a9122a52f0ba406b84e0a52b073c10652938a36051a948c1dd0b494a3e08182e8a51b00cc031528b804e1062944c5e30d514a1e04081b0a50b162c37a528386224a061e083bf0d511da63b48246a4ff0c048b28745048949f6161839524d949ee1dc83fea4f30e9437a52778952104a93ac4ed0a1d49ce1d086f4a4e3084c8bf926f8ed20912936c10305d549ae25a8418a4d310cc2095267893a1ee2932c0f505d5498e017805ea4c300bc210846724bf018492ed1670121496e0ed814ea4b3429c1c652178566085c03e805b221e1cd4897877b242d495e16282e8a4ab034c102525387360b0c8ab52518b86082a927c49f0f7149362c486f4a4970cc415a874b0eea492c0088260a4970cc40e0816ea4930bfc1c15247868a0e02922c2c305d5490e1b880d8a4830b0c0ee91caa4670774919523f89da42f291ec1f101221c943af523b8772100a91cc5750dd948de25c9136a46b0ab430686850ce548ce1689068a46312d42928416a45f10ac2dc8067225a07c2916c4b5082148ae2338090a0c303f4830510da21a1c9a914c4a90821489e2dc81f089bf12a426f44878192031c1c0429d853a1bd20d4c0f70352121c0555225a24a20c2911c3b507fd48860148400a43f10ac033521da0de08fa8adc5b10a3607c48ad8140a0fb0ab4306868520fa091a90dc50702411d3e0a0874f02e148661da8418a42f091413082ff065a0dea90ac5190831484e38d8062a42312dc828520f808a01aa2e0c0ab0b82082a906c4a90831482e0ec90eaa4131ebc376520785a2475a891c2ab2246097a902c4390e59480e32787e6a4030ed42198402a3ef1f2426451e7865a0e1c1bd51a98e36019a8cec3b50801465607b84850159462e1da8402a2fb1bb41ddc7af071d0ee61dd83b90d5145e6025829d091602b28bbc05f21ce43ca888c2d1070544363b38228a1f742040a850f982be43ca86bc049034a47da840c6cb0635416e03c9110a053016c86b484180b643ea41ec1b921f120ee07491a8907312748bb4835855e45e2227c07f089d20ce2c59080905f03fc82d482d8372479a413c1b92329207e0dc917c903701e48ce481585664432031c05700c5017e02b805e80cb015c032406180ae01822f6c6ad0bd917be35685ee82df01ec0b7424580b60912049c0790125025603c809484bf01f412f417180f605c20b9c07b02e5023e03c808e889701fc225424b80b6092a123c05b048d092602d8248828f01640a3414180b205020a1c0590285051602c8144827f016409f444980fe1122226c07f0899024603c80908a131abc284426180fa0982368c6ab0da1202e1a690288be31ab42f845e98d5a17a22f5c6ad0bd52026413881a8fef209c3fb4791904e1e423f7c8270fdd1f9e41a88328f8720d43e1477f906a1dfa3aac8350ea91d9e40f87668e77207c39d47b9905a462a3d8c82d0f711ebe3d887ae8f3b1ec43ce475b8f621d6a3f2c7e70fc91f563f387d48f8f1f9c3e347598fce1d62401c81510051fe640a87f88f8b20543e247f1902a1fc2385c8410e151ff642087fc8feb21043fa47a38f46202a3fdc7a30ff51f863d187e08fb31e8c3ec47d18f461f423eec8090fb91f5e40487d68ec720243b14015905e00523d9c82f0f651d9641787648ddb20f4376483790761bb2419c8330dd920c641886ec903b20e43764817906e1bb2350c81d0d411c2e40b86a0802b1c2c00a516981ca015c8b451b580b646d2879c10d00b243ca085c1b7021546f625491bca3ff1b1c36e5099810a426216cc08505b102c604080b0815b02040564457810e115a138c08504e109a6042826884d70214135426d810a09b2137c08504dd02ae04080aa8153020405440af810202ba0c1c083030541ae1de906aa3fb05ac0f85169a2d2017a8fdc1cd21d5042e03d810b030e05ba8fcc7090de91e0640a87808b8312242e051f781e6020405580a9040e47b410251f58e0e40e28f9c1cd029d47c632f82a0a3df1b1c36d4785855e03ac1c482da8eef1e143bb51c7839a471a8f6c707207547ae13990caa30f032433e51658382016c1809164a1a716943efc4f50ad11e863ef87a08edb0ae402d81c1230e434c3b6881f0f3d1efe3d187be8e9720b43a551e980f203841418039011d479e0848159027d479604181d72395478e03591e180860bea8efc1cd061a053a8eec0ff05820ba28edc1cd01b1476610c823ea38309d48e0472d808a01ba061c0c30d0e1cb4416878305bd475e25b80d8a3ab187484947338e66030a8e9c04520c947460229082a39f10ec03751cd820612a406c51cb820646ba888d1110125472621a806ea38f053c00c906480eb011c03a512b808244aa8e2c2c505d51cf6404873ca3871a1c26551c195ae0d6456a51bf86ca)) (q (ReplayFast.packedGroup 6 0x3f22425c36512711f969ed93d92142243a045c08b0fca4f6c2a8884a90ef163424947e58b4e150c792436381a2033c0668085070a19ec43d83651f9221da045c54301163a7446b408b8a8615cc44a8349030e4f0404586571d3a14dc4868087010613d488f856a811715cc2d383490d56021c0408077010a020c44d88370fca154429b892b05de15cc12d89391e623bfc7338fbb06c60d840458189274a126c25085ba9137021c04086450cb21934483889b123616241fa849491373a7448948959d3a22e42a188c10a6222f20c3d3c1065222b444a888710fa220444d80cf0042093c1cf83951c8a21a49ee81869e53020404288978cba4ef20c3c1871e520cc444b489b81020214151829f0c8a197445382271142226c44085db0c421ae48204e459c8a0bcc0408085010606ac0d8839f0de60a8a44ac895110d4f6e04080830b1604bc0d853d98102020c9ec53d78b064bf21bfc6ab06ca0dfa728ce8b04fe3e6a719c6ed0eb6066244bc081010638cc7944895865222b472893d727b6021c428929f1d3a225c29988949ce709fc13a8e72a7b7033406282069ca30ca445693d71ca24f6c434818727bb3a7476e53db84b624aa7cac0d1019a021c04193c50b4a159a495c8610aa224aa72ece5d04f23e52793c5db0bd53ace12d81869ca31c1c13980cf019a031417483850759061e0428f27030e06240c78eb2830f3c9c04080851c3e061c72853d78102020c9eb93d98b0e08040d753d7a7b2162c9eb53d98102020c0d8812f27af3c942a190a18a962172792c8590aa2243a483c64d120d3a7604380830afa3a72362c6c521413b7600f801702653a7627785689c8b02040428083053e0a941cf86f3035d38ce72283011d3a3b740c88e329d5704d41824e458102020c7928eab032239129eac81d0e221a2a6ccc08501060ce46cc9224a7a7193412d83390c7a4f46401879a9027204c40e53cf903a1fc42f44f27810202140418e471e4e064475653cd900618f29e4c2a3019e031417553bd84720a9296fd2df0c794eb618293c90da124f641f86fc92730d249d648c1810e4a7c46048cd919a24f432988c6919b191c32688cc926b24d43278649127924d649a864712713ca604080831d5f3abc9de8eb5031e3952387c70f10893abe7578f28a797194441b53c98e2620aa9e3c4e50925447e2c78365223d4f1604380830fbd4f0e017806122ce206a9e0c01f019a053a9dfc0cf018a0ba2757ceaf0322392a9dec187031238929ddc2c72773087c12853b7a1ce04fa9dac2c121854ece5aa8b41079a2cc29d8c4b508254ebe32686710fce210c9c853ad8c9a096c418912506654eae11186a8a7531aa41118344a74f01f41558734a4d30ed493453a5821a43f29d1c457274315fc99c539f80fe12843dc539d857207248874229842608a29cdc521077e10629ccc1cf039a3c4a9cbc16302894e5622d84671d0d4e4e0ea833d03054e4635d86fca71f03fc9c6c1cf01b14e2e2c2847b0de94e2607f938783a203629c2c4b7082d4e0e25484e0a7030afc145937f843609a2681c6250c42340a9bec64f21c133f630d861f0c2e33f281fd03f0da14dee1a6838ea6f313dc29183c10d514dde205802aa6eb13d497750a98b0e42a22f7c5db0bdd4dce9ae80d901060d129b8c45d08b6389a9b7c34d05ae41229b6c68d26d71c44414532ba6560df40e7931504094da60b18e14a6cf474c17d53658aae1f643905363820203cc71553618c72448a9afc02f08ba02420b7c1bf021a05ba90dc2c3070500f601e921aa6bb021416480d88e731094283873900c14d6e084810d1c2d1ce639c8120a1fb016487e535980a600aa3bbc2ab05b61ddc12e53578556085413a825ea6ab035c0658251003601ba9a9c68705bd055e0e9811502ad4d4625a8416a64312bc990534f83aa0cf4164837a85b30cf416c534d8c7a4d2e1a9934984b20cfa176c0f501590b9e17680c905cd3f2612d86671f914d1e1b6833ea68b163405381b2a6870b0c1c25341875e4cfe92085d494d729ac1a78c42a1c317642f547f58c221fd43f546e58dd21b942ec90e0a67b1c1437a533b8b06143a99cc4f50ac94cde0888182a66b199c37e533387d2145a998c50f265f1a9c301532d89de42f2995c1cf26530b241c1532789de143a988c34726214c9625c867ca64703dc2715321877a104a98fc5e9080f1fbc40043fd87fa0074203531d81ee02b298dc6db0d46181298cc7030de94c5e2be84ef0a214b3e32492cea62b05f41a253138aea0f44236463f8c8e18fa988c359066d4c3e11c82faa61b05f40d8530b87ea1452984c6cb06394c1e1f7930589da144a981c3ef0a2d4c0638385caa5ff20744018640a5fb13b428852fb8b1e42e297cc3f50c1118fe333863ea5ef1c1c10083aaa5eb160497752f38eb220da978c7fd0f814bbe0be8564a5db0fbc84852eb8bc200aa974c3eb092d4b9e1648380a5cb0f5c3d987caa5c71314235c65108d54b862f085df00554b262b992c8a5bf1ff441852dd89de158a96dd153071d4b660ff81f901b14b5e09782faa5ab0b5c14352d38c8a1bd2968c21b04d54b2e03f807925954b3e03f807d258d4b364128800a597131423552c980f601e41a781e9032d4b1e2ed8640a58b1c1c37a433b85de0d9419d52c38f8a1d5a960c07f09461ee295fc08101e6) (q (ReplayFast.packedGroup 6 0x17aaa6ac6471b19534e3599040a9a30afc17554cf83ce270a97fc6ad25fd53360f48194a997087c1638270a99315042a1852d19e5531e2a0852d13a1531629b89eea987072c10554c18cce0dfaa5fd15d0df952f632386491aa54bfe32492fea9770c047d752ff8bb64bfa6c5cd950c9e362a9fbc0e927ed24962bc8924a2b706f48ad522f81d248ba89ac0e9226952e625993a28feb18543fa50a18c2e42823b3c0eb0ecd48f606f923ca8771aeca1d53f381f201ca739c3b327e539767398e5ca7d301e49f453d386924f4a9a9c0ef26a54e7602d939ca3fb03948fe527f857249faa5bc4b72515510601c9440802b016c00a54b5838605ca949c1c7252508a601982289a07185c681522b81c648aaa59c10327054e3e161938ea56f00dc95b52cb8ca24b2a930c0e324c120e60768838906b03ac41a54b18946113aa51c5812945526e2be949aa8cf126ca335445806e5112a0ec58d28390d8e3638362a95f07340a845ef8c9217ba487c647121d4df630a937ca95b0d74856511183ba44429bac58126e94a8e08a92a2a4a3074492851cf81f6473a40dc0dd103552ae38191fe835301240d454a988fe0a54a52d4a1294a02b2977c45700520f0c977826ea94f100428754a58036007413580d708ad528e0be8566a9430324065826b0052115aa4fc4b905960362a4ec2010ba1526e0be946a850f40f4143549989de4ceaa4bc2c104a9525610c8252a927193c2f4549181ba02448b38062a91f057ca13532b872e4caa057c0f7015d52362599196a7bf085c9ef4a6b94d60d1c1a58a7aa9170d1c1a58a7ca9133ffc80486391f7934ae69594890ca2193c69454899a56362432a8d349a57191c32586491a55521e5e486531ab921964a8894d0a8e257a42dc5830a21216643288590a62216aa42ca1513d60f444fc5483820603fc2e654818d961052a3fc64f26fa17ac697c5db1a5d51de3119476a8fb19ac3338d00a8f72cfc30d8b38a8f303ec17554778c4e2deaa3ac3d1079e2cba682c6150c4618846824cfd99fe33f467c5135885644d2a39c745028951c610982b904894ab607892aca8df010c831546d843608faa35c4ef0ac951a61da9228a8cf0ecc22d8448a8cb0d141c25099843e4262885c1cd01e6442aa31c11521b119de0ec83828ceb19d406b86768feb17649be866b0fe945b615780ef0d1245b2a30c213048a08b4a2fc7650ed5517602680a8a8b701ec08681bf21d9516629985390a7e353aa2bc6550bd1428635a85d921421b42a25c65520811d9e0c8944a84571c9c3b3822aa47b00dc91e545584264ff2a29c2ff269d514632d9044a89f1a94190544d88e21382a25c283011d512616b834d0725511e2bf8492a88b0644a22401580fa085c00a544581be024291ec1912479510e3538514903f0c0440f54418506024aa1fc213048950f612d902aa87719ac30754398cd60d749c85437a7ae1392a1ac0e7055a1ee487e8717000a017aa19c2172051444e15991128e2b1c548a4543182c206e40fa542f82fa0d02a16c5db0c9217aaa15c15f22ed50a62ec85e8a84f0ae48d154258b124bf2a11c73f027d50862fc86a8a61713b42c4930aa83f1acc37d541d8cbe029c24b541b86b242e29d2c1bf274950662be86f4a82f00d4030941587ae1ecc38c54138cba1bd2a08d17f0e2e090c3dc4dc39b9e05746e14dd182c23742a07c24b0e8a051aa06c35d215a502e1c694098f5e2122a03c28b05c950162c086f4a80708e417a54018cba182a9ffc01b049d0dae0dd836aa7fb0ab481453fb8d4e08929fcc2130576091a9fbc4c92427484c3e653f5a062144a9f9c49b08b60f5622483d527e31ed43de53efa0ea104a9f6c4b708254fae06a80cb04194fa615880e1221d4f9e1cb833ea7cb03cc0cf80a8a7c713dc9f0c3c50d514f7e159824aa7bb07140a352a98afe114495453c1a06e172a9dec6a9263f12cc1e28456a41b4b642e8511f84a2008406c50a190461fb42f44fc989da3eee36586a89f7348342224f25808601c278dc4f108013bfe2ed85e88ba3161c2e84ec189ea4c842b14e45839e4d726ccc7ff0c7524961a8892492631bcc0d781ad009202b2492c659011a20743e2846e923f193c33385db263e18ea489c12905f5243e33285dd0c75243632f80a70545241e1f083f30055231e1ae937a9187013405848c187520b5434648819f3e3e9c31c8fae90f71fbc408484b910e061c06780cd070a229c06880cf11020d94450867b0cce3fd2045c08b110d1da63b480628117061c440884b011621ec46380d1019e0334461867f070a19c41b28ff490f7061c383836510f6096c8ff89251d3a246c299886090f7033c0668085070a3ee2045c8810116034406780cd010a233c4a083850cf621ec49f484b9d3a022c46088cf12622204490893f0ade1abc42548df89861a2a460c705030e033c06680c5070a0ba41d448bd810e020c2c08566912b2254721845b1c7d225622e84611e350d8e06880cd010e020c35285a50ad5022e043808b06c6237c74e88d7253e14c446d43639d3a0d8a3f2c2e9075d0d8e44a808b030e1f941b180cf019a22f4460838506ca03440678085123e19ec7e4484b85de212a460c25b0c9a0bbc1a48081003e005c04285771b32399c0c781331d8122f648d854b10c122e626b85d4913740cc37e487b86ca) (ReplayFast.packedGroup 6 0x585437a561782fa4af497a84512b2e1692b0ac58102fa0d049949597039e159c23f81aeac2721ec34855f782723c1aafac0f903654f3640e85db27994cce2c6812f2665544e26895128fab14243ea8efeaa7f0ee4200553daa7a54faaf9d281083157763569524abb71f542f855d1865257daae4d5f319be14e44e755c78b1e1c52adec17d21120bd4ade94512b921b641a083990e1133aeafa8ceb0a66274aaded5bd02fa422417a83452af60d042c096132b8e1c2437a92ef2b2e5774994820d2bb6528606585a4a5df16042b392ef294a528406a95a6ab8f0d041a282c921120bd419295d1070618b406381cf1262571ab09c58102fa0dc41cc83970dea24c406594a121a6528ab08c54f19d1583e38887aaac1b13dc823560b81aa138ab04c2d7163d581e2a58970ac0b150c5ac56038d8e580619286deabff2dbc2a1854d19c957ee27b86a8ab9b57ecae655fd8cce566aafdc5430a9a2cc2ae6d5cd16a5572632d95c702f257c4ae195c90c0618141f29046abf3111c1e3848cabef422417a481385ae204aaf3c32505ed57461a090892ba20bd419295e6abeb14bc2a489fcabe714d42a789eeabe304ac11e82faabdf1c1419486e0abdb574c02681b0abd7199ca8755e9860e0cfaaf3d329018e073c4985329868a4ca41a055e585ae1a32af1c6a50ad157862ba8d22abbf2b8416b8b22abbb565c0d789310192032c1a09247294a434a8d2c7e72349576e27a86cb2b1957662588456aba30d141a082c92ba1575e33382d72b35438e10d90e2abab09641a255d3835a06c407980acaba353c413595cf803600a41ff55c7ab8e42243024bbbab9e192c3268bbaab9f348432c8bd6ab97572cae055cd8a8e152c4e95487a90e191c3268bcaab9715142a48cf6ab9317842ef95aaab8f1784abd55c1941e27742a089faab7f114424654fb896216929e3c081010e031406893c6a9935704a6494fb2b7d5716112826701b15706ae395c52b81571e69d8d4f0a763382ae2c5310a8e33aaae1c083004255eaae0ccf70a5e3592adfcd450a6a33a2aded5b507f60f9c2c5812f250e0bec11a95aaab771774332863cab731bbc30155b7ab4a0d040e781acab6b04bcad9c58b0a2d56c64c9853917a556be0418085068556b62a885370a9a2742ad5c02b02f255ea808d0110a7e154c675501193a614ec4fe4f7fab5640442dc8f7eab5716c42d78f7ca50f020c94355a98bc20892ad3c20d035d56960d681b101e60832871c2bf04d5048609090e303e1568e1db8456ab43199ca0f558d8bc21aa26c4cd890c9619343238bc0a69b1774338934d27212fb6ac6864d0c8e2fb25f5cbeb0c9619345e14beb97d6196469b559f83fa0eb2a05d40b0df956762f093eeab374db48a455998cd6186c345559783ba0d02acac6670c76564e34c86fcab23202c3c087ab0719563e3f387a7072556366ca865317d555169a3836d2a8936266c48d350cb22fa2ac5c5730ae22a826c4c6510ca62efa5efcd890ca6193c5ef4d899b12195c5f45589809202a2ac3c1e7032953362b994ccab0b0d748a055838c92557aac0c0492aff03d4054557d87ee125aabdc345068255e6164826aaaef0f1c28a5575878e40faab9c57d09de143c98b9571876e55be0288400aadb331c2b98a86aad70994152556986ee0cfaab3d567154a15c456155678af215cc69250b186ba16dc2d48d1fa1620e3a54ecd1f0ae215cc54e55658af228c268fcd1f0af22af2ab1c57d09de014c0278514aac30d74824555f8ce2550c86ed0dd2721557636486a8a9e353c4135555b84c62432aacc63b21ba507a81fc649207e3bfaaa9d54321ba554aaabc6570fcd02762c6809ca9e31784a78555580a6100aaa9c6710d761bea9f1c6cb27c5554636386a8aa9f0964963554d8b221beaaa5c575103955263fc860ea27f176435a913ea5d7182c30283f925d542de1a990b6aa8f502ca875545a1320c6a9f0d34b0df90f0e1e193e0aa7b1924a9e55438bba19c431d554186da0d026bbc5b31aed54fea9f86570caa2efaa9fcbdf0cb234a2a9ec64d0c962ef281ed03d05112a6e04688370f8e11b254cca9b2a7a2a642b88aa8aa7b15cc2bc8d0c953715d42b7857715352ace55985791a2954ee0f4917caa730d741c75537894e172aa9ac2d5054554ce32586491a3d54c607b80aaaa5f0f142f1552d89fa06042b2552b894e115aa94c6552141549e1de84af08ad0eee1dd8848aa4b176c3248e99a0e217aa73cce991cf21a2474d5523894e1392503c1e903ca281aa90c6210c4a2a52a67d4cf1501547e06a8382aa3b07a44ad551ba53a173aa8cc6350c15545e15f8270aa2b07541c0551389b20362a88c4f700554b1e32492c6aa1f1afc1ae86fcaa1b05d40d747d58faa1fcaa85c61b1faa5426a6f8844aa0f040427255058bb2185432793ceaa07436ca80c80f0d153f5635d866b0df53f4e6ae866b1aad3d8e7e98f630b663f52a7fc6670ce235faa7ec6670ce23562a63c545298d53ee29b854d19bd53e601594f789f21aa2a7ac649198153ce069820c8c871774338864298ef0d6463b54f184361822a77c4d70b9553b681994dca9d70fac30454e989b2539e1f68496a9cb18fc33394e39006211c37e54e187f208ec30454df904a4522a6ec66b2721536e3f388232291536632786eca9af176ca694407880e)))) (q (q (ReplayFast.packedGroup 6 0x5bfe1ac940aadfb02040438494adf7020c0438568adf3052cb7bd3b10a555bd60a5831ea48f020c04280cd019e491cad756f381e202b2b78c5df07ce180ab77c60b0c0a177c1ff56ed8f5e231ab70c5812dc15bae10092ae932b0d644ca56e983ba0e02b73d2e7039e07540d756e58bc208cc30256e3819253cab70d3c52d4600aab6fc02b02f20d02afdc6cb2bf55b760ce96db8682073c99456d5836606bc09296d49a1b154468656d98b2e4ce2ad8d5b117b55b5e1f384f10a295b56041802aada7020c04283449f6b3ed46a785711a293ed62b785751a49397672e8fb49cd339747da8e6905063e42ad3c0c5019a569ab5ac0872d695b460bc812503612e261ae835917115b3e1ac8334ad9b2e842b78ba4ad971f7c2b384ab0b49326e2b7857119355b2607f820cad8f04940bd81b0a83f05eca0f56c5857e09b2b61c4f51f755b068698566ad7f011c03856bd86a646dab5dc1d302a15ae61858340a45700ec91556b7843609bab5ac3b700555ace0a0800b0f7126ce4d98543135d5ac61648270ad5f0d9462656ad863e0c6c0ec8150ac1b3eeca7b960cad570b3412854fba9f615a2b54c34706b20e3ab53c453091943ee87d8318ad47160427e817b2d465a96aec8568ad471604b3f856508ae05ec83a56a182ee15925fed6a1208d2fce5f98bfcad43049417b55ad86b22fba8c4d69523122bba808d5ad20215a7e30285df0bc20becb4ec125005546560269194ad370354209569980665182b4bc4f52cfd5a561ae836516095a161678250a86b016ca1a5611ad0a5692917c16b245d2ff6625836517f9572e7f785b91ed95706ae595c12c22353ab49c17b0ad15a461ac83470dfe457419b4cb5ab8632d2a7bc6cb29ed049e2c590310056049c28855c984720a9a43bc0a710ed531ea6395c897ef310c1b28bf697e70d741ac8bf2ad1f16040bb8568ad1b161c98c568b82261aa2b44c6b32ca14ba62c692e8ad0f07442d2568583a206b2b40c58d254951eea3d8b3cacff16042b1567d86b25372a84c09b035d507e27e8564a4875424a0f4cbf86de490a654c587258926fe654967d0a9214bc4df4ca99952323429e89bc996b32fc65a55c3ab8614c4ae1854b137d59f64dd8533191d59ee97a94a32c8f13ec22b5615ac8e5852b29c6b3207d141635986ad207e1414a6d561589a65852b20d6850a62152c50155c3995214fc4de4d75acfe59f42a4853319e5134e793817d2c820d0484d908909a60de4ae182f49ac3358450f85331ae932fe65f8533139559060be83412ca60ddcb2056778e0642d2b0ad6150d9e5994b3b96152cf6260eb4085470a96260ab40cbb10aa6261ab3bcf272c2a597cb3b49d9ad02151c2a589d8ad0333942a989f6acef3c9cb3b84d719de5a1cb4089ef8a8e154c4f75681ad0e5a042a589d0ad0f14c429d9680978b2f14298854b13112f165e2853f130d5a166a0853f13ed33beb4285470a6233bab42cce50a763502b41c4750de9594e793959703f21732b1cd0332a1d5856b1c967b2c2a597c7935615aca63c9c2c396152631594e5e9967f2cfa594c2a4853319dd594e2a48533191e33c4b298c02ad0332346739653180159fe6a289fb0a7a33a2b3ec9dd0a5e2812b3dcf2709ae59de79396770b9a59e6b2b9674acef3c9c0fc967582fa4ca25e9cbcd17a614cc4c9566f84b259bab39c17d0ad159c624185d4acdf111c320566d8192031c1c1566b876a1052b34c5db0c75599e30c8d92accb04bcb175663878e4282adec3d12b795986332860eac531c1cb14565f8b2e4dd2a80c7ed2a015976383965b8402161c2ea5659833e1752b29c34d2b8b1afc1ae9652ab87570c1a0957b068a0c1c11195c4acaf05d4acb56558b1e173ab29c66705ae502ab28c6bd0d7e30aab27c32907555936a0486fcac971bac1ae83bb2a1d592638188b8ac8f05f41a0836f06e25902b22c35d107e5372b21c8430df95906ae18f2702fa426c06c84510b32528ab1fd31d255d56f61e78cdca5df162c2884f27a5de3c9cade52ef9e4e2dbc977963f025e19242ed86b305f6089c82086211e4e2dc2b1fd2ef1e4e581c5a9563d80a61004b1dc029047d4bbe9778f2716e558ce31095092b413c9eb1c8f270a8658cab1cc12f05f605f484456378a6e15444b7563580a64872b19cf272c6315444b64f27a5de2dcc79392ef0a8a25eaa92c54513253c9e9778b5c880f089cb16427d8cae1ab413e87e71062549440787fd0d1a09d4adb427d880e203c3f690db1e4e09f4adb49fd8a9614c44fe562f86560bda904c34d24124deab16c32b05e9226e44d880cac570c94b0f554786ba199caa355bdab7a2daa3eec7330fba1652b14c6610de9589e0148418ac4b1fbc9be4ceb99d62d4aae8c705065247fa977d2ef02fa5742b11c13915a5588668c853913c9587e09782f6ac2f0d3490488c697c3089c17a44078bb61a3413b8281080e56da5efcbdf0c8e19343248be0a9c7538cadbc5db0c794bbe977817d2b6e1b1c27a93a9a75255eaadbc17d2c2e422427d95b705ea0c9499480d5082156deadb92eeac3b16040be92f50ad2565ca7d52ef82fa0d1484492ef05ea565c1929328ac3741c477f55b782fa56dc8449619864a0bd2adbd6190b0205f41a095b72af64224994802905ea031cacb81cf0db244149ba8567035e11f47dc56198b02) (ReplayFast.packedGroup 6 0x235a42cd7f70b024a1c06780cd2fe6080492383810106021c2b486a5003e4f140a88e9d063a0bcc8ab97e5018a005c03583630d9e37dc06780cd07021b3c5e288592b865fac29f82d718ed37de066801f02a2021477e8df702c62162bfbcf292feb5e3c1b157f38b023e52456ce9d0102008c00f8017004204cc2c096d486c722b43098362afe31bc4ad349218aea2482bf7c57b0de95fb632f9044a6df194c9b757e99eda057c7844dedada6221a6f5c0cf019a5fa26dcc65b278e0facb7e484bada6212a6dacdeb1bda36d413a8db89bdb09e413f8decafd702040428e68ad83386c2f38e2686c70344066808701060d8c84a86db0de25b021b1c08701061a941b1857b0ad1248674e8920afd35b4c1c057e7831207c2bf2c8a12e52096c4434deb9b6e37ac1418df6a5d7196c97557e3a64249dc24957e18cb6180aa21c58907ea510c97c57df8c9615e43f357dd804e13ec95e9773aee6158aabec09f0cbe0a941538265020655f4015491f892e124c1e38447123d5f6ebeb97d984ca0cfabebc02b03020d02beac2a52fa703d4055564d86b25934b5457d186a215cc3f357cf87a23bfabe6d1d1075d5f2e1cb9110af93098c19f554182fa5502be3c2010b9d5f1624292baa79f17649e757c381d25c42b0dc6492c354b6e35c92da9a9335242a889f4af83150c2a58a08af7f152c4ff40c381de030abdec6bf06ca0d2c49e57bba66a4474a1657b99f5a3c3c1808ff2ae831994ba0890ea16f0a8485b833ea0930d1c82447f185aa1fc2bdbc05105f55ed6b45802aaf6709941a2522180364882bd8c04901615ebe1a6838caf5b197430257ab81f2081abd4c58907ea143abd3d4f700555c0e25c9702ac27584c2f8559783ae565ab30c61d2cc15dae07386892ed546168c2917e824304240dc8120ade7162cb9f53f18766112c9f883d680830104b79535380964c7289ad3d70b060144287446386ca0bbc199435b8cce18f2004c00901d2018c39087d10e3e1c34007849f0d0e4d4c8e1873105ba44d41ad846508c64822bd2c65b0c155c1e08881130ac935be2c585149ab702141659706943735bc50d85331ab55e8e15c8248a82b00d41d98461282a5e8606e8062af3f0b2c138579d8c8e5e74401863b2b2a1a5441f579d908e207434986fcaf3712a420b57998b12145abcbc5cb0202173abcac6af0aee1f9a63bcc7719795e4e00e806eaf235e3c5bd8b870c2a2e029b5d36b0d215e3e1158b790c362dd2115c6170c422dfa01cc039050608ac0704789806601820f9c1f30ec61e226e8c16b1ba1373e0b581611b9d5e3612a8251061e42eabc5c02308015e26017808eaf0f00bc01c8df0af0b04340a05783821a05c2134d3ab04d15e069d58270a30b461416d577f8ec607d2bbec43128d15dee0178060aef3031c06a84e0aeef129cad1576d80325db219ac2ef06695dd68d9833eaee7075c0c1577183b60552bb7c07d00f6391a061c2b101855db60138400a37306e48dc813eaed70aac16f4959957e25640f68a82aed31c0c2ea522781da489abb3c10f2296053aad2d5a5039a06b2b5dc1152d755d9607c820caec712bc1de8418aec34764bafc323009e0bdabaec60d27f21dcc3fd8628aeb70f142b485650c0e57661db95d8aeb31a2ca339668aeaf043c0a9575583b20552a9bc5992a6e158aba9c5650ad212c465f8340aea3126c265574f8e0647baba6c6c70dbd0f1635385650ad20f14aec5539869e54e2ba5c12f262d2f1e5e3898b0a86261aa92cbcd2a4a2f6a5e3c5510a962f1a5e9cbc517a55d26335861b06fd5d1e333950128595d1633590e12e721fb4460c353101e230263dcc7b06ca30b2b63d6c726695d0e333903f2cd25d0622d868aad8f0d4cb63573fa062143ab9ec375074d09061a9824106350da60e4836921a15cee1648384ae73537488e937cae6f0c8c17b573586961f9ab99c6ab069615e4a6d571386460bd2868c0ef093a43423f8c5db0fe2200cb8985eaad7b199cb5e83ad05aa566aa81d5030c755cc602996b4a64711dc99153cd8d5a4f32b97cb391676199459e470f8d7e1c3c856572d8cbe0b9a8e1c0ef23851cc602b8730ae5742ec1295729810a020414f887ca35f03f40ee91aeae4f021416380d8a4bf1094230925eae4b16c40de91fc8e7300c439c5723837e05021cec39d0de951ae2be946aae43039c031571f8e3a0182b8ec7b507ad5c6ea0496a8ae3315c43f35071a0e2515a9b5d36b0da1056e0ad81591bcd5c5e351831eae2b0bbc1aa8302ae275384113825905415b1e16a83a8a99b0d3ca6654ef8b0a53ba3fac6bb0fe91d9e01b8766a6a70ac49a956818b025b1ab39c0a72d0159262c29648acd31924b3455b78b0259caa70c6492b6d5276383949ca883197ca704eff8c923bfa97cc65b25f103860709440adcb10dca5952b781be4ada965c57125955b662bd96d8a83f1604a0f54af8cba5b92993c57d264d504608794aea567016ca0845c181ee17023c5c0590f1512460dd92b2891f1244379848eae23108401a8060a74b01ec9d2570f808a42caaabc6ad2aad5c3617182e101b14236028908d02655c2e021806eae1301441ff5707820244e2b82c2270be14b6e96d86d0ae070b149c455ff99de165caff4d37ae0636543288d36ae07191c3258d38ae030a9c15282e104e1569e04180812b4d)) (q (ReplayFast.packedGroup 6 0x36c2c24d36902d6073470c53fd83b238940ed97fca46b43e470b520784ae01f470f52058d0a0b7a3d1d0531c4d09261b180d926ba0aa416682c31c3e3874710807d042e481c12380e727fa1dcc12487a3085a48d47158639240a38a2c23c2bb093212d425484af1c5a38ac714842d01d260242c984ccb00f00940ec9806b08b12dc20c478985561e24710584384ae387ac20c0ff23b560fe24d983d8766112ac1dc43b1c5d5d76bfe8e30a7ff60ec717804701f24ffc71681d106c612d406c82cf1c6246ac71086852e4e387c8e98e1b053e09d457453ffa7fe011cc0b9684a7ff38c402393ff1c8b1be471240479c3a60ec71780f91c8a38c4c1e8e2123a201cc0358e1b0836011cb60975d0d0610e4715583db07638bc34280f900e6474c20d84351c365b04bae4e459c3a60ec71780f9307a38847228e1f00e6474c21c8e1b053e38ac13a868915d160f616280f9301e0baa9ffce23059a0c1c9ff9064b07710ec9f952938836109c20983b51c4d391625b80f9010a39141658e2501b2476c15c81d103963854716830126b64a4c3a390df287e60ea903c3630c1a481c718583ba3a6386ac1bc1c500b20c04a07910f224e44bc008824aa81f002c006940ea4e301bc6d84313837206ec70a83131c491e2607d8db101fe38640818e2b01b603249388e1d0f1260dc128478981b603ec6d881031c5603fc70c92711c3a03243c48250a86348dc718478981b603ec6d881031c5603fc70c802902be06e402b80cb0826106420d85190f1216e438b871d0e361cfc3b182b5028a50c4712983985fe0e1cb365837893612747148e2d22525d8a938c07d02be06e41599271107a509c17f849d093e388c7128e2d1c6244461ca9110b06b057c8f3c14f1c2946161558275230a479c12e58338a4a38b28c7c49d231d5cee19e81dd2e7560c671190f51c3560be07c8e1901fa38ac07d8e21087638bc344816112f15ace3e687c90e865acac16c0fb01b160ae1969829830a060ac13c1bb055e1ee215ac07d056a443a826d28120994d661dc9358b04b45fc02f8e1b005a086401a802b0772389ac11ce23061a3852c10c67d1c61607e2e98e30a7730aa415582ad1c3e4ee470e581d80665ddac0dc3951c45606624f8e30b02f086417d58158442087c70f8227019603e407e80fb1c420a7c13a9815087610d471786072d822b8ac0ac21f1c3e09d47158e190b7200a420891290b9a2b82c09c44300e5603e1cf8e22aeef03a403155ff81de1a24266557984ea0b72a19c30d1c4546be1838e22a2630ecc71390b9886a01d23fdc07d286519ce70f934f1c2d18ae23897768c5303ac0de90ce862b0c5470f91130ee61e8c33986390ab3157c7144315896a0774164935d067a03e42ae8e190372385429292a702ae156418a809b04d1092605a860d22261dcc3d182490c72603c714424986a61a143068363055a48d424f84a5094638ac7168e2903ba18a400382171c3e0b2495c91af1c3236c4abc806304921c7c17f870d22620e0a314c3bd1c5a1a1430682ad1b2e41f41238773225e1fec3c3862b0c520b7c3598657069a44842b690b91b6210e4826851d0a2257fa85cc7730ff618ac85c88490f5e44bc3c382df26f655e68788717260705ac03350cf8d0a1834814807d00f6003470f8e1720fa0cf4164827304d940a6156805b2052433c108821704e655e470f47698c1a1da49815205895e18349ae8e1f042e444c83e90f104ea1c5c70d952708e2389c95a92051b61603ec09980f1c49604e0e481c11c5a60462af8e16b01f603c70b81bf0386385471685252ec5603e2af8e2d038e3854c06d4631c45602e70c8105037648cc7124769800600343b4580980fe126c8d851a39c2a4da48d158078626053ac02c5af0999600e1c48e24a6570e5cb36932ab00310ec03957ff8a4a5ff637c8e2caff70d8c34186851c56388416191cc83e71e141c481bb03e5573621993ec8137026c0d955c1ab9a5702bfcc95112aa150c4af57f785ea0bdcbfac04f0265351e2a585511a8d5fce638854518fd2e2e1ac8b0a97132e245c58365172544a628e852321753bbe6f081631dc53a7e0b1816902d63a7a71cc0e5225111e623c92729c6b38d413f82751c7138d671a82791ddd54965e39524afd71b2c29556a18b025a8276ad3711da93b5ebf58ed708c238aabf5c46708b638a2909c0e924264cbabf2c15f0289589e25b96272d095d4600e8412addb127c94355c380a610129e1c0dd278556b622d932f0c724f163e587bb08954cbe22d9750a6070aec8d8528781d210ac266918d00c13ace0bf83409bef0d140ea833e932b26544cb4c779a1e31da6f6c56f0ae628b2687cd0f03da079c5134d0f964607945184c7792e2259c0f48942978b3e5406c4bb184a20c82553cbb1154e15245464bb18a7a14cc5454a6786ba56b2521c34f068e299a47bd15f160d22b65d88577148522861a6834f148521f607d807290d315dc2bc8d0e86c70d8c45697f51e5237b41b18081010606ac434887d1d66228246bc65b11ad065641b87590329236e1f7932f2675235e2c483f52df921661f7927490af160c9814363819a031400f80171d3a0d8c10281332da65cdc0c382f686c70d8cbf98201117a16042c793c51d3a077cbfb885911ae236c47b853f10ad236ea5688492dda2f1246bc8db0a62) (q (ReplayFast.packedGroup 6 0x49a421d8e271b62015c27a90bb0a5238549b481c7219a5c42938c49f097638a476b91b90c720ecc9e24cf59c62387c06584af081a38a431c92710b5e10ac94f8cf49aef00a420c9763308a105424c84b51c5238c4716807f28e6387410f8e1f0c7235dc21d84331b62389c9b885af07664f1441d4d77843e387c15b82191c360884716927f1c5e35dc6d880333096071c0e48e15300e38926bbce2f1c5a12ec9ff84351c32173430396c11aed51ce03f84b51c5a106c24c927f0422016c15d94731c5e1a0c3b98db127fe38648c7c1bd231d1dce30682bb048e1dcc3e89846a8e7106c21d84331b62389c9b885af006a4fda9adc4372451467e24f84a31c56467c714516982be06e4083800526b660a48b4544d838a1c6c02c927f056a387c38b800b0f720ae49dd8e1ca7fb071402c927f02be4e749fe87170e361cfcbf2813f0a32002c98f96271c614ff693f842b00c14e7601993b51c354c7e24f82bd221d4aae02d8e1f00fa389438b871b0f724e747168e231c4a071470a81c11c2e04540dd8e19008e0e7c0a8859704194a3e3f091cf8b72473c716849d037a45b68b69762a39f389c2dc928f0876473c6d88e31006a05ac34396eca51f0ef420d85b924fe38bc34495ff099e127c22c8e31263e156cc2292358a461aa28e7c41b0b72077c93f84bb096e0b5421d92691b620414713816b2e221c7439087630fa246e4043980b2466600c0fa51b9a4fe12ec7148ed7093613228d8c4b7008e0b14c16801706c6473c717516d8a32165289cc2c522714596072915b82d60182830c0fd00e516ce9d8801d0b6638bc830801d239e38849ff8e1901d60ef471483b51c4e38ac76b849b0b721074413c4c90fb31f2c3dd94668b674ec41de83b51c4e16cc715848f1dae107c4e645b3a76203f4bc94555893e1552125c04705520ac412545558372016493f85b90d0610a4b5984cc849760b4710418b860251ccbd14047831636c4023841b22c9062e0238827085638aa023d8511c3a209c7158047093a38b40ee8e2503b6385418081d11c32075c9ad927f0b72058494791b8808f209c715927f30a238740da9235008e38648d8824b1c4a07640ea81dd1c2a385c9ad8e2d0b66058428d915b21fa05040c582bb0e921f443ec88390992155c2aa86512f2a1accb21424b904e38ac93f92352362011c70c98511c3a016c0da82b90e661d8c1258e1503b638b42d9928f22da07d2947c0c701a60e1c1c482eb1c4145b60ed916d1c59092ec288e1d00b6209c715927f236206d415c910f225e0c04125801102c21e2a8d8c8271c5649fcc288e1d00f602ec70b81d303aa075c70a8e251c5a146cc1b4047904e38ac93f923530a238740da80470396073c6d88e171c4a01ec15c91b0a4ff03a40769856a46b614470e80d501a648d46d89165087638bc3069820a46b49fcc288e1d0572090c712944d2e4648d293fc0d5309249fc71392691c5e523c0019860a4ff00d4c30516da2da4ff47184827904e36c421c88271b6245960638072904f614470e805b036a49fc71791651c4a073c0ec81d503ba513470c8e151c2e4d6c71680e500f610dc955928f20ee209c711851924fa51a47108e27055a00d487b528fa4fe38bc8b28e2503ba38b4a2681d5039e386407284372556385c03d98511c3a016c0da871d22fe386c9478732a55712942508e3130c638a2947d8511c3a034c15982ad251d459693f8e2f30a238740da80d30572459470a81d303b6073470b8e2d1c3201ec072984925563884c2d98650eba6152c32d8511c3a016c0da939f0f7238a42528e31086e618e1de93ecb0b70e1c93652abb092459470a81cd1c3203940ed8e2d036a0e2495598558b6207d2955d1651c2a073470c80e503a6385c03d81db1c5a614470e82b900b606d43ae985b0f714596c2498511c3a0c040da92ab22ca051470b81d730a7146c71652ab8e8e437c9555471a0aa38c2955d8511c3a0c040da80d3284e51c48da80e71c364a3e70f8e2105164a3a93fd8511c3a4aac0728e19039a072c0e78e151c2e3894180984930a649fc83b80070e3a6152b91d0e700cd4aaec2492aaa89b073c0ec8e1902be3852955d2ab1c5201fca26948fb0a23874a478e2d085e019c38b871b0e7e4e7471281d903aa385470b851b26b65c8a955d8511c3a51340da9321083610c4713803530ba38c4c3082ad25563882c30d84930a2387402d81b521ee01ec70b81d303aa6182c2ec2bb0ed1513606a80c7016e523c71684a11c52617420d8427289a389ac2ec0b730ba1c5cc248066a91f614470e81b503b607740e88e15291e3892c30d1a31c49617e1968172b0bb1cfc05b98511c3a06d4c2e8e2530b638b40ed81d11c2a523ea478e18b0bb073c0ec81d503ba386470a935b1c5a209c25085192ec638a2c2dc0b70182614470e81b501aa163c2508e29077a5d8c8d181d32745612e216984ab0b303ac07398579c324ffc6d8520585624812c2ac05f00ca03a421387a31c55614e0e681cb1c2a43cc70b5235839e07640ea8e19246a3852c28c0d3302e0942c27d3ff309b058470c584b893a1cc28b6c0c701a661246d893ff1c3201ac0b0801b1c2a388c8b68e1d061a093a8b6d8491b62031c9ff8e1902c238540e98e17309638bc02d807b00e6106c2d881b501aa10e4715916d20aa3882c25c16b3002) (ReplayFast.packedGroup 6 0xb4470e881f1c49051e1668117a35e093a003c1171c2a041c01381470832104c28c84cb1c5610e46d89369000e02fc05b814121ce1d1a003c027028e104c2658e2b087236c42188e27006a045c9b4841b0832146470a8107000e38b40e3814120ee1c740324007899638ac0a38007022e385400f80470aaa388492081031c4a46ac1808e1c8aab009c0a38413099638ac21c8db1086e38bc08b8e15003e011cc2c878b0372071470c8e2526c648cc1248e308997009c0a384130836001c17f81171c2a5b0400f84bb24fe24bc71685551b624da487780bf037207140df8e191c4a385c9c78e212e76387c2da84331c4e5c4439087d122f6132c2af8ed6a2f71a1ca184559806a484c2ac45b59b6249fc20d8d971c5e019c344871f0e421c343e8976b05ba133426586590b6a4822877c027028e106408b85551b624da493f84130836146470a810720535c8c0a04555804e051c20c84130836146408b8e152d82041c9ff843b086a613c70c8e2f1c4e06e42dc8555028238c43a491b10fa21f8471091cf237124be93f84bb004e051c209841b083213e428c81171c2a0164b6081070b1e071c24e878b1b624ffc21d984f1c3238bc29585cd21fa5acc41c85b10d8e227430d892e8f17009c0a384130836106428c81171c2a5b04083878b028243f483b80032e3d1e2e08b9368828f045c70a96c1020e126425a84af095238b47148e2b038e01fc93f814721fa16ce3c58e14828f045c70a84b530a5001e08b8e152d82041c0038499096a12bc2548e2d1c5238ac0e3807f24fe146c8934007804e001c2094143a7fe61342d94007822e106c0a190770e3a40a46d880071c3a051c710936921bf61640335085a4d238ba3a3c43708624da4717917b1c4d051e01282c104a1001e8148db1028641dc38e874721be106cb6087fb000e388405b8146a053050c3a487d108364ffc21c84351c3238ac71385b923724a3c710814723626062003c41b2d82001c03147fbae42001e00382448287045c70a80270ff606e470c93ff1b62106408b8e15020e14649b481428ff7045c70a8107027e1e2ec2793691b61051e08b8e1500b25b0408380270f160b1416082c3057e38c470e8e251c3e071403e8147221e49fc7158413086e38bc30693df21be10e43a38db126d24a823c5c1171c2a5b040838027003e011c06c982d01b603fc6d88e1902be06e409f878b20ee000c38e902900c11cce25a84b72eb9051e3a19215028d0e161808244822f5b040838027022a385c03d8117070a1ccc71882c505a20b2c1678e211c4a387c70e98590662016cc038e2d297238a4a5a84a121dd1cd61068e188e67045c3998e21022a0b0c71280d7004e106484297fc8e67045c06b8027004a1ccc70e84190296094a399d859070a045c06b81151c2e01ecb6080270e6638b425292291b621cd4306983b08251cd69ff8e1900b6616439a870d019251543fd8e1b1c3e0b2471288350d0a60ec3965229870a045470b807b2d82045c06b80270ef240a620d84128ef31cc4c2e80351c5e1d469348e268e67045c06b80270e650e1608b80d7022a385c0138750822f045470b8027022e0e143a8c1c31c5a1cce2928418870b007c023811701b20e1470c9363301638c4c208e210d0e127c06d87791c4a5bb470e81151c2e01ec3999028870b4a2c714980b1c6248a41c24733a51638a4c058e31022e5bb470e81151c2e01ecb6080270c1a5d8c2098e2f210a106c9348437087638b47138e2b278a36c21c2c1151c2e06dc03d96c1003e011c08b80d901b65bb470e805b0e6e1f449458e29301638c401383850c1a19acbb184131c5e421420d84371c5a20e47154385adda387402d81151c2e01ecb60801f008e045c06c80db0e661d443bc8e25020e210417f985f07094a2ec058e310946007c023811701b2036c3bc8e252dda387402d81151c2e01ecb6081072516052c84283851c5a0cb40e190ef29694a2e08b928ab017045c33d57e58612388a08bc115022e12d4257856aaf4712a47154779822a385c083802506a61de4bf28751301612e471694b506625e8ac05c67d0ef152e6a5c9844b00f1494c2257e58ef2045470b81c100f65b04b768e1d00b65f943999803893219f2bf2c01f008e036c93f80d9095a38aa3bcc01f008e38c43bc80db24fe036471584ab2ff95e8ebc98e1e8ef338c408a8e1703820d4cb768e1d00b601ecb608107004a5e4c70f821706621de413086391c5248a4bd18732a4530454013801f008e1264252849f08ae38b47159513210a48a23bcc1070ef25e8e3a88172af270d0413856eda866009412756c1ad820aa40128250ad830aa470e82bb1c6219ec70e82bb2c8712dc718532ba6d205ac7118e1906124caaa38c5af093a1f84b138594856b4c846d8842b0b5e127493f82b51c4251c471784331c4e5c44b138717291f1f6c2ca5471a4fe019c257849d24fe1c843e884cd0d0651c215ac4af1b6210ac2d7849d24fe0ad471392691c5e019c8c695fe856b36c402b85af093a49fc01a9711291e4a1c38d8e252c4e1a1c15a8e31291a387ab13c1c70386072470a8e17301a3892a47c4af006a16bc24e92870d0e44dc7185473808e05429e2c0570b5e127493f87b90f9246e41de84af242a1f7267acd77225238b4718821f1c3e0adc03e849f24fe00a400d8cf50826))))) (q (q (q (ReplayFast.packedGroup 6 0x389c01a80551c3e01f41598217056e38b425a80d90106008c0438e17083238a4292849b0766516c70a42b78866389c20d81431b62589c9e24055816a38bc2198143000e011c14591b300aa10242068d7720e9092e1708047049612d4b218e2d30363912125c24b01b1094e71780470952473421b824b8046104a0a3c0470582051c88f40b5828636c41b180b51c3a0c5c0a3c2c1028636c412997a2816b02d41b180470c1a051c71840b586c6050c6d88047016a387416091cd04a638aa09fd0bb04a102d61258e3106c6050c02382b72366036470f80b50586444c71290f10e2e050c6d89293028636c4033813f26d10ade15d8363028636c402380d7056e473425a84af1c5638b47148683085a60243b981c30392085c70b8e251c3e0cf49c082131c350ade0a1876f1b61092e1b18047028f0b148eb4143828638c40a3824b1c360adc70e98152d090ade67a8e2f028638c48d88e21028e03f471586890496386c9ff8e19056e1f3c38688351c4a1f348979859055a084c16f98390489092e67a8e2f028638c48d88e21028e03f47158689008a0adc3e7870d20c2092c70a42b799ea38bc0a18e31236238840a380fd1c561a24c2c84b727fe386415b8413308a106cc178839089f60cc70a431580560ade1da83bd1c4e38a420f932e849760bc0384147828638c425b8cf51c5e0d8c02380d927fe38640a18e3105a238940dd82cb1c3e01f48d88e2119ea38bc1678e1d00b60aa4c2c91331c561a2441a87870f0644bc3dc91b5093612741808e291c5a38541de9806828733d47178363000e050c3068e1d2776387c8998e2b24fe127c341824b1c36011410c90c3005603241d883b5077a051c7138e29083656b2125ccf51c5e050c3068e1d04960324c0a8250849733d47178143226638ac341849f24fe183470e93bb1c3e0adc1b193ff1c32011c0a3841b086a389c2dc84cd24e21f3c257870d235655e4710414780de4d54ba84143828612a47158cf51c5e1a0c5bf414399ea38bc1b18047028638740a38e2101f646aa0a3c1431c3a605c9ff8e19028e38940dd8389226638ac24f8cf51c5e1a1471588a51146030a0a1c1431c5a39142528cf51c5e0d8c9ff8e19008e18a471082c33059050e67a8e2f06c6092c9ff8e19008e050c05f81bb036e389470b97fb0629050e67a8e2f06c6092c9ff8e19089e3884c2c86850eda20d48308e251c2a433c24f8e2b0872050a3b6c05b19ea38bc1b180070f0e1e0c89792c1048e4fe471482111c360ef4022802a889f33d471783630496011c07d91b3305a387c1618e25089e0c0409f8e14889f444c3b587bb01f6113c1c391130ed6445c10b835904ba09cc173444f8eda385c2af8e29094644c42275061a7fe386400388351c4a436471144438886418286fc00728e533d621d888780e601c406597508f4338843449859096e12bc7188e2904a2086410f8e1b26c2387a129c1451c5a127493f93b51c3600cc12984b71c620dac717842d0d061e7e03187210fa260121b5ccf504a1094e3fd8047223d051602384b5028a0b043fd911e828b10ac25a8e2106d6106428c8525225238549b490df0e2e1cfc129825105fe0b340a281c51c490dae215927f00520ec41da83bd1c4e38a424d93bb2d0a387c71886872b590c5e02387fb23550c4e877831305fe3884c2c8007008e46bc712838906d60c5c711830d061e3854c129169276d0dae7128e1f0106385c1a18331110d0c5e877831305fe6164003832d06d61e7c3d0871b220e609418b8e14a1df057cc1147fba92e03fc70c81031c56388c17f830d060e38549fe8e2482770ab4c2c8007008e1c6c89780670ff64da417f814e80bb0ed4c2c95ff099a38bc34395cd1c6100567138035085612ec02e917b242638a4004844526410026390871f0e1a1c5c39f842b055a616402384af2ec649a428c8e2728e238b42928e150f0a38948bd82df070e002400a9249272d00560df85591c2d002601a871721e21c6421582ad30b2015c6cb82c905a2387c718807d236a127c3dc8009027600523c2ce15038a468a3a8c4251c4e12a4934427784ee12b48c345b7a726385a13bce2f1c4643bc71098131b6246e470c9859095a12ec0b5875100ce1c7438f87630e1a09dc256804704f7155406c4277b0b2198c6cb82d10596389470f81bb0f0a20d41c4827b04ee07d42db93d4a373616425691b9239e387c38b91cb1c3a0b3c33f51cfa7fe36c408084ad000e011c3a8806700c64da40168035006647cc0a88e271c360c4421e85ff286e48ea3a8c4250ea1472e00390f1236a0bfc8f98e15060244dc71251b9808e356a89cc3b52b9943be71784ad02060b1421b84e1125e388c081926d24e6197c174492f89c21614272476f86c66164710927f1c56011c02e80b52399062ec078e18816b36c4c2c8e21058a38c41618e25016a04fe00380472ffe054205ace1526d2616471082c11c3a0b0c7128301058a38c430682bf1c3e444c87887170ede41dc93f8e2b016a062c09f8519000a019420d842728d2389a08bc2c1022d207e023871f0e1a1c5c02b836301b246ac16782cd1c4238c4712985925820d7c902478b837a4e7a3a3c4371c5e0d8c02395132a4d16d608191388997155402384cb058a472a2aac0070042005c01183631c5e10dc9f744cb9c3236c47109803059e) (ReplayFast.packedGroup 6 0x36c402a818b1c3a616402382611c2a06fc0e38e171c5a020c91993691c6210ac12480671c5e49a400a42618496389428c82151c5609740c58e1d00aa61640a18db10a4a38b4995842b0b5e0ad409d8e290f9a132402e93708497030c0e281c9089d030e10a8e2b04ba01540c58e1d055a050c6d89859000e011c0618e1f04c2389c01a842104ee1cc438b807f001a43c47148245095e0bfc9ae824a84c3030c70f808504ba01540c58e1d055a050c6d8985900ae011c1da8261221e01fc71484af01b20b2c718807f1c5212bc0c58e1d24d222743068e2e84c309ec209912f028636c402b805530b209740c58e1d055a12bc714807f0e5e1d3425a8e2d273e1e0c10a8e2b096e38c434382df070e035c0618e1f008e1ccc712838325ce0bfc196833d048a385c008817281870854715825d00aa062c70e82ad028636c4c2c8057008e01f410b93a7221e1dec38d82771c4e0ed413d932127da104c7148e3101ae18e40618261070e0d6490b8e2484f7050c6d880550316387420d813a84ef00d42109776842b097402a818b1c3a0ab40a18db130b2015c02384a904f609dc1b180d90596387c03e82b7221e1c6c10a42b784f612a4023827706c6036416882c684f712a40a18db100aa062c70e9859008e0b3c163935d1c3e414c713803504f61ef438d912f00be04dc8da427b856e12a420983b104f638a47188047059e0b1c9ae8e1f0c7209748dd844a859f01540c58e1d055a616413d8e2900fe050c6d8825d1c6212a43bc82cf062b1d4471742cf84f638a403f8e310952097402a818b1c3a0ab40a18db130b2015c023860d0492389416392c110820d743c19204858f38942548047038a07240dd8e151c5a386429285c30b490ade13d8e2900fe38c4254825d00aa062c70e82ad028636c4c2c8047083610dc09d87791c5e1e1c124920506be389213dce3104ba01540c58e1d055a050c6d8985904f63894bb19321083610dc71787850ed214940e48e2c84f712a412e81431b62011c1248e2f086e4c8212ec0550316387415681431b626164023849904ba1e149b48e2526ba387c13d8e2b056e38c482984a31c4e38a401a932100be10dc38b8e2f21e21834889427b84f638b402a818b1c3a0ab4c2c81431b6209743c28e25093e126c7188e29010e48ca15bc27b1c5a01540c58e1d055a61640a18db104ba1e147128555246509ee02a818b1c3a0ab4c2c81431b6209743c28e25008e127425284a11c5638c471482d1220509760a18db100aa062c70e8007008e053c0a882ff0a4a38b424e84a5094238ac7188e2904ee440c1658e1f236a43c438b8215a56a1e8a09bc2ff000e011c09b91e68317085412e8e2b04f60b1c70f82cf1c62035c0a18db1056e49a47139321031638a215bc21504f60b3c718805504ba38ac34381431b6238bc2168b3c842b09ec1678e3100aa09747158687093e0b1c70f807d059a389415480cf30b2050c6d8841b042a386c10c82b71c5e05140a18db100ae001c0e4984b0f7200b43e48314856f050c6d882b7028b0514716425d84f601541b582cf1c62097415482cf1c620b1c70f82cd1c4a0d5c20d9859028636c4003862906ce1c5c3c18067106a388c70c91df26d10d9e03e9859028636c402b87750f621ee40e481c106ce38b470b82610abe004ca588e288c530aa41678e31058e387c1668e2506ae050c6d89859094612947148e2d086e10c47178e27256a1c5c38f870d106a0b7c70c838724a20614925981086af050c6d89859083601f402b80070c7238a43158e27006a018c38b871f0e1a097416e883505be09cc12d8e231c320e1c8ef8e15038a1ee42528e2d0b8649447938b1684bb1a1421b8e2e842b01f402b803304ea085403187170e3e1dd4386935704ba18a416d83570cd21ee21b5c27b058e387c1678e3100aa61640a18db106d638bc34287351c36448c31486390f0e38a438d862b256a389a39ac05504f60b3c718836b1c5e1a140a18db1000e086439a97311c4e109c59e4735843201540a18db104f60aa406b80cf000e38a440f92b51c4e014c1da802a86d709ec1638e1f059e38c402a91bd24ee4c841e08e290c720dacafd949486d7387c16a8e1b053e09d4573427b86d638ac02384a904f50dae02a82d5008e0dac71783630f420362314c2ab2af10dae1b58047096e447a125ce250602479a02ac0551c41051e270892f09ca197c96240b5857e501a02ac0b51c5e01540a39321049638acb72905309520b9c49792a484970154a68824a862f60d470c425388561e7a125c0b51c5e01548e28e31028e4c8471481431b62387c0c58e2724d2035c175418b8c7212ec251803508423b5c9f885e50c61051e20d81471c3a02d47178055238a38c415d8047086e10cc7158e27031646cc1258e1f1c5a01f415b424b808e46cc70f81431b6200d4715927f028e387424f824b010e5d8c06c852505864da49558060849738ac02392710b4e16e439a418b896a12bc7168e2900fe0ada02ac1471c3a02d471781431b62015492b82e91c62035c15482c3057e387c9348e27006a062c318841326420ec4714824b1c565b94497865b0929092e25181431b6249fc210947d2b59062e05a8e2f028636c420d84371c5649fc24f92ab22ca062a02ac1471c3a02d471781431b62015c02382e104a638ac93f824b0866)) (q (ReplayFast.packedGroup 6 0x5312168c9df13c6150c4f642cf8d4a0c72163c0d304a10ade0e58206856b193c30a85d90d1621ec2f4427b9ba23bba130c4ed2f510976092930e849f0d4432c8a9a84970d4432c808d0af240f2124c6472b75091e1f49798848b197430442438d461a94976421f821a1d3a10ac3c7088e59ca0e2c25b05de0d941a4833283170bec1e39704828b089c2f74143869a555a09ec2312ad504ee11b813105f504de37886ef091a1254054c0f70151045e32f8876818712740e487b880bf0b449c64055932a0d741b289aa808f011c7db827f1f2d011e14182791f25005637881b2802303b4933400999fa340c6828d0a800f001c17f80c31c3a002470a8011002a011c8638e1b0f12610a003c0470186387400880091c2a005402f8e25000e387c3c48e1b0432045a003c05f1c4a030c70e80091c2a050c6d880551c32057c00a80db000e087c09b8e1722ee00ccc18405f802a040c71580c31c3a002470a81431b62015470c815f0022030405e80db273a017c38b944d284504de9c982d90b02026a061ce23001238540a18db100aa38640af801501b6030c70d917f0e321d9400882b91c4a0ab4710839505ce09cc11440c380220ae471282ad1c420e5415980c31c3d015600a80ff008f38849dc80118012005406d81431b62004409d804726c6127424f81371c5a38c470e87851c465f2c71240478022050c0238015020a015471480c90e8e4c8202ac0091c2a050c25184a100a9011e09d8011017e002470a801501b603240a18db1008e040c07f919f1c563864718849d026e057c7168e1d1c464444a138e248277004417f813b1c3a02fc0048e15002a036c0a18db126d21dc209dc015028636c409b8e2b26c6040c70c93bb062504de0a18db1093a051202ec0c92185015671884cb1c59004602a8e1d0022388c87a82fa80ab00440048e15002a036c06481431b62001c023813b1c36084c0c587170e3a1dd48788763048a0bfc711813700aa38848c28e1f00ba0e1c1cb8e19037238e441e818500f616da02ec1431b62011c09d8e1b0426005406d80c90022062c38b90f1048a0bfc09b877500aa38848c28e1f048e002470a805d269e4acc0df8e16826f002470a813b1c36084c0c5871721e209147118011002a036c0a18db100ae057c09b8e190f720e5c09e418b8276386c0a18db10066002400a80db26d2017a09dc009028636c49b4813a827b01f403d800d1c3e385ca298244827700440048e15002a036c0a18db100ae365c02a8e2103160e1c09d87170e3a1c7c0e287630e1a386416d82df037238e40fa86530f7215cc1a8807b1c6504ee00a80db028636c402f813d000604ea0e2c3971c45062e02a8e210022017409d8015001238540dc8e1926c6071c71681bf1c2e004406580c5028636c4003855d03160714713917b0ab1071602983b5005641bc2919218831700540048e15037238649b18143085636c209ec015001238540dc8e1926c6036c0a1921f1b6104ee02a8e210012385400a80db0196050c6d880570f7250d438b851900ce106c20b405d8012385400a80db028636c403e807b0172387c70b94530ee1015600880091c2a005406d81431b6203fc70c81b90ee2388c17f839500aa01f403d867280ab002470a801501fe38640dc81031c56036c0a18db100ae1ee438b80548023005406d81431b62015c0048e151c4a071409d910f225e1d0c3dc871700ba032c0c58e27027a3874180838500224f7428c9218827b01740a18db1027a00cc70d8219002a0324127413d80ba002470a8e25038a050c6d88057002a036c09d87b90e2e062c7138007008e43dcc1a8e19027a4d8a0c5c1431b6200d400a80db028636c4003804704ee017c9b18316827701740048e151c4a04ec70e830110fd04ee903805d9c4a017409d8e1c827b050c6d8801501b6032c09e8062827704ec03e8e1f043e0054064825082770bfc0048e15038a005406d81431b62015c3dc910f0e2e1d743a1818b027609dc713418b801238540e2801501b6050c6d88057000e011c71593630206386471090f90712124470b982b1c7104ee0048e15038a050c6d8801501b6032c06280071c460c3c09d8e1b00661cc409ec42d210904ee10c935880bb002470a8e25038a005406d81431b62509c2d98009802a050c6d8800901fe38640b5805c81870a2c173405d8186005400480ff1c32040c71580db028636c402b805d109e1c6cbf28e2503764c7cc0f40c3801200540a18db101861fec70e40c3802a002407f8e1921be14940818e2b0b72520c5b68015001203fc70c81031c56437c2dc8525290638b4061851901b6050c6d88057056a38a43c5824315f1030e38b805d802a002407f8e19020638ac06d81431b62015621593028013050c6d88009085610bc18a8e2a8013437c2928e2d028636c471080551c3a005406d813b0ec21f340618e2b093a16bc264805d2bfe4dc47138e2f1c52002413b40c3a1be14947168e21028636c400a80db020238640b581bd0b6207d4711838707123894184966c80ab001c0239433029d00560618015096a589c7164015828636c410a93690316387406182151c2a0714712804726ba387c00a80550e2e43c48da813d12dd085600a90de80ab005410a8e2b028636c402a985904ee019c713841b230500561258e2501860854715825d0286) (q (ReplayFast.packedGroup 6 0x176022805d00d50b7e18a82de8f0722543c18e4108ce3c7a92ac65f041d49462e6924b9efe28c2924c35d069e45f2920cb8715d60b5c59644cd893e1a1c2665229821e452c0a851858af61c0c27a86c70b2e46142954e198baa07442e542758da2208c86d8e1904ea18f212fc5712ac9085e10b82b304bd40a60b19028a43f18b4ba65217a9fe36028a7c6ab229d12ce2598456a42b0604909c4fd02354826042949ea40f146c7385205818e0354272446588ca116c31d5201a762419a77dc05900b63bea8f9c0432f69479e3bd8ffaa3bf15e42ba8a8a985713d429549df8af2277a559cab30aee15d45524c19983230ac4d48531133d30ae299854b185530664ce8c190a7e308a8eec4ef09fa04ca8ebd32906f93e4e1ee8f92a39f040c27251cd8a32404467b853913b9472ea66857325e506561a7819487770eeca6e51c5a0222814679854f1ac92f8e249945d09192f0e5e18d2d0cb22f8a5e1c6570caa2f0a8e1c657237b195456d51bbaf521a9c97c51b98d5a193cb9a51b584b20cda8d8c6ad2c3536563278d948f2b0d543ca4691898a1a428d7c0172f1546ae1ac9152a34737140b18ea29b7f05846df519f81020a7a8a9c38f22a645228c3c6670c8e4f528c2c5cf039a45028bfc0530bfe480268fc35d1a3d128603d84a10fb945ee06e9262a24f128c893505b88ba416a8bbc4ed2675416e24d905aa2d3106c0315141af2e08142e7513583be5952888d11127ad44c62b9953a9f2f0d644189121224a1a747cb4cd189ea5b642cb8cd09ed707b4b544f67a0664e4275cceb902b63ba2341c6831ece1a147c546838d121a0c7b547018cce1c02894cc5d0a86317a686c54b1a1932be65786711961448ea7a8cc4a23f1824219860499a34a9c2954ccd999a19246685117a22e28543248a1ca22f193c3238a12a227279432789ea9c5f4aec14f4a0b9c5e331456081e514154446b6c85972a351d1619a83331ce21d14889510faee615a2883c365228143e61b290ac9cef06dc73b50f58ca65792315c57d0c551dbe01a876ea1e31af4aa650ef88a65f721adc64706b5039e0738066a1cb15eca9b50df893e470a7dbc0251f6d433e32d92e8a18f116cc1f50c1885a60726d8c7071b61428e32f90a2a15f0a4485750bb81ba5dea859c02f2f4142162539322a0c31c0ca7750538afa4b72399c1a50e6540f603c976ea04713b489a500f81ee5f12282c6490a093f9e32494e29fcb191caca4fb780325a8a7cbc3472d9d3e4e2bf96a69aeb273c6ba48b98b0a22e27c8c57125c53c662ef959c81330264a744efd8b5e3fba777c0f32575137e21884de9ddb013c8594e7781be5f9a738c1bf2f09397e2c285d50dde1232722c2792f11013602683b708fa10020e9c08303a640da71cc1d526b938de16592d09c6b1c0c2e54e338b0a196c26b83eb091938c61da90e49c5f38bc0f381ed150938bea8e89c69c5b0d5470e4e2bafda3c9a714c5911b25120624092729c4f086cbcf4e258b1649d2711c66b13dd388634383929c3f48642224d9383d2364a2dbc6510b6d387617786c49c371c1c2c3934125ed38669b686d09c2f0794b544e158d56536a6d8c5872f8d18ae993862b25b9365e1a88653102d36561a78816947f28fc99d46198bb218643074d93a95a5024a9c4d91827238ea6bbc4ef2ac648726a4d79709c2172a69dcd3b1b2619c46ca4d3b8cce19ac6c84d05afd237fa681c57f0cb6114c1f28494895b12b42724cfda1f6053a67ac5a32d4133ae2c0817d2ba5337e35686af19c52a6e32786672a023bfa4f7c89b0d15274633582b4939f273c29d89ee939f273c29f854b19bd273e4e7853113a12996a638cea8f471e8c71a8e3694834a7c1db906c947f414c2e549fd82fa55ea4fdc31d063e0b3409f49f185860ba4063934293db095c19f8345059a07541c1499586fa3f42452c32905e9228ea7687ea90f717642aa487780a2467240cc2ef103121062c78fd48fff199c3ff483d86b24502380d0c10e0120e60dc81f0807b059c01e48358e0a593a40fc3eb2f491feebf5814b26ed1f563ea8a41068e28fa3eac34d069229923e7c351069e2e923dec35106962e723c1c8951e311dee3bd8783168d1e8e0448e351dda0a0c77e47a1a50210423cfc01b004a04ca3c4c0c924a91e1601280292b9e4bac2014783a7661dec1e58b368ef751d49d947798eea2b6c14182791f211dd62338461201d1dce2bf84968ee3199ca70476f884a5c94896916488931284224476d809e012c0d8476984b609223aec3d10fa91d4608995108e9f18f49e883328e8f4b8411c82448e6b0124a98473381e602ae02480aa8e634a0420a46738ce6185430e8b368ce72ce43118b7480130024a3b86730c4a187c6c34673a8ee36342f294772ccd19a6014826e8c53009400c823e8bdf011403845b7898a1a2a2d9c649279915669dd83208aab0f44a2b44cbaebe5c4a248c237089f04ac17d444b85ea4c2411b814b00550e5e0f2838f0f5e15e4376438586460ea41d591dd06350dae16b97ae862b516418a854b0aa234ea1b3d7c11a910d5e04384b1270d011e0238e771cbe09d473843178dde0ea218ad459062a3592107c4d7041d0c56a2c85451a890c4e18990230d0a3f92189c6830d0e3f9a187c1cb2f550b7e16f8a0f13f614b450242df85be27f44f842df8a86) (ReplayFast.packedGroup 6 0x5efc69e4d3f869a0d3c5254a019186010422249f5940234fc29f89f49403152c2988a00a9bf15d454f54dba13a53da093c3df024d53461a992faa7bb1954b8c47d58faa4f741a5835117255336014801d047d12c6a3584b1221d531ea08831899eb13d467a4d479a8e25ca887c4ef0afa443c0888568a98b15bc2ba8b44a943031ca504a6d869e29b2a5cc4ef0d5152d61a797dea93f0ddca4f54b182fe0de41a0549f86f20362a3bd6bb068145c6184917102a151a629d855312dd44d60989134a8a716940eb8568a7ff4ffc1a053dd869e1f529b5c54b12f1484e5b8855112f1477e5b3853f12f146fe81b8444a2a70c8cb0f51438a962d5289ac129005544462bd85d50b9e166c81b4cff8a7e14c44f94cf39b2e2b8a674d33516ed339e1a096bb064105ee0bd921299cb2dac2a8897299c7043c18f4ce186ea036266aca550af22ffa62dc34f2f290636004818d1679316641090331046436c3b88c57a6964cd2629c1110265313e9ee91df19a906360c68b3722922084819882321b61acc627833f06a64cd459d4c4f84b21dc459d4c4dae1a22b2605c6670b6d3016359858704021c1c60288ad05aa4dac25d85d4980b0d4c9954925898a24920acccbf067d04860ac8120980305f4a17937103ba4ca25f7c23700552a568be9135224128fe2768583147d2a461e39176951715ec96249d58b0a1752432c0a70b1a06ba387c13905de0d9438786c4866b0d948199125066a42b2387c78f15161c3a19ac58f066906360c68b3e88c7347c3ca858f13a906360048865160e118c0c6836522921c544118a8b8b1e1e5c19ac33513ab05b4a35486590ca118c0c68c0713aa2664a348551180a160c383911093b3096c3b849d594aa302c5338bf5133207948a949ad8e124112231c86508c626b41a58a9515225484a5c837e935b063423186b918a631644d685510a7e31446279177078e40fc62b48ad8e0e450a432d74b0319118e0c68bef0b1604bc4cc92fd28d1063666f8865031a33fc6858c0d18b633a435f8365115a1e7423148ad909251da231c3650d7e44ec0b684630ade33dcb6c8cf31a1213ac99a85db1032210a231c64f106240cca3b418d801227644328cdf0d6631344ea8ce31802339c54583650c9e0634231879d1092527a231ca8b08c646fc8ef857319aa33843838ce52146096c45651bf99ce5ef43338ce4831b30041b28c8d25b64edc0c694532275276600491be93ab21944ec89d4a8a7537c3cc49d98a0a2762432d45310ca316c1a58a9690cb514c43247f18cce1fc2a29d45318b60d1c64c95c11b62165c6ba545380123134a2994b506ca52c24eacce30a962752432cc4d06962a2c2a58864989b31342a589aca973199c5494bef97de0d2c52a4e1b84024f6470d8db0a8ef4cd468451bfa8ee52d48df854b2d5d52d6600854b133151dea3b94b1ab8e36c4ae0532ba6561c52a4fd33519c951de533837d001218dc1958ff2a8a751dca4f854b28a5527e4dd8347135951de62683471919454e606915317e9299e5338bf514ce0d9461f5475a75609ba6c8c08d1b2151ce2b9914ea8e3014c8185469981a14fc601545b8fd61ff4a705459a0621442a2bc6f3054d4fc654b894d0aa22a3a544ca890af215cc66c4a89951e15c45444ffd8a2a0bec27984f1046e08c40154a4394864fc461f472f8eca1cba7fbc1cd02a93a0606580d5040939f67408ff708ba116c73e4ff79fee119c73f4e819d023ff42308ff8a8ab4c742ea4f1b825e4b5cad9885b00a63c6a676ccff13aa14fc6764cd78a7e335aa29cc5b068e3262a26d57320a550deb4d90eaa4cb0a8493282a4a8674a8cad24c5998b2316aa18c2e71fad509e1418ad8a8471e7c17d5407869e07941c953ffad760c721cbc34f072d4ff6324864f1a0d22864508a7706a22e7a9fcd05f2c294fc61a3834b14ed4f762bb8575151139ce739868aa7af089ca1653cd86125d5294cd2990acd4f1632f933c98b3314c3108c58a773197c05382a48fe31c4432787f10d19302e605862118194ede35c914ea76707b48be53a7811a06620cac1e503294e7e25d858f29394e7607b84e0a72f012402582faa71b089c9c3c11d05f54e0667495bd19fd4dde16b8ad8a6e312449b651cda892583c87a51c5a39a47129b6d31525ea099444a536983960674102536387c61e4a9b0c12b2d394d5e07f94d0a6ab043c0a853438c2a5d129a0c5dd2cc14cc632d91f4a22b1c1c88a532b8b1e36c2991c7ed2e090a76179829d2dd54c7e3598579229d4c2609982fa8fe71fcc0468759033536d66ef81631dc11e8e6da81630f454c0e84a86a510b54bde05681aaa50b19749424ec18b2e3b02979cdcd02ba3702821c64720854ba61e39326a5c7029c32f82a6a5bb1974b4650e7a1ce39c2838c6550bb241c2960c1bd03e14ad62c185caa567176430a85e883fb07f4a8452ab8d5a5412950c3490696294a949c62d07de1b6c37786f126614a3e36d86a30c0d1196232868a91bf194446f528bab1a53e276cd68b0a163bb2416cf891d2e20b476c527f8e0e173a80fc49f094a128c80f4e4f80f201fc72750c78cce5e7231cc639218d49c635686af1aa9455624d845d09924554049526780fa01e403f8e6ca4c70b5c51052578b06145a78fd5fb2f4d11ce23996829c831aa444ac4fd09f600aa18ac54316b5)))) (q (q (ReplayFast.packedGroup 6 0x1d1e7948746989356bcbed46c18d824d025fecbfd05e931169dc966f2ce52af6505864912ae281ca67912292af2a044ab81ed15792eae1a88bc897435d5c17b4a6da91629b45d5497f869a0d1c4bf498393060d345d0854b0a8e26ea5d0c9bd0aa632324d5c9ab17420d2462149ab869a0d1c5ca494993560d3c1a3894894f729ec5d1853f1297252c1a8898098831f3c53f4ba397460d4453e49ab92960d2c4d54baba9163112542ccc50aa2271a53dc34d069e251429f8a4694f32e841a88a7a936326c45d58351150926c61a6834f149d26be4d785310a9626c24d7c9af0a7e31a2534ca6918820d2c53c4a7394e631241a58a8494e70d3c1a38a729407154c29d8a0294d30d3c1a38a68af8b2a8460b97c183ca54e2bdfc9e90af2256a258d10f08ae035499b84b0af6b1acc36795ad183259045dc8cb4af5f014420257aba2921fc4414553f827654fab84c6a90772142cb8457a7af124cea385c6ab0bb640fc281870a986730cc2b78c20af47352c2b98aaeaaef089c17995770be15e8662c9148af3f199c7f3579da76e30b2bc7c2d722bd5b1e333880f10865b1c346578b98b232c2ac5c66721e9309e30f83c707d2309c52b8a9d0d7240fcab9d58b2ae615e4690578987e20f7c89a903110b55e1630f8e14984f1aac40b914f0fde1a6435b86b90bd2309abbdc50f2ef6145a123c58907d242f412396fd2ef713c489a57778a962d5abb7ca2d06a22b72afdd5fb144a0d4456a576ba3a65f32bafcab1069e32cabaec34d19695d462a58b5aae4745e48a14bc195460d445e04a6fae4629bc1a78c46ae8b068414f573b957a0d3c6605723868e0d2c5405631ac6e2daa68ccab70af2346230fc61f2f1d569629f8b609387284caf589c28c3f187cad2551baa3658c45a95721825213c482356a187d23ff2ab5c12f25ae35bc11e96a0a2f3162c097966525ae495c38382012dd6589c37a809b22f10bb649d92cf126d0a5e14b82ec8c3f187c1f7956b046a08f41b190310c264bb61f7851325da177c89a571f8a7e2d9a315c597253e18acaf0845689e7054cbab84f310b55826993932d09de4394b4283df08ad4dae9b58b5a934f30842a589a6a9bf582456e494f8aea253a5cdc57f0cbe125c24680a5013e114465f97da934326842a18551133921a65cd886929bd5b96b728aaf0aea2a82b72c5770af23442b0dd61b2dc95c465198579168d5c1646d8b00adf3309c29f89a2addf5f2406c49e592ae15e44f256ed9e12058c6ff56e59a2615e455856e1a26a0beab21c33f1bee0e0a04bc237012e0a9ab03c32b2805306e17793d2934326842a58c1a9a7f2c4430b8b12973721a45564a719a7e590c5404a4d94e229341a58b9a94e30d441a48a709753581c513834d14412a0e5d48a4d069a2a0a5d4c34f06a22ea2b6bc1812af54c260148027003a08fc98456cfaa4e158ab60d36105ed295e52b85730af23042b59c99d0aee251a858c6eb2161097e12f8b450ae628aab57c04f0055563617a958d05ed583e2a58aa8ab1b18a4bfa4a5794ae15c452e5573ab162b029a4d58d0aee55ca6f6cb4b0af228da500d60f1bda2d4a057c0af140131569a48c54ad4f28d42bc8b48ad47165c51f56a1846a40c2b4ec58b025e5b5c96b851109e6411ab4dc57919b55a168879316ad07193432c8cdaaccf2ccc29f8968acc315444b4565b8cbe4932b27c59f147d590e1a88ba6a4f7113c93d4d0794720d445744bb986ba4cd25dbcbb71a0e19345dc5627acb64654b754bb78c8e194c5db561b8aee15d4551560f8aee15bc518560786a20d3c56b55fb86960d2451055e58aea2d1aaf0ce810b99574e1f297e0ab9b0a9415080f5015509469dd8250ab935a2c09955c78096013c0d955bd80564b84afd4d8f869a0d1c56a4be597ca363aa76c65b29d956ceb6185e12dc120fe2b8883f21e153bea93929e97cb191c3298be49323287432689909a9b53bc6a685711a2553be2b795e091b75e3c30994ef2b4a160cad9861f11b6215c1f7933b0dde13c47dc95bba2b2175426d9104ab67160cbc788590c3d5696ab2854b2b4956b65ad853116cd56965ab861b16b54cfe1d5933f0b9d567694f90e508ad5656aca8b510a7e25b2acac5310a9625baac6cb410af228b2ab9c575145553bebc7861f2ae60fbcab5823d06c608d481894ef29ef0bcc28954ef8c3e5e3cab983ef2ad608f4ab294ef00d603f48e991d10cea587ca7b8d0f1eee1a0c8d654f786c6184ca7b83af0dde5bc2abcc65d2b9153be30f978f06c6184cab983ef04861114254908f29de57ca847c6070c161a9c8475573862a186c1b34315862a2dc2a77d307025253baab5c3630c26181c17d94e98bbe53a2ab2c9750c3625e2160c0c92575094612882c1054155365b6856f16ad54ee5b8856f16b540be8178ae89b1f363c3268be68c3f187c367947a8c3f189c30f8b7e895b174c2565537a26a4c3aa98c1110681145689a8514aa43182cb778051261d54762be9274a98b53142b7857116815316a628b52aa37150cb035511aec6123aa82c6cb2df154064ac81e503d22822a7bd7132e6e04a482354f5821e411aa77d0470bbe5832a76c3630c26182c1f292eaa9d3178489a54e38bbe480269ec0cb01aa082a694c1510639318684e968a977b54f46938bbd1a5219c42ee934d0c7a096c6304cff99fe) (ReplayFast.packedGroup 6 0x5be43248e148c572fe45fa862b17f5231e2a58a7d118d257632389a6928b452441190db2a86111c94f48c7848e2bd2203cc2d184a192493a9663185d091e30f86b9048e101c463898d130a1b444118821206625143268bb912b9251635c861f0da2208c53f8945130e2a3cbca498d918e101c12386b90c3e2614368882310421e5c81989c113662634a1e965f12c92636a878671131926ce35c861f0da2208c3cb86cf2a4a3c9ca1e89b2930b259c463c61f048e101c4de89850d721b4441587af0a96291430f86b90da220ac3d7882120660d74463933503ca2ac2522c54b2f8229124dec61f130a091c203854b0d721b4441090330aa20d544de89c12cbe0df41ae9335299d2706203861f0d721b4441090332f6926f67938c6a930b152c58f8407848e1ae430f86ab137a29dc54089c114fe1b444118aa909da09844c293b70ada21642878a41080e42c4bef89e2930b1934325898495531ae430f86d1104629fc35589c32fd65f7c4f088d723765ea41fa97212f312a3e323899095035a7453b4a7f869e0d344a24a77937a5fa24e0c967137b091c30f85530aa226f44e0835514ee160c53f917710b2290253fc2470a7e154c4e0861f0d721b4441587af0d9e29fc5d99665151a0794a248cf094ff270c4de4a7d8d9e599253bc6b90c3e1b4441186ab14ee09845dd8a7d176a314466c834d1e4e5f7c5474a7d87de2164712856d276e0d3c1a68a4894ef270c80849c1937a15442a9853f048e1ae430f89c10b0629dc42c8261173e5a0c368882310421e5c86d9033038a2aa461f4a77991e270e1f793269383187c5d297e70c9a15b42c58c41229d26f62a986cf2cca27044de862b031926f636796650d72187c4de86d110561ebc29f82472f162f4455b81e5289235a24e0c6cf2cca1ae430f89bd0da220ac3d785510aa614fc12389c113862ed4bed93f09387187c91f953d138629c454e979c93871ae43688823207e0f1c93a856d02864edc1a78a4893832f3c8088a7b0c9a309c99349bd8aa2154c29f82470d72187c36786ab0da2208c41087ed21b640cc4de966514fa27048bb83c71dfe29c464997df247e2ef24e0cc9d191d26f66488cb7247e42ac64f8c412fbe29fa4a9c9bd0a862702123c6cf2c0e1ae430f86d1104240cc123978b1385101e4aa854d12990dfe4aa853712a5091e12386cf2c0d091e30f837f0d721b4441587af048e152c65797c10c3e1b3c2038aaa86ff091c2a5837f1959091e36796070aa6063435c861f14ee1b4441587af2f821ae4123853f195e2a04315d177247e0f7c3154a818c3e1b3c55b84078c92101a53bc553195e1ae430f86ab0da2208c41090db20662a0411c91bb2fea322c53b864b2fbe290c554d34d19292a062a9818d0c3e1ae4657853f048e29f436888230fda1aac55497df150245dc91f83c71dfe3282540c53f0d7232e43248a809553187c53e86d1104240cc41190db0fda1ba41a58a8122ee0f1c77f8c4715234d346644a818c3e1b3c2038cb894fb29f45488a80848f15442a58caf048e32ac2a5855115520d3c0f2861f18e70d7496d42478aa2154c29f8caf0d72187c3558cb306aa1b444118247047246ecbfa8cd9296a2a3a123c6b90da220ac3d782472f822a3a123c6b91982091c91f9533276e15b454e957524e9091e368882b0f5e208c3558c73156a358cbef86490bb6410468b82270cbe091c13290b699831b3c37484072e7532ce2a885530a7e1ae430f8cb719225fd46598cc0afeb08e41f7936c996748fc64f864b196527864f0853b13995fae4a9853b129932be3679607195e5fa635c861f0da22084819911713861ae46594caf8d9e581c35c8caf0c3e152c368882120661b3cb32978b1772354abc5c61f0d721924659c5db2082089cbe544078bb6101c8204caf92ce1b3cb328c438a962c7a1bfc6b90c3e1b446598c43195e0dfa659d78b19651e363258e1486ab1ae436888210f1a0d1c1778355060a058496d57e7996e21646484a91952240fab5ac3c72d695f96027946cafbb2ddc3278b82afb707944634391925a4b2443c41e383c60e42bebcf2505f55f361da8bfca6af4b8c9ab93b892bb27e462d895caf971b3cb164a6d8a7e29b2b5ac4e92675545e1529517054d270e4e18a14abeb01cc81a8f252be95076a0e96b5022d5f1e12d867129c15f1656597c1142d5d6668885711a955d4ebe289e898c3318409953f99e5219749fc56f18f124afaa9bc227078e31124a7c577129d533ea178c6ea8870d3c1a68a44a7f357c4b4f52f782aa055cbab80c7039a4bda97cc64d2fa1327653e8ba32fbe4cb464e48cd919a362497c94e928854db6489813b0e8d281e794865d2de252bca9b495792ae281ca678cc0a4bf037492f418d8d9e063245ec8bd26d94dc645e9370a68316349fc44cd81de1332722c0dd1c891e160108784817702ec9a052ebaba64baaab5d3db2ad55a769ed969ca567193c959530d8b024c32ba3c62d048543be2bf90ee9f6f009c7db55d38bbe574a727c07b1c9d49c63559270acdf193cbac557d997e5dd287bc05721ed540e062957ca9175becba9475d8caa1d72127c579049d094e0748252a81f191ca81525f8076497a3c2c01b0f094d0605c940ea24703acc134011837a00420f9c0eb03e5286ead797d693eb27d450d4c8d8c9e5d1a39cc1690e71)) (q (ReplayFast.packedGroup 6 0x173a656c0b118a20bcc1948ca18a223276a1295c0992f488c211cc97085e108c2148e0c8f071e0c0ae8cac98a3327419495c101620bcc2888cb920f632846289304997753342094cb98a2202c41798cb9075a1bc497e4cb98162328465c86010732506265cc0b10a2232de1799304994302c41798511194208dc659d19d260932be1948634995b3b5c76a8ed2994358f498240b1816232b49988ca0995b02c43838ca120761444656930920da4a7a656c7070a2228fc8bb859d07c6104a650c0b1193b53bc2884c97992e109420e8e10992f383c215901a9923408c8ce917681630ca40588c9123765702649c5df29c650dc17d4c9186520c8c554c54d18711436324864716f1130628684c1098e2d32286cb7109862d12058c2fb0652570428680b120f62e7c28884ed122604c455492e1188231461f384129883143c3798608955304c48ce93268a9b2aa44bd854d12e114365cf83290a221bbc37895c109da244c098850f0c6a46749708604820b3e0c707815f1e3902c619495c1065214440988105016202ac0658635140e104c9bc944c820b04c4489851109da0eb48b78b9f065218d46208c5129c6423cabc850d07ce137489a8105044a43549c9948a98a313b42be919d0a1d3106166978c9553154c2a78b728a232aa428883291c360bdc0978a648a232aa46498c410a22314455482f3140a080438393452c4d310655492d71ae914466288aa9192231041fe91af244204bc96b94710a21324e70d8a0499235a746ba4c8f8c0e322e17d85e10bbe4d82639c5911669317625484e498a32aa4ada8d74988f342c66e84c519ed31062c5858d07f9056e0ad8dd6951f2a3c4bd4c3f965e2b6459f8a290af20d4470a49cd93b6273426289d2987713c4b704c2582625cfa506d6bb0631278e6128a0d0986278a61cc18d167d2aa6b358aa898535b4c0454a57a912295a613c3e7155514f6a34853c940b28148e24c258982131c4f54c1d8a1a0f8c9e3913495534c9c5544a05a022281260cc5890929305e0b18ef693bb06344ee4c13a79a51da608c96f12da14b44b84c0f80a25722604c0512612100a603c0510805300e148834497ff013c83786a91dda177c11f4bfb9f1e398413f8f9e97f33fc478683011f552fd66778d731abe14bc684498f943a194c4c74bd1ac76100a5dec027003a04ca5ddc2fb2af601446294bb98192034c1034bb58516438a5d9d191040d07d607281f48a7b25ec29e8b68974b12ac2e74b9f86465b4c0c34b9182064a5a213c6612afe123a20fc427172210b420f8e00972338142108ffa956f199c4f74a05956e153c29a8a04956f283c29e8d6485fb3c942f782fc8fcb035c065907b0fc92aae89a82f6955335d4452832905ee013c099802708292a3e581813916d12a0612d8bcc94ef130469c4a5d85ea0bdc52dc04f20c5295e73e8cda93e341eca834427a006380c2138ff887570ebc4f883aa94ab0f442f44a458b065d3c219927494831604a094a0ba5c23f224ffc5dd0ce2183a4e3c5530a7627fa4e0c7ed21b63bfcafc9668937b13bc1aa83b70ad126ce97193b9057e5e021ead2c729c20ecc25183d492a7254c2a8854b1955094e24e8252934f2e342b78b9093475e8c2b7857715811f4ebac85750ade348234fc08501024f222f4c7ed0fa617a434f8508933f021404082a4933b48fc4cdca4122ed265e2ed903f2a6e50b24c6c57d10b1261e1a7834d288614c452349858e6a11124bec0c92f2525762b88c5c928f08c49ac4945aba6411c97548c7a4ae5e242a3c23105f5141631a97a4880f241c122435589de5a94a354247848e0d544d2853f0aa6152c2a88c291812307c618923f0b0645dc60b8859078e30eca948c3886ab0d5412386b90c3e271c368882120662874a1c8a1686ab091c30f854b06aa101c6588aaf03ca0d3c639440786aa101c2a88553048e1ae430f85050da220ac3d78547118e5f0454948c7a2ee0f1c2c186b90c3e1b4441587af247e2164ba997c52a525f0456345478d72187c368882b0f5e282ca9c8ac08a0b091c64b8cc5247e160c8bb8ca3199e21641e3850486ab101c2a8854b048e187c53e8cb11a960d54b2f8c6c8a0b54a466544078a9614fc12386b90c3e1b3c65d8d410da220ac3d796652f822ae2123c61f048e101c4cb88c70a0a268c2a389472d660d3c4ae4547933a151c4cc89a10d9e30644a2897d12bb257470a497d8aea266cb6c859709ae433c0cf85cc928b265c1a6960712f914162038247118e26744cb861f128a251c1a78504928b101c12388c7133a265c30f86b30bb6192481f86d10a0a41041e383d110460d34113899b21b631144be48c7848e101c4cb861f118e2514130899b0c9629f44a3834f263d25164638247080e267c29d89c31331231e12384070c3e268c3c6c6b325d240fa203c2470c3e1b3c2a58407183226844ae89451839101e46385510aa614fc123861f080e26144c68261130e160c42c8a5519aa2ffc1a7878c930f098452e8a5718220d3c3258986931b154c29f89c3180526165fc8bf517f618ae2c18858880f231c2a885530a7e091c30f862b130a101c8bb83c7131a594c603498da2ee0f1c355923f0d661b4481f882314be52d46094407985a29742038649069e15b44c3d14f0d6a30ba4c2c5530a7e296c60189850af24cb46074985869e) (q (ReplayFast.packedGroup 6 0x906b9c82410fe9261e3678a79130e14c45d144e78d9e26bc65a8bd32b5a27d4b3e866b09cd1f9634c87e48c23176430840a9815212325d7c4bb13812b0ebb1848c94ff15d463549cb94fe272c0f68ac295532aa46048bae99331ab49e74c0da642414c9d8937926a130265548c089397272c53f8a86952f32646069249152d139e27390f4999f4a8c99481d90681204e1a688129993029c1ee9254998f4b44b2142878af202341434cc1998205ac0b08dd29983378c0b18ee499430f7c89a4c47ab5a358261dc5831ff9257e61d93632269252e4a5895e82b732840ad8dc8973b311c5ce4cbb977a301a65cd00b1f36404c7458fc7007e038c7289154996749d45024caf89b61752656c13113b9327677f9429142d324e69e9506991b125c628d523092909fe7e08f9904fe3a12623c349069a312a61cc0d72a3d13de27b9550973b2e741a38bae8beb309c2b7921729fe17d2540cd5f150231c2613d4fd1fa5283e5078bff1b193076745901308ce402a4c3c987069a30261a78a5297ff193c32a8d3897ef5f5415043cb97fe0f2c6aa4bf197ee0d641ae8bf087970f2c1e78d2c97ff0f341e78d1497c7233c12d88f097a3409c6234b9f8de21b725c8c57b2a5929e6a218a7893e71ab435789f295530d441a68a8694ff079c0f28cc694af193cb224a0f8ca2193c69649dda0625e9a4eacfc71fc209e474549c582c23c224a5ca0f03d2272a497c7030db9235e88986510caa28523f2c6ad1d311ef653f894a8f274a8c90583408ea354044e245f58cd635f22ced5a11faa14466be85431aad120669185431a2511e60b58f74884f531c1d3440f8d76388a1f1d4fb0ac90e660ba80b086e31bc41d281ae81630dc41a0408baf020a7a029c8870116014c70d80b0870b0bd411896c0831b32344fb40b18162014c28883992b8102c604580532c3d022e045870700a614440c6971301621b2c81d8239070a5fdc52e84f913f50e16a9f91768163022c383805301620ea4288818d0d965c4c1c2839ba18a0c7a1c2c5112e261b2c2658a5d09da45dc7e4906f0bf208fa058c511031a1b2cb89808b0e0e014c058839b07c60e148bb903b047254fa058c18d01161c1c029851101620f8e365971314ba4ed418f40b18b0645dc05896710de908962ce85cc831b022c38380530a2252ac0c683e3207608e431b8009192208921f1c05305ee014c045870718520634288804f07c608d4207813302225b62207cc2722ed0f8e11f958d043a13b491a8a3e844b0ff48f340b18b060892045c0530a220e640459713081e08e411880b10cbe144436584cb2e6e014c213923b07c61d4452e89fa87c702041f193c6884f022cb89840f046202c432f85112e6e13b460e8792881f144404584cb2e6e5c4c05880530d96103cac68a5d29c65722207c4ed025241bc5ff88d7047d0f8e04380c501a224bc2474147a5421ef453a408bab8202c40298589011618d417a82f70a224c842c48131025225140a3841327de49dc065823117c61bbc3f241478b120f8ca66840f084e4a9404f8146884f123424786ef0cbe109c89e408bada6022c32f93c68163144405886cb09965cdcb898053250211e49d895c914ba419a23cc6cb250213b4094906f27dd02c6029851101620e6638291fe8163570402982f70162014c288813102520e64a0193bf25c218d4a0193bf09da0bd482383e721210e6600480b102625f4c094863500a6137428882f526420e64145823127de0ed420790550846295a1ccd1a71975063602982f4816357040298511016241ec1d786f105ea0bdc094804f01a213b42079047294d02c6058805305ed02c602982f5016208e455440b180a60bd4094851109da30a45ff86350d46104c1da90912999014e0588053031a144438382010b1a32e2112c5d50b9e040c25584e0831b014c194851121565702058c0530652144485580b12cba5702058c51100a6137410085870e0e173c9bc927680a702c41948053031a120423c8225212e32b2112c0b100a6063424083a1073e0ca44ea822501620e7c1d08053031a12044ea83990a220ca464e805288f311ec23c439998120f8c1cc4481890612020c6c05301620e84194818d2076089632f924d2b81063602980b1044a446c0c6422585f602c4ac08053031b0634990848e831b02c402984a9074214440c686f508ea4a7c8e7418d895202c4081892e80a702c4029818d044a08e41da8399a34e104a112c18d00a632bc0588b9f064614441cc85f50cba0bec84683e7292e44d411282bf05d2032c2094399992618120c6c053195e02c41cf8329064614440c682f30732108c4ee85cd12d2167482a947b2e5e3b6c0b48e1293bb32bc288832300a606341799305065257021ccc511064632bc029818d04722e44058418d9926181a029c51107320bcc0c683fd00a632ca1ccc2fb173e06341fe9221076a44d20c6ccaf01620e841cf832906460e6421189f1001227740c68c4719ee2a5c0f38f8893e315ec2ea4399a96602c662880b105e60ca42888cc106520e641d18caf18a202c417983230a22509461c89f123ea40ec664842300a62f42664c475253d27c683d89f120a2108a660d30b195b4cc4ae04ca199923ae21ccc32907320eb43838c5101620bcc650439998a214441cc8cc1195933260b2815f1d4d33062c28cb98b2e) (ReplayFast.packedGroup 6 0xbecb0383e112fa14f4190810f02660124abc8c6105490f869539161266d0b06107865d0c3e141402997f528060fcc1f583e105f604cc629811305820d041a98395054e4aec06584570e2a163c2b542c1841e141402997f5284619741f983eb17ee5c0416082708a0b1b3c107861f05f6014428282f52f9636340998c530c12043c1a083530d9e1c548db858f20ce59043338c468c13014462996b9181d1416367820f05f6014432e85050d4633542f08d8d021e0444123825112fa0c8429ec4872d6249148f84505841e5eb436784e7886618d2107c20f09ce5b4c645853d0c121bcc3778f270d9e185c2828399040259746b084db09aa0dbc461d57d1159141630f820f25ae141229ec20f09ce4b5c30f853d041e0bec09296d32f96014c1cc89071e4e161c38382012cba358426d84d50f0b099c0ac453dae2614163c285050a9625844bc89772bae259a282cb5916b62c7caeb8adc89cf1b3c29e820f25ae187c28297132be2230c27396c30bbe56ca461c58d0cb63e64b7e8c8a8a7b083c28282fb024a57c4b8992d70c3e0b9c29e96c309cd14f62f98fc125c1141610792d70c3e1acc36888230f2e436c461854b15ea2b7458581c516b10c0e9dd95e8841f14f418197130d9e187c3558505119a0bec3cf8bbb2af6314c02491491046208486d90331306083c48987e6841f4d24500865b041d260e3228d890afe083c8fc48cd86065c4c3ea853d0c3e139c36588cd19a22802466c7851c29230e4bb896112ea25e43b489648f0b263c2a594868a0b0c0cb8986cf0a7a187c35587850a0a45249a488231186260c3f348c38c8a54623c2c53d0d9e18d43c28bbb0a7a1b3c31a878506065c4c30f86ab04de230c1f2853d0d9e3e64353863506065c4c1738d752a0a3f0497548c38faa0b9c9a488c31b12011c4188ad715aa2ba46848ae48a7b46ec18197130c3e233429e91491046208486d90330d9a3854489ca83269a26c2366d6a7269a37b229ec53d0d9e0c0c36688cd2e260bec8dd861f0faa244c30486a319b5244e3778e152c12097a366c2fb026204a478c86168a7b1b3418183fb2da60fbc30f891314161b3c8dd88cd0a791b361f7861f22922084819882321b60c0cb8987d523761b3c17388cd0c6a19d470a96a71bda177433893910c7a3e748e08fe88c2f18d4303430386060bec30b97cb00a6508c366957b18a601244c5865b103e15fc21b849693170c0cbe586172846187c8a48821206620a4388882305f655ec0b68bbd023a36249a48e151b12436c3aa86ab1a0e5dbc2988a8709ea262c76b8d7318164d345a44a8796ca4d345b1498b8e0e5672366d4231775185e17d86170d9e58b4489813100a64b841f786090de6216436694b88607185c367861f060646ec12386b326621b4441186ab2bf628046b48e15205e2f94329974915a5185e614824686072a1c4c586ab2bf630fc4c8953d1062310430b86211a2e2c5cb8286ab0dda1e7438986b306ca0c0c49e4d179a7e0cd457e4c418d561bb43ce871310621acc5888afb14660d94bde8335060530fe373856d26925c4493a83c70e8b4284b5343038a320bbc18183050c1a5ddc3a249918d6645248a78823187e555c8de498b950e091c4c5805309da0fbc489930722ee31043518990995f0d9449e4c3f95c619645a34ab38e0e345a29ec53d187d2a1e36682fb19b6262c0a38ab31ac5262e6c486b30c3e4d244c54991826258b4970805307de182437786a9195e40c49fd826d2d8a4354543498f9322191c4c75027818e582a808d26d0ac2045a5e5cbd90ade2f2a7fdcae10ade2b727fccb7312f615145ae4fd387723a9a286c50d2fb93f06042836301023f024bec65d0f3e25f4ae68c61ad620afcbc9497d8f3e55e463080ab2d6225f24c2d12b13093186150829f0cba01246304fc798963c927e0c0472e513e6632d8ed30c0926264c495b09e3b035422b4f0d8772383210bd119042d348e691897b16d214e45b94ef594762d3c0468aea9ddf25e4262896a9daf097c5708a31168a0d449d34ed5869e44c2769d4eb0c693ae6a2d942c9d4f41bc9444d439a8604e46104e41846208dc7204e99a7b604bc7fe83f107be0a5e2a3802a8097012c14b4e859a9613146884795868e1e52728c543163d388e5858543161d3836bd795c305f53806bfc85512c1d37c635c82ef2759372669886551b0d3636bfa8635140d328674e932719424c5a6c5c6530c9e2b8a2d9c25b0b6535ce5738b6f2fa228da6b4cad5161e2c5497c8a249acb176c2ee8b749ac759445c28b8116062c645b48b5d170e177417784eb0d5e410a55ad49505e90dfe1bf855115690e7e170839f1ac340dc2ea4d138caa344a696c3d120e12aae17a823115552f3e0f48794956b14fc55a498babf6453a4c4c98b0aa214dc4c4498b931614fc5e74d23ac6e2d7c29f89709a2f1984a0c4cafa92e09541668a8682bf3d5c77a815f1be1312e8ac8caf00d52a1e5dc83ac93c7278c543834b1895345610280ff1dde0a7a684d0332cf9204e329881299ef362c32494d499e30f0c24a4cefac4a205a676c4b51c3d0f2e1e5938099b712c41e1910e99b30f1c99d4cd59e524b8253ac7330e6a17524f1c34f068e29d24e6c9e3139931ae0248132941b28341a04c25aa2a5ba42b24c098d9e271c67649f5825204c401583b91849)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29bc359861f0da2208c41090db20661a6c1a78ac7269a2b1234dc61f0d661b4441090331046436c5488cca879b083c140971103f6091c46d88df1c290486090830485030a0436681fb12a2236c53483cd069e45243598aa0879b1acc55191488503254436683cd05020d3c37492e917750a063668281079b07ec4a888db0d9a1a6c1e68a850f1a1ba4359914918b2208c41090db20664d3465e853719850f361e6878d2da61b344a882fb0e8a04c434d81fb0b0632b40148a7b04ca3124a58932717ee34541bb86ef1ac1252635997a08f1b1b3434d81fb14da25223a2c69b0d9e07ec65a469b8d9a254446d869b069e1d143c68a368e8b1b3434d8281869e254417d811d11b607ec3a2895b05021acc8a48c592ebd256e557854b12b51a6e4a888db03f61a6c3c68b288d3753bc0fd895285030f44140869b207d1d164a4854b14d50f364a888db03f62ca4b2983cd163514261e885088d9b1d1446f895111b61b3470a4aa3994631646524aa195462a82366c8db22922084819882321b61b323a2c745145625443a281fb11b62c7458491ab03ca25aa551cc5915451d163a2825f18011d166028c010caa1d141e39498980b30144a84c0198022542602d349180319545f2c8db1c292eee85088db2ca62b2a5d2c5790fc9277e3108b4c92a307ec12344818caa193c240494f929e277c4a84b658bb250ea4dec57d13790d562be8354873f07641cf4b4b84724fe254cc4f126c5297eba3929284eb193413a4a1d8ca25d024fdc3471f2d26461a791ca931f191cb5e49858c9e4d0a3aec4f52b39167eb698c008943070c250459d81da463a232c5892a050e861c39500873f45c4baa432fad3a3c6a140c5750eb907ee30f8991041e07ec96b839f05020e848a488230fda3bfc2ed8d2b104240cc414871121b61acca628e15062a1dc499a8465065e2c221d0c99103f60a0496b8a7485030e7c02992d7041e34ac8a488230fda5c4c140870704020e8477f96bd290a16742cf97cf0a7e34722cfcc6f1842350c1b28df08b3b4f64b2e932b1b6213541a9859f18990e8696b820f1a560e821cfd2d7041e34ac8a488212066208c86d86b305020bd41cf898504b21674a708c59269a27ea4c2c2fb05ea0cfc1a283952e89167631d914910521c442ce439f87325b4c02985870e0e263c1cf836f11590e866028d5d0a9628720fdc20f132207ec1d0897d1a564524410903310521c4441190db0fda1acc52f8a991c2a26142ed8eff266a1dc4232832f2251261654c914910461b3c70091b918fa150c63643a1850226445a581fb074226148a488230fda1acc62c820f1a564c9c1e390a1193a15446be43a185ea0e841ca833f051e50624c2c28113222d2c0fd82fb2292208c3f68985041e34ac86d882120662d949a68d6d0a7e28625b2cd81143a14e46b8498580a6083c36784ed0c5e2e0c77f83c70a1e2614a2b4b4ba2921acc0fd831518b229d6b028b6e8b3b0d9c2ce959893f735fc2a18c268c7736042a18d5c83f71c1c02989fb2c12083c6958a5f0e0e452441190db0af653bcb2085db2d7a58cc333863b03f6163c223929894bf452441187ed0d56586c52f8a752e663214be78c6e94eb2b3cbe78ab093f71c1c14082fb1696160c53a89fa969745243598b4b18b253bcb204b4ba9de56b2564c12505f5297e551973518c92956739966888cb199c23249918c3e5c4c4c8820f19c926464c8820f168d26463838281041e1b3c46f89910b0645e417d8a7513f62954588973314be53045634a5595925ccc64049fb80a60bec09882f52da632b4014826518920e5414f4991841e53bc67f48df841e34aa3f2c7e5229d1a4633588de8503083c367979113f6083c52a92d704be54f48a4899110521c445a58351146628c45158a35227e0a043488d06969725842a88ae094ab27ec2c1820f2c5127ee10786cf2f22546c107953d229220a438889fb16962d9452a83d10a9642844ba4a55969a29545a44b6596ae29545ad4b4b96ea2de452ad50b273e56624fdd149104a208c107953d0d564d2417d8e15023a5dbc68389fb14aa2a365158d9715b527ee6798a32918732fc46143e1829627ea128c3e104a12a1e071915494172e942ea49e18afa06044de42259d0208924d8c0d7217d263e9ec90372cb9262e35389fa93071b2c50643fb89da0f9ca8283fb141525f6b429317264e0edc2584913857a015c07481bb20b523361b69347213228323c9c36d2d611d1e2bd8ec08c2f5fac2a9853f151918264f0855319ad16765b784c5169510f621e85ca8a7b197415345058af211b2273c1d701b1083e367820f05823ca4645824509ce4fe21f0d3bb049a4992160c20f0cba187c160936d048a1a8c17d83e10a0a5c4c8a4882120661e4c3678a8b05be0c54615858f0b3914161f0820f1e520b0417d865d0d9e182c31a96070a0a14f492a8e330092027c3a39531095e527a29ec6cf0e12428a282c6cf041e3ca416082450bc2177c9b6960707c21974128860b0c6a500c35185d70d4e187c8a488290ff2141418a943b06cd1416282835306ee0de41848715206e163c2e6852b1d021062282c32129de304a1f0c20f058209142f082fb0d9e1974351936d0c3e0f84b89970100921d1c629897d266214144d0831506ce152cba489648a0b309c921858f0afe5c1a1f0c65d04a2) (ReplayFast.packedGroup 6 0x5cbc5db88a119020df45338daf14ca29b449e870318de4d22640c5ef199e331c3c48aa712d131f663a82fa952b1afc54a4c7580a60cac1798c750dde1b643054c7585e6014c195928f0e631b5c3984c6f8cb640e2632cbbd08292a9e4df8e9f154e07949794c61967a2c6c8e68ad8979f258c4b3896512862f3c4b84c51803248ea4dac1cd1369313637880150362072cbb243e38b020f8a5f1c8db236d24fe5f1893e98830d8c0438085291224fa1f0c2f7009e08d41f0960c987f18cc004804698634b9c8b182a298532b8c16b8b788d071a0c7c48f8d0d0e3da260fc97912c20b5c4b342c78d920bdc163823505e9306636482f905ee04a453482f493171a8c4c54c0fa57e0a9a605d3bb2d560cfa1f0c6a70bbe0f82537d4af005608ec97543e18d960f84015482d905a3c823c9d73d074e1e4c1b98a6e980b15fc9e24c018b1e424a5e8c6cb2de91c065c3870117092f062c18d6097770fbc99d4bafa6a25d8c20a83bf0ac52eaebb19052925f1b2449746918c3a1a422d5d5990b563f525cdc5dd25bd2c562c78d98961319ac8ea4ac7a05e194c3238ae695675e44317924105ce2a82551cb2d069e28ea550c6751a763fa2548c5211f752a3651d834b16312a1635693dc94f7357c2b78d8294eb2dcc2b78b5c8d9b034436486cd23fe1b7c378926924e91b360108a750d921b3253aca752e6d0be617c82f7058e29de11882f4842b2a6c10a940e94eb1b2438291ff058d29be04f80d894db1aec35e8b6294d72c7c2b78b2285f3294452782f90c5229a6b5690c521860c74069815094a30bd417b812b024a4764b564a4f8f3e0b1e16396ab147b338cb5642c7863a0c6c1639354942f314426e49e98c9e195c57449dfae722d5a3fac96b07a225b21e6c6710dd20f349a58eb88b271ba430a90e10cd65ce43fa87eb0fda0ae4819880f1faa1a2c346859321a12336aa286cb11991e4e15182a704361e4a18bc319062e0e9ca65819f0545264e5ed899303ce294a096c12d07e235ba4dad6bb07c5269635685751a59268e33591a49147228c959489b913643d24adc66b27a9254688e92b291c32f446c28a771a15237e9d58bf6815316240548c188e8b021404082a28d9b007c0668deb1a51112e05283ed24a90e6e36582f504620bdc5de8a5d0736112a2f6d6b129960c6a288c0170046100cb7e44d18aea32aa240c36d06350eae042919e824f049cb7943a58bca17b42f885d90c9e37221b3c0ad048d0b462c680a329cd06368b390b2815b187c19a836703f602b40c6829d8e0e161c14e8e1a831b0d9c0fd80ad046e08c419a818d27b6162c0979458831b0d9c0fd822709021acc8a490411046176c3f68227090217c431d82d11a963a142a8818c85a3150c1e88d20815b0d9c19a85e505a2161cb14404b8b0e0804ae3870707560bccb7580ad00961d12168c367066a5d2c2f2953d05a20c542688a7486cf1b3c19a836723da452441187ed00a6237c18a82df0c9e1b34bf683a525c6089c28846cd814e16340299345035e020c366840b0709237e2c693db025e5a821b3c33500a60d9c458c707040222e21b3c33500a64ccc19a8f27062a2684711974906cd1efe3339335156e2ebc4214511a1c250b42884745a192567a2dad0e90b6a466408b46cd8cbe163493982f325c5027607e809c8d370364a8995be85a31b3c68682d089a3452441487111046436c3599742835b45bca3181ac866b091c30f833487ab111caa743358d361b343598335207e13448a488230fda50b401f822721b6197c2c484ff00a6106c22c83d504b20bd493982a089a31a6c3668335229220a432f87f123ea0c5219ac6cd0d36014c8f6833514ea0fa4b6980530cbe1d14b69805309a2136465f8eb32ddd1e3613180d8866b1a6c3668a3723da1e34029914910421efc91f833518fa26d429c8c74866b0d2c19a47bf934645244118b1523722e0a3c6d1ed186215444d247459f262e6a366d1490d661a6c22c85e517be1b34029841b0e8a1e345748c592c66452441487110cce1a2c24e86b3104240cc99a81c92bfa0abc077882321b64b3c81f86ad11be59bc2b987bf2e6a22c439b48df8d6640fc8a488290e22208c86d86672c6657f4345966f01de12743d891f68f1b2b9c3a2c0530d9a17945ef914910461fb434d83512f2a1e342ed942d0e8a4cb45ad478d8d9a17945ef80530d364cb48a4882306a25e545ac47458d661d12366c6cd229228dc3598c5914711d1633382748d9b45244118797144a1b3451b81c514451b365278a3d2982294235cc0ef20ad1a6e2f286b913be0a04113869b0dd244fc2f286b90d6634bc820469b8bca0a04113869b0e8a1b343f247458bca34aa366c281044e535cab946b98c3e0a0411386550d3644fc359944b0bb61ae42a88a168d73089c89f8d7c8a6f14dc6a0469b8d36277c123805305021ae41188ca10d360a041138d2b0d6641042ed8d110a9627a235ccab30d361aac8a488250d721bac5468bc08d730a04113953d26921f9234dc2470c3e1a6c35c80530caa0a04113913f28961b442ed88230fda17c41e383d10d9a1f943a282311942355a3a2d49917562aba366d4992dc91a6e0298281044e1a6c11882370caa1acc8a4944b1046176c3f688e10be227741e88c1e8d37198454543cda1c23d9c3f54281879a07ec107828111be)) (q (ReplayFast.packedGroup 6 0x53a0f3c365137104fe029832a813b2cb41ac8b1880e3116c99783b325c90056895813f002a079c1888071013909fe156943e813b0bfc66f8cef061a0274156943f0ed644bc392878704fe059c003407180e210ec2f7431180e210ec792427f81d60a0c8f481e505b501c6899807084d301ac882914c80e309fc00a807103be09a4809816111b63c4c91485251efe17345b9427f84fe079c00a813f00e244ac0ef84bb0b3a402c7458c1d12b2010c88281610b72107406280cb1e2a4a0c20c939b0622043c01585252e1e08449d585cd16de3e6c01c8cb92b062db22cec68911b62e1a221c3b91dd909fe21a96be83cf079c8a291d105f509a60b38ecc83cf005403881df04fe059c7628f25220a48a407e8fdf0b7210ec2928fe10b9a236c5b9401584d20054bb3827f027e01c400a82f30656079c96b81df04d20eb489586ef054e5d9c3838c651c7a0a0ca9241e783be04fc038832b04d20eb4377912b002a0bcc15397670e0e319471e827f0506264c19a82c11496079c5ea427f82c23c0a00ad12b03be337c9518eaf13e604fc038832b04d20eb400a870700a610e4292924a84d344ac0ef914501f601ac00c8cdf18964a8c92d8eaf2266494209fd12b02ce05847648f091e4a452c8759229220a1b2c06480cb01f603f47f7841b087614949cd8ff3027e09a2038c071138a059c7648f25245210ecba642699fa239ec7d18ff10d1201e402d82ad0b3902760b38ebe80e30c94221912b00e2312c0219105013a272413486a50d8e5284bb1967e84d301c404e843b0db5027689584431896077c8a28071220a032406582552ece38f406f804305e61bbc37887030db21b542e98cdb2be606bc15380fd01924a0421a96d5013a084479384f5185609a42af827f0eea1de472e8ada84ff3f6c7d8900d04fe41f2625c1df19be4a8c0d5444399ca1c0c22186db2e9e1b2403889f319be010c2bd8c4a888733940ef84430b9a10ec792923119bd33be0b38eba99cb077c41a8d0e92b3059c76743a192b20e840f38cc299c7059c0b58dc480e301cc0388f25018e00640a78cdf82c2059c7514cdb82d6059c0b08e091d9e5d9c78a4cd78a8225b266acbd503d22e9a0ecc1d926a909b6793826c99a3020404384928eeb1dd49ca8e889997236c3f24cc782c2058c6f34cbfa4ee108a65ec64f19dd32ae611856f1869329632486ad2362577440e83c7044e200c622495192a23f52651c6af2a9532061f7956a98fb41acbcd966b091931d663a951a935326844d44c758b2e15ec93f45278a3e149c8374aa78a46147483747d98fb22a9a637d1af2eda48849ac4c6582c2059c0b58ef11d765d9c6f74c4f96722cf433586751eed13deb4584f7208d3046b308b3e95bf09ec4b44aa78936116c41d4a15806a0184be180e51eb527e60798209041a16040cf8cf503a25d8c2b349f382a6055400c80c700d5253e9f585d329e619f246bce9f0f3e05740b38dcc8f3f3a7c6df8dc08e6b1cd43cf8c108f7b14b44b7479f936e31ba39ac79f0db20ca439a85872dba59e42e7473586521e7cb6982f30db21b5c082862d0c26285425d84d70e6a136c4f589f9154e2b7c46b894f0f7a27cc4ba895b92b625e256fc329020a135c25d862d0c2634ac398934917522b7c2998b5712b62d6a56fcaf716420d746274aa7853e098c8884a158af62a9a4fcc2e724fa5f2417549eba6d25b6a4dbc5330a722d4a3cfc79f2eae1b6436b8105065210ec4db49c98b0e312a4dbcadf1822015431686132d1a161c3228c652c92175425d89b7081e25d24dbc9f913d6285450c89c9136e0d1c4d24c6580aa077c4ba897912ce25941a383ba95bf0df456f8c6527d657ca637cb5f0a8a2d42632d1891981313e5b1840f16cd2b7e2c38437154f172c25a95f28f3f3b743cf8bbd2eae1b5c082862d06522a9c2f191f2954f2a9c1be9189182208246604aa7977a49ac20c935b2bc1299e14c82e6948712242ea49db83ca25a24ebcadf16420b5c5b349bb81ae4682082c1050046105228bd1a3021305a40ae8dd2820b59ac28b810900a60cac08285ef18de145c084810500a6089c4dd49bfad92034c8ab49bb966e2cf45788b1b16720d74b9c467382ba05a46eb4105820a5f5c0298c6f0655041617d89bb25ae014c1959757137e2994beb92d7129a18c459e89690ef619cc08249bf833a29949ab81f90cea5cbc9948a6706fa1dec80649bb85f625a402982e72eae2b643188b3d15e22c6c599867305ae57da4cccb3d16360eec59c4517acd6145a4a6c70320750b0e19f82c32c8522864a1857712d91cc635686af16a9145e084863100a60cac45085171902014c195863105f617bc637851718ca299481d85ef00a6337c6278731129a2664553977102aa5de42e6499980a6290c5338cdf1a5626fa4a6c05319be313c39885ef199e31d4553473193b625344cc89d71376235c3984c7580a61e24b2182932fdd3196a668414937f077c627917d137d145e28985170d4a1bc436d48a1a64e3192398c34f2c890426b3588a118ea31f4bcd85ef0cea014c98782e72ad60cac398972f021232063818a64821317bc11e8185261e014ca2892f719d60df453390151da23f8c8068e0b1e2e03bc0848738914331f42f7805306562284637d79b0e631cc421148a18cea014c63a930f18fa08f411a93f50656) (q (ReplayFast.packedGroup 6 0x7860478faf01fa04049c28f5915be2cd429285b11f55024e07e8df3020205ac7ac408f873a3e940818fa1056203f46f9805701ee3984017807902023d6406d842522ca1c5c0478fab094a06f43dc408f81b6040c07e80f71cc204047ac839d1f4a37cc017842522ca078438c87251f4203240498f2f031239140478f9f04e64b42049c7190e4a1c5c1ce8fa502063e8415880fd1be6015c07b8e61005e01e40808f5901b60e8c89187b91f4606e477b8115012611c623082da8127024c0488279030a4e4c7cf43a389460b6e2af8fa683c31c7c38687190e4a1c6c7d082b11be6015c7c780e123d20a0c230818905b63e9c79781e127d2157c2528faa873b5df421881031f420ac407e8df301ee3984017807902023d640b5839d245a3bdc1d184a31f4e11c42cb84dc874706e406d90f6873b03f46f981011eb214640818fa10562015c07b8e6100f2036c7d585b1094a06f43ee42158bb6029c48f84bb04290c5e2cf942f26e20d4c2c787be828b28040a282731e4e0e8c37386eb2a760c5c535839d05ae0d6412d866713fe1a74a0543e38d860d74335940a874728040a282731e4e0e8c1f183172a765d24aa643e398be28040a282731e4e0e8c46d81450dce0c5ca9d954d0d6a1b4441188291042436c38890330ed216ac5b743a394ea5314194832707460e7455a856d267a196cae88ba1028a1b9c375825b07c62f5c61985db05de19d42fa8f1129761d3a1f1c14504b657442b68a01267a196c37386e30dd6317caa68d6505de199412486c30e9e4f4c40186a106a605b4274883503ee0f8a1d1ca01028a09cc79383168667199c37386eb06661d3c3ce869910924cd21cecb6f0ade2d6218bcb0f0ade2c2a0a2ca010a020514aa094c51ff6029c32f84e5280a0c8c18b86a70d4626cc83785ed121a0b841b8952f19e50c5e2b68a011ff653147ca84d1062e035c06a92a908a23194a6443178ada28040a28ffb298a140419187d307465b0c7ca865f062e21943c981772e190c5eaa081f7073a49e44da831707c50e8e32f9405014e13d42b0886503620e741d19411059d1f4e2b68f950a02051450087d30d4a13f4b8994c51ff628044a396728fa7158cb4796c30b49140626881450fa602b453d85db135a269c2688cab06ca0bbc35f86e30dd61f7c0b6913b0f321e7440488490a0242b42d48d4e8fbf13442b686e705be1f7c223955f170126b62b68f951ff61344a628a01028a05f443281fd03ee0b7c954970d2ab603624aec45326c10d5e1ab92b9022d1f4e0a28a01298a3fec27284d11a8e2f6a281c675201113467fd94c5180a051650081450a062f2c4d68fb509a250bc1a987150b1e4dc2268c1450a062f2c4d68c7f104240cc2688fb512ba1f4c3598359266a353263fd1491f6926b60a285030cbe26b45004c71a29246ac1ac88231056077c3cb87af10ca0e3416a816d236a24325edcd550ade35ea5e5ca010c3e3ed45cac65f1359269e638856f18fd1d4644a96930055140e0a2850314023c9c3a896cd06b229fc4d38be3172a199c5e54a7f85fe091a3dfc8db0e29140e5e6856f17b505167fd8a01298a08ec0a285030ade2d52281c23b16d5051664d8a01298a15b47ca8a7f0b3e1b9c37186eb2a7646243df856f161e0bbc35f8b6f0bb6199c99a89ff108609643f688192772140c0a247bf940253142b68f9514fe167c8c4953b1936197c37386bf16b21efc30a954c99372804a62856d1f2a29fc62fcaf50ade2be253fc0a72d021b24b0c832504624d641c284532ce5134664d84d1193d25764ae8a7f18bd25762b7895c97af354c2b78d789733176c37386eb1fce1a743a745b597320b142da4b99a5c6389c4864b9597ae15bc5e44751972a15bc5cc42f98d920c948ff82f887430e843a84cdf88564fda1f2c0c323ed08eebf68cef19be33949a288650222020c673823b07ca0f0cb394ce7a5c60afc672886519be13940be90112f01337e672934510ca04440418ce725d61b4c66f4cf38b1a045c8f2856299cf33949a288650222020c0538ce699df33949a288650222020c05393b919cf340c11d4ce589ca08e49ab44e59696139466f862d00a5139604380c501a24f6408b967307d6139266fc65d04722d2c6458ed28fc71be43f142858ca64dbc9a582849807162c0978ffc959305e4b688c031591336e1329614997308e4a904c959b4e4122632d513022d230eb2e83999b6212ac1cc41c58d7e0712213d4cb2e6e0c8cb89821b176a17b4b5886cb084d0db61b6934711861b2cb9b83232e264eec5da842691874d1c1b6832327760c6a1ccc0530732136c461479582da1e5262acb6b16c214e44b94c4b8a5a2d52614c35d15e13076353811a97ab5d3c83084d719d9260e3a6978289030db44c18480949f187c8db49ff86661e7442495930e9d2726855962b020a587a239c587253e165c23985ca938b0e3ca04939093735c6c41e49a98472083a31ecb3f00125cbc59986bd0da22f8c411882921b61fe431e89ff19f61764307463d86a6014c64a8cf91a020d642ed864918aa18f24d0c3250209264e52782f692b30d943a747878606339a0e2c1c506ca52fa3bcc61f29a51dd6323861f2bf91daeb3692448bdf30a4592423b847608cc015459d9352268461185451869079e1b28e232fe6079a188ce3b06023982186c1512d86) (ReplayFast.packedGroup 6 0x305c0e68207033a069c10691fb002e3ea41b991032d9502f60498f5900c637cc60b81691d7a043c0e68cfc80c7005c7d48439017900e68ac8f58802f005c895801701263d640318ebd2196069439980010186073488591ed040d005e01c80170187305c6f94017802e3e9400090b88073024c7ac803928223af403180931eb207340a8801901e100e60498f59039a005c7d280010072053c87580191d7a05a48e48df280c705a46f940398072024c7ac9253210100e600b8fa51cc200047d090b91be600bc1da80631f5a1a2401c406380c6000400b8fa5217237cc0b48ebd085610cc061812f180d030e7d08e610bfe17ec7c782a7284d018e00b8fa51f42018c3448fad000242e46f980931eb2305c0b481cd1d7a081c102941123f60144831892f09da3eec4199713258a17dc31740638002005c7d290b91cc237cc01780399be6024c7ac8c1702d2094c75e8fab00c6504200bc001002e106c21080731be5005e7308467078e12ec0498f59002e00e4061925301ed030e6f980c304e6063494d40c381263d649298fa301e637cc02b80e300f20004085818524561c8c3d880c28217024c7ac92531f4603cc6f9805708ce038c03c800102161f2c3e487bb01870ba415482bf058a1ee40618f9f1f5e07047d586390021042e41d85a7176503de7d18083010a021cad78f2f1f3e123c19888ea8073005c6f98fa11cc209dc23387270f9a206c07090df04e609e47c7839d1f5d005e7308467007603c400b804500863e3c75e80f71f5a179c0858fa101c200e439380132e39042e233803b01263d64079810b0f6a141c1ed410b88ce038c0498f590e4e1f3491584c9030a063c2d3830f1e5d03de000980081e7127c24e8faf2e063eaa078c00100d5024e04981671d7902f60008072812705ac6f9808f80024412031c525182d000607b808f1f52036c00080bd1be6024c73080f501e63e847ac85b902d6018c7d280f103c2042c0dc91651f461c741c481bb2efd078624f849b1f5e3e9c28e852308fa4ef20dcc0931cc202f46f980f31eb205ac0478fa90b7203d47d0800102164a1c34392371f5d042e00280f10a32024c73080f31eb202f46f9800101ee036c2928ef7037240a2078c0631f4a00041da926a80c702f46f980931cc203cc7ac816b011e3ea42dc80f51f4203dc50a87210fa2018a049c0f1018a032c00080c901263d649c48fa1017a37cc07b810b03de4f0a0c8c49b1f4d042e00080bd1be6031c60b81691d7a14949aa40f18002023c7d4845908ba119c7d395d91f49024e05e8df3005e000407b808f1f5216e48b2816b0e321c7439087250ec61f4473b8f2f0126117416d409381ee023c7d480db0122132424d8092817b000407b808f1f52036c07880f91cc23d642dc81e11f4a119c05e84d11f4e126c41340bd81e239840478fa903c23e9423380f91eb216e407d8fa1000203dc06d922b0e521cac3b187d10992133c86f80bf0d123ebc9138fad02c210ec9c285251ded004616d8f2e8003023c7d48fab0b5e023c7d48fab000200447d383bd017a398407880f51be63e8415880631f5e1f34259871b08fa042a05ec0bd0e4e1cac38d87d100c63e8407f80fb032237ca05ecfab000200447d383bd018a02f46f980fb01f23e847ac82b105563ebc7cf84b308b20384a22857f1f1e3af4b83821b2d5d02f61488fa101fe02f2148c0f700c61f3413bc71b216502f60088fa7017a023c7d4849d03221c5c3ed916c83eb062479741919eb200bc07b91648023023c7d4849d01ee00443e687cb0e361eec0c88fa101ea03fc07d8e611eb237cc0179164832303dc0478fa9055e0ac41558fa303223984a338fa5216637cc0f0c0cb076a10d420941919f3e023c7d480f11be606447d690c11f1e0a4484341919f5e023c7d49139021709dc7d2401181ee023c7d480db0992117422d8e611f4a03d47d082b1021500067d580011cc203c407a80f31f42018c6f98f59011e3ea407b80db02d6015c3e687c90e360044001806080c703dc0478fa9099a174c7d74001811e3ea47d5849d01b601e40008ef700b2071c39b87e10a361652000c08f1f523eac24e80f701b6032c06480c500023d6407c98411be63e84017806327ee1c8423387d11f4a1334085d5ff03223eba000c079011e3ea47d5849d01ee0324085851903c2004402b80011be603ec7d097631f4e2a1c0f7c273050609e47c792d11f3d078607b808f1f52036c38b87c90992119c22e8fa51f4e41ac21a8df3005e456a085cfab037a01e40478fa9093a036c3ee81df011e173444c40f7811e3ea4065841b083a41447d2409389a23e9a047c0f701fa39846f9809322f6023c7d780fd1be6042c212842f1f4a064689c8fac8217023c7d781011eb2042c0de81bb1f5648dc7d1410b8e3a1d8c38c87250e2e1d2c04980fd1be604047ac80f71cc2040c7d080db0192078475e81910ece4adc0f78e451f1e09cc1c48f9f26fe086c7d1832d05b2042c79741e183ea0782268c1890abe3cba1d1d3c301c209cc13c8f8f073b38dc7cf41f5a6420ef40478faf09b212ca0f0c7190e4a03f46f980f71cc2040c7d08fa703c210c47d2846125625054070827304f217947c797e51f3d07867d3871d0ec61c64392809301fa37cc0808f5901ee39840818fa103c2169c0fa8b3d05ae4ac494f977d1f49)))) (q (q (ReplayFast.packedGroup 6 0xec0c2801700261ca491580911f5211642308fa700c63cbc0df821e80c712a40c280010abe06747d58f590ede018c2704013830a00142d3801720ee1d8c73888391e5e06747ac4005802e024c20d800500ce3e9405b8013030a01bc22c84771cc200ec03190bb01ba4972037c005017a02da009c0b7000a000400984770155004e00080c30182024c7308005016e129c009806f02223cbc00c80250126106c00b90bb0e321c9406e80671f4a00ec00280b7094e000427180e108b211d47d093c3012209e413981891f3e08fc7ac8bb929e103860888f2f0126106c00b90bb0e321c9406e80671f4a00ec00280b7094e000427184592786024413981892326081c7ac40139f5a004c730406f8836398400b90bb0e321c940008f8f09c611649e180e104e62fec7d091932365004e049841b002e42ec38c876501ba019c7d2803b00de04cc0278f8f1286179c117822d011a004ca0b40b780ce3e9400091051be600d4049841b00ca039c7308001016e44146f980671f4a3e9c1d987170e3a1ec43b1814f03b607347d58f592e4a11240c284590155053e0738e6100de02dc0a78001000a02dc88280670952039c7308df31f4a06140d28f590ede06e47d5414f8092418a073c0c11f5a000403780b7220a019c0498df31f4a3e9c1d9841b002e497c06e8461030a505c2f38a5b1f1d03060028437012502de0028093086e3e9c0338fa50126106c7d680b70092010c0278e611be63e3c2f39414816f3bdc002809300de02dc28c851b1f5612ac21c80c1177a1062060cdf31f4e019c7d2800500de005c0c2925f1cc206a40d082df2bc61b7a05bc005012610e477b8fa700ce3e94049841b00de005c6f98035016e019438b873f1ce2314c79740659be6005c03240b780ce3e9401a80930836005c0c2925f1cc206940d08f591e5e439c8b24067800a10c4049400580de3ea40a78fa500a2019c7d580050b723d640e880b7021e418c8fd9411033a069c36582f50a4e0ee4b98907521a502de0a78fa5012602dc1b181c2816f3bdc0498fa9029e3e9400285b91eb202dc0338fab096a063c28c9686816f106c00b80c1016e127c25e84bf01e63ebc7d084351be6039c38c871f0e4a1c341d182dd23d63982002c0671f56053c7d28fa90126005c00281ef1dee078424d8fa70866021c7d680f31f421a245b841ef821e47eca08885d0d960bd428f844283c3019c7d5800503c2146425a968683c300140c7c0671f5607440a78fa500a23ea4049801700020ed42198435096a3eb46f9836301d2036415493a51e5e04440ce929d29861e140154005829e3e9404984351f523d640a78fa500a2024c20d8df3000a07840c78e6083c303b400b80010156070622c847d1f4e126c0b984c8800b37cc7d48f5900ce3eac049841b030a00440028e60802303b400b90bb0e321c74392876326be39dc0084005830a37cc7d480930836005c0d08f2f036e489c3b0875f0e361d348b2800502e1019e7d4800103c206148828df300ce3d640de922e80cf019c77b81e10b1e06740d393392821019e7d4849d0b5e024c0f78df30382019a0f7c14f1f4a10d404941e19f5212742d7814f1f4a0144049806f20c63bdc0e08067086a37ca033c41b002e019a0e1c4331f59070628d81c7291d019e074871700cd063e037801718a607d44aa4173a3521f320a7cfa9002e00040c78fab0b5e12740a78f59220a37ccbe1876f0e4206143e881831075053e0008173031e3eac7d4814f1dee146c24e85af002e070c90387490fc216520a7c001039a44140a7418f831e3d648ac8001031e3d640e88fa9029f37cc0a78206837314942d2418f9f5216e400b89708307000422c8467015639820a7c017030a06940a741739e5e067415b414fa4c23982085c63700123eb2049c06f2b8201bc532810b0d9e024c7d28017000214648ff870520ba3ea420e814f1be65f0c38b871d0e7e1f5c2ab85b90a4a3d6477b81d11ce2082c0ce8f2e82171b3c000817323fe1bbc3788705021614647d580931f4a005c0008035084a060c7ac818f0b5e3ea450b9205009206942e0418f802e024c7d2842513a5060e2d8936522c905ce0378a648127014403783b507fe11640498f2f030603dc0128107021e3bdc0df83b5002e4c8420a841324223e9c28c80d7093239c43a0874d0f7605cc226832d04e2220207bcedd00a203dc8c5418380de01441da83ff231616346dc806f00a25f348c5409380de024a07bc3b52095024e028918b010604441da8bfd00a204ca037c01701263ea407b806f0306274a0c6c5190a36104425a8faa83074c9c1da80931f5203dc2d793b11f55053e000970a80df000420e842b1f4a37cc028806e82175c2c6f940f781ee10cc99340f781264c9c07b843519da2eaa07bd32707de5d34bc88fac818744146f9409381264c9a05ec001094e138a049c0930002137a049c001264e0fa462e4063887237ca00bc0931eb2005c7d480bd00c612a4a8340638002024c7ac80631be6305c0e681691d7a043c8fd80e326d206742408182817b024c7ac80631be6305c0b48ebd23f6043c0e680171f52000406184d5017a03dc041819d293e060a07bc0931eb2018c6f98c17018605a475e80e3adb25042061c0931eb2018c6f98c17039a05a475e91fb021e43ec0498f5900c637cc0b48ebd0002) (ReplayFast.packedGroup 6 0x4bb408d855f00ae016669d86752256474424780591a721e0c50f40599cf23fe49578ef480af474c63a8246802f10e48e980370d46090c29186032fc2173433a865d2a4e0bcc0208049002e546c69d40179db64084791901d204a3e3474d815d038e16c400b40498c3e3fe201bd1ef0de21b1c01b8c2b2672580c9514037809208f4024823923de1bbcba686c70e0a102c28e80492842180c5538525081a1bc4ba785e508360bcc192972b00ae0164b7d802b183a05ec0b6855f026e02bc01b921506f900de173867505a60cfc5e280db0faa018c07e803680ab2fc42a28054806f082463b91891d6a1a0c7bd8e551efa3de401b807080c7082446b8bce80b303340eb8c1d0055015e8438a1b04dd012628e91ef0de21bbc36392932e9e182c40f83f300925d6c62982fa809310cc8f786ef0e0a148cbf8804900ae5a7c2fc84f680af0124219974d05e64b5c024843323de1c14bf886f10dde10c421a83b5080a4d840a2974d0a3a148c17985250b1e4eac9dc961905ce2b1c793873123120df402b8059034a330202cc493088e1e8c572955315cd015e4b0896726de25e2024c43323de1c14bf886f10dde148c28e8525086210d41da83c725de58440a2855f2b6e1d448378049080a045ca2389f911ae25d44b3897912e625fc95540498bc2447a01cc7b70e7a048a018c33d2d61005e230923c802700c4008d165225a47f2002c057084a0394866805880030bdc00880391f4a004c77b810f00023ea40c1932728de37cc0318c6b1cc1000601c8fa5000a12a400080170b0645dc28786a5209a1e846f9841b006a019200bc0131dee00e47d2801128de37cc212805900da3d62000c4a90002104c01c8011000a0efc99d8bbc80031c643d980391f4a00440028001083610e426b84371be602ac7d6907f006a398400b83b1077a3e9c2308d3307ad005e21c8df30002004400284d70156398406e84371f5a0d8c02b871d0ec61c5c0098ef70b4e005c0248f591cee3cbc0e982a900de3eac033878b0ac23e9a037c52524d5019e002857b09ae5b3a024c4a9039a50448ed91fb0b86171c2e491410a520dcc18d401380723e9400880050b4e005c0008067004e04447978049011e37cc01a80131f52019438b871d0e7e1d8c7389207031a3eac26b85c301563d6473b8e608027023c6f9806702223cbc01c8fa5002e004cbe1849f0e2e3ebc39f94b70a3239c2024c02700723e9420d841d009101b601c8fa50022001400b80012f8642ec7d48e610b92562481d80aa80cf00e4008932700c304cc02782f480b300d48b2403980b200e46f9405980b2004400280611f525df421894ab01ee142c03397a90215019e21884a900021382030c0611cc2018c22c845d00cd018e00b842b21761c843e8871d0ec61c6439280dd000a169c264849d093e126c7d58faf1f4e157c04383a31e5e3e8473b80f31eb101860088017201e3ea401c8df301d210ac0b9806280b30ed400880050b4e005c0008107021e044477b8f2f037e016473080ab201e3ea4030818d02821d243e8806300ea37ca031c011201e3ea400080ab000a169c074842b00c5018600b841b086a37cc07481c080b3043c77b81111e5e06fc03d8059003e0ed400b800100c2106c21a8433086237cc7d68fa901ba42ec037871703121cfc7ac92071ce23eac28c81d1096a52dc06c8faf0552493a030c10f1dee044479781bf020e00142d38017031a05043a190770ec21c7473b8f5920f237cc85d842b009349dc7d44013802200142d3801703065f0c8c6883a802300142d38017030a00447308049034a06847ac8f2f036e004c7d280611f5203b40f887610e365f0c0788df280c3004c7d280111cc206947ac81a11e5e06dc00281850b4e005c0368df3006a03940f887610e361094030406d80223984024800100d9004e0088e610002004c24280b68027000400990b91be5004e0088e61034a3d640d08f2f036e00142d38017030a3ea407681f10ec21c6c009918080c7116423e81910991004e2158fa8802300140c285a700c637cc0498f5900263ea421580dd002e42ec008871d1f561d8c960401381263d640318df300263e9400281850002024405bc4312705024601780dd08b2120c04885bd0e523eac3b197248127018c0098fa5030a00140ce81f904023cbc04980e31ded024e00b81bf0126170c7d5920713061d02049c10d037e37cc06e805700f2005c7d4806f1f5a02dc39f80930282126c28c8fa7086641aa05bcfa91be6005c38b842b2175024e0df80170e7e1d2c3dc90f302de0aa41b082ff065a0dec7d1406f837e005c21690bb0e2e1d2cbc1406380263e9401cc00100a24722009c01301ba037c01c8df2807712a43d240138002004c77b803b01863cbc00285a7002e109485d871d0ec639dc0718f58807706747ac80131dee00ec0c280050b4e005c031845901221ca43b181f1037a06ec7d58fa30a4a0762031c19d1eb2020c01d8185000a169c00b800100c6024439187290f621d8c0f880bf037a06ec7d58fa3096a157c71c92331f4e2204c1e406388ce11847d480631f4d004e01d8185000a169c00b80130a363eac037819d1eb220e43af872508e20242037c03b030a3cbc0df810d00de1164049406f9e5e04340df803b030a01bc049c0910e461d2c0b8406f88c2019ea938fa68027)) (q (ReplayFast.packedGroup 6 0x2cdc1b388db01e220a459e87f1167503de56c8b3f0066187c59e80f58ca657f459d40f386420d4c3df407580a62cfc2f280092292208c86d8b3d0c9e385407a8b310aee28a40798b0700ea2cea07acb3f133a599a079cb1b229220ac3d78c710066457a073d6d32b5502de8a488290e2219ac8db950b016e5664a3980e681df03bc24e83e481e3236c8a440e78392127415786b881cb30bc1ae8cc281c71b0c335835d113503061fa85892062145204fc55d0d5100c61138bdf0be100b6016809f02fa50bc98a812b025e5b4c02982f3211208c42cf838501824314018409f813e013c01640e192c22bac2a98ad8813f027c0438c0d0265027e070802d85ea04fc17f802c8103020404f8451293d038611c863700120bcc00f850281bf197c9718c6b054d00ce59e9377163500b67928303005a037c004863500a603840198b7d16fe25245ba403380a600b431a80df0012038428686750d6a1b44411882121b640cc00f8f9d00664d3459d40338d6a1b4441487f91fd2384c7d982ad00661864a3040e18cea2acc69d8aa104e63e747098fb304fe517c11440df8c6a17941078b81167e2e1c69d86750c3a3fa47ce8e131f660ab4b4c4031ada600c2060c2f50436302c06080c38d964a02060c39f141900c6b8b8f1f1ae900b602982e7005a0bd4145834505ee04440be8c0d00c100b602982e7137645d4b69813f0182030c07a802d067e0c2c44b803114ce037c11896d3288e54bc72040df80a60b9c13996d322ea26ec09f80c301ea00b444b8637001203fc19f830905fe030401882f3105a21f40ad823704620c2c4e680df1876485401580e70e8e18f206fd6d32eda4d62018cc0d00a626ecb699175027e030c06482e701ea19ec01682a50cbe225c0048637018221f407280e7082500b631a805305ce0a3c14582fb00620d0408880df13765b4c8ba813f0186032433d826501ea03fc060827310fa03840718c0d07fa03c49b0802b08ae0a0401683cb2036402c7c18e8f1c1e4074489901881e35b4c02982e7051e0a2c17d80310682044407089bb027e03048ba80c301ea09940718c0d01be032433d887d01ce0396b9780e481cf007464b40e587fa1dec80e40e385f65b4c4af80e3003a50745de40e3980e1dca070ca071972574c53740df8c260024a768a07197100c602989bb2da645d409f80c301920b9c33d828b04ca0a3c07a80ff01b6030417f8307061200c431a80df01c2002206fc05305ce09cc43e80df10fa007c7aa8f9d1c263c8c019942a81c3281c65c95d30825037e6f38f571df639647c68f2b1f123d747748079093e06fc11482bb0e5d030ea4f9774818326ec8ba810324da46ccab4408f86a2023a031c32500c60f8417a40bfa5661fb440787eb2066193c33594dd13a23f54a1c83690d1902f63469639101902de335861b2b3502d60cf96f0815f11641404093acba36c425d8c00806f18b401b4091909e50d2047c5790cb2205a044c2672ad1021e01296d6810725142014081a57a5ecc44a407582fa57543b840718cce163432f821480df096c199893880db231c53b8cac80d3098c1b7834280cf187c81f406584b62e62031c325058d01763649600803f007c8d6405b816a0b0a02cc35917c501262ee86710091015e16b834d070e09cc17a82e7044e369414240498c9a096c1778958808b01141f0804900020bfc00b85190106021403b8081010e0d8c7418e051f7a3ffc7a380dd0566016402b8f0f201206fc086912680b3005c0248001010a0d8c7de82b31c0a020474180dd01063d1c0438fff00b600dc28c8057188252242928861200a1544250405781a2033c33f4049808a525486180cf07c1011640f820f006e015c30586f310b22d7437786070bbe1a9c5c3804500921d74bad8b7302da323c1078b4f0aea1abc5758a3b06a24f2c17d8759023a561c4bd4057806e207c1078b85170e2e0433285dd008a2bac5a78049078e0fcc1f78b5d0d5e015c51d8b87049e111c94f892516e5015e27a820f170a3edc2c092e12eb65b0c0b6817d1606306c58c4045806e207c1078049295e500432e83c707e60fbc4838b81008a015c5a58bf680af022469b8259170a2e1c5a78b5d049215d440287c708da11bc22384c5253e2dca022c65d295e083c5c08d370a7a0a94a8b82d504b22e145c38b4f0492199440190db108e203c3478fd5098a163c5c88b72802f00dc00b820f008a0126042808100921974152404986c6020404293bf008e233a022c435008a005c01b86070c16500435386a30bbe1784379885900920bec1958043220a4d84ade814b0192314cbc6957b090e0c82024c0170c161bcc42c94010dde181c8f185e10192031c03480fb01f209ac1d6971319160bec6299464808b44ac00b881f041e00dc8f180fd169e10d4a938e7c802f005c022806b018a102c8234017886a005a00fc66b0cce2df200bc05d002e2f44022803700d647448e980c701920094a01826b0ba6007c1238d3b24823f6200fc2f7074e0444a32401789f2007c012805d008a00dc21c80170d96052c3fd83210b1e0bcc289930f0236157c179835323a61efc02c40178872474c27c8025008a00dc00b8525021e052408a91d10b9a44ac0358513261e0324135946521120124a92859d03ce275200bc23909f2005c295843923a6007c012803705e6) (q (ReplayFast.packedGroup 6 0x452441487110d2225d207ac0f512da05cc0bd896b0aea5e144bd417b92ee03d44bd861f00c605cc02e90ff1c2a1dd452788a105aa0d4c11d88ad183d05ce4bd805d0ca605ca07ac96d0d5e01740bd80f50c8e25da0bdc0630e0625b42ba88a108e625aa07ac06312ea00dc019805d01ea12ec261896b0b0a38d42c786bb134503d6031974f12ea184c4ad406392e2018c4b687bd12e205ec01b803319ae018e0bd8a5f006625c429a896f04c225ac02e86510ae2273426e885100c603d4ae889631286259c63b8209069e0d746cf917c82f705ec691854d131a00ca0bdd51b12f505ce4d4896082e3017430a85d902e21c0c3359327078e524c15a87eb097640cc42092b482e3116402e89711dde4c9c1e389d082df0ca44b3415b864a30620a4c1ed137101760608b2b0096017458040c181822e1cae8814916cd012e0a48b6701822e1c364832500962dc445386dd2c321bc4af3814f16b615144bc414f89da41bc4fa414980962dc429c897882834eec19f40c1a426012e02580c0816b072c05a41378aea1422091d15322f1045e2c58e9881530d3405441158c8e5b1a085c3ef07f503ee99f83ae81ef010c7e340a98ca64b5203ac647156d015e99394c48097012cb3b80a912f1012e0258b2b00ea03dc5ad897900ae2c0407d892f170d03ee9b580f7ac3e01d603a80c19602012c595805d80ba25e203ac325170e4dac19290a923be2e1a025c0751c360c8c0608b8700ea080438388a7015a04fc5bc88c31172083c4d4804a818301d41948e1a80eb25e451c8707114e02a407b811d2ba20ca40298b7f064e41fc45286dd1742184c31682272ed61a9403a8dd116f22d6c2ec806d217a2ba44f48d07169a17ac2bc87f281532e1cba88b872e3e2e1c0548b79066a03c441187ed11b61acc5c1942d207e089c1e3828122ee162491f8cb281532e1c054861f229102a64d48ae9058208d411e86ab1472229c412808f169a196c1fa80c108a602a207bc32905ed017607b81ed03ca2dc451c805716b601748548b6680bb015c5ad80fb295a21143c880f703da2dc40f28a390b0e077c1ae838705fe14fc70e8b87162e1c0c4e48ccf025e56d42ea816709b64c0c220879e80af015c02e41078a9200ca07dc58f01ee079451c80fb16ce526c58b83470e1d03ee07b81e5147207b48548b7081ef03dc5b880fb020e2d6c58b834708c5015e2a58b870a92015c0194107820e2d9c2d380fb16b6042c2c7857d293651ac51c816d069e54e42b987a70eaa561c08e92fc8217364c8558a38820f03dc29c8b7081ef0e1c17f80f716ce041c08a8b170216166cb3a4115ad52429c716410b820e03dc5b3949b0a662d6a083c0f716ce15ec1ae838714720d3ca9c8d1f0f52163c3c885330a7e38745ad8b87162e51ac381817f228103de1c382ff0b2e03dc8c28247170d03ee2a28b7081ef16049ba93390f2a2c5a03ad5d100bb14cc5b340498692012202bc0370d8e015c5b88a4516b6017400f950e80bb2dfc36390950c2600dc5bc835d108621243f687af10f62d342c284d72c92077c9bd801f17062ba432f89c080af25e41ae82ff00ae364c51c90ab0a8a2d6a02bc97916f21ab42c784f518564a8c2b293a10b022d346958397147100ce02b822700662cf459b80531636017461497391671017659e8057044e00cc59b80750d920c941208b3880af2cf403a961901f62b640838b2f00ae00cc59b864f15e21afc0298b1b185203dc02e8b3b0cce24f41a3859f160d041e07d8ad90066017403a961915e21afc0298b1b18522cdc9dc82592f3e2cea07dc0752c322bc40298b1b069a0b5caa38b3a80af01742ba92d7166100ce0298b1b00ea015cb0c8b3d15e22ce407d8ad900660d341f140fb80ea017402b961901f60414363888f191603d411d927b048903ee17a805780ea017407a8053163603dc11c8ad900ae184c2fe8b3d2d1a0514b97881280af223c11a805d01f65b040298b1b04722b641a6807501ea2cc407b95d3165e15d432c86ed0f5e2cf4019805711ed03ee11c8ad900ea017407a8325020a03ecba78145167a014c58d80f718524dba07dc075064a2ce4578823915b2014c58d861301c62cf207bc05d00ea1ab43578b37166203d6ab592d72c3e17fc083405d81ea2bc402e961900e903d60298b1b06ba28a407a8b3503d20d3c4cc40f592d2017407b80f5020a0bd207bc0f71662160c03a805314522c6c0f28703069e593c8a0858f1a3e42d457840f780a601d42999185166503d6b3b807480bb017407a93fd166d03d611c8bb680bb014c514807501ea184c07b805d166203ec083c32505e60414081d2fd0de247ba07dcb1b167a28a41a780752e9a41fc6278b33166a20bc6498d3d2d0e1af46398573062636ac8d240f780a6276c58d405d80a62c6c07a86131452316c3d380752a72017457840f580a62c6c51489db00a62c6c514834f044e01d407a8239166e2cecaee85730af22cd44a68b2e81eb2cf4a3e8c6080eb2cfc03a8b2f00a62c6c59d864b01ea28a41a785792f0903d603a8b2f1676192c59f861f00a6091c07a822701e2208c3f6942d166e26a401995fd167903d603a8b3b167e187c1078b370d6640fc96b877a80eb014c59f807528f62b6459e803301e901d658d80f714520d3c6088b35167e26a403a8b3681ef2cfc07b865f0476) (ReplayFast.packedGroup 6 0x2f4a049c4ef264e4cb4bd483c72cce594c4e34059ac82280c9969666807f03bc0d4803f0dce187c36796410d66452441090332b5a199c99a809306a6091c65a942f00b226ba077d74b007d02de3598066807f1b3c01f80b717ea4c9c07781cd0a76359c55c83f50af2346a0e6cb3715260fd4b4d40ef866a1b3c01f80b717ea4c9c1e386e70c3e1acc07888230fda073429f8c9c816f00fc05b86b300ce0f1c99389ce816f00fc4e793270c2e15e430483f5181100fe0e9853f0d6e00fc993932d078e0fbcbdf806713c900fe0e9803f269214c435b80b70dd6076420d8d59122a2ab444e80ee83b306a426b856d0dce187c33885dd03b2091c9808cff0b1e38cc223955883b31adc0789549105102de20d86e70dd6187cb72891712322abc22c8d5d016e355a01fc1d3066a590407888290e22208c86d87ed0d6e14c420d86e70c3e019ca16803f2b5a199c52a41d383a628bc2bb8b5083a73a7498b84ef264e4cb40c883c707be0fbc14089e11dda1ac468c81cd8dce019c8508d6a835306a43678a05028a4c9c1e384ef262e3a7499683df07de0644ab9828113c22a7477686b100cd071e02e8c770d050186088819d00c1070e56d82d7163907066f481631dd506fe9ed8c02816b02d40cf8e8083731ab490141b78b065e24bbd416f8caa1fb42ba83d102dd064627790bd12f9062611882a6830708e4b0c40ef8c8e187c8a486b30cce1dd4bc2882928e646dc92182af0af21c44077868a81eb09ec03140658d4a13b44d086dc80c706444bd81b9114a060c0c8897b037258644b181b703120174032817100c625cc32780f50d5a259c4bb85db194a1bb44b08f270f3a50f44b241b9836e0624031897301ea089caee8976832306dc0c8805c836f01940c181a9ae960512032c05d00c625cc032861512e9019602e81a9036e259c0b8806312e6060c381934112ca25dc87f807106b22584032827c8353018c4b989770bb605c402e864f030625ec31090ff0d6601c43bc827512c106361e395b482e30174031897312d606a40c6817101ea018c4b987f5255625d20c6c18d030506a6031897300ba193c0c180f50d5a25ec310914910461fb43f3856d0aea25b409784ef2c3e55dc17d418d8aea5d2c4b64183830625b402e818d035225c40dc95d10f7906e60d48c7712ce017403189730c9e060c45089430d5a06e49248962837301740d4897100c625cc327894301ea060c4b697950f4e31dc4b3818d10a20c94296944912de0e6c4b041a980ba06340d481b712cd063603189730c9e060c45080f5031a25ea0dbc70700c625cc1948975114a089c4c241a980ba060c450819112f61c0c0c188a100ba06444bd806312e6193c07a86ad12ea0be4b2289628323018c4b9864f01ea06363108e148307018c4b9818300660634312914910521fe402e8b6512e906360c1805312ce250c4bd818d032224bc4b88c770ae600cc07a806312e61ab402e864f0c46131c8be87e327a906464bd818d0306014c4b3896300ba00cc03189730c460d7435f81910e0625c4263807512ed0646031803323fe25bc29a89710c6241fa0c6c32512c6060c4d0805312ce250c03189730d5a0174327835d1daa25c438196a28307060c0c6819112f60ca4192896300ba018c4b9896701ea1ab452b89748323060c07a806312e60cd446d8e15031f193c02e418d83062f8407a806312e61ab402e8cbd12e9060e4a18579265a25aa07ac06312e61ba40c1896d01ea25ecab2914910461fb40c58943066a0d2c1a7896506da259a0c5d5b5025e062a07ac0f512d6060c4b6806312e605c60b8897481eb03d40c1932d12d9060e0c1818980c625cc4ba861500b9060e0318973030625ec0c4896b2292208c3f6887b12e906260c1897b00c625cc1b3818912c20d341a4896712ca0c8c4664189830625ec32f806312e60174bd589768307018c4b9818312ce0d3c1a6894312c201740c4807112ed062627f818312ce0d3402e818912e2018c4b987f51dde2a6c4bb418992c2018c4b9884f109a1c0c4a690b512ea1fd405f89628307018c4b995d1064e0ca44b7896312ea29b4275818312ca0bbc5f086e48307018c4b982f5044e0f344bb40f581ea00cc03189730c46017207ac06312e600cc0298967069e250c07a89c912da0f3c37586e90306210c0c4852f12de0634af389632202543a0c6c2f3295615044b8418980a6259c1a38965069e250c07a834d12c258642cf41838fda05be2f4938d0be103d60298967068e25941a68961069e250c18b897a80c705bc07a806300a6259c1a7834d128625842c3865d16964c6431a416f81ea018c02e816f12f626a44b08351069a250c4b382010e0e25dc30f898e82f7161ca09416f8c5a03d4af78967069e0d344a18b4b12c103d60bd80f512de05bc4bd806310a214c44b6885707de4cec08984f1208e083a0bdc16f12f601744d48053183e1dd44bb416f82de25ac32d80630b0a05cc07a8c7c82e718b4b24881f23a62f520b7c06300ba1c0c07a896f0ca205cc4b686af0a5e15d401987e70c5a210c4ba907f0db619ac36489632a1e05ba0b9c06300ba194422c86bd0e06297c01984c302e62c244ba417380c6160c2c792b51a92129c82940f580c6214407a84ed22ee408c1f3817312f61b1cba785f3251505ce031826112d618ac019805d0c4e))))) (q (q (q (ReplayFast.packedGroup 6 0x642046c3350cae1acc46d808d04e61f548a780af144e0cd40788821206602bc5188a250b52506a046c191015e09cc2f286cf031a02345159317265a00b20c6c1910d66195c09782fb044e08ac36888230fda06342f84191833602b413985e52e26132ca36934703220d24711419b86ce06441a689528323236c0a280c38cae3852057c185066a195c057835111b6089c70a81850ae65c4c63b8b2301e220ac3d7944900b902be0c2833511b60d4432b87e50ae6452441187ed285a2dba046c0af044e023419a865511b6030c0c88351174906460468a31015e089c32a913f066a15c45418cca818702bc113808d066a236c36786550186292435985710a86512c8a78a790bae3f244c440c3866a236c32a80af044e15e466587cf069e1acc2a1944b14f2175c7e489810a722e8a046c4590d9e29c454e808d14962e9c66a85ef08b21aac1c987a72a7a1f9a046c65908b22a7453886ab106e1f9c3ac8823146602346a38a71050235dc35893170da2047446d80c30335053e1b98ce0819f01444cd40aba62e014443b80ab215645dc10440ab809a0cac98b805110ee02ac855804d22ee030a055d317215601440268d9d015655c48bb814f166e2a2406783350caa2a5a0a7c0512ae245dc26e8190815702ac7299317215601440268f71029e3dcc22e80cf03233dcc43b841d1edd053e0288c9109b9033e59b833519b902ae85592ad009a033c39980ab018e053c87580f4829f013419540cf809a58ba03ac6bf00e9030e0e9833512ad014602882311941014617d804d01864c9c1ef80512269030e06280cf0756212c1754051a1564c9c1f8923f01865f4c055804d0ba6036c10890ab247e0a0499383f107be0fbc1398191065a3124132966d070e0164317979100a1030e17a804d21564c9c1f883df247e06441aa8c4904ca05fc14f83950185042ebd9802a818759b490d8e2e80a334ec55087771f9d0136026814f00a21b2c276840b1d4d0146026814f0d9613b47e981bf009a053c08586cb09da014c7e48fd30bae45dc0618209044e002431980511ee9030e27686cb029e01347e98cb680a3074c4ab8abd0ef10136855804d2e2648fc140810b247e053c33a8d3b0c5e5e44a77820903a63e32026c2fb009a197c379814f0d9613b4940956f0a1d01360268fc901864802026c99f029e1b2c276814b264e01441dc840100564eac9dc82a5009a0bd486c833f2d09053e9878fc90cba08e44cf94e88217053c32e81ef1f9217e44cf810a829f07d497e86cb064a5864366814e83eb07bc36584ed0de616242c58fc90772178c753801b11bd07be93a86f12169079e20f803283c302dc03141d9965a28ec76a8b7283a7272c4a540b7998e02da0e6d7d91e4d06a667b8d3704762fb20c5c1d120d105663838bc0826f3fdcbb885ce81f718b498d40ef886e5442060c257292e0a8205bcdd702d63ba202cc32900b101b6895920f054d016638286e100a618b405b8e1b00b203bcac640598cea1c148ff80590dc2014c31688a5044e03044c2806d016e2d8436e866b0c261ac407d83530dfa21143fb860f0bba2dda07dc70523fe0c9c5d08e1b114a2ad441a83a91e22080c14c851b0b7e2fe2077c7050dc2014c05b86dd0d4a10cc99d40b7914a089c02c87050182261437080530c5a47fc5b088a5044e016438280c1130a19ac37080530c5a1b743588327016e43c437e835318f60ea45da833e816f229411380590e0a03044c286e100a618b436e86130d4a47fc05b8c4b16d502de3358053217a2dac42387110b6e5882036c8a5044e016438280c1130a1b84029862d064e2bea033c93d0fce230202cc7050dc2184c02c8053114a18b411380671aa201b4a168d5680db019c02c87050dc2356430986dd0d621fb408a8d5680cf229411387050dc2014c31686dd05ee0c9c42580b71c36019c30986b10d4a4cec2c180ef2f4e01b485e83c7087a086ca9e97b10b1e04dc07d8c37158a28445ee8d911a4d03ee1d287eb206603ea09bcc3d1a622b3450c8d9117cd03ee55a86ff06a60ea419f82d5149a584c83980fb182a15e453040fba1f20c442348c6281df1c148ff832709e502de5b68067012714e4031405980b2019e38291ff16c5016627f91470e0a1b8430984eb00a6229431682270a5a019c6bf8d8700b237240498d3080cf019c38286e100a618b45ba40678e0a1b843099147114a089c275864f00ce024c29989e681270f44aed813680cf14b427f80590a66282202cc7050dc2014c3168e1b129a563201fc8230fda062a018d5950062016474e9317264e0f1c4de8111007e599c3598067138e083c1f39046807f4c5c02c9327137a044402884ef1d3a15f401f861f07be0fbc01580932c625d2c0c8828104620bcc5ef946d1c2a29c438380fb040643940ac4093a64e0f1c05b803180b2590450193272cce0fbc0188d670a7e284a018c61f2292208c3f6974b264e4c5c0288e9d07be26f4088802b07de0f1c30f8281046200c202cc0590c3e024c2bf86cf05be35d426b80ef19fe196c1f58ac281df03bc35986cf007e187c19a86490bb64524bc290411052089c0d4865f0fe2311a0d4d713130d03be35986cf05be35d426b803f0c3e59748a48cb5104620a43f690db0e2203bc67f8649132e050c5e940ef8d9e0b7c6ba84d72cba32d411d95ad2b16) (ReplayFast.packedGroup 6 0x1f41a483370f2e1e9c3cd88030f021e740d28177036106ce03d807d06920cdc3cd878100f202a402e41b180f201f449d80a911f9069603f807d0b5a0e3c47f863f11f905de03f807d0c9a02e632086950dd90286045803b0172028405180ef8342579a050c0b90142028a05cc35d22e5028e469835911a1028603c807d064a399a045c03b001a1584a3a86c72ec50106335889c807b19ac02e403b801a00ec136826f01ae00a49d19762807701ec03e8f3b207a00348428f390b5e004e03d807900fa23e458788bf26221e6c3c080a9125900461928e48801b004c2c0800d02fa06bc9f5807702fa393c03d807d00f2391c13280112cf616040d796870b0205f41e286c709ea1aa2008c95d2619003600680130022160403b88650362393c9ab84530079004603b85b52d02197cbf68177186200442b08453070a1b544d9906f17dd004603f80791d0e3a5437c86f70022199c05088fe802301ec03e88ed2d2223f2006c03b0b02004c03d807900fa0104045800d1c8e5b9c72580a1002203ba006c03b0082022c009807f00f201f40bb95271cda4b9c743800d002202861ac88ee8117051403d807d12062c3c5a9892d0ca20d1c98886af2449010647f808b11f100f61798384807742ac27785812a4e414c25a94528027004c01e80a70b02028c02088ff00f601f405088ef26221e74424883d0075028600980a70b02028403b8fb7021613eca9385688083160405080a700f601fc03e8041011602e40d28f4f1e723d2c16492e7184a0354b2341a580f601fc03e84c511d24c443cd88030c7e241205cc0a701721314077c35911d102e603d807f00fa3d3c79c8295051a5234a028f3f1ea61a147a286d91ea1028e84290272d95022e00888f28083160403b8fb7078a042c27d955d0b3d00f62c080130142029c03f807d11f2240c4968651007a010445e83c51252156c333863f2aba200c46e88472a1d010647c807b00fe01f458793110f36200c31f8928807b23e403b807b00fe366c2b4856709fa13bc27d858f028a042c4fd8b0e802701ec03f807d02fa004c47c8929125a2c3c31f93d12621004e0be80a7001a004447f88ef00f601f4988879b0f3a1f14424883d00264b2c01dc927215624742a288628027029c006401180f601fc03c807d1f221f04892818d11da4c4447e400d80f601fc03e88f31212241431f88070f3a05f498888e8800f06140f780b3001602e403d807f00fa169c3818587000e5fb4b46800d052a004479b81a1033e3b0c7af82070baa106c0b3801303e237e43b0843f0e7600f47e5400d8e065fb4006952724cd0036008807f00f25a341478e750e065fb42c382730082173c2e5979703f2356c74a80b3001a01fc03c84a900765c9c749907d1cc5010603c807f0022393cb468293051e39d413985a7030a075c0208e8703e6395c0ff85c324123a4474a868700b901062ae82c9269e0cf4364808a80231c0cbf69526800f1c0c0c2968d0022069402093410416001c23f8489206a122c051820327ca397a003c587030a01e40d9800727e603ba105d6b705f503be933938b04150106b468011065e03bc9908185041a01041038202841b19d403f8079000e3a3474a8507184d081e2c38703033e5da4505939c81df03bc1fe41a583de00442c38703034a081caf6820d042a4654b2c42158b0e01fc03c81b3000e07fc85c8dbb02d2213a106c7030abe0edca9585ca840f07bc0d2974b0022579cb46858700f2081c0d88007254601e41068e3f02ba213a106c5071125082e059800b00f201f46db87391cd5081e0c280b3001601ec03e8041040e067c10194a91d5a3cd439c8dda840f161cbb4931d26a6113a101c0b3001601ec03f8206834b0044b4685870e060614059800b00f601fc26b88b920c25cb40ff81a50406067c23f912b040f377475887391e99080e0d8855f091d069633a807f00f211ec24590b91d223a540038dbb1cea1a1c0b4910880235a343818011040e080c0d288b908f606747274207802204bc095968d0e0601fc03c807d01de0ff4201847b091639b49a0866881df17ec300974f13420bd2008c12f01de004401981710a92224a008c58701de57d4b4687030b0e169c0c2807f00f20694103819d0baa11d40088e8d084a36ea0d2c587034a290a103c07b00f239346d98425006503be2c387032b76080c26b88b917aa386486b847301dd080e38185872b76106c09585a7030a081c101819d0b9e157c00842078e665152101d5271c9d004600180b900fe01e472b80111b7507d645786bf2d2107be02c88aa83374f4431f41918ae615c4437418d80fe01e403e8f9125e218fa087c18d17025864af3804f0d920c94b6981910462302c18f810f250200aa0c8c191031a2e04b0c95e7009e1b2490e91dd0d920c9452894ab1e4d06460c68b812c32579c36483252da608d41f08c0b147906360cd8ae5031a03c441587af069a06441a981ef071906460c68191041e089c07888230efe0cfc12c880b009507be16b804a833726a40c8cb7516fa03c43598c59009506361b68b26815f40ac40a9714811b0d1c585403f832200fc0569153011a00fc05680f1104602bc32b82730d560a04113913f064623345268a9f2e322afa046c03f032202bc0c68053247e0dfa01fc1910cae02340cd88db007e03c20cdc08d14fa)) (q (ReplayFast.packedGroup 6 0x26a4462403b800600441c382470076200441280f08077227403f807d0c8500460018011003302ec368861f00050046445882321b6004400c82ec807301fc03c8655262500664118003003226a41078227046a00e449688cb00061aac49d8f2725f221e201cc8cb00061aac03e93311212092c4fe8878803323bc001882300321dfc03c807d13525c4c11388cb06920a24326893a8033000c4d4879711de00e400c88ae807301ec03e834906720bbc471401980f601f419d40119046436c03f807d0c7e227a003c0f1259a4b3a001c1ef1116001c0018011069e01ec03c885303ca006445795390f4e1d540cb81930aee047498b88b68033000c00388ab064a006449788be8033000c00388ab064a214c00881e5069e01ec03e92c90ea61d6489287ad262214e41c788b311760d4c0a09080800f004400381e5109d001e008834f00f601e40038197032615dc08e93171125001e3ac87ad000e21fca9c8010800f00441a780031156001c0f7807b00f201f4364805d05ae02a417387810f560e341a983251e7a0c7418d8141254d00460038866801f0794031400b8d5a5362001c0031276002c00181ef001e01ec03e88ef262223fa007c07f00fa02843cd40038016001c03f807d0006003c43a819b0071003e03d807f00fa15cc00792c90eae1d4c40191250c7e4c44476400f83de22ac03f807d11ce23f41a590c725fe0d94051818311f5000e005807f00fa003c31f8807100a200c3ad879d0f8e004401c8003003100e600381ef00f601f4435931110d9004600888ab03de23cc4a688f8802301fc03e863f100e1e74455807b26222c3c4a688e8801f07bc005807b00fa23b447e93110f3a2124b3e889c8017001c008803b008201dc44f800700fe01f431f8807100a200c3ad87c7108e57ac04088670007191c007800b000601ec03f807900fa0d3c2bc8505194611ac97f8199032e130c0f2803907b1020645589032cee235203bc1910102191c0c6807710dd020643a890525924b0c96540418076004449d8041121222ac040800700fe01f443c892d069e15e42bd92ff282624da040c703125901060038191008221e403bc07f00fa0d3c96487570eb6200c05c40418c96242201dc01103de23f447988ff003307bc003886d0af2192c455807f00f201f431f8667031a201447c87c70e0615ec8c2846b282623d425d88fb0d7a172c2ed8b14802307bc44588ab0afe001c32f931900221a9c27d84f509de02cc0a280191252248c2c886bd013100660a2807f00fa18fc3338803108e00641a7887321e221c200cc07f00fa18fc3fe8647218e4bfc41883530d5e3124a2089108023022c00880bb0075004645581ef00ee01ec03c80250032009c0c08a1b2b2e4ca404080108077022c2c788ab0afe197c98c807700fe01f40778145153202cc01d810b1892157c19e923700823f32077c0070166026603f807d01321ffc31f409990ea24a41a781e901dd022e455857f000e197c98c952d0ac615940bf80b3013202ec045887512520d3c0f4857301df4b243a9875b0eb240cc3f487ad0df638842dd40998afe22ac32f93190166026405dc6bb113902ce003807f00fa24ec1c887570143200c321889c813315fc2b2817f0ac654b445580070cbe4c64045887512520d3c2b992c90b221d6c49180991202153c42f409980a2246435786ed0c9e00dc499408b88a622ac2bf865f263201dc03f807d0c8e18fca72866721b60d4c4078c49014a00ec04583ed0132125c34d84bb04c654d4347408b9156001c32f9319014a07bc03c808b092e0fe4aaa97b6811712ec64984ad0d1e0e2472d403b814a197c2bf932d2ac60fdc2328c8c8027029c03b817d21362194727903d03f211443c6400d8b0205f498a84911592099444a810b2b6e4f8cb0e4007915607bc003800d1e4e00ec192803b002601ec03f80791cfe03bc7a1403b8026003403f807900fa0df401d808b116623441ae8fc31d0e23bc16b8fdd057e45aa045c00d002600ec1be807b00fe01e403e931106b21e6c3ce8f491d0e36b43c088490342067c7658f7b016643e4050808a816701ec03e93110f3a21242c780b311ba20f4b4b88d88167163c03d807d26221e74424879b0f021e643c88359030a1afc05988bf2b0a5a5c45d40b385de02cc001807900fa02a405d81450b5a13fc09040bb927224ea01dc07b116a239c47c88d306920d9489d879d109242b4883858f2d2e23d2009c00d00f6004c2c7803b017622d447388d3069244ec8ae90f8817700ec009858f001a01ec03c807d0116221498896910f361afc3c080a18152238a045c07b00fa07d4459403b8076004c2af86c900ee01ec03c95e7024a0c94b0c8e490786411c857403b8026157c03d807d0076022c1928f308117239c03d807d06fa234c1b28f328077004c2af88850b1e01ec03e969106b21aec35f86bd1e660df40ee8381059a3cc4796830901763b7a009c00d002601f404580a1007601e4737819f1ec205dc47381ed10a905de03e80a1011600ec03c8e6f034205dcaf3837d11a60d947e24177801a028401d807900fa022c737819f1ec205dc1ac81b282ef22fc45a81ed10a50286006807b00fa028445f88b511664c443cb87a71ed6214a050c0a100fe01e403e817711ce23bc054877d20661ff47f288ec82ef003400980a100f6) (q (ReplayFast.packedGroup 6 0x2c72061c22b00ba03bc20d80c315b643d4816836b2892127c07684c9057a06ec3e48891010d030e00b816f15ba2e2c1b54089866a03bc044932d0502089c8e180f110461fb446d92e90be102260448a270112005c510833502562892044c33501e2208c00b80890186050c2bb8b0b025703c441587af06b20dac02540c3866a030c2bb8adc818703c441180050bca1aac05ccbdf0fcd02260788823002e2c7c2bb8089172646e45d6408991b60014061401786ce236c2f28005002e2f7c70a4017802e3c9c0a2808906ce03c441187ed11b60a049eb9572802f005cb2f803081134cb40774017866a012c19a80b9021d00160f080051356152c031400597520d9c00b82fb09a6001200bc1252da604ac0f08367002e00ac07786cf08165d745e94017802e0cfc84c803104462a44a278fba802f022401496d301de179436783791e4e585400b8e0d0c5e46fa0f0c6b301de4cb4374822b0da24c9cba58823078e4c8c14041ad93522b920a7c1cf271e303a03ac707148200e63838587007244ac07b96ea807300e44568db100a601641a991ed27b206b4309829d03f6597425d84ab09b6053c02e8b0300ea2e120d6c0592f2200e44568587040244540d681e080730b8417193d90402161c962829b035e597401c8db083eb0d7454a41f3a4b21b12016c05300ee00b4b1741f18e12596a006c58102fa4c54a17859f26e2098c006859925b25424a4f41efaad249920f1c65d04660994ad4934704a107363568d94839308c4a11406180a60bdc03096da81e72d8c5b08b43134a2d42062cc8101dd011e0ae8ee4803b19d45478d3b1e45006e3538f1e802f00c400b84ed0872147413480f90b9a546a00bc43b0062005c365840b086a10e4a6d80c5003a3eec89580310d96236c2f1801b044608848329083008e0a7c5e385cd0b1e1494079401da47e3894140401b803600742f140c5a41e0314b8741c1a41e0bea0d9c64f1a2506c600a8f6c834f1514031412d8a9e00ca093c12d024d04161af81e280fb01dc08240238472322c12e865d05ea008c20382652b520c0c03e40238066014c011962c834b07dca86419f898600ca0cdc6ad14ad06662228e1f081210120cbc01d046e383417d80431f71064e324934c81bf199ca1687ef01bd0646b898239126a5c4c11884cb032200ac11c836d21de34aa0c8d71304720c9c1189737099619140948d2b23ea427478f82de831b1ab43578b7b16ba05de4e1807682a332243338c868283084c937928c8243160432f80a708a60f7424a41199d563302051c66b0d76205c49e81b927aa46943fb880f0392184434682b90145044e16b96fe81df014c03b824681c3199c06fc801108a4f843b840d18b0a144426b8cd0819b130401940c1877233c205fc0cd01a2169205dc21727bd02e630a85d901e220a43fc943a800b05f467585810ed9000e00180048167000c2c940a9800643b2051c00321a1028600190fc810f000c3dc40838a66018a040c12514d101de011803280e758d417d4023804602040398077076a5204029905101ae26c45d84073804659ac0118081029641441da948101a201cc83a4081804601dc1da948100a6006c010802501020884970821d04461054209923b25ae035c06580d513620134a2e82e521f60c9461f80e081030094b5f83b52902020404185210d51020e8c180d502a102061da80810106021c855966a810f014c740841281070094010801b076a5204ae78403208e020c04380df0a8d021e1da8021004a006c20190472b9e196c17d94232196069cbf14083a4a603fc1909423049a08ec174408180c6006c1da948100a609ec46b86a92e120bcc28594230806020411d82e68103018c13d88d705e6006c1da94810d52142c201820f064a5c2401280530102037c920408180c601fe6e78db480ef0ed4a4080770102021c03f408181025b4c1da8c0d004a006c04195ce81030ed4b6994810c6a5864af3821d1db245fa03bc3b52da6520403b834501020bec987854726b204647e94081876a00b4b6983252bce060c1c28aab197501de1da96d32902099403f80770d52020419296c1155629744c54081876a5204132807f00ee00b417d930f1fa501deb69807702264c3c628407fada600ac039d3592f6d008e0408029004600741e08f1f082e032c039979b0846020403f92808133161c2e54081a4ee02041928635110e108a045c8d700c5020693b82fd083e02043188415082603441f09618810318d420f407f8d9218d203ed495018101ee61c929080cb1c0c032933a80f30734b6f4077827640c2020c44f040900ee149946c807312ac2734019a7b20e62009c003017d00463579238800f07040b0816b1bb1000e02080070076241400188230f86004401c89188007006400140118082001c01d89050caa000c00883c721422272008c4ef2676010401d8003007e24a403b88c4800f01040018011070e091c0038013127501de0018011070e091c0188543009a2462009c00300220e1c12386cf00f201f407888230eaa1dfc05488c50cbe004c49487092592411443a4013800600441c3824700f601f407888230f2e4c4447680790efe02a44628077002621d203bc89d0082193c0018011070e091c078882318b6246427787ed19b24aca020c00300220e1c123803b126603c4411877f0362) (ReplayFast.packedGroup 6 0x2c62061c005169d02ee0028b688173001457540ad800a2cb2054c005160502960028aba812b0014531408d800a2d7201fc0051a6d00e60028b8480634a140bd8b52803332fc0194005800a15440314005800a00640188b6b13520174aef877516dd00c612380ef006201741078235047a26a435580f11046436c01c803f111a2b5c58289dd0ca60d2458f87e70aea2c747198b29088e243c593403f81e220ac3d7805d135200fc0d6978f162500fe0788821206620a438888db2cfa19ac87a8ad4807303bc018820f046a08f4b6989dd00c6310c0788821206620a4388882321b6236c02e89a9158e007c08790f5269a2b9a018c005006228cc03186cf007203c4b91403980ba00143598b25104240cc01c8b1106b233a201cc005006228cc2c38b2500c603bc01c834d15c62b2408b91428073208c002803114661aac01c8d2b168e1f9c2ba974b16a900e6002831714fe134c57d4031800a2c94077834f14fe2bec078882300624cb45aa850d2f2900c600286ab168e5f7c5bb401981de001402e801916d626a43598ae10ca600c401c8a3104be0d4430f914e807300640028b6b018a546a018d32d2a3500867938b0e8033018c00280191352569400289a901de018c0289142803300c430f80ef00ba018c002801915c6362c8a48823104a008451990a92285008600286ab06a2023cbca8b47265a2d5200cc20f047a4cc400c8e1b04025974179963e80331acc077862b00c636249a4914f0a965dba006c0192cb9001600684ef06ce001432a800d007e179436788db01e2208c3f6802100720a0411390e10be20f1c99d808d04120e843178f74811b0034002865511b603c441187ed007200fc14082270be20f1ca7b40398b164b5cabb961e804300348a980050caa236c07888230fda00fc0fd8227285a438446d836d15965ccc6414005801a00140569153000a02b401f80210502188407888230fda089ca3f4005807e00342f286cf000a02ac01840218456452441187ed007e00340028d351dfe50b41e38227037e0a02006c367007e00342a58170801b003401f8b40801b008401c80052da655040064039804200fc04a8005092206cc07888230fda236c2f2808d00725c4c5a98227046250b42f585d712363c7c29b408d811a2c7a04ac03f036603c441190db0fda236c35587e716b23bfc22f8c272cd1008601f81b301e2208c3f688db0d560a04113942d00425b943f34021807e0a0404a88db01e2208c3f68227285a1bac010409591b600fc0d980f110461fb4140822721c2043a044d14522560a9a01fc03f01de001432f808909ae3e4a044c00506ce236c07888230fda436c077932d007e0f740448121177a5cdc3558145017602e2044c6490bb650b411382fb188a2ef201fc367007e03bc996800501e2208c86d87ed11b6197c2f286cf011219242ed8eff285a0f1c1138c4528460254a8b80a50056197ca8b912b0c5e536c7dc409586ce236c07888230fda50b4113800501de4cb486d8eff078e025432f97ab06290256b89865f0b0a135c24683d503dd02261b3803f01de4cb400280f1104240cc41187ed11b61b3c04481c9012a02a405dc36706da03c441280ef265a051405d863b039a394466240bb9582150c55740a98afe112c0158c4929a254b204ac6cf000a0d9c46d80f110461fb4077803f01124cb441587af0cbe1aac0548a8b14e602e43738a372f2a025205cca7310561ebc41288230bca205c0dc8ccd222e2b3c70b8c8481531b3c00280ef06ce236c07888230fda00fc04480ef265a05140788823015229cc0dc80210a863602054c1450d9e00140c88be51c020d2c711409593ee31b470b8cb08113106c17f865f08b209cc2f281850b1a029c1c28491064602e426b9255078e02ecb40829700560bcc108818927724d5c84191752dce532c111830d0c5e02242f8815f222d022605480892f0e443404a40bb827a2b2401540b986462e52054ce971c225e1ca4840899d1636f473282b901d2050201fc0ef265a001407888230fda236c32f85e5133e0344113942d125500866368aaf23723572002c005015a03c441187ed11b6008401f942c804302240108005015a03c441187ed11b60bfc2f286cf2e26132c19182272ec251b49be8001017618bc7de40898042001405680f110461fb446d803f285a2fa201fc2272e25008601f8005015a03c441090330bca03bcb8984cb002e18a411f835306ea0dcc010903725f6021e1918707293a4ad4bfb40178e0e5c4c19183a92ec218a418c919319f9001604480a904560d9c07888290e22001487a805c800b0d9c078882b0f5e20a43888089007e169c061845901de106c11580a9002e0014095806300ba40b416b866f0cda07ac26481050f92220c04340a981120d9c078882321b6005c594805d13b22c12044c0050bca1aac07780890b4e0d9c0788823150a2b6c99681450171022656b808901da08ac002914906b220ac3d7838d028602a40614143abbe2f62054c00501da0d64115914910561ebc1c680ef265a2b742f291b7056246ac0758715094a06f42c788212066208c3f681df0d66063c26b85d11c2a1bbc16880d11f26507c015821102862fa477f870b07920f4c17888c90151050e99a8ae681db005c56a40c381120d9cba580f110561ebc4148711104608ac0618b1f02de)))) (q (q (ReplayFast.packedGroup 6 0x25c2cb9482819f033c0a78006816700cc02480730046072405940cf86122972059c6cb09ea1aa494085e281571b2c6fb814d06f21562039c06300460cac66782f505ee08dc629834123ae5b6c8a5827a80930124006c00d005901460068076809300cc05c8095011a02cc357822d007207340fb93af26962e6a019c07300660014028804904160172024c0e7015600cc02880730092014c31b820305ce04fc7eb40bf8d7e0382055c03300e602ac06781f081473db46ff8d0502ca43ac764403380e60144024813f05ee0984097807300c6028c028810307ce0bcc0828117021600cc05f410b86c653d2081c07300a201248bb84dd042a014c08141058bfe0bcc11e84dd042a400a081c32b0412074c7b940e780a2014a063c1112ee63c7499b40bf9e16058c0b08e0320f23dca051c04900a201cc09f82f480a301cc028932d042213b411689c32f2242ac04a80a3016702e41a881428147001464c83c70afa143a039c0b300b201cc99680a3215604c4522805105ce547402c82091c6210cc02e8c770cea1a0a039c0490d8e02cc27680bf076a01cc82840bf814649d4378863123dd02ce05186c7260a50940598c6f05f502ce98284330205028e0518103260a17fc17d40a394be1b1c276813102523c64354407381aa43acb7b404982ee0122026c1e103750126365804d09da01240988073243a5c4c002804d215613b43658049026201cc10b86ad09da0134365804900ee42ac0988073012a4cb40fd883120661ff405980a3007102ce116934d0071028e11686ad2156025441887fd01725f1c0624073a43a5862024c6cb009a13b40399304801b008c02480871e4e029c37796d3001a05f41a0957b06ee00a481b8245014603642cc95272945028e37780cb24d64832006c0231e4e003405195f1004601240438f27014e080c173962d046a039c20581550656081478040a7818e07e40ba89308147021c01186610091023e277946b0ad24cec2cc95a2810f008cb0a4075804602e2034c2d7068a0d0412c83532b2101260be802300921a9c35193a8809301a4011807529460d041a2908904b20d4c024858f035232a401186050c26080c111407580d201d42c086f50046021c2b296570b8a06bc1a294a521364d741a0408780d201d401184fb068a55ec66d845680eb166425794a280d33c9c011c17d0045012601c8005045a07dc35d8fe68047008c03a92470b0e0d042488ac9068a042c13184fb0ad2159422a81dd25b254249b9402382fa008c32f80a71c561c241b88745010d008e2c0817d004601a40fe80492a4e528c2b480bf011d008e2c0817d0e121bd41a08023000a084c2c0817d06a64c5414a81af039e028ca5193eb21a5028e01c84472abe08b2047c4fb09fa1244085404989ea01242b240878b1a029c0d2817d10ca01a40fe835701b21144a5140498b4616845e2401d834e023200bc05d164e2c944448b230166044a009c0130cba2a2a009c01323da5e443178013045a1c1c01c81f7002e02a402e80b9000a057c024809526820312009c20f000a18bcbc88087018601d402e8105012a09cc356822d070e028c110805306da02a400983d1011a0144279801c810f5e44317820f045a00142ec86ad0e0e017401e80c30172021c9598555078e02342c19257267649d427880f70031021e3f587ed0fde40cc407808f1faa1a2c9cf8142802f5c4c00b83230c520dcc8048679246e021a122c57b0b2e4f0211fc0531386198208bc24507de08fa012c025022d091621880088487184cbc890950d92090657e805d0c2a2bea11fc4a920a108f6031823d209e381423c85c30b9228fcbbe423da0060bf411e8e04806710a4019423d885600ca105c623006506fe19287348037006c3fd4023ada6008a091c059024505ee3c393fe82271ab465e406f82260d64349869d00dd05be03b81ea82bf199c13e414198ae0d6a052c17b02be0504052816d132103be08f806281db05dcb1640a586820d4c11e4095812a05bca77816f018605bc04a81bf01de03b42778bbb006608b42bc80a50d2220443fb86c1007106fe116800502de03b404a86e701de13bc30a933b078e50a44a887eb0b1e1ff48298447121e00e20b7c0ed012a2674076932d0ada2eba077c13d0af205ba076c1430aee023204ac0ef0072199c0df8145265a014c03b823f0416592c04a80ec81df04f42b980ee812b15cc04a423f80a6074a00ccfb9003108f60bd815f1daa0502119d40700c500160028b7a803b001400e418d800a06320a8c00502a1076600281d8835300140d441d3800a074a117c005170d08b60028b80813b001404e422b800a24fa111c0050e0108860028a8c843f0014551421d800a278a10bc0051551085600288e0842700145ff4211800a2faa107c005141d08360028a8084170014ab64207800a2e720a3c005028d08160028a8e8407001492041fb800a2f0a0fbc0051a7507ae0028bf283c3001449041cd800a2fb20dfc0052acd06f60028cf68377001448541b3800a23920d6c005128106460028d448313001463c4185800a334a0bdc005194d05be0028d3882bf00146924143800a28ea0a0c005154904f60028ad0825700145294121800a308a087c00516e5041600288a881e300145e640ef800a3612076c005186903a60028c6681a3001447840c5800a) (q (ReplayFast.packedGroup 6 0x13c01d96d30682044401586f50afa068c5de401d800a0bd400e8353005a41fc316802306820cfc17b96d30222086c02789dd005600ecb468bbc8047008c00e803980524622016c01d0052008c0049188803b0074014c05900090076002802305ea52ac00e975506fa59b417b920f13d603d2012c0050e0627c200ec01d004759dc002401d85ee001403194ab2eae5bb48ac81b0801f001438180f6801707b457c4009800a003c03e86c72502014c00489bb082500260028009001e01f4363800b2502221c03b8053199e0174031807f016e1a149f680068017001400582fb0012003c03e974f00a601dcb6d8013833a0822005c005001e01f4363928100125d3c02996d305e6004c005801d1e4e082200ec053001e0bcc4438077199e022a009c005001e0bcc004807d2e9e01dc0298ccf09f2046c0bc8013019612a425b805b0149004e002800f00fa1b1c9408412801f0014004974d05ea002420b966b2f36032c39681e68013014c03b8ccf0011003633a801f000d0026002800900fa1b5c27a92812ded002e11b8296801318c417a88870bfe03d4002805300ee01844e48065041100160058033000a00244e1807d280500260058005138605dc006820305ce00b4195801313290016024820f001200340228217000a1ab404a86ed0f5e003c095803f001a00a2004c00d00460024022821c8013007404a800b09de0024024804d024e007404a800b004a002200ec01d021e002cba5800b001213bc99d83df10b6003401180490961007600680230016012400286ad00660074074818902a220fa00ec03f06b2018c01f80050d5a4eca007c049007e001401c801c801300b4006807706fa18dc0048013001600cc007404980920144006802300164cb40198013001218dc0074049801a0144011800b265a0122028c00b265a00cc03e800d0406002431b9430809301dc1be4045ae96002a01fc00d015900e600681fb042e0014101814306a61ab41ac80c501860cfc12c82868053080c119401d80ba0254356800d26de02b2009c00d02dd003e03e8ff2801b0034191800b00a6270cbc8862f0cea07dc804400d801a0224005400d8016014c99681230b06003c01c8013001a06dc463802909de031c047400d801e1c1c00580332d12014c4e1800506c606b406881870366003408a401380a6160c4e1932d2c51003e005858300a64cb4962823f00165b4c0db823100e500362ed86ad0fda2064b5a8efe801701440c6801300ba01440058323045a19ac35d84cb2e6e0074196800d007e051c00780ab0fce24f48d28067101e0d4c2c786f10d1a0b541d39063253a0b3c2b2401380a2002c02983230092184c046804500250126005805106460034ac6803f807e0074196805d001e003401c866700a201c4024800480e3002c21383232e26003433a8fbf04560f82028c05d0072199c028822c8093012405c40518d760074007800d015602e404680a906921abc6574049869216ca01fc2df00161c1c2c3820100725954031803f00ba199c00e832d001e003400580ab01e208340c881c506921af409091a50646109c6d1401d811a031400680490027020c05d400f80160514059805311620252006c00b003a004c087400b80ba02340058143015a002c04a80ef001a008c00786af26de02e2007c353068205b4005809501561abc0ca8062801b02ac62d87a7013a0d3c007838e8017002c03a80ad001a0d1c062400d801a02cc056800b00ea0174055808d0d5e1f9c42180c52cfa08b2005c0ad0016014401c834d00ba199c03780c4801b0034043805d007202c411d80052f2201c2058c207015a02e4333806e801b021c062400b80160034062400b815a02a400580b10167030c2ba808c81630bbc1a3832d06fa07ac0558063065636a43f3917d0f1e077c00a86bf1d563412005c32d06fa07ac05580b10016080c1738c9480170d1c05582730476001493886bf00ba06e4005893d2c8a1e3c3ce8667015d02c6196837d03d60514058865f04761a7c1958385199218dc0048ff28163080c02e83472a8e00e2055c05d0c8e00e204dc1ff0135029610481c680e7008c039817f016101ce011807306de5f22039c2f5004601cc052810f0276014c4ee815904ca4f9a052c5a7011300cc6914073803a008c031810f23da53bc046803f8a6602ea011c0730066022401f8005007206f4011821f0bb61ab40118095103a20c4401903302821af405d4073811200fc0de803900e6029401f80050d5a008c04a881d1006176c1ad8259067e0d4c0ec40a58046087a039c073011200fc0028023012a087c0dc4073814a2c7c03180730a662c82052c023014a0d3c0a140a5807e001435681bd0046025440e88031086022401c85db02821af403980ba811300fc0de8039000a1ab40118095027a06141a7881d1062200c8198193045900fea01832b2da608e401c865d004607bc0318259045a19d40fb803f06a6022486e8248811304f40c2834f03ca271201fc2390cba07bc131930f280602240558023177a01dc0f1811d068204446298907080e4e5c351957924da05ec82c89bb00e61dcc0e9803f08ae36847c28f8b1bd202941178f87098a1f62055c23901d901ce0318049004600ccb69802d00e602ac059930f0cba08e404481ef03ee19d41319037044a0364067834118a6) (ReplayFast.packedGroup 6 0x6c516402b80362962001c02b000600ec017802d06820154021817d18a5015601485a7007600bc016834100260074667805500c6058c0b58ee680ab00a42d3803b005e00b41a08013003a333c6ea8de502c2018a009c0290025014e1a0833f04ca178c04f402f805200ec00e8057199e014c03140038056000c02b402d8052007402a4003800a00a417d801d199e000c36392811856001400480370d8e14747534003805200ec017801d199e169c0148063000600b41ae8516805f00a417d91d3003a333c031805b005e3b9a01dc02900c6169c00e966d00b20df4667806100763b9a030c02900c6016e0f68545163d01660149294808300a400e837d2cda27aa017c15d02c23ada015c029005600740318057199e00bc1a9966d00760104773816b02ce37548828ea4808300a400e93992db64da40208ea502d2375201dc029003a05740b181610076073cb6d93690082371a01dcde5220a3ada017c029003a27b4031834100a600bc0b0803b1eb60c040128af88077018c0b1815d003a072c0208df51b8e0c040ce8af515f214cc01d8af6805f00a40318053068200744f680011df201640e580b51c8601046ea816901ba00bc752916905e64da438c8ef301fe1d94782828304510106014906501f2474c02040598052018c773816b02ce37547529145004a3c141c48b2280a7014c78940578052018c00e837d2312015c7be816b002a381a02bc0531e2600748e391fb1c0e05a4766405382ba058c0b08ecd1c0e45647be402b8052221c00e802b0012018c8c48e0702c605ac0b48f131efa47ec7664051820e04b45a9404f8afa13bc28783df006649ac5d5404d80fa0002025c02915dd006e0148b1f003600740258b531c522bd2025c01d15ea00a4002804b0d5a2c7c1ae801b0a320d3c000807d00c607940c78d1f22fa163c8309348809700a400d8519163e0d3c5aa805d0092537c1f18b568093001432e8703000201f411c80fa807f1e248ab401b8036051401d8b50803b0014192800080372d44002801d00362d5401b807715e90076031805d00522c7c0f2834f06ba0eec5ab401b8052001458f86ad00362d4c00e832500c62bd40f2818f249100ee00280292309006e0148005163e07a435685e500020c9400d8c210076492200dc029163e07a4356864f003500eea5e8d5c8037492457a401795ba195c5aa4001800a000403b801b2c32005c031803b007e012c11380370a8a01164ef8b5480370014000801b2c320bdc09286c914d1006e02280050002006ca01803f05f21bbc34f839b02b50116002803f000201dc3648045243e264a022d58d007f001400080770066297c0ad403b800a0004025801d00762dac00b9619044e5ce45b6403b800a0074000801b1646012c03b80170306297c1738ae12bbe05146d2936e806b2c9cb9c8b24805b2c7c590852d1645008ea1687ef017d000e57b8af90a5a2bd2000c001003a2db40018063006615145ab4003803a00040318b630a722db2000c0010056008c00b919b003e3fd2000c005004609540008017003a000c28c95d123fe5d34378802d214a00d49928ff50576103421d9269086e14945e28dff2dda3fac7f78f0901b65f0c24f93a50e2e3d043d8855f28ce3fb201ac01701aa06d40eb81db03a245d433e8f411e123db47e88ff5021a058407582ad086e028424f8fee805b001400195d10d8e008c205802d0cee37ac1c1837d05ee419c0ea82f52116013ca7c402d800a000c33a974d006e00cc00b801d1fea3fc4206843b24d210dc2528dff1fd63fbc01a85af16a62dac1e88cde8007008c8cd800500b2008c12a8001002e0074bb1802d00f612d42d296871fea3fb490c81b51eda0aec30684a31fd6000c7f9843b1bfd00b60029763005a055c2b585670d4a2e7a016c02d002e00ec784851b1fe100ee00280232ec6016461c8383083207541df856a805b00b40028023002e007402c867d16be19e461c84b9008900b65d0802d000a008c12a8001002e007402c807b16be3fd430684b51fe65a1c21b95ca805b008c12a8001003a5d8c5af802d007618342d890050b7210dc800403b8b62401a016c00500b2008c00b803b1fea00b47bb403b800a016401182550002005c306803b087610dc80f803f008b3bf47f8403f800a0164011966d07060bac0da81cf1ec63b8c6f0827b012100ee01180171fe63dd4016c1cf0705008e01480230056034c064801d2dc60df417a82f72652333c0c0920f009e05f4099932d04f605c2015c05300120df2011c029003a034cb718063002e06c40514017800a016400b401b864e001200bc005002e0d4c364831d063600149dd802300ee00740ad803323fe052c0a696190dde1bc4bfb93b50432430cad395e701ae013c84f936100360a8c9f181a121a5008e00280770d92487c52f82f52bce020452e4017a312001417a82f7009e0d4c19f821b0682044400496d3002e241c31692e12b721b8200bc0052da60bdc1a9834102220bd419f821b009e00ac113801d215e427c01d827300461bc401686d326b2030402b803f06ba005a01fc02d0c260d4c19f82f5044e096400f8aff1d722bea016c00506a60bd419f822704ae0d0400e974d0dbe055c358802d2f72017457f80df18a900b6002974d003a017462a861516c6024c072402386a60cfc17b82f50436))) (q (ReplayFast.packedGroup 6 0x4d408e8025035644ac0b3802782d2378a012c01d1446289435f82ef060a1c4c42494dd1469008600e80e68037000c002811d11ae000c002800b023e007408e912b0042006c01c835d009e288a010c01d014a070200dc003000a00540234003800a04749b380330042017400d82d7003a001408e86730d0a1a240018101004e00941ae8ad3261e0902013c363003a047405f805f02d20302012c02102120012010c01d0049006e00d802723a6001400e80250041009e9c38004804b024404a8ff6803701cc00e8005023a035c01d80a91fee006c17d400b8066001408e800b261e020c00e805d15ea0d7417d82270089006e08e809f0b0e026c068920f0041002e019801d000a047403980b7001602a401280212256006c9b392ae803700cc041976f005600bc1f1801a804b00cc047801d026e161c0164021823a00da005c033016e01cc041801d000a04745a981ed004a008404582fb004e002c7fb803782d2370a005c03316a60074002811d11ae002c05d80a0804f27cc8e9815d1dc100860128005023a008489580c301250096019802c804300cc0418b5303da02dc039801d000a04740b48dc3012602446ef401980660082005c005023a235c1cf96bb2ee205540a981ab1efe009c81384850031001602180050016013403580fd20ca00fc19f826504c602b40248025006d013611b91e0809344acabc96d30116025494086ef0bc601b404b94f88087007c01f86750016007400280bb2da6001c021808b01524a0403b849100f1010e01980050086002c01f8341003a02ec33a801f000e02d4abc81cb067e098cb698009006e033c81b81970331010e00f800b000a00fc19f82630cea007405d80cb000d00fe00f801d007e016402b80a50cea002c00280bb0086025400386ef00d9010e01b803f8066007405283530cea002c00280bb001201740548049019e29b40cb8d2b00d6066400f84bb000e27bc0208243007e04e47544037806e00cc4db854516bd00de0198b530a722d42005c04d0066007402e8005001602a402480cf007200dc01f8533008a2d5c5aa85e7114500de01980a9006e14cc04380f3068e2c3201bc03300f6028433a8c27202d002e019805100162c3c02e803700662d4c2998b5e806f00cc1a38145003a2be4021819b16d9002e019814500ba07b42a2800b006e00cc03883472d521e9c0dc8b5480e300cc585400b8066002c29c8c68801700cc0a48b50800b0174002804d003a01cc00580a900e20274121803f027214cc0198073003a029c750839f01d6028476240a78066020c1218073003a5d5c053807f220a136c01240a780820d74781403f815200fc30a8b60813b3b1cbab8f0702c2058c7b491591bf901c6019800b0152029c05b400b801600cc028c083002f1514038400b8066051400e8005002e1abc028864f013a0b5c1a6958f2ac2002a04ec0170a8a2b82028c6af01b22b8c01981450ca60d34ab080b92b1d005e0198145003a00145a981ed002d0136019804c800b00cc002804d809a02a4028405585ae369c9b74005800a00cc01b8021810e14cc0414005806600dc00e805d0042015432982d7000a0274ae283e3007e0514ab086af1a81027601b8af6800b00cc02e8055004201cc00e80050a662bd2002c03305ae00dc1ae83e3281a07cc2c7869726de15b40a2808f0156001409b86a5013a4bd44344055806600dc02e805501ba029e29980de80ab008401b801d00ba01545c783e316c50156019801d00aa0d742998b8c80ab00dc02e801d00e6008435e80a701d60e34a0587af0cce02c402a96231d4102c6019881f1b122f240088bbe814f00cc03d80b1071a3f847628da728161e9c02a86670d021f9c40f8bc90aea2efa04ec03300f604e47818533014101a60be80688043007401b80c7004200cc1a6834f2ede14cc52340218042001404785870dea363c053817d013900861a38020818f0d1c1a680370b4e031c7938539172d031e019834d069e5dbc2968a46809f05f42c081ae806700cc027804c817307b4616409980ba199c57f4085810a174c1659197018e062c33c80b9011e0262076c0892c9a2c42060cdcb02ba3762000c0c1000103ae6098000811b02340004091811e01dc3788090802f2b7457a80170e62585a05bc083016e2b72074c08f03e9039e05d807a81cb2b9403380b785ae0172048d1fb016d01660528058806b0244000401b80362ab2014c0290069038601489ea81bf00a44eb40dd8052537a06dc029038500160b98004816b00a405a4037806e001206cc0290bdd035e01489be81a300a453340cf929a0012065c02922ad031e014894e818b00a4b6d40c380523132060c1bf000902fe0148c38817700a466740b980523a0205bc029286502ce96e8004816300a45c440ad805251e2055d095000902a6ba78004814b00a4b3640a380525a52050c02917e1027eb468004813b00a49944095a3de0012049c6db0009024636c8004811f1c0c002408d8dae0012045c6c7000902260148b24810f00a4590408380522c7a040c029163901f60148a2680f700a41be40778052082203ac029165101ce01482e680e300a4591406780522c9a032c62d000901860148ad680b700a4582405780521daa02ac2f30001010e00280372e9e2daa01fc0052e9e2d8a01dc029007d00be00d8ab0805b) (q (ReplayFast.packedGroup 5 0x18c0008021003a4a8c1a080390006001c0058073000a3d940b58dfa800b000400e90eb01aa034c0058005044e19f4072803d0021001e67180271d69000e000801d000a089c8fd82fa800300cc031801d000600d400c800706a600e400496d306820004007800d01c2072c00980c90489003e21d8008800f00cc031801b0032001c00b803d001601cc02e806701ca2d5c5728f030a8a01540b18b6d0ada003c6fd40078032002c0398063003a02940208007220a01fc01e80e48037007400d80bf226d006e00c801f00c63304042833f0035007e2e991048037198c0058073003a001411381df010a432c734806115a62b5435f964c80334544002400b800a089c001800b00ca007c33a801105f600cc031801d011a001c00b803900024a040298c2a800f00740528041220a001a00bcf1702c2058c7c091591c150046031801d254600841a0803905f643ac8a591fb1c1605ac7c0400b8066018c00180350c62041c096803100590016002800b06ba1afc02e80030c2600440048065002e00cc001801100120194398805d000a002c1ae804500c600d430980e329ba5ce44248ae30f5e00641c781ed03ca2dac519858720764b4caf280e8803300cc02e800500160d74a6e88470e22210c86d80030c26038c008800900ca5ce4571803d05fe00d404686e9069e02f4519838b2fda2d1c786867516ee28740be80c51f090046031800505fe01ec005835d0d7e01740018011003200f4a6e9739108a03b4588879103be0054177811880330d7435f8613002f2dd4bdd8b7c802300cc031800300ca0044083802c802300cc002800b06ba000c03286bf00ba00d43099451002e2d5c5898b490d5e0d1c2ba86510022067c9b787130f3a461c0574017800600d4a288063000a002c1ae805d002e1ba432286510776027c0f68b44802f00f40018065000a002c1ae805d0c26103c05e80cd033e02cc06d400b800a017400180350c26005c03e80190146002c014806500ce103ca28819f01010066004806500520d4ca1740178c26005c00480650112008c03a40178066020c2bb80630d5e1afc04680a300b60d2c177800b0dda448429987130b1e021c18284f5026a14aa005c03300c6020c327800b0111001602e8017000a1bac00c8577003a012c5698a2300d22bb404c806f15fd0066019801d15e9005e0198003006a00142b6801d15ea15d482f8af2800b00cc02e8003003a018c57a800515f6002e0328106800b00740258613000a0d1c5768aff079a2bf2002c11315f9000e03180030016005c05480188007007400d92a300420d0401c80050016047c02e8003003a006c95180210682) (ReplayFast.packedGroup 1 0xba0074031800b00e600049518021068200e4001912b002a471cbb38eaf03563d94931807c8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36022 : (runProg 6 (evenMask 217) (s36022,get4 s36022 0) p36022).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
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
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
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
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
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
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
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
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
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
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 27] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h44 h63 h64 h76 h84 h89 h90 h94 h99 h108 h109 h115 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u35 := (R u99 Z1765 99)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s36022 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3805,(R Z7760 u28 28),(R u1 Z3 1)⟩,⟨Z800,(R (R Z4871 u76 76) u115 115),Z800,Z800⟩,⟨Z1761,Z5444,Z1761,Z1761⟩,⟨Z2605,(R Z6840 u28 28),Z2605,Z2605⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4132 u20 20) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1087,Z4985,Z1087,Z1087⟩,⟨Z1961,(R Z5574 u120 120),Z1961,Z1961⟩,⟨Z2879,(R Z6996 u28 28),Z2879,Z2879⟩⟩,⟨⟨(R u71 Z369 71),(R Z4499 u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1358,(R (R (R Z5099 u20 20) u84 84) u120 120),Z1358,Z1358⟩,⟨(R u44 Z2137 44),(R (R Z5698 u115 115) u117 117),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7238 u28 28),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u109 Z644 109),(R Z4771 u76 76),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1603 u127 127),(R (R (R Z5185 u20 20) u84 84) u115 115),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u126 (R u109 Z2384 109) 126),(R (R Z5847 u117 117) u120 120),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3531,Z7460,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3858,Z7842,(R u65 Z29 65)⟩,⟨(R u65 Z853 65),(R (R Z4904 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1831,(R Z5470 u120 120),Z1831,Z1831⟩,⟨Z2677,Z6890,Z2677,Z2677⟩⟩,⟨⟨Z290,(R (R (R Z4176 u20 20) u84 84) u117 117),Z290,Z290⟩,⟨(R Z1124 u94 94),(R Z5008 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1992 7),Z5602,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7042,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z462,Z4584,Z462,Z462⟩,⟨(R Z1393 u89 89),(R (R Z5118 u20 20) u84 84),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R u99 Z2230 99),(R Z5734 u117 117),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3359,Z7285,Z3359,Z3359⟩⟩,⟨⟨Z683,(R Z4806 u76 76),Z683,Z683⟩,⟨Z1650,Z5237,Z1650,Z1650⟩,⟨(R u109 Z2438 109),Z6345,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3611,(R Z7578 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z917,Z4924,Z917,Z917⟩,⟨Z1860,Z5510,Z1860,Z1860⟩,⟨(R Z2744 u61 61),Z6911,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u7 Z316 7),Z4228,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1161 71),(R Z5038 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2041,Z5632,Z2041,Z2041⟩,⟨(R u57 Z3032 57),(R Z7108 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z515,(R Z4724 u120 120),Z515,Z515⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R Z5138 u20 20) u84 84),(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨(R u44 Z2253 44),(R Z5757 u117 117),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3424,(R Z7353 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z719 7),(R Z4831 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5265 u120 120),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2488,Z6733,Z2488,Z2488⟩,⟨Z3671,Z7652,Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4036 u76 76) u117 117),Z163,Z163⟩,⟨Z1049,(R Z4961 u115 115),Z1049,Z1049⟩,⟨Z1931,Z5536,Z1931,Z1931⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6961 u28 28),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4356 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1210,(R (R Z5066 u20 20) u84 84),Z1210,Z1210⟩,⟨(R Z2079 u120 120),Z5665,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R Z3123 u108 108) u122 122),Z7191,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u44 Z553 44),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1564,(R (R Z5159 u20 20) u84 84),Z1564,Z1564⟩,⟨(R u109 Z2339 109),(R Z5786 u120 120),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3471,Z7431,Z3471,Z3471⟩⟩,⟨⟨Z761,(R Z4850 u76 76),Z761,Z761⟩,⟨Z1741,(R Z5300 u120 120),Z1741,Z1741⟩,⟨(R u121 Z2542 121),(R Z6783 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3757,Z7703,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3823,(R Z7768 u28 28),(R u1 Z7 1)⟩,⟨(R Z807 u76 76),(R (R Z4884 u76 76) u115 115),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u99 Z1792 99),(R Z5450 u117 117),(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨(R Z2611 u122 122),Z6854,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z247,(R (R Z4137 u20 20) u84 84),Z247,Z247⟩,⟨Z1101,Z4991,Z1101,Z1101⟩,⟨Z1966,(R Z5584 u120 120),Z1966,Z1966⟩,⟨Z2897,Z7004,Z2897,Z2897⟩⟩,⟨⟨(R u1 Z389 1),(R Z4543 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1373,(R (R Z5104 u20 20) u84 84),Z1373,Z1373⟩,⟨Z2161,(R Z5703 u117 117),Z2161,Z2161⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7248 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z654,(R Z4775 u76 76),Z654,Z654⟩,⟨Z1614,Z5208,Z1614,Z1614⟩,⟨(R u126 Z2391 126),(R (R Z5857 u117 117) u120 120),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3548,Z7481,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3862,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z885 u20 20) u26 26),(R (R Z4909 u20 20) u84 84),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u44 Z1835 44),(R Z5477 u117 117),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R Z2689 u20 20),Z6895,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨Z294,(R (R Z4181 u20 20) u84 84),Z294,Z294⟩,⟨Z1129,Z5014,Z1129,Z1129⟩,⟨(R u99 (R u71 Z2010 71) 99),Z5608,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),Z7052,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4659 u117 117),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u90 Z1433 90),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u99 Z2235 99),(R Z5739 u117 117),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3376,Z7298,Z3376,Z3376⟩⟩,⟨⟨Z696,(R Z4811 u76 76),Z696,Z696⟩,⟨(R Z1654 u94 94),(R Z5242 u115 115),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u44 Z2455 44),(R Z6533 u28 28),(R u44 Z2455 44),(R u44 Z2455 44)⟩,⟨Z3616,(R Z7592 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3886,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z942 u20 20),Z4930,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1893 u45 45),(R Z5517 u117 117),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u62 Z2777 62),(R Z6922 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4241 u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),(R Z5044 u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2052,(R Z5638 u115 115),Z2052,Z2052⟩,⟨(R u121 Z3048 121),(R Z7128 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z532,(R Z4737 u76 76),Z532,Z532⟩,⟨(R u62 Z1509 62),(R (R (R Z5143 u20 20) u84 84) u115 115),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u44 Z2257 44),(R Z5769 u115 115),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3430,Z7364,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4835 u76 76) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1720,(R Z5273 u117 117),Z1720,Z1720⟩,⟨Z2500,Z6746,Z2500,Z2500⟩,⟨Z3689,Z7659,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z180,(R (R Z4052 u20 20) u84 84),Z180,Z180⟩,⟨Z1070,Z4968,Z1070,Z1070⟩,⟨Z1939,Z5542,Z1939,Z1939⟩,⟨Z2828,Z6973,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z341 7),Z4379,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5070 u20 20) u84 84) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2083,Z5670,Z2083,Z2083⟩,⟨(R u62 Z3192 62),Z7200,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u44 Z561 44),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u63 Z1571 63),(R (R Z5163 u20 20) u84 84),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z5804 u120 120),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3498,Z7442,Z3498,Z3498⟩⟩,⟨⟨Z774,(R (R Z4855 u76 76) u117 117),Z774,Z774⟩,⟨Z1749,(R (R Z5307 u117 117) u120 120),Z1749,Z1749⟩,⟨Z2581,Z6792,Z2581,Z2581⟩,⟨Z3764,Z7732,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3828,Z7788,(R u1 Z15 1)⟩,⟨Z811,(R (R Z4889 u76 76) u115 115),Z811,Z811⟩,⟨(R u99 (R Z1813 u67 67) 99),Z5457,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2635,Z6876,Z2635,Z2635⟩⟩,⟨⟨Z269,(R (R Z4145 u20 20) u84 84),Z269,Z269⟩,⟨Z1108,Z4996,Z1108,Z1108⟩,⟨Z1973,Z5591,Z1973,Z1973⟩,⟨(R Z2904 u64 64),Z7022,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4567,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1377,(R (R Z5109 u20 20) u84 84),Z1377,Z1377⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z5713 u117 117),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3335,(R Z7256 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z663,(R (R Z4781 u76 76) u120 120),Z663,Z663⟩,⟨(R (R Z1631 u28 28) u64 64),Z5215,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u63 Z2407 63),(R (R Z5864 u115 115) u117 117),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3575,Z7503,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3873,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u90 Z895 90),(R (R Z4914 u20 20) u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u99 Z1845 99),(R Z5490 u117 117),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R (R (R Z2715 u84 84) u115 115) u120 120),Z6900,(R (R (R Z2715 u84 84) u115 115) u120 120),(R (R (R Z2715 u84 84) u115 115) u120 120)⟩⟩,⟨⟨Z298,Z4197,Z298,Z298⟩,⟨(R u7 Z1139 7),(R Z5018 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2018 71),(R Z5613 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3018,Z7062,Z3018,Z3018⟩⟩,⟨⟨(R u90 Z486 90),Z4668,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1461,(R (R Z5128 u20 20) u84 84),Z1461,Z1461⟩,⟨(R u44 Z2245 44),(R (R Z5744 u115 115) u120 120),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3385,(R Z7333 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R Z703 u94 94),(R Z4817 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1659,Z5248,Z1659,Z1659⟩,⟨(R u44 Z2461 44),Z6713,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3620,Z7597,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z3980 u20 20) u76 76) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z966 u67 67) u84 84) u115 115),(R Z4934 u120 120),(R (R (R Z966 u67 67) u84 84) u115 115),(R (R (R Z966 u67 67) u84 84) u115 115)⟩,⟨(R u109 Z1899 109),Z5525,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u62 Z2786 62),Z6934,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z326 71),Z4315,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1175 71),(R Z5054 u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2057,(R (R Z5647 u117 117) u120 120),Z2057,Z2057⟩,⟨(R (R Z3093 u28 28) u64 64),Z7144,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R Z4741 u76 76),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R u62 Z1520 62),(R (R Z5148 u20 20) u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u44 Z2261 44),(R Z5774 u115 115),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3446,Z7390,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z740 71),(R Z4840 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1729,Z5279,Z1729,Z1729⟩,⟨Z2504,(R Z6754 u28 28),Z2504,Z2504⟩,⟨Z3696,(R Z7688 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z4087,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R Z1075 u117 117),(R Z4974 u115 115),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1951,Z5549,Z1951,Z1951⟩,⟨(R u63 Z2836 63),Z6980,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z361 71),Z4416,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1254 57),(R (R Z5090 u20 20) u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2117 121),(R Z5677 u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3202 126),Z7206,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z621 u45 45),(R (R (R Z4761 u20 20) u76 76) u84 84),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1582,(R (R (R Z5175 u20 20) u84 84) u120 120),Z1582,Z1582⟩,⟨(R u62 Z2362 62),(R (R Z5811 u117 117) u120 120),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3505,(R Z7447 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z780,(R Z4861 u76 76),Z780,Z780⟩,⟨Z1753,Z5421,Z1753,Z1753⟩,⟨Z2586,Z6804,Z2586,Z2586⟩,⟨Z3780,(R Z7738 u28 28),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3835,Z7806,(R u65 Z21 65)⟩,⟨(R u65 Z840 65),(R (R (R Z4895 u76 76) u115 115) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u115 115),Z5464,(R (R u99 (R Z1817 u67 67) 99) u115 115),(R (R u99 (R Z1817 u67 67) 99) u115 115)⟩,⟨Z2669,Z6886,Z2669,Z2669⟩⟩,⟨⟨Z286,(R (R Z4161 u20 20) u84 84),Z286,Z286⟩,⟨Z1115,Z5002,Z1115,Z1115⟩,⟨Z1977,Z5596,Z1977,Z1977⟩,⟨(R u57 Z2939 57),Z7030,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4575 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1388 u89 89),(R (R Z5113 u20 20) u84 84),(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2189,Z5719,Z2189,Z2189⟩,⟨Z3352,Z7266,Z3352,Z3352⟩⟩,⟨⟨Z677,(R Z4801 u76 76),Z677,Z677⟩,⟨Z1639,Z5228,Z1639,Z1639⟩,⟨(R u109 Z2429 109),Z6245,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3593,Z7531,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3877,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u90 Z908 90),(R (R (R Z4918 u20 20) u84 84) u120 120),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u99 Z1851 99),(R Z5495 u117 117),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2735,Z6906,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z308 7),Z4216,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1146 7),(R Z5025 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2023 71),Z5619,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3022 57),Z7080,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z503,(R Z4684 u120 120),Z503,Z503⟩,⟨(R Z1472 u61 61),(R (R (R Z5133 u20 20) u84 84) u115 115),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u44 Z2249 44),(R Z5750 u120 120),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3413,Z7338,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z710 7),(R Z4824 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1694 65),(R Z5255 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u44 Z2472 44),Z6720,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3661,(R Z7643 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4012 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,Z4956,Z1023,Z1023⟩,⟨Z1924,(R Z5529 u120 120),Z1924,Z1924⟩,⟨(R u62 Z2792 62),Z6944,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4335,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1202,(R (R Z5061 u20 20) u84 84),Z1202,Z1202⟩,⟨Z2069,Z5656,Z2069,Z2069⟩,⟨Z3115,Z7165,Z3115,Z3115⟩⟩,⟨⟨Z547,(R (R Z4746 u76 76) u115 115),Z547,Z547⟩,⟨(R u63 Z1557 63),(R (R (R Z5153 u20 20) u84 84) u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u109 Z2325 109),(R (R Z5780 u115 115) u120 120),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3456,(R Z7413 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4845 u76 76) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1736,(R Z5295 u120 120),Z1736,Z1736⟩,⟨(R u57 Z2509 57),Z6763,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3732,(R Z7696 u28 28),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4111 u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,Z4980,Z1079,Z1079⟩,⟨Z1955,Z5557,Z1955,Z1955⟩,⟨(R (R (R Z2874 u115 115) u117 117) u120 120),Z6991,(R (R (R Z2874 u115 115) u117 117) u120 120),(R (R (R Z2874 u115 115) u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z365 71),Z4443,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R Z5095 u20 20) u84 84),(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨(R u121 Z2125 121),(R Z5693 u115 115),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u63 Z3231 63),Z7222,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z631,(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),Z631,Z631⟩,⟨Z1591,(R (R (R Z5180 u20 20) u84 84) u120 120),Z1591,Z1591⟩,⟨(R u62 Z2368 62),(R Z5840 u120 120),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3522,Z7453,Z3522,Z3522⟩⟩,⟨⟨Z788,(R (R Z4865 u76 76) u120 120),Z788,Z788⟩,⟨Z1757,Z5434,Z1757,Z1757⟩,⟨Z2596,Z6823,Z2596,Z2596⟩,⟨Z3789,(R Z7743 u28 28),Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3806,(R Z7761 u28 28),(R u1 Z4 1)⟩,⟨Z804,(R (R Z4872 u76 76) u117 117),Z804,Z804⟩,⟨Z1762,Z5445,Z1762,Z1762⟩,⟨(R Z2607 u122 122),(R Z6843 u28 28),(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4133 u20 20) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1088,(R Z4986 u115 115),Z1088,Z1088⟩,⟨Z1962,(R (R Z5577 u115 115) u117 117),Z1962,Z1962⟩,⟨Z2884,(R Z6999 u28 28),Z2884,Z2884⟩⟩,⟨⟨(R u71 Z370 71),Z4527,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1363 u28 28),(R (R Z5100 u20 20) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2141,(R (R Z5699 u115 115) u120 120),Z2141,Z2141⟩,⟨(R u126 Z3302 126),Z7239,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z646,(R Z4772 u76 76),Z646,Z646⟩,⟨(R Z1604 u127 127),(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2386 126),(R Z5848 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3545,Z7466,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3859,Z7846,(R u65 Z30 65)⟩,⟨(R u65 Z856 65),(R (R Z4906 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u44 Z1832 44),Z5471,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2678,(R Z6891 u28 28),Z2678,Z2678⟩⟩,⟨⟨Z291,(R (R (R Z4177 u20 20) u84 84) u120 120),Z291,Z291⟩,⟨(R Z1126 u94 94),(R Z5009 u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1993 7),(R Z5604 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),Z7044,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4607 u117 117),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u90 Z1421 90),(R (R Z5120 u20 20) u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u99 Z2232 99),(R Z5735 u120 120),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3372,Z7292,Z3372,Z3372⟩⟩,⟨⟨Z685,(R Z4807 u76 76),Z685,Z685⟩,⟨Z1651,Z5238,Z1651,Z1651⟩,⟨(R u109 Z2440 109),(R Z6453 u28 28),(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3613,(R Z7588 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z935,Z4925,Z935,Z935⟩,⟨Z1863,Z5511,Z1863,Z1863⟩,⟨(R Z2745 u61 61),Z6912,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4236 u115 115),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),Z5040,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2042,(R Z5633 u115 115),Z2042,Z2042⟩,⟨(R u57 Z3033 57),Z7112,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z517,(R (R (R Z4733 u20 20) u76 76) u84 84),Z517,Z517⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5139 u20 20) u84 84),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u44 Z2254 44),(R Z5758 u120 120),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3425,(R Z7356 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z720 7),(R Z4832 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),Z5266,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2489,Z6737,Z2489,Z2489⟩,⟨Z3672,Z7654,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4039 u76 76) u120 120),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1051,Z4964,Z1051,Z1051⟩,⟨Z1935,(R Z5537 u115 115),Z1935,Z1935⟩,⟨Z2825,Z6965,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z338 7),(R Z4359 u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1222,(R (R Z5067 u20 20) u84 84),Z1222,Z1222⟩,⟨(R Z2080 u120 120),Z5666,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u62 Z3189 62),(R Z7192 u28 28),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u44 Z555 44),(R (R (R Z4753 u20 20) u76 76) u84 84),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1565,(R (R (R Z5160 u20 20) u84 84) u115 115),Z1565,Z1565⟩,⟨(R (R u109 Z2342 109) u125 125),Z5796,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3472,(R Z7434 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z764,(R Z4852 u76 76),Z764,Z764⟩,⟨Z1743,Z5301,Z1743,Z1743⟩,⟨(R (R Z2556 u115 115) u117 117),Z6784,(R (R Z2556 u115 115) u117 117),(R (R Z2556 u115 115) u117 117)⟩,⟨Z3759,Z7704,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3825,Z7774,(R u1 Z12 1)⟩,⟨Z808,(R (R Z4885 u76 76) u117 117),Z808,Z808⟩,⟨(R u99 Z1793 99),(R Z5451 u120 120),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R Z2612 u122 122),Z6855,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨Z261,(R (R Z4139 u20 20) u84 84),Z261,Z261⟩,⟨Z1103,Z4992,Z1103,Z1103⟩,⟨Z1969,Z5587,Z1969,Z1969⟩,⟨(R Z2899 u64 64),Z7007,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4548,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1374,(R (R Z5105 u20 20) u84 84),Z1374,Z1374⟩,⟨Z2171,(R Z5705 u120 120),Z2171,Z2171⟩,⟨Z3319,(R Z7252 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z655,(R Z4777 u76 76),Z655,Z655⟩,⟨Z1620,Z5209,Z1620,Z1620⟩,⟨(R u126 Z2393 126),(R Z5858 u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3550,Z7482,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3864,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z887 u20 20),(R (R Z4910 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u44 Z1836 44),Z5479,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R Z2691 u20 20),Z6896,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨Z295,(R (R Z4183 u20 20) u84 84),Z295,Z295⟩,⟨(R u7 Z1132 7),Z5015,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2012 71),Z5610,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7055,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4660 u117 117),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5124 u20 20) u84 84) u120 120),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2238 u108 108),(R Z5740 u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3380,Z7305,Z3380,Z3380⟩⟩,⟨⟨(R Z699 u94 94),(R Z4813 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1655 u94 94),(R Z5243 u117 117),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2456,(R Z6557 u28 28),Z2456,Z2456⟩,⟨Z3617,(R Z7594 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3976 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z943,Z4931,Z943,Z943⟩,⟨Z1894,Z5519,Z1894,Z1894⟩,⟨(R u62 Z2780 62),Z6923,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4243 u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),(R (R Z5047 u115 115) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2053,(R Z5639 u117 117),Z2053,Z2053⟩,⟨(R u121 Z3060 121),Z7139,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z535,(R Z4738 u76 76),Z535,Z535⟩,⟨(R u62 Z1510 62),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u44 Z2258 44),(R Z5770 u117 117),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3441,Z7365,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z733 71),(R Z4836 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1723,(R Z5274 u120 120),Z1723,Z1723⟩,⟨(R Z2501 u108 108),Z6747,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3690,Z7661,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z4067,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R Z1072 u117 117),Z4969,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1948,Z5544,Z1948,Z1948⟩,⟨(R u63 Z2830 63),Z6974,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 Z342 7),Z4380,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5071 u20 20) u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u57 Z2086 57),Z5673,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 Z3193 62),Z7201,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u44 Z564 44),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1574,(R (R Z5172 u20 20) u84 84),Z1574,Z1574⟩,⟨(R (R u109 Z2347 109) u125 125),(R (R Z5807 u115 115) u117 117),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3500,Z7443,Z3500,Z3500⟩⟩,⟨⟨Z775,(R (R Z4856 u76 76) u120 120),Z775,Z775⟩,⟨Z1750,(R Z5308 u117 117),Z1750,Z1750⟩,⟨Z2582,Z6794,Z2582,Z2582⟩,⟨Z3775,(R Z7733 u28 28),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3829,Z7789,(R u1 Z17 1)⟩,⟨(R u1 Z814 1),(R (R Z4890 u76 76) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u115 115),Z5458,(R (R u99 (R Z1814 u67 67) 99) u115 115),(R (R u99 (R Z1814 u67 67) 99) u115 115)⟩,⟨Z2666,Z6883,Z2666,Z2666⟩⟩,⟨⟨Z270,(R (R Z4151 u20 20) u84 84),Z270,Z270⟩,⟨Z1109,(R Z4998 u117 117),Z1109,Z1109⟩,⟨Z1974,Z5592,Z1974,Z1974⟩,⟨(R u57 Z2933 57),Z7025,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4568,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1384,(R (R (R Z5110 u20 20) u84 84) u115 115),Z1384,Z1384⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z5714 u120 120),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3339,Z7260,Z3339,Z3339⟩⟩,⟨⟨Z673,(R Z4782 u76 76),Z673,Z673⟩,⟨(R (R Z1632 u28 28) u64 64),Z5222,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u63 Z2411 63),(R (R Z5866 u115 115) u120 120),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3579,Z7510,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3874,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z897,(R (R Z4915 u20 20) u84 84),Z897,Z897⟩,⟨(R u99 Z1847 99),(R Z5491 u120 120),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R (R Z2716 u84 84) u115 115),Z6901,(R (R Z2716 u84 84) u115 115),(R (R Z2716 u84 84) u115 115)⟩⟩,⟨⟨(R u7 Z302 7),Z4199,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1141 7),Z5019,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2019 71),(R Z5614 u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7070,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4679 u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1469 u61 61),(R (R Z5129 u20 20) u84 84),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u44 Z2246 44),(R Z5745 u115 115),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3386,Z7334,Z3386,Z3386⟩⟩,⟨⟨(R Z704 u94 94),(R Z4819 u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u1 Z1666 1),Z5249,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2463,Z6715,Z2463,Z2463⟩,⟨Z3633,Z7632,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3983 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z967 u67 67) u84 84) u115 115),Z4935,(R (R (R Z967 u67 67) u84 84) u115 115),(R (R (R Z967 u67 67) u84 84) u115 115)⟩,⟨(R u109 Z1902 109),Z5526,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u62 Z2787 62),(R Z6936 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z330 71),Z4319,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1177,(R (R Z5058 u20 20) u84 84),Z1177,Z1177⟩,⟨Z2058,(R Z5650 u120 120),Z2058,Z2058⟩,⟨Z3102,Z7146,Z3102,Z3102⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z4742 u76 76),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1553,(R (R Z5150 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u44 Z2262 44),(R Z5776 u120 120),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3451,Z7391,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z742 71),(R Z4842 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1732,Z5283,Z1732,Z1732⟩,⟨(R Z2505 u108 108),Z6755,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3708,(R Z7692 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z4095,(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨Z1076,(R Z4975 u117 117),Z1076,Z1076⟩,⟨Z1952,Z5552,Z1952,Z1952⟩,⟨Z2848,Z6983,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z362 71),Z4427,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u90 Z1328 90),(R (R Z5091 u20 20) u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u121 Z2119 121),Z5678,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3207 126),Z7210,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z625 u45 45),(R (R (R Z4762 u20 20) u76 76) u84 84),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1584,(R (R Z5176 u20 20) u84 84),Z1584,Z1584⟩,⟨(R u62 Z2364 62),(R Z5812 u117 117),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3506,(R Z7448 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z782,(R Z4862 u76 76),Z782,Z782⟩,⟨Z1754,Z5429,Z1754,Z1754⟩,⟨Z2589,(R Z6808 u28 28),Z2589,Z2589⟩,⟨Z3782,(R Z7739 u28 28),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3837,Z7810,(R u65 Z22 65)⟩,⟨(R u65 Z843 65),(R (R Z4896 u76 76) u115 115),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,Z5466,Z1818,Z1818⟩,⟨Z2671,Z6887,Z2671,Z2671⟩⟩,⟨⟨Z287,(R (R Z4168 u20 20) u84 84),Z287,Z287⟩,⟨Z1118,Z5005,Z1118,Z1118⟩,⟨(R u7 Z1981 7),Z5598,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2940 57),Z7036,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z436 u89 89),(R Z4576 u117 117),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R Z1389 u89 89),(R (R Z5115 u20 20) u84 84),(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨(R u44 Z2196 44),(R Z5721 u117 117),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3353,Z7267,Z3353,Z3353⟩⟩,⟨⟨Z678,(R Z4802 u76 76),Z678,Z678⟩,⟨Z1640,(R Z5230 u115 115),Z1640,Z1640⟩,⟨(R u109 Z2431 109),Z6269,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3594,Z7537,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3878,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z909,(R (R Z4919 u20 20) u84 84),Z909,Z909⟩,⟨(R u99 Z1854 99),(R (R Z5499 u115 115) u117 117),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R Z2740 u61 61),(R Z6907 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u7 Z309 7),Z4219,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1148 7),Z5027,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2030,(R Z5621 u117 117),Z2030,Z2030⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7086,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z505,(R (R Z4711 u117 117) u120 120),Z505,Z505⟩,⟨(R Z1473 u61 61),(R (R (R Z5134 u20 20) u84 84) u117 117),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u44 Z2250 44),Z5754,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3415,Z7340,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z713 7),(R Z4826 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1695 65),Z5261,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2478 u64 64),Z6725,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3663,(R Z7646 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4016 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1032,Z4957,Z1032,Z1032⟩,⟨Z1925,Z5530,Z1925,Z1925⟩,⟨(R u126 Z2815 126),Z6945,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z334,Z4336,Z334,Z334⟩,⟨(R Z1203 u20 20),(R (R Z5062 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2074,(R Z5659 u117 117),Z2074,Z2074⟩,⟨(R (R Z3118 u108 108) u122 122),Z7172,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z548,(R (R Z4747 u76 76) u117 117),Z548,Z548⟩,⟨Z1559,(R (R (R Z5154 u20 20) u84 84) u120 120),Z1559,Z1559⟩,⟨(R u109 Z2332 109),(R Z5781 u115 115),(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3458,Z7418,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4846 u76 76) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1738,Z5296,Z1738,Z1738⟩,⟨(R u57 Z2512 57),Z6767,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3750,Z7697,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4112 u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1080,Z4981,Z1080,Z1080⟩,⟨Z1956,Z5566,Z1956,Z1956⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6992 u28 28),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z366 71),Z4447,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R Z5096 u20 20) u84 84),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5694 u117 117),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7225,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u109 Z632 109),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1600,(R (R Z5181 u20 20) u84 84),Z1600,Z1600⟩,⟨(R u126 (R u109 Z2377 109) 126),Z5841,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3524,Z7455,Z3524,Z3524⟩⟩,⟨⟨Z794,(R Z4866 u76 76),Z794,Z794⟩,⟨Z1758,Z5436,Z1758,Z1758⟩,⟨Z2598,Z6830,Z2598,Z2598⟩,⟨Z3800,(R Z7746 u28 28),Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3808,(R Z7766 u28 28),(R u1 Z5 1)⟩,⟨(R Z805 u76 76),(R Z4874 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1763,Z5447,Z1763,Z1763⟩,⟨(R Z2608 u122 122),(R Z6846 u28 28),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4135 u20 20) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1098,(R Z4987 u117 117),Z1098,Z1098⟩,⟨Z1963,(R (R Z5581 u117 117) u120 120),Z1963,Z1963⟩,⟨Z2885,Z7001,Z2885,Z2885⟩⟩,⟨⟨Z386,(R Z4539 u117 117),Z386,Z386⟩,⟨(R Z1364 u28 28),(R (R Z5102 u20 20) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 Z2147 44),(R Z5700 u115 115),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u126 Z3303 126),Z7243,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z652,(R Z4773 u76 76),Z652,Z652⟩,⟨(R Z1605 u127 127),(R (R (R Z5188 u20 20) u84 84) u117 117),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u126 Z2388 126),(R Z5850 u120 120),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3546,Z7467,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3860,Z7852,(R u65 Z31 65)⟩,⟨(R Z859 u89 89),(R (R Z4907 u20 20) u84 84),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u44 Z1833 44),Z5474,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2680,Z6892,Z2680,Z2680⟩⟩,⟨⟨Z292,(R (R (R Z4179 u20 20) u84 84) u120 120),Z292,Z292⟩,⟨(R Z1127 u94 94),Z5010,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1997 7),(R Z5605 u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2956 121),Z7048,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4608 u117 117),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u90 Z1424 90),(R (R Z5121 u20 20) u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u99 Z2233 99),Z5736,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3373,Z7294,Z3373,Z3373⟩⟩,⟨⟨Z689,(R (R Z4809 u76 76) u117 117),Z689,Z689⟩,⟨Z1652,Z5240,Z1652,Z1652⟩,⟨(R Z2452 u127 127),(R Z6493 u28 28),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3614,(R Z7589 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z938 u20 20),Z4927,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1870 u108 108),Z5512,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2772,Z6919,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z318 71),(R Z4239 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),(R Z5042 u115 115),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2044,(R Z5634 u117 117),Z2044,Z2044⟩,⟨(R u57 Z3034 57),Z7119,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z518,(R Z4734 u76 76),Z518,Z518⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R Z5141 u20 20) u84 84),(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨(R u44 Z2255 44),Z5759,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3427,(R Z7357 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4833 u76 76) u115 115),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),Z5268,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2490,Z6739,Z2490,Z2490⟩,⟨Z3675,Z7657,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4044 u76 76),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1054,Z4966,Z1054,Z1054⟩,⟨Z1936,(R Z5539 u120 120),Z1936,Z1936⟩,⟨Z2826,Z6969,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z339 7),Z4364,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1229 u84 84),(R (R (R Z5068 u20 20) u84 84) u115 115),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2081 u120 120),(R Z5668 u117 117),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u62 Z3190 62),Z7193,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z557,(R (R (R Z4754 u20 20) u76 76) u84 84),Z557,Z557⟩,⟨(R u63 Z1566 63),(R (R (R Z5161 u20 20) u84 84) u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R u109 Z2344 109) u125 125),Z5800,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3489,Z7435,Z3489,Z3489⟩⟩,⟨⟨Z770,(R Z4853 u76 76),Z770,Z770⟩,⟨Z1744,(R (R Z5303 u115 115) u117 117),Z1744,Z1744⟩,⟨Z2560,Z6788,Z2560,Z2560⟩,⟨Z3762,Z7724,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3826,Z7775,(R u1 Z13 1)⟩,⟨(R Z809 u76 76),(R (R Z4886 u76 76) u120 120),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u99 Z1796 99),Z5452,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2620,Z6858,Z2620,Z2620⟩⟩,⟨⟨Z267,(R (R Z4140 u20 20) u84 84),Z267,Z267⟩,⟨Z1105,Z4993,Z1105,Z1105⟩,⟨Z1971,Z5588,Z1971,Z1971⟩,⟨(R Z2900 u64 64),Z7010,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4556,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1375,(R (R Z5106 u20 20) u84 84),Z1375,Z1375⟩,⟨Z2180,Z5710,Z2180,Z2180⟩,⟨Z3326,(R Z7254 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z656,(R (R Z4779 u76 76) u115 115),Z656,Z656⟩,⟨(R (R Z1628 u28 28) u64 64),Z5212,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u126 Z2394 126),(R Z5860 u120 120),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3572,Z7488,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z35,Z3866,Z35,Z35⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z4911 u20 20) u84 84),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1837,Z5488,Z1837,Z1837⟩,⟨Z2706,Z6898,Z2706,Z2706⟩⟩,⟨⟨Z296,(R (R Z4184 u20 20) u84 84),Z296,Z296⟩,⟨(R u7 Z1135 7),(R Z5016 u115 115),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2013 71),Z5611,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7056,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z484,(R Z4663 u120 120),Z484,Z484⟩,⟨Z1447,(R (R Z5125 u20 20) u84 84),Z1447,Z1447⟩,⟨(R u44 Z2243 44),Z5741,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3382,Z7320,Z3382,Z3382⟩⟩,⟨⟨(R Z701 u94 94),(R Z4814 u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1656 u94 94),(R Z5244 u120 120),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2458,Z6577,Z2458,Z2458⟩,⟨Z3618,(R Z7595 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z3977 u20 20) u76 76) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z954,(R Z4932 u115 115),Z954,Z954⟩,⟨(R Z1895 u45 45),Z5522,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R u62 Z2781 62),Z6924,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4244 u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),(R (R Z5048 u115 115) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2055,(R Z5640 u120 120),Z2055,Z2055⟩,⟨(R (R Z3069 u115 115) u127 127),Z7140,(R (R Z3069 u115 115) u127 127),(R (R Z3069 u115 115) u127 127)⟩⟩,⟨⟨Z538,(R Z4739 u76 76),Z538,Z538⟩,⟨(R u62 Z1515 62),(R (R (R Z5145 u20 20) u84 84) u120 120),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u44 Z2259 44),(R Z5771 u120 120),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3443,Z7371,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z736 71),(R Z4838 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1724,Z5275,Z1724,Z1724⟩,⟨(R Z2502 u108 108),Z6749,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3691,Z7677,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z4071,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R Z1073 u117 117),Z4970,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1949,(R Z5547 u117 117),Z1949,Z1949⟩,⟨(R u63 Z2833 63),Z6976,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4407 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5088 u20 20) u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 Z2112 121),Z5674,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7203,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z599,(R (R (R Z4758 u20 20) u76 76) u84 84),Z599,Z599⟩,⟨Z1580,(R (R (R Z5173 u20 20) u84 84) u115 115),Z1580,Z1580⟩,⟨Z2348,(R (R Z5808 u115 115) u120 120),Z2348,Z2348⟩,⟨Z3501,(R Z7444 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z777,(R Z4857 u76 76),Z777,Z777⟩,⟨Z1751,(R Z5310 u120 120),Z1751,Z1751⟩,⟨Z2584,Z6795,Z2584,Z2584⟩,⟨Z3776,(R Z7735 u28 28),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,Z7790,(R u1 Z18 1)⟩,⟨(R u1 Z817 1),(R (R Z4891 u76 76) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u115 115),(R Z5459 u115 115),(R (R u99 (R Z1815 u67 67) 99) u115 115),(R (R u99 (R Z1815 u67 67) 99) u115 115)⟩,⟨Z2667,Z6884,Z2667,Z2667⟩⟩,⟨⟨Z272,(R (R Z4152 u20 20) u84 84),Z272,Z272⟩,⟨Z1112,(R Z4999 u120 120),Z1112,Z1112⟩,⟨Z1975,(R Z5593 u115 115),Z1975,Z1975⟩,⟨(R u57 Z2935 57),Z7026,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4569 u115 115),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1386,(R (R (R Z5111 u20 20) u84 84) u117 117),Z1386,Z1386⟩,⟨(R Z2187 u122 122),Z5715,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3341,Z7263,Z3341,Z3341⟩⟩,⟨⟨Z675,(R Z4799 u76 76),Z675,Z675⟩,⟨Z1637,Z5225,Z1637,Z1637⟩,⟨(R Z2423 u45 45),(R (R Z5869 u117 117) u120 120),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3589,Z7513,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 Z899 90),(R (R (R Z4916 u20 20) u84 84) u115 115),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u99 Z1848 99),Z5492,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R (R (R Z2717 u84 84) u115 115) u120 120),Z6903,(R (R (R Z2717 u84 84) u115 115) u120 120),(R (R (R Z2717 u84 84) u115 115) u120 120)⟩⟩,⟨⟨(R u7 Z304 7),Z4203,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1143 7),Z5022,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5615,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u57 Z3020 57),Z7073,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z493,(R Z4680 u117 117),Z493,Z493⟩,⟨(R Z1470 u61 61),(R (R Z5131 u20 20) u84 84),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u44 Z2247 44),(R (R Z5747 u117 117) u120 120),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3388,Z7335,Z3388,Z3388⟩⟩,⟨⟨Z705,(R (R Z4822 u76 76) u117 117),Z705,Z705⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5251,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u44 Z2465 44),Z6717,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3635,Z7634,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z87,(R Z3995 u76 76),Z87,Z87⟩,⟨(R (R (R Z968 u67 67) u84 84) u115 115),Z4954,(R (R (R Z968 u67 67) u84 84) u115 115),(R (R (R Z968 u67 67) u84 84) u115 115)⟩,⟨(R u109 Z1908 109),(R Z5527 u115 115),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u62 Z2789 62),Z6937,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z331 71),Z4327,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1182,(R (R Z5059 u20 20) u84 84),Z1182,Z1182⟩,⟨Z2061,Z5653,Z2061,Z2061⟩,⟨Z3104,Z7147,Z3104,Z3104⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R Z4744 u76 76),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1554,(R (R Z5151 u20 20) u84 84),Z1554,Z1554⟩,⟨(R u44 Z2264 44),Z5777,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3452,Z7397,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z745 71),(R Z4843 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1734,Z5292,Z1734,Z1734⟩,⟨(R Z2506 u108 108),Z6759,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3713,(R Z7694 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4107 u117 117),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1077,Z4977,Z1077,Z1077⟩,⟨Z1953,(R Z5555 u117 117),Z1953,Z1953⟩,⟨(R (R (R (R Z2872 u115 115) u117 117) u120 120) u127 127),Z6986,(R (R (R (R Z2872 u115 115) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u115 115) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z363 71),Z4435,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R Z5092 u20 20) u84 84),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5689 u117 117),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z7213,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨Z628,(R (R (R (R Z4763 u20 20) u76 76) u84 84) u115 115),Z628,Z628⟩,⟨Z1585,(R (R (R Z5178 u20 20) u84 84) u115 115),Z1585,Z1585⟩,⟨(R u62 Z2365 62),(R Z5814 u120 120),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3517,(R Z7451 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z783,(R (R Z4863 u76 76) u115 115),Z783,Z783⟩,⟨Z1755,Z5431,Z1755,Z1755⟩,⟨Z2592,Z6813,Z2592,Z2592⟩,⟨Z3784,(R Z7740 u28 28),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3839,Z7817,(R u65 Z23 65)⟩,⟨(R u65 Z847 65),(R (R (R Z4898 u76 76) u117 117) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u44 Z1829 44),(R Z5468 u115 115),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2672,Z6888,Z2672,Z2672⟩⟩,⟨⟨Z288,(R (R (R Z4171 u20 20) u84 84) u115 115),Z288,Z288⟩,⟨Z1121,Z5006,Z1121,Z1121⟩,⟨(R u7 Z1986 7),Z5599,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2941 57),Z7037,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z440,(R Z4579 u120 120),Z440,Z440⟩,⟨(R Z1390 u89 89),(R (R Z5116 u20 20) u84 84),(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨(R u99 Z2226 99),(R Z5722 u120 120),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3355,Z7270,Z3355,Z3355⟩⟩,⟨⟨Z679,(R Z4803 u76 76),Z679,Z679⟩,⟨Z1642,Z5233,Z1642,Z1642⟩,⟨Z2432,(R Z6309 u28 28),Z2432,Z2432⟩,⟨Z3596,Z7566,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z910 90),Z4922,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1856,(R (R Z5500 u115 115) u120 120),Z1856,Z1856⟩,⟨(R Z2741 u61 61),Z6908,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u7 Z314 7),Z4220,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1149 7),Z5036,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2032,(R Z5622 u120 120),Z2032,Z2032⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7097 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z512,(R (R Z4712 u117 117) u120 120),Z512,Z512⟩,⟨Z1487,(R (R (R Z5135 u20 20) u84 84) u120 120),Z1487,Z1487⟩,⟨(R u44 Z2251 44),Z5755,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3417,(R Z7343 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z714 7),(R Z4828 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5262,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2482,Z6729,Z2482,Z2482⟩,⟨Z3665,(R Z7650 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z141,(R Z4024 u76 76),Z141,Z141⟩,⟨Z1044,Z4959,Z1044,Z1044⟩,⟨Z1928,Z5532,Z1928,Z1928⟩,⟨(R u126 Z2816 126),Z6950,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4343,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1205 u20 20),(R (R Z5063 u20 20) u84 84),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2077 u120 120),Z5661,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R Z3120 u108 108) u122 122),Z7173,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u44 Z550 44),(R (R Z4748 u76 76) u120 120),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u63 Z1560 63),(R (R Z5155 u20 20) u84 84),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u109 Z2334 109),(R (R Z5783 u117 117) u120 120),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3469,Z7421,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z751 71),(R Z4847 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1739,(R Z5298 u115 115),Z1739,Z1739⟩,⟨(R u57 Z2518 57),Z6773,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3754,Z7699,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4124 u20 20) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1081,Z4982,Z1081,Z1081⟩,⟨Z1957,(R Z5568 u117 117),Z1957,Z1957⟩,⟨(R (R (R Z2876 u115 115) u120 120) u127 127),(R Z6993 u28 28),(R (R (R Z2876 u115 115) u120 120) u127 127),(R (R (R Z2876 u115 115) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4455 u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R Z5097 u20 20) u84 84) u115 115),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5695 u120 120),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7227,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u109 Z635 109),(R Z4769 u76 76),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R Z1601 u127 127),(R (R (R (R Z5183 u20 20) u84 84) u115 115) u117 117),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u126 (R u109 Z2380 109) 126),(R (R Z5843 u115 115) u117 117),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3527,Z7456,Z3527,Z3527⟩⟩,⟨⟨Z798,(R Z4869 u76 76),Z798,Z798⟩,⟨Z1759,Z5441,Z1759,Z1759⟩,⟨Z2599,Z6837,Z2599,Z2599⟩,⟨Z3801,(R Z7754 u28 28),Z3801,Z3801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3809,(R Z7767 u28 28),(R u1 Z6 1)⟩,⟨(R Z806 u76 76),(R Z4883 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1764,Z5448,Z1764,Z1764⟩,⟨(R Z2610 u122 122),Z6851,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4136 u20 20) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1100,Z4989,Z1100,Z1100⟩,⟨Z1965,(R Z5582 u117 117),Z1965,Z1965⟩,⟨Z2888,Z7003,Z2888,Z2888⟩⟩,⟨⟨Z387,(R Z4540 u117 117),Z387,Z387⟩,⟨Z1372,(R (R Z5103 u20 20) u84 84),Z1372,Z1372⟩,⟨(R u44 Z2151 44),(R (R Z5702 u117 117) u120 120),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u126 Z3306 126),Z7246,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z653,(R Z4774 u76 76),Z653,Z653⟩,⟨Z1606,(R (R (R Z5190 u20 20) u84 84) u120 120),Z1606,Z1606⟩,⟨(R u126 Z2390 126),(R (R Z5854 u115 115) u120 120),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3547,Z7478,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z864,(R (R Z4908 u20 20) u84 84),Z864,Z864⟩,⟨Z1834,Z5475,Z1834,Z1834⟩,⟨Z2683,Z6893,Z2683,Z2683⟩⟩,⟨⟨Z293,(R (R (R Z4180 u20 20) u84 84) u120 120),Z293,Z293⟩,⟨(R Z1128 u94 94),Z5012,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2007 71),Z5606,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2961 121),Z7051,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z473,(R Z4611 u120 120),Z473,Z473⟩,⟨Z1427,(R (R (R Z5122 u20 20) u84 84) u115 115),Z1427,Z1427⟩,⟨Z2234,(R Z5738 u115 115),Z2234,Z2234⟩,⟨Z3375,Z7295,Z3375,Z3375⟩⟩,⟨⟨Z691,(R (R Z4810 u76 76) u120 120),Z691,Z691⟩,⟨(R Z1653 u94 94),Z5241,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2454,Z6497,Z2454,Z2454⟩,⟨Z3615,(R Z7591 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3884,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z940 u20 20),Z4928,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1871,Z5515,Z1871,Z1871⟩,⟨(R u62 Z2774 62),Z6920,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4240 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),(R Z5043 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2047,Z5636,Z2047,Z2047⟩,⟨(R u121 Z3047 121),Z7126,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z519,(R Z4736 u76 76),Z519,Z519⟩,⟨(R u62 Z1504 62),(R (R Z5142 u20 20) u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u44 Z2256 44),Z5768,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3428,(R Z7360 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4834 u76 76) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,Z5270,Z1712,Z1712⟩,⟨Z2495,Z6743,Z2495,Z2495⟩,⟨Z3677,Z7658,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4051 u20 20) u84 84),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1060,Z4967,Z1060,Z1060⟩,⟨Z1937,Z5540,Z1937,Z1937⟩,⟨(R u63 Z2827 63),(R Z6972 u28 28),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u7 Z340 7),Z4371,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5069 u20 20) u84 84) u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2082 u120 120),(R Z5669 u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u62 Z3191 62),Z7197,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u44 Z559 44),(R (R (R Z4755 u20 20) u76 76) u84 84),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R u63 Z1569 63),(R (R (R Z5162 u20 20) u84 84) u120 120),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z5803 u117 117),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3491,Z7439,Z3491,Z3491⟩⟩,⟨⟨Z771,(R (R Z4854 u76 76) u115 115),Z771,Z771⟩,⟨Z1746,(R (R Z5304 u115 115) u120 120),Z1746,Z1746⟩,⟨Z2576,Z6791,Z2576,Z2576⟩,⟨Z3763,Z7730,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3827,Z7782,(R u1 Z14 1)⟩,⟨(R Z810 u76 76),(R Z4887 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u99 Z1802 99),Z5455,(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨(R Z2634 u35 35),Z6861,(R Z2634 u35 35),(R Z2634 u35 35)⟩⟩,⟨⟨Z268,(R (R Z4144 u20 20) u84 84),Z268,Z268⟩,⟨Z1106,Z4995,Z1106,Z1106⟩,⟨Z1972,Z5589,Z1972,Z1972⟩,⟨(R Z2902 u64 64),Z7014,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4564,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1376,(R (R Z5108 u20 20) u84 84),Z1376,Z1376⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z5712 u115 115),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3333,(R Z7255 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z657,(R (R Z4780 u76 76) u117 117),Z657,Z657⟩,⟨(R (R Z1629 u28 28) u64 64),Z5213,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2401,(R (R (R Z5863 u115 115) u117 117) u120 120),Z2401,Z2401⟩,⟨Z3574,(R Z7491 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z890 u20 20) u26 26),(R (R Z4912 u20 20) u84 84),(R (R Z890 u20 20) u26 26),(R (R Z890 u20 20) u26 26)⟩,⟨(R u44 Z1838 44),(R Z5489 u115 115),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R (R Z2714 u84 84) u115 115) u120 120),Z6899,(R (R (R Z2714 u84 84) u115 115) u120 120),(R (R (R Z2714 u84 84) u115 115) u120 120)⟩⟩,⟨⟨Z297,Z4195,Z297,Z297⟩,⟨(R u7 Z1137 7),(R Z5017 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5612 u115 115),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7059,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u90 Z485 90),Z4667,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1449,(R (R Z5127 u20 20) u84 84),Z1449,Z1449⟩,⟨(R u44 Z2244 44),(R (R Z5743 u115 115) u117 117),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3384,(R Z7322 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z702 u94 94),(R Z4816 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1658 u94 94),Z5245,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u44 Z2459 44),Z6597,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3619,(R Z7596 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z3979 u20 20) u76 76) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z4933 u117 117),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R Z1897 u45 45),Z5523,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u62 Z2783 62),Z6926,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z325 71),Z4248,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),(R (R Z5051 u117 117) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2056,(R (R Z5643 u115 115) u117 117),Z2056,Z2056⟩,⟨Z3071,Z7143,Z3071,Z3071⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z4740 u76 76),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u62 Z1516 62),(R (R Z5146 u20 20) u84 84),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u44 Z2260 44),Z5772,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3445,Z7383,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z739 71),(R Z4839 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1726,Z5278,Z1726,Z1726⟩,⟨(R Z2503 u108 108),Z6753,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3694,Z7687,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4079,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R Z1074 u117 117),Z4973,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1950,(R Z5548 u120 120),Z1950,Z1950⟩,⟨(R u63 Z2834 63),Z6979,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4411 u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1248 57),(R (R Z5089 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z5676 u117 117),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u126 Z3201 126),Z7204,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z620,(R (R (R Z4759 u20 20) u76 76) u84 84),Z620,Z620⟩,⟨Z1581,(R (R (R Z5174 u20 20) u84 84) u117 117),Z1581,Z1581⟩,⟨(R u62 Z2360 62),(R Z5809 u115 115),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3503,(R Z7445 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z779,(R Z4859 u76 76),Z779,Z779⟩,⟨Z1752,Z5419,Z1752,Z1752⟩,⟨Z2585,Z6797,Z2585,Z2585⟩,⟨Z3778,(R Z7736 u28 28),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3833,Z7796,(R u65 Z20 65)⟩,⟨(R u1 Z823 1),(R (R (R Z4894 u76 76) u115 115) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u115 115),(R Z5460 u117 117),(R (R u99 (R Z1816 u67 67) 99) u115 115),(R (R u99 (R Z1816 u67 67) 99) u115 115)⟩,⟨Z2668,Z6885,Z2668,Z2668⟩⟩,⟨⟨Z285,(R (R Z4156 u20 20) u84 84),Z285,Z285⟩,⟨Z1114,Z5000,Z1114,Z1114⟩,⟨Z1976,(R Z5594 u117 117),Z1976,Z1976⟩,⟨(R u57 Z2937 57),Z7029,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4573 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1387,(R (R (R Z5112 u20 20) u84 84) u120 120),Z1387,Z1387⟩,⟨(R (R Z2188 u108 108) u122 122),Z5718,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3351,Z7264,Z3351,Z3351⟩⟩,⟨⟨Z676,(R Z4800 u76 76),Z676,Z676⟩,⟨Z1638,Z5226,Z1638,Z1638⟩,⟨(R u109 Z2428 109),Z6029,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3591,Z7520,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3876,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u90 Z907 90),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u99 Z1850 99),(R Z5494 u115 115),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6905,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z306 7),Z4215,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1145 7),Z5023,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5618,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u57 Z3021 57),Z7077,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z499,(R Z4683 u120 120),Z499,Z499⟩,⟨(R Z1471 u61 61),(R (R Z5132 u20 20) u84 84),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u44 Z2248 44),(R Z5748 u117 117),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3390,Z7337,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4823 u76 76) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1692 65),(R Z5254 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u44 Z2467 44),Z6719,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨Z3637,Z7641,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4000 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z969 u67 67) u115 115),Z4955,(R (R Z969 u67 67) u115 115),(R (R Z969 u67 67) u115 115)⟩,⟨(R Z1920 u117 117),(R Z5528 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 Z2790 62),Z6940,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z332 71),Z4332,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1197,(R (R Z5060 u20 20) u84 84),Z1197,Z1197⟩,⟨Z2067,Z5654,Z2067,Z2067⟩,⟨Z3106,Z7158,Z3106,Z3106⟩⟩,⟨⟨(R Z545 u67 67),(R Z4745 u76 76),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1556,(R (R (R Z5152 u20 20) u84 84) u115 115),Z1556,Z1556⟩,⟨(R u44 Z2267 44),(R (R Z5779 u115 115) u117 117),(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3455,Z7409,Z3455,Z3455⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4844 u76 76) u115 115),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1735,(R Z5294 u117 117),Z1735,Z1735⟩,⟨Z2507,Z6762,Z2507,Z2507⟩,⟨Z3729,(R Z7695 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z194,(R Z4108 u117 117),Z194,Z194⟩,⟨Z1078,Z4979,Z1078,Z1078⟩,⟨Z1954,(R Z5556 u120 120),Z1954,Z1954⟩,⟨(R (R (R (R Z2873 u115 115) u117 117) u120 120) u127 127),Z6990,(R (R (R (R Z2873 u115 115) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u115 115) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z364 71),Z4436,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R Z5093 u20 20) u84 84),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨(R u121 Z2123 121),Z5691,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u63 Z3229 63),(R Z7217 u28 28),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u109 Z629 109),(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1590,(R (R (R Z5179 u20 20) u84 84) u117 117),Z1590,Z1590⟩,⟨(R u62 Z2367 62),(R Z5839 u117 117),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3519,(R Z7452 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z787,(R (R Z4864 u76 76) u117 117),Z787,Z787⟩,⟨Z1756,Z5433,Z1756,Z1756⟩,⟨Z2593,Z6818,Z2593,Z2593⟩,⟨Z3787,(R Z7742 u28 28),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3854,Z7834,(R u65 Z28 65)⟩,⟨(R u65 Z849 65),(R (R Z4901 u76 76) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1830,(R Z5469 u117 117),Z1830,Z1830⟩,⟨Z2674,Z6889,Z2674,Z2674⟩⟩,⟨⟨Z289,(R (R (R Z4175 u20 20) u84 84) u117 117),Z289,Z289⟩,⟨(R Z1123 u94 94),(R Z5007 u115 115),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1987 7),Z5601,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2945 57),Z7038,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z453,(R Z4580 u120 120),Z453,Z453⟩,⟨(R Z1391 u89 89),(R (R Z5117 u20 20) u84 84),(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨Z2228,Z5732,Z2228,Z2228⟩,⟨Z3357,Z7278,Z3357,Z3357⟩⟩,⟨⟨Z680,(R Z4804 u76 76),Z680,Z680⟩,⟨Z1649,Z5235,Z1649,Z1649⟩,⟨Z2434,Z6329,Z2434,Z2434⟩,⟨Z3609,(R Z7568 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z913 u84 84),Z4923,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1857,Z5509,Z1857,Z1857⟩,⟨(R Z2743 u61 61),Z6909,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u7 Z315 7),Z4227,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1158 71),(R Z5037 u115 115),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2038,Z5623,Z2038,Z2038⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7098,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z514,(R Z4716 u117 117),Z514,Z514⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R Z5136 u20 20) u84 84),(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨(R u44 Z2252 44),(R Z5756 u115 115),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3422,Z7348,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z716 7),(R Z4829 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5264 u117 117),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2484,Z6731,Z2484,Z2484⟩,⟨Z3670,(R Z7651 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4035 u76 76) u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1046,Z4960,Z1046,Z1046⟩,⟨Z1929,Z5535,Z1929,Z1929⟩,⟨(R u126 Z2818 126),Z6957,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4344,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1207 u20 20),(R (R Z5064 u20 20) u84 84),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2078,Z5663,Z2078,Z2078⟩,⟨(R (R Z3121 u108 108) u122 122),Z7176,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z551,(R Z4749 u76 76),Z551,Z551⟩,⟨(R u63 Z1563 63),(R (R Z5158 u20 20) u84 84),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u109 Z2336 109),(R Z5784 u117 117),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3470,Z7428,Z3470,Z3470⟩⟩,⟨⟨Z758,(R Z4849 u76 76),Z758,Z758⟩,⟨Z1740,(R Z5299 u117 117),Z1740,Z1740⟩,⟨(R u121 Z2541 121),Z6782,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3756,Z7700,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4131 u20 20) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1082,Z4984,Z1082,Z1082⟩,⟨Z1960,Z5570,Z1960,Z1960⟩,⟨(R (R (R Z2877 u115 115) u117 117) u127 127),(R Z6995 u28 28),(R (R (R Z2877 u115 115) u117 117) u127 127),(R (R (R Z2877 u115 115) u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4459 u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1341,(R (R (R Z5098 u20 20) u84 84) u117 117),Z1341,Z1341⟩,⟨Z2136,Z5696,Z2136,Z2136⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7228 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u109 Z641 109),(R Z4770 u76 76),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R Z1602 u127 127),(R (R (R (R Z5184 u20 20) u84 84) u115 115) u120 120),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u126 (R u109 Z2382 109) 126),(R (R Z5844 u115 115) u120 120),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3528,Z7458,Z3528,Z3528⟩⟩,⟨⟨Z799,(R Z4870 u76 76),Z799,Z799⟩,⟨Z1760,Z5443,Z1760,Z1760⟩,⟨Z2602,(R Z6839 u28 28),Z2602,Z2602⟩,⟨Z3803,(R Z7757 u28 28),Z3803,Z3803⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36022 ok36022)
