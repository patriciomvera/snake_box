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
private def s29018 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109960491778120) (lf 57349) (lf 57349)) (node (lf 1017906985415508131) (lf 7822239236948668891180) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 927853687049044106) (lf 8560145008904202862600) (lf 927853687049044106) (lf 927853687049044106)) (lf 7449960527)) (node (node (lf 42334217805837) (lf 864793387331960856) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449485359) (lf 954863184077553718) (lf 7449485359) (lf 7449485359)) (node (lf 1008921229322191048) (lf 8560009907512451268628) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 17249018081)) (node (node (lf 10403111059) (lf 7895981168451274506268) (lf 10403111059) (lf 10403111059)) (node (lf 105015911211163) (lf 8412679173491640680512) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967005339) (lf 7010555471708161441828) (lf 14967005339) (lf 14967005339)) (lf 3359031)) (node (node (lf 86322065875085) (lf 11543642156) (lf 86322065875085) (lf 86322065875085)) (node (lf 55530505183301) (lf 1008923971389489238) (lf 55530505183301) (lf 55530505183301)) (lf 1876069) (lf 3375481))) (node (node (node (lf 1597587) (lf 10469212184) (lf 1597587) (lf 1597587)) (node (lf 1324087980348203014) (lf 8412634126500250615852) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 121510062301381) (lf 7674512144379207122956) (lf 121510062301381) (lf 121510062301381)) (lf 974899)) (node (node (lf 647185) (lf 1008916274136809496) (lf 647185) (lf 647185)) (node (lf 16040583343) (lf 8412580091001303466042) (lf 16040583343) (lf 16040583343)) (node (lf 1728659) (lf 8560009908611962896406) (lf 1728659) (lf 1728659)) (lf 3326217)) (node (node (lf 47832447000599) (lf 9150422815860589019164) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362592287) (lf 954873079279550536) (lf 4362592287) (lf 4362592287)) (node (lf 1810645) (lf 909828291207708714) (lf 1810645) (lf 1810645)) (lf 3522881)) (node (node (lf 4228112407) (lf 116560715481146) (lf 4228112407) (lf 4228112407)) (node (lf 125907571875973) (lf 666609718516678668) (lf 125907571875973) (lf 125907571875973)) (lf 1062977070777794724) (lf 3383707))) (node (node (node (lf 11074117765) (lf 12885426200) (lf 11074117765) (lf 11074117765)) (node (lf 837765199746654346) (lf 9150593961442522431532) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 6375989323) (lf 7010483400919983849484) (lf 6375989323) (lf 6375989323)) (lf 974903)) (node (node (lf 1695903) (lf 116555749425176) (lf 1695903) (lf 1695903)) (node (lf 1507476) (lf 954865382698156090) (lf 1507476) (lf 1507476)) (node (lf 122609976631447) (lf 8560172038198548529174) (lf 122609976631447) (lf 122609976631447)) (lf 3293463)) (node (node (lf 1677910037) (lf 7822338307344378200092) (lf 1677910037) (lf 1677910037)) (node (lf 864796144299262110) (lf 954875278705459276) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15101321375) (lf 1044942878038360132) (lf 15101321375) (lf 15101321375)) (lf 3342673)) (node (node (lf 18143888220177) (lf 116561655005256) (lf 18143888220177) (lf 18143888220177)) (node (lf 1761487) (lf 5903624711100845686792) (lf 1761487) (lf 1761487)) (lf 62129454227529) (lf 136348770959384))) (node (node (node (lf 109960827576452) (lf 1008900880973791256) (lf 109960827576452) (lf 109960827576452)) (node (lf 95119232770189) (lf 7527172402059630149686) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750395977) (lf 8560145011103226118156) (lf 53331750395977) (lf 53331750395977)) (lf 136905708339384)) (node (node (lf 11879456909) (lf 94568469331996) (lf 11879456909) (lf 11879456909)) (node (lf 1107989974287311014) (lf 900825485704495168) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 8120885273) (lf 855785095008075808) (lf 8120885273) (lf 8120885273)) (lf 3211559)) (node (node (lf 102815008776339) (lf 1008892085552283676) (lf 102815008776339) (lf 102815008776339)) (node (lf 1153027620231119024) (lf 1117004865827897420) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 123710025113761) (lf 3506533)) (node (node (lf 864779649745649808) (lf 14227947604) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 15638077641) (lf 6272631650169745866760) (lf 15638077641) (lf 15638077641)) (lf 7584194667) (lf 1138800)))) (node (node (node (node (lf 155659) (lf 1008922874092453972) (lf 155659) (lf 155659)) (node (lf 1315106069256880132) (lf 9150422824656682041388) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 42336231399437) (lf 8560226073697495678984) (lf 42336231399437) (lf 42336231399437)) (lf 62129856946225)) (node (node (lf 95118293082253) (lf 1008908577555300376) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228243495) (lf 963870382929657910) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229322158224) (lf 7010510426915794632724) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3187075)) (node (node (lf 1220629) (lf 774704905331245084) (lf 1220629) (lf 1220629)) (node (lf 12550750362) (lf 8412724209487914467392) (lf 12550750362) (lf 12550750362)) (node (lf 122060556353690) (lf 828755801064947750) (lf 122060556353690) (lf 122060556353690)) (lf 3359035)) (node (node (lf 990879889489084564) (lf 109963377180726) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 97926681079912863791333380) (lf 1026938370301657174) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 107598678076771388835266596) (lf 3473785))) (node (node (node (lf 872488965) (lf 864776894657298456) (lf 872488965) (lf 872488965)) (node (lf 12282355879) (lf 7896161321232462676012) (lf 12282355879) (lf 12282355879)) (node (lf 130306155323533) (lf 5682272791614206427148) (lf 130306155323533) (lf 130306155323533)) (lf 2023651)) (node (node (lf 385055) (lf 1117002666804314136) (lf 385055) (lf 385055)) (node (lf 11216124826914795126800) (lf 8265042167208377647162) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5704818709) (lf 7674584207470803320854) (lf 5704818709) (lf 5704818709)) (lf 3260685)) (node (node (lf 84023517546404981246148614) (lf 8265006121918684200988) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4228341791) (lf 8412679177889687191624) (lf 4228341791) (lf 4228341791)) (node (lf 15101305037) (lf 1044936280431722544) (lf 15101305037) (lf 15101305037)) (lf 3162443)) (node (node (lf 10805829783) (lf 12483166266) (lf 10805829783) (lf 10805829783)) (node (lf 8412670172896167502018) (lf 101166881873968) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1958121) (lf 3539327))) (node (node (node (lf 13221798021) (lf 14362001432) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131685) (lf 94565517049900) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712335) (lf 8560027917512914272268) (lf 1712335) (lf 1712335)) (lf 16712130743)) (node (node (lf 1140957193) (lf 117654858416152) (lf 1140957193) (lf 1140957193)) (node (lf 34638307581975) (lf 963872582355566650) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653068439) (lf 7010483408616565243930) (lf 135804653068439) (lf 135804653068439)) (lf 3244315)) (node (node (lf 18143619751945) (lf 918820093407363100) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738356162593) (lf 963882477557563468) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967038111) (lf 1071984267011932264) (lf 14967038111) (lf 14967038111)) (lf 3342681)) (node (node (lf 53330676293661) (lf 13422641224) (lf 53330676293661) (lf 53330676293661)) (node (lf 57729796874309) (lf 5903633718300100444168) (lf 57729796874309) (lf 57729796874309)) (lf 1621361843598295112) (lf 11543863340))) (node (node (node (lf 109960827576452) (lf 1116987273641295896) (lf 109960827576452) (lf 109960827576452)) (node (lf 130304007577765) (lf 8412616117599299239990) (lf 130304007577765) (lf 130304007577765)) (node (lf 101553310987325458780586000) (lf 7010438369321756573716) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 892989)) (node (node (lf 14026940553) (lf 109961632350236) (lf 14026940553) (lf 14026940553)) (node (lf 12953526455) (lf 8265060184905422045248) (lf 12953526455) (lf 12953526455)) (node (lf 8120868937) (lf 1044936279357980704) (lf 8120868937) (lf 8120868937)) (lf 3326247)) (node (node (lf 1286173) (lf 85769424027676) (lf 1286173) (lf 1286173)) (node (lf 5033730115) (lf 963886876006727764) (lf 5033730115) (lf 5033730115)) (lf 1153045214564942032) (lf 3391851)) (node (node (lf 1008911880453079184) (lf 125358687682646) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 114912455598217) (lf 7674593206973476683784) (lf 114912455598217) (lf 114912455598217)) (lf 7584194661) (lf 963864887586111532)))) (node (node (node (node (lf 1138821) (lf 116557561544788) (lf 1138821) (lf 1138821)) (node (lf 15369281699) (lf 8412580083304722071596) (lf 15369281699) (lf 15369281699)) (node (lf 100344827939109294114897932) (lf 6051198665889813790732) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 62129454063665)) (node (node (lf 112711552835717) (lf 963875879145439256) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702695) (lf 1008906379606097974) (lf 11879702695) (lf 11879702695)) (node (lf 14430150867) (lf 7674701299961603538964) (lf 14430150867) (lf 14430150867)) (lf 3482023)) (node (node (lf 14295408787) (lf 7896026204447548293148) (lf 14295408787) (lf 14295408787)) (node (lf 4362575917) (lf 7822338331533634011208) (lf 4362575917) (lf 4362575917)) (node (lf 1810525) (lf 909828290939273254) (lf 1810525) (lf 1810525)) (lf 3522875)) (node (node (lf 1302559) (lf 123157516910646) (lf 1302559) (lf 1302559)) (node (lf 125907571876035) (lf 1026943867859796064) (lf 125907571876035) (lf 125907571876035)) (lf 125909316706469) (lf 3375485))) (node (node (node (lf 2483134469) (lf 1008892084880637976) (lf 2483134469) (lf 2483134469)) (node (lf 90067113590792198824411146) (lf 954857686519414828) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707800064226900869260) (lf 7010438364923710062604) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 991349)) (node (node (lf 1187979) (lf 1026932871938015256) (lf 1187979) (lf 1187979)) (node (lf 864788446912544912) (lf 9150485882748046737466) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 120960574963908) (lf 828755799991205910) (lf 120960574963908) (lf 120960574963908)) (lf 3244303)) (node (node (lf 118209782210711) (lf 7527172387765978988572) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115691405471) (lf 9150593976835685220424) (lf 106115691405471) (lf 106115691405471)) (node (lf 14832738461) (lf 8560172052492199690288) (lf 14832738461) (lf 14832738461)) (lf 3342667)) (node (node (lf 12819095707) (lf 116561118134336) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172895966150788) (lf 5460866824533992112136) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1958115) (lf 109960491499544))) (node (node (node (lf 319495) (lf 917528) (lf 319495) (lf 319495)) (node (lf 24741897609229) (lf 7822257256844736544822) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972619) (lf 8560054939110678544396) (lf 14966972619) (lf 14966972619)) (lf 2039929)) (node (node (lf 2214731785) (lf 123152416636952) (lf 2214731785) (lf 2214731785)) (node (lf 105015777091735) (lf 1026922977138868282) (lf 105015777091735) (lf 105015777091735)) (node (lf 5839167561) (lf 1044936278955327514) (lf 5839167561) (lf 5839167561)) (lf 3522845)) (node (node (lf 1269787) (lf 954848890023739420) (lf 1269787) (lf 1269787)) (node (lf 106115691389105) (lf 1008918473831350348) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510338129) (lf 8560226103384309628990) (lf 6510338129) (lf 6510338129)) (lf 3342687)) (node (node (lf 87046201075363972919787536) (lf 123158993305676) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 57729259970569) (lf 7674521149379438624776) (lf 57729259970569) (lf 57729259970569)) (lf 16712016073) (lf 13422911560))) (node (node (node (lf 352267) (lf 918834384642424856) (lf 352267) (lf 352267)) (node (lf 1062946280693907620) (lf 7896125297933001785398) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 101553901350691461164236816) (lf 6272586620770541846548) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 2105565)) (node (node (lf 7674638256168252833928) (lf 123155772080156) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 136352328261814) (lf 9150503900445091135552) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510157849) (lf 8560172043696106668064) (lf 6510157849) (lf 6510157849)) (lf 3260715)) (node (node (lf 51129505521691) (lf 105564659515436) (lf 51129505521691) (lf 51129505521691)) (node (lf 15235326147) (lf 9150593983432754987092) (lf 15235326147) (lf 15235326147)) (lf 1153045214430625952) (lf 3309935)) (node (node (lf 2885984291) (lf 15033253984) (lf 2885984291) (lf 2885984291)) (node (lf 1663051) (lf 7231916385199915925512) (lf 1663051) (lf 1663051)) (lf 7315693613) (lf 963870385144250422)))) (node (node (node (node (lf 1204363) (lf 1117015860944044039) (lf 1204363) (lf 1204363)) (node (lf 15369281669) (lf 8265042159511796252716) (lf 15369281669) (lf 15369281669)) (node (lf 121509793849541) (lf 828743704692031500) (lf 121509793849541) (lf 121509793849541)) (lf 974965)) (node (node (lf 7527046280383705464964) (lf 1116998268757737496) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819226795) (lf 7527136375461634375738) (lf 12819226795) (lf 12819226795)) (node (lf 1761491) (lf 6493974572352735019030) (lf 1761491) (lf 1761491)) (lf 3211529)) (node (node (lf 14295408773) (lf 7527109337371195686940) (lf 14295408773) (lf 14295408773)) (node (lf 35738356244535) (lf 9150503904843137646664) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241820749) (lf 1071957877524906022) (lf 6241820749) (lf 6241820749)) (lf 3375425)) (node (node (lf 6375612447) (lf 136351656640566) (lf 6375612447) (lf 6375612447)) (node (lf 117111747322053) (lf 125351842627684) (lf 117111747322053) (lf 117111747322053)) (lf 1062977070778040516) (lf 3473789))) (node (node (node (lf 10000343173) (lf 1116978477548142616) (lf 10000343173) (lf 10000343173)) (node (lf 102815948431523) (lf 9150548925446248644652) (lf 102815948431523) (lf 102815948431523)) (node (lf 1695823) (lf 7010456379322219577356) (lf 1695823) (lf 1695823)) (lf 991351)) (node (node (lf 1302667) (lf 963886874261880856) (lf 1302667) (lf 1302667)) (node (lf 105564995944592) (lf 9150503897146556252218) (lf 105564995944592) (lf 105564995944592)) (node (lf 120960574849172) (lf 855785094336987158) (lf 120960574849172) (lf 120960574849172)) (lf 3162391)) (node (node (lf 117659959279767) (lf 8412616103305648078876) (lf 117659959279767) (lf 117659959279767)) (node (lf 105015911309471) (lf 1117002666804641864) (lf 105015911309471) (lf 105015911309471)) (node (lf 6376054863) (lf 936853188446388286) (lf 6376054863) (lf 6376054863)) (lf 3211601)) (node (node (lf 14966841503) (lf 12885770304) (lf 14966841503) (lf 14966841503)) (node (lf 1695945) (lf 6272523563778688778248) (lf 1695945) (lf 1695945)) (lf 2023591) (lf 125351036649483))) (node (node (node (lf 9740205138888510980100) (lf 900814488306286616) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90673421238059478307651620) (lf 7822284278442500816950) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16040845519) (lf 882806691430170636) (lf 16040845519) (lf 16040845519)) (lf 141303956185273)) (node (node (lf 5436088337) (lf 125351842578456) (lf 5436088337) (lf 5436088337)) (node (lf 105015642742935) (lf 7822320312737077985344) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120967255) (lf 7010555469509138186272) (lf 8120967255) (lf 8120967255)) (lf 3277089)) (node (node (lf 102815008792731) (lf 8412679153700431380508) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115288670369) (lf 1026932872743518284) (lf 106115288670369) (lf 106115288670369)) (node (lf 6510223393) (lf 8560289163674697580624) (lf 6510223393) (lf 6510223393)) (lf 3375461)) (node (node (lf 106113677893777) (lf 136353133035596) (lf 106113677893777) (lf 106113677893777)) (node (lf 7047028745) (lf 828750301493461000) (lf 7047028745) (lf 7047028745)) (lf 13355938164705535475786) (lf 15301959780))) (node (node (node (lf 1400971) (lf 1026920777309929496) (lf 1400971) (lf 1400971)) (node (lf 1433647) (lf 7896161326730020814902) (lf 1433647) (lf 1433647)) (node (lf 123709085556937) (lf 6493974571253223391252) (lf 123709085556937) (lf 123709085556937)) (lf 210014640652382)) (node (node (lf 1812127763) (lf 136349911810076) (lf 1812127763) (lf 1812127763)) (node (lf 11584834534455804051498) (lf 954868681233039424) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 12691900407449786056728) (lf 8781695102167609573408) (lf 12691900407449786056728) (lf 12691900407449786056728)) (lf 3211569)) (node (node (lf 85837127663780156267462668) (lf 117659287601196) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14161633475) (lf 116555749605460) (lf 14161633475) (lf 14161633475)) (lf 15369789635) (lf 3457393)) (node (node (lf 15235063971) (lf 136354743648356) (lf 15235063971) (lf 15235063971)) (node (lf 12175328513094792527882) (lf 882806691161735176) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 15906480301) (lf 918836587893719098))))) (node (node (node (node (node (lf 90117) (lf 112159515033676) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 8264961094718503436332) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 7674728314962298044424) (lf 1679437) (lf 1679437)) (lf 13503521126143666798638)) (node (node (lf 80999653353768227677749252) (lf 900822184887795736) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3154468903) (lf 9150539923744552026166) (lf 3154468903) (lf 3154468903)) (node (lf 8265082710607389065360) (lf 8781370836397368541204) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 17249018049)) (node (node (lf 14161207443) (lf 8264916049926136627228) (lf 14161207443) (lf 14161207443)) (node (lf 12752216234) (lf 963875880487796800) (lf 12752216234) (lf 12752216234)) (node (lf 14966939803) (lf 8560081973902582349860) (lf 14966939803) (lf 14966939803)) (lf 3408183)) (node (node (lf 88521223348365) (lf 136350985551916) (lf 88521223348365) (lf 88521223348365)) (node (lf 55531042054213) (lf 1008923971792142422) (lf 55531042054213) (lf 55531042054213)) (lf 57731139018789) (lf 3408249))) (node (node (node (lf 1597603) (lf 774704900767711256) (lf 1597603) (lf 1597603)) (node (lf 10846928735012479320070) (lf 918828889097732140) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 130306155323589) (lf 8191020978444014092300) (lf 130306155323589) (lf 130306155323589)) (lf 811091)) (node (node (lf 253963) (lf 1026930672914726936) (lf 253963) (lf 253963)) (node (lf 1450033) (lf 9150449853951027707962) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 6272631657866327261206) (lf 1744981) (lf 1744981)) (lf 3178765)) (node (node (lf 47832447049751) (lf 7527136358968959959068) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638576148527) (lf 954873079682203720) (lf 34638576148527) (lf 34638576148527)) (node (lf 1810637) (lf 1044936280029069354) (lf 1810637) (lf 1810637)) (lf 3547567)) (node (node (lf 6375596055) (lf 123157785346106) (lf 6375596055) (lf 6375596055)) (node (lf 125908377247941) (lf 765696606900404250) (lf 125908377247941) (lf 125908377247941)) (lf 16040927459) (lf 3408255))) (node (node (node (lf 13221601413) (lf 13422362648) (lf 13221601413) (lf 13221601413)) (node (lf 837764100167843978) (lf 1026915280154820652) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7449731147) (lf 7231844329804901122060) (lf 7449731147) (lf 7449731147)) (lf 7986667575)) (node (node (lf 1695919) (lf 1117009263874179096) (lf 1695919) (lf 1695919)) (node (lf 1343636) (lf 954865383100809274) (lf 1343636) (lf 1343636)) (node (lf 14430134423) (lf 8781532967083465801750) (lf 14430134423) (lf 14430134423)) (lf 3326231)) (node (node (lf 18143619768329) (lf 8265060165114212745244) (lf 18143619768329) (lf 18143619768329)) (node (lf 864796144030826654) (lf 9150539935839179931724) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025162959) (lf 936859785516154954) (lf 123710025162959) (lf 123710025162959)) (lf 3391829)) (node (node (lf 35736342732825) (lf 117661166649416) (lf 35736342732825) (lf 35736342732825)) (node (lf 117661570236610) (lf 7010429355525432049672) (lf 117661570236610) (lf 117661570236610)) (lf 66527500738633) (lf 10470121500))) (node (node (node (lf 109960827576452) (lf 1026915279751708696) (lf 109960827576452) (lf 109960827576452)) (node (lf 130303739125925) (lf 7822320307239519846454) (lf 130303739125925) (lf 130303739125925)) (node (lf 62127843418185) (lf 8560172032700990390284) (lf 62127843418185) (lf 62127843418185)) (lf 140754200363192)) (node (node (lf 14026940557) (lf 100066027552796) (lf 14026940557) (lf 14026940557)) (node (lf 1107989974287310998) (lf 9150485886046581620800) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 6510256201) (lf 882806692772347936) (lf 6510256201) (lf 6510256201)) (lf 3227943)) (node (node (lf 12550660251) (lf 9150593952646429409308) (lf 12550660251) (lf 12550660251)) (node (lf 1153027620231119008) (lf 8265105231896812109908) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 141302345490593) (lf 3309929)) (node (node (lf 1008894837821505680) (lf 14227996756) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14027399305) (lf 6493992579054663139336) (lf 14027399305) (lf 14027399305)) (lf 7315742821) (lf 16644137080)))) (node (node (node (node (lf 286731) (lf 1026937269984591879) (lf 286731) (lf 286731)) (node (lf 1315106069726666756) (lf 7822284272944942678060) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 59928820162629) (lf 5534689831825006821388) (lf 59928820162629) (lf 59928820162629)) (lf 62129856913489)) (node (node (lf 112710479126669) (lf 102261695397912) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449468967) (lf 9150548930943806783542) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229187940496) (lf 828755799856988180) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3318163)) (node (node (lf 46731190542357) (lf 9150359765465805717532) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362575931) (lf 1008911876761583680) (lf 4362575931) (lf 4362575931)) (node (lf 122060556288154) (lf 828759099599880230) (lf 122060556288154) (lf 122060556288154)) (lf 3391803)) (node (node (lf 990879889489084556) (lf 112162400469046) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 97926681115943860034904068) (lf 1117010363385987158) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 107598678076773038304034852) (lf 3539321))) (node (node (node (lf 2483101701) (lf 900805692213133336) (lf 2483101701) (lf 2483101701)) (node (lf 100067236438178) (lf 8265096202707324796972) (lf 100067236438178) (lf 100067236438178)) (node (lf 130305886822541) (lf 6051207673089068548108) (lf 130305886822541) (lf 130305886822541)) (lf 2023635)) (node (node (lf 647199) (lf 954875276826345496) (lf 647199) (lf 647199)) (node (lf 11216124835161333678096) (lf 8412616119798322495546) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 102762974726246480931749908) (lf 828753600967917590) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3326221)) (node (node (lf 84023517546408279848181766) (lf 8412580074508629049372) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 96111964126363120197550110) (lf 963880278534307912) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101304989) (lf 7674701315354766327856) (lf 15101304989) (lf 15101304989)) (lf 3195211)) (node (node (lf 12819112095) (lf 136351925076026) (lf 12819112095) (lf 12819112095)) (node (lf 7822338331541218279556) (lf 855780694075883568) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040927399) (lf 85771235328024))) (node (node (node (lf 7231862348606289805445) (lf 15033171992) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 33538393350187) (lf 1116987273641803820) (lf 33538393350187) (lf 33538393350187)) (node (lf 14966989007) (lf 828753600296828940) (lf 14966989007) (lf 14966989007)) (lf 2023639)) (node (node (lf 2214731789) (lf 117655261069336) (lf 2214731789) (lf 2214731789)) (node (lf 11437512784544503578662) (lf 9150548933142830039098) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16577650839) (lf 7231844337501482516506) (lf 16577650839) (lf 16577650839)) (lf 3277083)) (node (node (lf 2214797333) (lf 9150503880653881835548) (lf 2214797333) (lf 2214797333)) (node (lf 1441187619047702576) (lf 963882477960216652) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1008928926440472734) (lf 8560172060188781084734) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3162463)) (node (node (lf 53330676293657) (lf 13422690376) (lf 53330676293657) (lf 53330676293657)) (node (lf 44535120437257) (lf 6493929528659879837704) (lf 44535120437257) (lf 44535120437257)) (lf 1621361844068098120) (lf 12214255627))) (node (node (node (lf 1138699) (lf 837769590141796376) (lf 1138699) (lf 1138699)) (node (lf 130304007577741) (lf 900819988146356278) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553901283135817486237712) (lf 7674521155976508391444) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 761917)) (node (node (lf 11879587985) (lf 112160655638556) (lf 11879587985) (lf 11879587985)) (node (lf 16711622839) (lf 8412634137495366893632) (lf 16711622839) (lf 16711622839)) (node (lf 5704851481) (lf 7674701306558673305632) (lf 5704851481) (lf 5704851481)) (lf 3162411)) (node (node (lf 18143888236565) (lf 1116978477548830748) (lf 18143888236565) (lf 18143888236565)) (node (lf 1614019) (lf 9150548947436481200212) (lf 1614019) (lf 1614019)) (lf 1013431976714698912) (lf 3441003)) (node (node (lf 1008911880453062800) (lf 14362214486) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 128106595131529) (lf 6494019600652427411464) (lf 128106595131529) (lf 128106595131529)) (lf 7584194637) (lf 1008900883859898412)))) (node (node (node (node (lf 1204357) (lf 116557561593940) (lf 1204357) (lf 1204357)) (node (lf 11611185285) (lf 9150449846254446313516) (lf 11611185285) (lf 11611185285)) (node (lf 114912724082885) (lf 6124985642184786214924) (lf 114912724082885) (lf 114912724082885)) (lf 13577312605488510992464)) (node (node (lf 112711552966797) (lf 1008911876090232856) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819243183) (lf 9150593966940080570422) (lf 12819243183) (lf 12819243183)) (node (lf 1745107) (lf 8560145015501272629268) (lf 1745107) (lf 1745107)) (lf 3547567)) (node (node (lf 10537312389) (lf 8264961085922410414108) (lf 10537312389) (lf 10537312389)) (node (lf 4362575901) (lf 7896125307828606435400) (lf 4362575901) (lf 4362575901)) (node (lf 6510321749) (lf 936849888703545382) (lf 6510321749) (lf 6510321749)) (lf 3244351)) (node (node (lf 2214846491) (lf 125356540198966) (lf 2214846491) (lf 2214846491)) (node (lf 117111747289283) (lf 9150612004428334268512) (lf 117111747289283) (lf 117111747289283)) (lf 130307766132933) (lf 3391869))) (node (node (node (lf 4630618117) (lf 1026906483658555416) (lf 4630618117) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 9150539918246993887276) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854109071898132620) (lf 7674521151578461880332) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 958565)) (node (node (lf 1302673) (lf 112157300195352) (lf 1302673) (lf 1302673)) (node (lf 105564995961004) (lf 7822338323837052616762) (lf 105564995961004) (lf 105564995961004)) (node (lf 120960574963860) (lf 828759098526138390) (lf 120960574963860) (lf 120960574963860)) (lf 3260687)) (node (node (lf 100066162565266) (lf 7822320292945868685340) (lf 100066162565266) (lf 100066162565266)) (node (lf 106115691372719) (lf 9150611991234194735176) (lf 106115691372719) (lf 106115691372719)) (node (lf 1826911) (lf 8191291214212866113584) (lf 1826911) (lf 1826911)) (lf 3375437)) (node (node (lf 14966579355) (lf 117660629778496) (lf 14966579355) (lf 14966579355)) (node (lf 8412670172896167501956) (lf 5682227753418909384712) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1859751) (lf 116557561364504))) (node (node (node (lf 1122313) (lf 16643981336) (lf 1122313) (lf 1122313)) (node (lf 33538393350181) (lf 8264979114614571089974) (lf 33538393350181) (lf 33538393350181)) (node (lf 16040714443) (lf 7010555458514021908492) (lf 16040714443) (lf 16040714443)) (lf 1693419988264583272)) (node (node (lf 3288473609) (lf 123152819290136) (lf 3288473609) (lf 3288473609)) (node (lf 135802505339063) (lf 102262098444346) (lf 135802505339063) (lf 135802505339063)) (node (lf 8120885333) (lf 828753601639006240) (lf 8120885333) (lf 8120885333)) (lf 3178785)) (node (node (lf 85231410240267290920763402) (lf 954848890426392604) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691389089) (lf 1008918474234003532) (lf 106115691389089) (lf 106115691389089)) (node (lf 6510338081) (lf 8560199085085080240196) (lf 6510338081) (lf 6510338081)) (lf 3408225)) (node (node (lf 106113677910173) (lf 125358016593996) (lf 106113677910173) (lf 106113677910173)) (node (lf 7047094345) (lf 8559964864919107715080) (lf 7047094345) (lf 7047094345)) (lf 136904835899593) (lf 14228217940))) (node (node (node (lf 614411) (lf 954863182198259736) (lf 614411) (lf 614411)) (node (lf 1062946280693907596) (lf 8265060179407863906358) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 114912858317001) (lf 7010456383720266088468) (lf 114912858317001) (lf 114912858317001)) (lf 1941725)) (node (node (lf 1204243) (lf 125354795368476) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 7896161332227578953792) (lf 1531963) (lf 1531963)) (node (lf 8120967193) (lf 8781532972581023940640) (lf 8120967193) (lf 8120967193)) (lf 3309867)) (node (node (lf 15944730714125) (lf 109962706092076) (lf 15944730714125) (lf 15944730714125)) (node (lf 1663171) (lf 1026937270387376212) (lf 1663171) (lf 1663171)) (lf 1859683) (lf 3342703)) (node (node (lf 2886000675) (lf 15033303136) (lf 2886000675) (lf 2886000675)) (node (lf 12175202411205714526218) (lf 7674638242969750470664) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 7315497005) (lf 1008906381418037302)))) (node (node (node (node (lf 1335435) (lf 1117015862219309152) (lf 1335435) (lf 1335435)) (node (lf 1026915284114751620) (lf 900814490588217388) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130305886871749) (lf 7010429357724455305228) (lf 130305886871749) (lf 130305886871749)) (lf 958515)) (node (node (lf 7527046286980775231620) (lf 918844280247222296) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040452267) (lf 7822284280641524072506) (lf 16040452267) (lf 16040452267)) (node (lf 14430134467) (lf 828750302432985110) (lf 14430134467) (lf 14430134467)) (lf 3227913)) (node (node (lf 954848892909928580) (lf 7822257242551085383708) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362592315) (lf 7896161336625625464904) (lf 4362592315) (lf 4362592315)) (node (lf 6241820701) (lf 8560145025396877279270) (lf 6241820701) (lf 6241820701)) (lf 3408193)) (node (node (lf 2080595991) (lf 105565599039546) (lf 2080595991) (lf 2080595991)) (node (lf 125907840344261) (lf 1117018059967381604) (lf 125907840344261) (lf 125907840344261)) (lf 1062977070778040484) (lf 3506557))) (node (node (node (lf 11074084997) (lf 11543085080) (lf 11074084997) (lf 11074084997)) (node (lf 102816082649251) (lf 8412724198492798189612) (lf 102816082649251) (lf 102816082649251)) (node (lf 5436465227) (lf 7231817308207136849932) (lf 5436465227) (lf 5436465227)) (lf 8121147479)) (node (node (lf 1433739) (lf 1008922871206674456) (lf 1433739) (lf 1433739)) (node (lf 3959873587) (lf 7896161328929044070458) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 1044936278686892054) (lf 1761367) (lf 1761367)) (lf 3211543)) (node (node (lf 963870386419851410) (lf 900805694495195164) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 7084410014100092207262) (lf 8265096220299510841420) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 12913153249393488019486) (lf 1044939579503476798) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3244369)) (node (node (lf 8191210140627843104918) (lf 12885819456) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1761481) (lf 6493884492663606050824) (lf 1761481) (lf 1761481)) (lf 1108016365787955366) (lf 7113736199))) (node (node (node (lf 9740205143286557491204) (lf 918828887084204056) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 90673421238059478307651596) (lf 7896071254737473241142) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1712209) (lf 909828289194442764) (lf 1712209) (lf 1712209)) (lf 140754200477928)) (node (node (lf 5436219409) (lf 7517061144) (lf 5436219409) (lf 5436219409)) (node (lf 135802505322647) (lf 7896107289032050409536) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510272537) (lf 7674638256163890004000) (lf 6510272537) (lf 6510272537)) (lf 3195173)) (node (node (lf 102814874558611) (lf 963856089278496796) (lf 102814874558611) (lf 102814874558611)) (node (lf 141300197695665) (lf 9150611993433217990732) (lf 141300197695665) (lf 141300197695665)) (lf 12986944728738600452128) (lf 3391845)) (node (node (lf 123705863938193) (lf 117661971955796) (lf 123705863938193) (lf 123705863938193)) (node (lf 14027399365) (lf 7010483398720960593928) (lf 14027399365) (lf 14027399365)) (lf 13355938164705535475754) (lf 1138794))) (node (node (node (lf 1663115) (lf 100062672109592) (lf 1663115) (lf 1663115)) (node (lf 3288719403) (lf 8265096208204882935862) (lf 3288719403) (lf 3288719403)) (node (lf 114912724066449) (lf 7010483405318030360596) (lf 114912724066449) (lf 114912724066449)) (lf 210014640652350)) (node (node (lf 10134659219) (lf 6715389547731715719196) (lf 10134659219) (lf 10134659219)) (node (lf 11584834534455804051482) (lf 954868681635692608) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14967087307) (lf 828753601907441700) (lf 14967087307) (lf 14967087307)) (lf 3244337)) (node (node (lf 85837127663781805736230924) (lf 123156845821996) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15235375299) (lf 1117009263874359380) (lf 15235375299) (lf 15235375299)) (lf 15369789603) (lf 3482023)) (node (node (lf 11476983971) (lf 917610) (lf 11476983971) (lf 11476983971)) (node (lf 13893214411) (lf 936849886690279432) (lf 13893214411) (lf 13893214411)) (lf 130307430383788) (lf 1116994971498381370))))) (node (node (node (node (node (lf 155653) (lf 1117004867103031372) (lf 155653) (lf 155653)) (node (lf 1315075282931302404) (lf 7822257251347178405932) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 44535388921925) (lf 8560172030501967134728) (lf 44535388921925) (lf 44535388921925)) (lf 16040706222)) (node (node (lf 81000833945388945089052676) (lf 954865381221548056) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228243499) (lf 8265105215404137693238) (lf 4228243499) (lf 4228243499)) (node (lf 941365585509941392) (lf 7010501419716539875348) (lf 941365585509941392) (lf 941365585509941392)) (lf 17248821441)) (node (node (lf 14161240211) (lf 8412490002516081475612) (lf 14161240211) (lf 14161240211)) (node (lf 12752216218) (lf 963875880890449984) (lf 12752216218) (lf 12752216218)) (node (lf 14161633435) (lf 855785095276511268) (lf 14161633435) (lf 14161633435)) (lf 3424567)) (node (node (lf 121506840682645) (lf 102266795671606) (lf 121506840682645) (lf 121506840682645)) (node (lf 55531042086981) (lf 9150593984532266614870) (lf 55531042086981) (lf 55531042086981)) (lf 107598678076773038304280644) (lf 3424633))) (node (node (node (lf 873787397950750852) (lf 819740897712504856) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 100617059360931) (lf 918828889500385324) (lf 100617059360931) (lf 100617059360931)) (node (lf 114912724033677) (lf 8559955859918876213260) (lf 114912724033677) (lf 114912724033677)) (lf 811059)) (node (node (lf 385035) (lf 109958276907032) (lf 385035) (lf 385035)) (node (lf 62126769446957) (lf 7822320309438543102010) (lf 62126769446957) (lf 62126769446957)) (node (lf 51132995625029) (lf 6493992586751244533782) (lf 51132995625029) (lf 51132995625029)) (lf 3195149)) (node (node (lf 84022336846697872777953286) (lf 7822284264148849655836) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638576148511) (lf 9150539933640156676168) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810589) (lf 8781505956480817807402) (lf 1810589) (lf 1810589)) (lf 3195205)) (node (node (lf 6375858207) (lf 125356808634426) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311429) (lf 101165808132128) (lf 125907840311429) (lf 125907840311429)) (lf 1908963) (lf 3441023))) (node (node (node (lf 11074183301) (lf 13690830872) (lf 11074183301) (lf 11074183301)) (node (lf 837765199679471754) (lf 1026915280557473836) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7449862223) (lf 8560009903114404757516) (lf 7449862223) (lf 7449862223)) (lf 2040055)) (node (node (lf 927837191354318986) (lf 1008923970718318616) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12349374612) (lf 8265105217603160948794) (lf 12349374612) (lf 12349374612)) (node (lf 16577716439) (lf 6125039693076896153626) (lf 16577716439) (lf 16577716439)) (lf 3162395)) (node (node (lf 2214797335) (lf 8412634117704157593628) (lf 2214797335) (lf 2214797335)) (node (lf 860289795624386718) (lf 8265105227498765598796) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123710025162911) (lf 1044946176573243466) (lf 123710025162911) (lf 123710025162911)) (lf 3490133)) (node (node (lf 53328528777241) (lf 123158724870216) (lf 53328528777241) (lf 53328528777241)) (node (lf 1646665) (lf 7674512142180183867400) (lf 1646665) (lf 1646665)) (lf 66528037642313) (lf 85771235967004))) (node (node (node (lf 13422895236) (lf 94565113888792) (lf 13422895236) (lf 13422895236)) (node (lf 130303739125901) (lf 7896107283534492270646) (lf 130303739125901) (lf 130303739125901)) (node (lf 62128917192781) (lf 5682272796012252938260) (lf 62128917192781) (lf 62128917192781)) (lf 958557)) (node (node (lf 10805715081) (lf 102265050841116) (lf 10805715081) (lf 10805715081)) (node (lf 1107986675685179542) (lf 7822338327135587500096) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 8120967253) (lf 909828290536620064) (lf 8120967253) (lf 8120967253)) (lf 3260711)) (node (node (lf 12550627475) (lf 1026906484061798428) (lf 12550627475) (lf 12550627475)) (node (lf 1153027620231053472) (lf 8412679184486756958292) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 123709890896033) (lf 3342697)) (node (node (lf 1008911880453079196) (lf 136353669906516) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 15638012041) (lf 7010501413119470108680) (lf 15638012041) (lf 15638012041)) (lf 7315742797) (lf 837764092583575559)))) (node (node (node (node (lf 286739) (lf 1026937269984591883) (lf 286739) (lf 286739)) (node (lf 11611185315) (lf 7896071249239915102252) (lf 11611185315) (lf 11611185315)) (node (lf 44535388872717) (lf 5682263784414951669772) (lf 44535388872717) (lf 44535388872717)) (lf 62129856913457)) (node (node (lf 112711552868493) (lf 900825483422728216) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449600047) (lf 8412724203990356328502) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 7010555462912068419604) (lf 1728595) (lf 1728595)) (lf 3350935)) (node (node (lf 10537312403) (lf 7379517370382741323804) (lf 10537312403) (lf 10537312403)) (node (lf 4094124077) (lf 9150593972437638709312) (lf 4094124077) (lf 4094124077)) (node (lf 120960373571738) (lf 855785095410728998) (lf 120960373571738) (lf 120960373571738)) (lf 3440955)) (node (node (lf 990878240020267148) (lf 116560447045686) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 112713432342723) (lf 1117010363386036310) (lf 112713432342723) (lf 112713432342723)) (lf 128108474425541) (lf 3187075))) (node (node (node (lf 4630585349) (lf 954848888546885656) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 8412670155297269645356) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132676) (lf 6272568601973985820684) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1859795)) (node (node (lf 647215) (lf 963882476215304216) (lf 647215) (lf 647215)) (node (lf 106114751783085) (lf 900822187169611834) (lf 106114751783085) (lf 106114751783085)) (node (lf 117112149942421) (lf 7674593214670058078230) (lf 117112149942421) (lf 117112149942421)) (lf 3162383)) (node (node (lf 84023517546408279781031942) (lf 864776897476165660) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691405495) (lf 963880278936961096) (lf 106115691405495) (lf 106115691405495)) (node (lf 14832804045) (lf 8560145030894435418160) (lf 14832804045) (lf 14832804045)) (lf 3244363)) (node (node (lf 14966595743) (lf 109964048269376) (lf 14966595743) (lf 14966595743)) (node (lf 8412634141899923931268) (lf 104465953628222) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2023657) (lf 1138712))) (node (node (node (lf 73735) (lf 15301640216) (lf 73735) (lf 73735)) (node (lf 26941055131661) (lf 1116987273641852972) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040730831) (lf 828755799320117260) (lf 16040730831) (lf 16040730831)) (lf 2023607)) (node (node (lf 3288473613) (lf 1117010363385823256) (lf 3288473613) (lf 3288473613)) (node (lf 11437512784544503578646) (lf 8412724206189379584058) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1108007568553951382) (lf 828753601236353050) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3391773)) (node (node (lf 1677893641) (lf 8265096193911231774748) (lf 1677893641) (lf 1677893641)) (node (lf 1441187619047702560) (lf 9150548943038434689100) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1843297) (lf 8781532989073698357310) (lf 1843297) (lf 1843297)) (lf 3277151)) (node (node (lf 87045020344130017658339344) (lf 136352864600136) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 7047028805) (lf 828744803935240200) (lf 7047028805) (lf 7047028805)) (lf 16712016101) (lf 12214951990))) (node (node (node (lf 106507) (lf 864791188308672536) (lf 106507) (lf 106507)) (node (lf 130303739076749) (lf 900819988549009462) (lf 130303739076749) (lf 130303739076749)) (node (lf 101553901350691461298487312) (lf 8559964871516177481748) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 1711431637323710524)) (node (node (lf 14027071633) (lf 116558702215196) (lf 14027071633) (lf 14027071633)) (node (lf 136902151184567) (lf 918839884214009920) (lf 136902151184567) (lf 136902151184567)) (node (lf 8120868889) (lf 8191210140623480274976) (lf 8120868889) (lf 8120868889)) (lf 3195179)) (node (node (lf 18143888236557) (lf 100067101294636) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624713411) (lf 1008922871877861460) (lf 13624713411) (lf 13624713411)) (lf 1153045214564941984) (lf 3457387)) (node (node (lf 1335331) (lf 136353804124246) (lf 1335331) (lf 1335331)) (node (lf 128107132035209) (lf 828759097586614280) (lf 128107132035209) (lf 128107132035209)) (lf 7584194605) (lf 1116987274916986924)))) (node (node (node (node (lf 1335429) (lf 1117009265149542484) (lf 1335429) (lf 1335429)) (node (lf 15369347237) (lf 7822320301741961707564) (lf 15369347237) (lf 15369347237)) (node (lf 130306155323595) (lf 6272559594774731063308) (lf 130306155323595) (lf 130306155323595)) (lf 13577312605488510992432)) (node (node (lf 6346382602072256233604) (lf 1026926274868150296) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040468655) (lf 1116992771199991862) (lf 16040468655) (lf 16040468655)) (node (lf 14295916739) (lf 7674755343157132083220) (lf 14295916739) (lf 14295916739)) (lf 3383707)) (node (node (lf 117108525670533) (lf 8412535038512355262492) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094009373) (lf 8265060189303468556360) (lf 4094009373) (lf 4094009373)) (node (lf 6510321741) (lf 999900283486847014) (lf 6510321741) (lf 6510321741)) (lf 3309887)) (node (node (lf 2214846487) (lf 12214681654) (lf 2214846487) (lf 2214846487)) (node (lf 125907840311491) (lf 123152819372128) (lf 125907840311491) (lf 125907840311491)) (lf 128108474179749) (lf 3416479))) (node (node (node (lf 4630814725) (lf 85769020735512) (lf 4630814725) (lf 4630814725)) (node (lf 90068884532267569981440010) (lf 8265105209906579554348) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707854107422429315212) (lf 6125012663782550487052) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 958549)) (node (node (lf 1433745) (lf 112157702848536) (lf 1433745) (lf 1433745)) (node (lf 97318457409680) (lf 8265060181606887161914) (lf 97318457409680) (lf 97318457409680)) (node (lf 117112082825364) (lf 7010555464011580047382) (lf 117112082825364) (lf 117112082825364)) (lf 3293455)) (node (node (lf 117658348609682) (lf 7896107269240841109532) (lf 117658348609682) (lf 117658348609682)) (node (lf 106115691372703) (lf 109958679838792) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510338135) (lf 8560289146082511536176) (lf 6510338135) (lf 6510338135)) (lf 3391821)) (node (node (lf 12819095703) (lf 123158187999296) (lf 12819095703) (lf 12819095703)) (node (lf 14430052547) (lf 5903588682303826657288) (lf 14430052547) (lf 14430052547)) (lf 2023663) (lf 117657073008664))) (node (node (node (lf 9739988966106397196292) (lf 819749693805658136) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055082509) (lf 9150422830154240180278) (lf 26941055082509) (lf 26941055082509)) (node (lf 1827023) (lf 8560081960708442816524) (lf 1827023) (lf 1827023)) (lf 141303956300009)) (node (node (lf 5435957257) (lf 1117015860944044056) (lf 5435957257) (lf 5435957257)) (node (lf 101717107859607) (lf 1116994970223198266) (lf 101717107859607) (lf 101717107859607)) (node (lf 5839167513) (lf 7674593220167616217120) (lf 5839167513) (lf 5839167513)) (lf 3211553)) (node (node (lf 10404098780955983101962) (lf 9150539909450900865052) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 141300197744825) (lf 9150593979034708475980) (lf 141300197744825) (lf 141300197744825)) (node (lf 53332689952801) (lf 8560226106682844512324) (lf 53332689952801) (lf 53332689952801)) (lf 3490145)) (node (node (lf 123705863954589) (lf 13691076684) (lf 123705863954589) (lf 123705863954589)) (node (lf 5436416009) (lf 5903651732698609958920) (lf 5436416009) (lf 5436416009)) (lf 136355080077512) (lf 14362435670))) (node (node (node (lf 1155211) (lf 963870381587218456) (lf 1155211) (lf 1155211)) (node (lf 1062944631225090188) (lf 8412634131997808754742) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123709085573325) (lf 7231817312605183361044) (lf 123709085573325) (lf 123709085573325)) (lf 17181802716)) (node (node (lf 1543675923) (lf 10469851164) (lf 1543675923) (lf 1543675923)) (node (lf 34638710399019) (lf 8265096213702441074752) (lf 34638710399019) (lf 34638710399019)) (node (lf 8120770585) (lf 8560226086891635212320) (lf 8120770585) (lf 8120770585)) (lf 3457325)) (node (node (lf 18143888187405) (lf 112161729380396) (lf 18143888187405) (lf 18143888187405)) (node (lf 1728707) (lf 1026937270790029396) (lf 1728707) (lf 1728707)) (lf 7181475939) (lf 3375473)) (node (node (lf 11208532131) (lf 136354475212896) (lf 11208532131) (lf 11208532131)) (node (lf 99740291179273090748661770) (lf 8560081958509419560968) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 15906676941) (lf 100064887128118)))) (node (node (node (node (lf 1597579) (lf 136348770959466) (lf 1597579) (lf 1597579)) (node (lf 10846928735012479320070) (lf 900814490990870572) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 112713566560397) (lf 7231790286609372577804) (lf 112713566560397) (lf 112713566560397)) (lf 974947)) (node (node (lf 253969) (lf 954873077803057176) (lf 253969) (lf 253969)) (node (lf 12819226791) (lf 7896071256936496496698) (lf 12819226791) (lf 12819226791)) (node (lf 14430134419) (lf 7010483406417541988374) (lf 14430134419) (lf 14430134419)) (lf 3260681)) (node (node (lf 1237015) (lf 7896044218846057807900) (lf 1237015) (lf 1237015)) (node (lf 35738356211759) (lf 8265096218100487585864) (lf 35738356211759) (lf 35738356211759)) (node (lf 6241755165) (lf 7010555475006696325162) (lf 6241755165) (lf 6241755165)) (lf 3440961)) (node (node (lf 4228112411) (lf 109963645616186) (lf 4228112411) (lf 4228112411)) (node (lf 125908377215173) (lf 1117018059967430756) (lf 125908377215173) (lf 125908377215173)) (lf 1044961022799544484) (lf 3539325))) (node (node (node (lf 13221568645) (lf 12214255640) (lf 13221568645) (lf 13221568645)) (node (lf 6862972516324592599178) (lf 1008900881645305900) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6376005711) (lf 6272613637970259607564) (lf 6376005711) (lf 6376005711)) (lf 8121147447)) (node (node (lf 1695883) (lf 1026937269984591896) (lf 1695883) (lf 1695883)) (node (lf 12416491669) (lf 8265096210403906191418) (lf 12416491669) (lf 12416491669)) (node (lf 6376054807) (lf 7674701301061115166742) (lf 6376054807) (lf 6376054807)) (lf 3227927)) (node (node (lf 18143619768341) (lf 900805694897848348) (lf 18143619768341) (lf 18143619768341)) (node (lf 864796144299327662) (lf 8412670172889455689804) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15101321431) (lf 909834889216999492) (lf 15101321431) (lf 15101321431)) (lf 3260753)) (node (node (lf 1318945) (lf 136352327729216) (lf 1318945) (lf 1318945)) (node (lf 1695939) (lf 5534689829625983565832) (lf 1695939) (lf 1695939)) (lf 1908841) (lf 7113736203))) (node (node (node (lf 9740205143287027277830) (lf 954857684640038936) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 97318390292645) (lf 8265006136212335362102) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750412365) (lf 936849886958714892) (lf 53331750412365) (lf 53331750412365)) (lf 1153058410315186360)) (node (node (lf 9731940489) (lf 136347495776280) (lf 9731940489) (lf 9731940489)) (node (lf 135801968320663) (lf 8265042170506912530496) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120885321) (lf 8560081971703559094304) (lf 8120885321) (lf 8120885321)) (lf 3227941)) (node (node (lf 10537361555) (lf 9150548916650155622428) (lf 10537361555) (lf 10537361555)) (node (lf 141300197695649) (lf 112157703094348) (lf 141300197695649) (lf 141300197695649)) (lf 123710025212113) (lf 3424613)) (node (node (lf 123708011454621) (lf 123159530176596) (lf 123708011454621) (lf 123708011454621)) (node (lf 15638012101) (lf 7674566185375712411656) (lf 15638012101) (lf 15638012101)) (lf 13355929156955920744490) (lf 917511))) (node (node (node (lf 1155085) (lf 100063074762776) (lf 1155085) (lf 1155085)) (node (lf 3288719399) (lf 8412670160794827784246) (lf 3288719399) (lf 3288719399)) (node (lf 123709085556881) (lf 7231844334202947633172) (lf 123709085556881) (lf 123709085556881)) (lf 210014640521278)) (node (node (lf 10403094675) (lf 7379472334386467536924) (lf 10403094675) (lf 10403094675)) (node (lf 11584834534455803985946) (lf 9150539929242110165056) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 14967087259) (lf 7010528450110397169700) (lf 14967087259) (lf 14967087259)) (lf 3309873)) (node (node (lf 88521223397525) (lf 125355869110316) (lf 88521223397525) (lf 88521223397525)) (node (lf 1613893) (lf 1117009263874408532) (lf 1613893) (lf 1613893)) (lf 1859779) (lf 3391859)) (node (node (lf 15235080355) (lf 16643981418) (lf 15235080355) (lf 15235080355)) (node (lf 13758980291) (lf 1044936277747367944) (lf 13758980291) (lf 13758980291)) (lf 7584211051) (lf 963875882702389312))))) (node (node (node (node (node (lf 286725) (lf 963886877818667092) (lf 286725) (lf 286725)) (node (lf 10773348923200854310916) (lf 8264979109117012951084) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535388921869) (lf 8781532959386884407304) (lf 44535388921869) (lf 44535388921869)) (lf 62129856946281)) (node (node (lf 81000834017446539126980612) (lf 963872580610506776) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468971) (lf 8412679167994082541622) (lf 7449468971) (lf 7449468971)) (node (lf 1008921229322190992) (lf 828753600833699860) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 141303889002688)) (node (node (lf 945840594210685075) (lf 774704904928591900) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 104466155389082) (lf 9150548936441364922432) (lf 104466155389082) (lf 104466155389082)) (node (lf 122060556353738) (lf 8560145024297365651492) (lf 122060556353738) (lf 122060556353738)) (lf 3522871)) (node (node (lf 720662262378037388) (lf 105565330604086) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 97926090784102505085681668) (lf 1026938369899003990) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 107598678076773038304280612) (lf 3449251))) (node (node (node (lf 1089541) (lf 837755296490422296) (lf 1089541) (lf 1089541)) (node (lf 12282290339) (lf 9150503889449974857772) (lf 12282290339) (lf 12282290339)) (node (lf 121510062301325) (lf 8781316788803793485836) (lf 121510062301325) (lf 121510062301325)) (lf 13651122103079349665842)) (node (node (lf 647179) (lf 109958679560216) (lf 647179) (lf 647179)) (node (lf 11215908654132681342992) (lf 7896107285733515526202) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6241820741) (lf 7010501420816051503126) (lf 6241820741) (lf 6241820741)) (lf 3244301)) (node (node (lf 84023517438318590189256710) (lf 7896071240443822080028) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4228341815) (lf 8265105225299742343240) (lf 4228341815) (lf 4228341815)) (node (lf 15101305045) (lf 855785096081817648) (lf 15101305045) (lf 15101305045)) (lf 3227973)) (node (node (lf 10805829787) (lf 12483117114) (lf 10805829787) (lf 10805829787)) (node (lf 125908377182341) (lf 936836691275677728) (lf 125908377182341) (lf 125908377182341)) (lf 16577847529) (lf 3473791))) (node (node (node (lf 13221666949) (lf 14227767320) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 9150611975841031946284) (lf 1417261) (lf 1417261)) (node (lf 14027448523) (lf 7010501415318493364236) (lf 14027448523) (lf 14027448523)) (lf 16712130775)) (node (node (lf 1187857) (lf 1026938369496236056) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 963872581952913466) (lf 1499191) (lf 1499191)) (node (lf 14967038103) (lf 6272613645666841002010) (lf 14967038103) (lf 14967038103)) (lf 3195163)) (node (node (lf 1677910025) (lf 918820093004709916) (lf 1677910025) (lf 1677910025)) (node (lf 1581121) (lf 8412679180088710447180) (lf 1581121) (lf 1581121)) (node (lf 14967038159) (lf 1044949475108126800) (lf 14967038159) (lf 14967038159)) (lf 3277145)) (node (node (lf 35736342732817) (lf 125357748158536) (lf 35736342732817) (lf 35736342732817)) (node (lf 5436416069) (lf 8559955857719852957704) (lf 5436416069) (lf 5436416069)) (lf 1621357445551784008) (lf 85771236016156))) (node (node (node (lf 13422952585) (lf 94565516541976) (lf 13422952585) (lf 13422952585)) (node (lf 97318390243469) (lf 8265042165009354391606) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192777) (lf 5903633724897170210836) (lf 62128917192777) (lf 62128917192777)) (lf 893021)) (node (node (lf 11879456905) (lf 105563585773596) (lf 11879456905) (lf 11879456905)) (node (lf 1107989974220062870) (lf 7896125303430559924288) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510256153) (lf 936849888300892192) (lf 6510256153) (lf 6510256153)) (lf 3309863)) (node (node (lf 6862900449933387776138) (lf 1026906484464451612) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1153027619828400288) (lf 963886875604074580) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 141302345375905) (lf 3359083)) (node (node (lf 8265006124671624773776) (lf 123159664394326) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 128107132035269) (lf 828753600028393480) (lf 128107132035269) (lf 128107132035269)) (lf 7315742765) (lf 954857688331354156)))) (node (node (node (node (lf 548899) (lf 1026937272601968724) (lf 548899) (lf 548899)) (node (lf 125905692565667) (lf 8265006130714777223212) (lf 125905692565667) (lf 125905692565667)) (node (lf 100344827939109294114947084) (lf 5903624713299868942348) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 62129856716849)) (node (node (lf 112710479093893) (lf 954868679756480536) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702699) (lf 1008906379203444790) (lf 11879702699) (lf 11879702699)) (node (lf 5839167571) (lf 855785094202769428) (lf 5839167571) (lf 5839167571)) (lf 3449251)) (node (node (lf 117108525670547) (lf 7527091322972686172188) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094124061) (lf 1116998268758130752) (lf 4094124061) (lf 4094124061)) (node (lf 122059885199514) (lf 882806693175001126) (lf 122059885199514) (lf 122059885199514)) (lf 3473723)) (node (node (lf 990879889489035404) (lf 117659958689846) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 117111478853827) (lf 1026943867457142880) (lf 117111478853827) (lf 117111478853827)) (lf 128108474425509) (lf 3219847))) (node (node (node (lf 1409392645) (lf 963856087935844376) (lf 1409392645) (lf 1409392645)) (node (lf 58827831877675) (lf 954857686116761644) (lf 58827831877675) (lf 58827831877675)) (node (lf 8117504253868195217548) (lf 6493929530858903093260) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16510632146)) (node (node (lf 81605370723245044590002182) (lf 1008918473160097816) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106114751766673) (lf 900822187572265018) (lf 106114751766673) (lf 106114751766673)) (node (lf 121510330671253) (lf 6494019608349008805910) (lf 121510330671253) (lf 121510330671253)) (lf 3211535)) (node (node (lf 118209782145171) (lf 9150449837458353291292) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115691405487) (lf 9150548940839411433544) (lf 106115691405487) (lf 106115691405487)) (node (lf 14832803997) (lf 7674728336952530599984) (lf 14832803997) (lf 14832803997)) (lf 3293515)) (node (node (lf 10671579287) (lf 112163071557696) (lf 10671579287) (lf 10671579287)) (node (lf 8412670170696942895236) (lf 122058139672670) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1908903) (lf 105562444922904))) (node (node (node (lf 188423) (lf 868376) (lf 188423) (lf 188423)) (node (lf 33538124898341) (lf 7379535399074901999670) (lf 33538124898341) (lf 33538124898341)) (node (lf 1695947) (lf 7010528436916257636364) (lf 1695947) (lf 1695947)) (lf 16577650871)) (node (node (lf 5435957261) (lf 1026943867054456856) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091751) (lf 1008908578226700346) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510272597) (lf 828755800259641370) (lf 6510272597) (lf 6510272597)) (lf 3490077)) (node (node (lf 2214797321) (lf 8412670146501176623132) (lf 2214797321) (lf 2214797321)) (node (lf 1441187618913386528) (lf 8412724216084984234060) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6510338141) (lf 8191291221909447508030) (lf 6510338141) (lf 6510338141)) (lf 3318163)) (node (node (lf 87046200935750735069642768) (lf 116561923440716) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4899512329) (lf 7010438362724686807048) (lf 4899512329) (lf 4899512329)) (lf 15638241481) (lf 12483387450))) (node (node (node (lf 221195) (lf 900819985864507416) (lf 221195) (lf 221195)) (node (lf 792728653582860428) (lf 9150485880549023481910) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 101553901350691461298454544) (lf 6125012668180596998164) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 2105581)) (node (node (lf 14027202705) (lf 117658213859356) (lf 14027202705) (lf 14027202705)) (node (lf 16711688377) (lf 918839884616663104) (lf 16711688377) (lf 16711688377)) (node (lf 8120967241) (lf 8560145022098342395936) (lf 8120967241) (lf 8120967241)) (lf 3244331)) (node (node (lf 33537319477275) (lf 102266124582956) (lf 33537319477275) (lf 33537319477275)) (node (lf 14161584323) (lf 1008922872280514644) (lf 14161584323) (lf 14161584323)) (lf 1153045214564843680) (lf 3285391)) (node (node (lf 2617548835) (lf 125359358771296) (lf 2617548835) (lf 2617548835)) (node (lf 1044949476249731208) (lf 7010555456314998652936) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 7315693645) (lf 954863185889493046)))) (node (node (node (node (lf 1597573) (lf 123154631311456) (lf 1597573) (lf 1597573)) (node (lf 125905692565637) (lf 7896107278036934131756) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912724082829) (lf 6493920523659648335884) (lf 114912724082829) (lf 114912724082829)) (lf 13577312604388730732592)) (node (node (lf 7526974222789667537028) (lf 105560230330392) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11745452199) (lf 7379562422871689527354) (lf 11745452199) (lf 11745452199)) (node (lf 14295916691) (lf 5903651740395191353366) (lf 14295916691) (lf 14295916691)) (lf 3178761)) (node (node (lf 14295474325) (lf 9150404801462079504412) (lf 14295474325) (lf 14295474325)) (node (lf 1564735) (lf 918844282260521032) (lf 1564735) (lf 1564735)) (node (lf 6510321693) (lf 1044936279760633894) (lf 6510321693) (lf 6510321693)) (lf 3350935)) (node (node (lf 4228128799) (lf 12214730806) (lf 4228128799) (lf 4228128799)) (node (lf 125908377182403) (lf 1117015860944175200) (lf 125908377182403) (lf 125908377182403)) (lf 130307497435301) (lf 3441021))) (node (node (node (lf 9463472261) (lf 85769423388696) (lf 9463472261) (lf 9463472261)) (node (lf 102816082665643) (lf 8412679162496524402732) (lf 102816082665643) (lf 102816082665643)) (node (lf 8707854109071898083468) (lf 6272586616372495335436) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2023543)) (node (node (lf 1695889) (lf 1117004865827602456) (lf 1695889) (lf 1695889)) (node (lf 105564995960976) (lf 918836586081779770) (lf 105564995960976) (lf 105564995960976)) (node (lf 990909030104334484) (lf 7674638250666331865110) (lf 990909030104334484) (lf 990909030104334484)) (lf 3326223)) (node (node (lf 117659959222418) (lf 8265042150715703230492) (lf 117659959222418) (lf 117659959222418)) (node (lf 105015911309487) (lf 1117002666804592712) (lf 105015911309487) (lf 105015911309487)) (node (lf 6510338079) (lf 882809992917844030) (lf 6510338079) (lf 6510338079)) (lf 3178833)) (node (node (lf 14966579351) (lf 125357211287616) (lf 14966579351) (lf 14966579351)) (node (lf 1646787) (lf 6051162634893771505672) (lf 1646787) (lf 1646787)) (lf 1958055) (lf 123154631229464))) (node (node (node (lf 79791760533807327459983364) (lf 864785690750451736) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 33538124849165) (lf 7379562420672666271798) (lf 33538124849165) (lf 33538124849165)) (node (lf 1958095) (lf 855785093665898508) (lf 1958095) (lf 1958095)) (lf 141303956299961)) (node (node (lf 3288604689) (lf 125351439925272) (lf 3288604689) (lf 3288604689)) (node (lf 135802102669479) (lf 1116994970223247418) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510272585) (lf 828759099197227040) (lf 6510272585) (lf 6510272585)) (lf 3244321)) (node (node (lf 10404224882845061103626) (lf 8265105201110486532124) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 106115691323553) (lf 1026932872340865100) (lf 106115691323553) (lf 106115691323553)) (node (lf 6510321697) (lf 8781695121958818873412) (lf 6510321697) (lf 6510321697)) (lf 3514795)) (node (node (lf 123708011454623) (lf 13691125836) (lf 123708011454623) (lf 123708011454623)) (node (lf 57729796874249) (lf 6493974564656153624584) (lf 57729796874249) (lf 57729796874249)) (lf 61030076604459) (lf 15033171975))) (node (node (node (lf 1269899) (lf 1008906378532012056) (lf 1269899) (lf 1269899)) (node (lf 1062946280693858444) (lf 9150503894947532996662) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 123709085573321) (lf 6272613642368306118676) (lf 123709085573321) (lf 123709085573321)) (lf 7449862207)) (node (node (lf 1812111379) (lf 10469900316) (lf 1812111379) (lf 1812111379)) (node (lf 34638576050203) (lf 8412670166292385923136) (lf 34638576050203) (lf 34638576050203)) (node (lf 12691792315561036808216) (lf 8781587015776552484896) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 3178801)) (node (node (lf 85837127663781805736280084) (lf 116559775957036) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1859779) (lf 9150611997831264501844) (lf 1859779) (lf 1859779)) (lf 1876195) (lf 3408241)) (node (node (lf 11476967587) (lf 15301738596) (lf 11476967587) (lf 11476967587)) (node (lf 12175328513094859710474) (lf 855785093397463048) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 15906676909) (lf 1116992772475125814)))) (node (node (node (node (lf 1335443) (lf 136348770959472) (lf 1335443) (lf 1335443)) (node (lf 1324083581831888902) (lf 8265060173910305767468) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 130305886871693) (lf 7453151215494289850380) (lf 130305886871693) (lf 130305886871693)) (lf 974931)) (node (node (lf 385041) (lf 963880277192015896) (lf 385041) (lf 385041)) (node (lf 16040452263) (lf 8265006138411358617658) (lf 16040452263) (lf 16040452263)) (node (lf 1728707) (lf 7674566193072293806102) (lf 1728707) (lf 1728707)) (lf 3293449)) (node (node (lf 30238650343447) (lf 8412553052910864777244) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362592311) (lf 8412670170690432434248) (lf 4362592311) (lf 4362592311)) (node (lf 1843421) (lf 8560081977201117233194) (lf 1843421) (lf 1843421)) (lf 3473729)) (node (node (lf 6375596059) (lf 112162668904506) (lf 6375596059) (lf 6375596059)) (node (lf 117111478853765) (lf 136347495825514) (lf 117111478853765) (lf 117111478853765)) (lf 1062975421309026468) (lf 3359103))) (node (node (node (lf 10000375941) (lf 12482723864) (lf 10000375941) (lf 10000375941)) (node (lf 783720904639398026) (lf 1008900882047959084) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449747535) (lf 828750301761896460) (lf 7449747535) (lf 7449747535)) (lf 974935)) (node (node (lf 1433759) (lf 116555346771992) (lf 1433759) (lf 1433759)) (node (lf 1507492) (lf 8412670162993851039802) (lf 1507492) (lf 1507492)) (node (lf 14967038163) (lf 8560145016600784257046) (lf 14967038163) (lf 14967038163)) (lf 3277079)) (node (node (lf 13745439023113) (lf 9150485866255372320796) (lf 13745439023113) (lf 13745439023113)) (node (lf 864796144299327646) (lf 954875278302806092) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15101321423) (lf 936856486981271620) (lf 15101321423) (lf 15101321423)) (lf 3293521)) (node (node (lf 35736342749213) (lf 112163608428616) (lf 35736342749213) (lf 35736342749213)) (node (lf 1761475) (lf 5682263782215928414216) (lf 1761475) (lf 1761475)) (lf 66528037642341) (lf 9329000472))) (node (node (node (lf 9664798852) (lf 963864884028997656) (lf 9664798852) (lf 9664798852)) (node (lf 130304007577771) (lf 9150449851752004452406) (lf 130304007577771) (lf 130304007577771)) (node (lf 62128917192783) (lf 1044936278015803404) (lf 62128917192783) (lf 62128917192783)) (lf 140754200477880)) (node (node (lf 10805715085) (lf 136347495825432) (lf 10805715085) (lf 10805715085)) (node (lf 855785096552431766) (lf 8412616123096857378880) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 5839069209) (lf 8781442900588476366880) (lf 5839069209) (lf 5839069209)) (lf 3162407)) (node (node (lf 12550643867) (lf 8412724189696705167388) (lf 12550643867) (lf 12550643867)) (node (lf 141300197630113) (lf 1117004865827848268) (lf 141300197630113) (lf 141300197630113)) (lf 141302345490641) (lf 3457381)) (node (node (lf 123708011454609) (lf 125358553464916) (lf 123708011454609) (lf 123708011454609)) (node (lf 13490495625) (lf 8560009900915381501960) (lf 13490495625) (lf 13490495625)) (lf 1941613) (lf 917515))) (node (node (node (lf 24740957921293) (lf 1116992771199516696) (lf 24740957921293) (lf 24740957921293)) (node (lf 4228259887) (lf 954863183674900534) (lf 4228259887) (lf 4228259887)) (node (lf 123709085524113) (lf 7674566191972782178324) (lf 123709085524113) (lf 123709085524113)) (lf 210014103650366)) (node (node (lf 14161191059) (lf 7822194192156302082076) (lf 14161191059) (lf 14161191059)) (node (lf 11584825526706189451290) (lf 8265105220901695832128) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 14967005387) (lf 8560054952304818077732) (lf 14967005387) (lf 14967005387)) (lf 3326257)) (node (node (lf 88521223397517) (lf 11543593004) (lf 88521223397517) (lf 88521223397517)) (node (lf 46734412161093) (lf 8412724221582542372950) (lf 46734412161093) (lf 46734412161093)) (lf 1859747) (lf 3252619)) (node (node (lf 15235113123) (lf 16643981424) (lf 15235113123) (lf 15235113123)) (node (lf 13893198019) (lf 7674701293364533772296) (lf 13893198019) (lf 13893198019)) (lf 7584210991) (lf 1008916277022687304))))))
set_option maxRecDepth 524288 in
private def p29018 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd82371c6e30efe1c4a398c7170e611b163c686c48d5b01b406682550062020a344c0d700e638cc2ac86890d593b4e0d482d502653b460d480c49d9f07d410d4ecd8076018a057c0af0c1e1ab43c686f705553b2e22b80c48d671acc0574e33887638ca764c03b1b2136d601d8db49d8f0f940314ec581de3b0e22480c49d8303bc7574e279c4e021a75fc3df00c538e609980131b2101a601e80688d7b00dc71c46b1809a02bc02686b10efe1af474581249d7b183c2354ebb864e220a75cce6103a13ade3188d629c2338440574eb5850637ca395c78f0e553ace03c828f01893ac602680af0d5a1e3434b8059000e1df2757c44b01893ab626382e49c2702bc70981269d570a440624ea9879611a2753c54d08dd3a963d186789d470b2410e4ea1816e0ada74fc07b088e03bc0624e9d8b02086a74dc029010d3a4e74980ae9d331cdc2354e9788a6181274ac29b0c093a4e358869b00b11ade35b80ae9d2301340a181269d1f02cc746c0bf05690fe62eb83f89d170b1c1154e898aaa3602743c69b0e753a161ca859e9cc7050c7314df78d5a02ba3becdf7043d189e3ca877d0c4d3a0e18d89849cf3013473c4e8185ee0caa73fc0c1017e181273ec36b078539ee068805d809a017273cc02b00a939de0a180d104fa087270fc04d005a0f4402b4e0186920aaa373c55508dd08760268e1f0e9e1b9c10e800d000e380270fc04d0d3e1b0470f4e119c22088273ac0b3017e0ada739ce190d9139c607d82c08de71d3c3794e0980f23822393c77f0e4d39be07d8df89c4f389c05746af8d5e02ba6c0c0af08de36043564dfd83ea37f2736c69b0d4d39ae07c812484630bdc1184e6985260d02733c07104611c6631887189ccb0c2c18d834a8e171e543854e63809a03440ca81cd024a398670c86d69cbf00e46c84e5d81d60ada72dc7410e2e1aaa717c07501c2099c7174e598f0a1c72346c68d0e81395e148822a9cab194c33687830f2a1e4a729c0b31c3939461488de68e3318e432947099c921c243d087188f0b1e1c3c246b58d6a02ba3a1c7950e85393e0738e1c9c9b07741b2467d8c7e14d433e4e4b83620d12724c2bb064e0bea6f6c0df1bd9391e22680c49c8b0a843024df9836a37e2375c78d0dd5390e0748e4187c6019a71fc347055538f63bf86e29c771b5c34dc77f0d3538e606e805e9c6f050c0e64e35809e02bc709812c9c67036c05746f98f421c22376c6ed0df20aa26d4c0391b511a963c786a49be337c41544e318f3e19f26b9c6311bbe1e7e3368d730f3d1d666b087589c5f010404a4e2380e201440f98e2304661b84716c78f0dd901861f180609c2338443714e2b83ba0d9a714c0511c45389e356878d0d451a36057868d0d6d389635880ae9c4707cc10f4e218306078270fc055000a049237cc78f0df1387601c805e9c3701ec22380c48dfb1bf40574e198efe1af270bc84f1c2b17f44284e138d7a38463bf86b08dfb1acc6d381248d171a2c37e4ded80ea060c6f646b98f1a1ae2707c04f005603440a18def80aa02bc6f786969bfb0a74167822a8d971dbc36546df9bfa1b7a706c19b0249382e3c686de8d8f1e3c3634e0983ee0912703c0af0d8e1e3c35746898d12381636981ce9c0703ec09946bf8d7e1dbc3724e01824a01546ffc6b91bfb1e3434b4df580f237d26fdc68b0dcd1da63ca87689bf30b440994df78dce02bc34586b49beb0a641204df383e608726f8c0af0dee37be3c686ac9bdb00fc04a4deb816602d41a24de9853a379e0fa822a8ef31e9c30a86918d221de21f4c03d07d1358e31c8d62867f11542b4433d867e02fc19e4de581820d026f1c3990e0f14b425846938d261c1a0fec1fd0c5d37862e8865a8e331c641a646958f021a543cf8ddf8c7219f26eec2a306951d4e336855b0ea61e4a6edc64905d6197a176c6490d060bb432f4dd99b3600926ebc7190d2a1e7c6e94dd583ee010410d4dcf8922373a6e9c6410cf93746248852f1b9f045c2594dcd8e321c063d087008ea71e543a94dcb8a4619d26e4c12105991a3e34787050599022e298808b03b6062a6e3c2990479371614b823e9b8714b42fa83a308593706340865a891719e4309879f0f421dd2240c481016e122a6dfc5990ce612c26dec01300420eaa6ddc305061236e603c81f7053208fa6dbc4c7097e041a6dac0e700bd36ce2d2862e9b631a043314daf85521b7c3c686f69b5b02dc06081e29b57192c1e14da981ca01826d3c76f0d7d36962d285ad0c5d368e05e80249b4317a46cfc6330b163676336875d0f0e1e5a6cdc1f90c5d366622783c29b2f11640624d958c5218b42664d938c8a19826c8c0e500bd1d2e3c6874a9b1f03ec08d41eb8a5210da0f2c1eb016607926c6c3ed00c5362e2fc86749b13112c2444d87856e02fc0f34d858baa19143174d8381ce018a1f5c3eb00c536063c687368abf159c2b286748abb157c2ae86749aff192c26643e981d20fa40304d7d88920f8c1e14d7b9aee0afa6bcc66d06961e4c3ca871a9aef08641088024986305146184d758a6219d26b9c7a10f2135c631886530b0e35be3c1875b8f2a1d6a12cc2591adb19b437a877b0f3135ae2fc8d698a5219d26b3c1130581359623b847f0189358e329867b0f0235863d0879e9abf125424b80249abb0aec18c830b05f1356e15285ed04b1) (q (ReplayFast.packedGroup 6 0x373e2958dce8b1315d42c4500980923c82803cff5018a01dc1845005880e101460e500386220a946bc50018c2a3ffe34887889f973f2c19e81ab1f7a07827fec14718153fee27c87490d413fe607680df18413fde01484070109054e0cd80f902a53fd603c8299018903d607a80f9181910ae1b58043085602642fb83b09c27013c7094ff3809200927f8c57d1fdf19343174fed835e040409d4feb83620c0414c833a9fd30c046e34fe7862e08b418142b981c20262159c2b9016a0aca692c22f0bfa34927f2c5310126063a7f1c29306893f861b38fdf9e4a15c248dc91b06262a6a7eec6830ce93f6e2938f8c9fb3149c2584fd7893214227eac0fd02cd3f4e2fe867a9fa30e6425c4fcf896218b42cc4fcd8926378a7e5c1ab1f930a641a14fc7892612c23b5c58507671d743b543a98752005c1d94fc581c602627e1c6810ce93f062908fbf892612ca7c8c5e31f213ef60af83089f7708541614fb9874612da7dbc64f05c53ed624884b49f670e7425c4fb18d0a15a27d7c49109653eb61d1859e9f571a140ee83629f5314947d3c15f0a1136fe1ce8dbe9f4b15ec0124fa3873610da7d0c29906813e7e2bd857900493e763b387909f37124c2834f999cb20d327cbc1db03aa03127cac11705853e4e0fb823e9f2301cc0388f8f8aea17727c6c6850ce9392e14c83011c953e2e03984430e513e2603a80df01893e1e291850c9f0b010c04b4f3381da3cca7c1c1ad01da3aba7c0c17501053dfe13f834906553df601680d307a201627bdc27f06921ad438a832a9ef303342048033010d3dde295818e806f00dc04b4f758a8e12642834f73835e04040b3456f8bf210d22b5c56f0ce215aa1f5c03d07d53dc60d781329edf068416481249edb126428f853d0a0d3dae07e81a702fa059a78dc36b098e3c6a7b4c0cf006610340434f6782ce041428346ed849207c43764f65856a030c2424f63835607a27b0c4bd02593d7e07782b49ebb03fc7adc5b10b6a18ba7acc07503190dde1bb83750c5d1b7e36f821e9eaf0a4c1a88f4a9eab388c1d54f53892212c27a8c1ab1c413d3e1ad86749e9b07bc73c86df04453d2e07782b69e930bcc1a24f47887a1ca27a2c1b501893d0e01480549e8315840f44f3f864e08d279ec0290796103479dc0571e7339b40424f3786a20cea79ac0bf03c10d5e1ab82931cb93cce2b081e69e6310fc3944f2f8a5a19d2796c2f7050a1b143758f2d001a08d2796c2f7033a054a795c30906813ca614982b69e4f0cc40624f25852606e47604d978372365a791c4911bc53c8671183ae9e3f09f430686029b2f0a846cb4f1d87aa156402e8e3b039d3c6e22a83c29e3310340424d8d81d2363278bc52d09653c5622483c29e2715640e74f118892120a787c0b501660d02136c26d0ce93c3637c87909e17008c1d64f0987aa0172783cd9b043539862a984bd039e39840934daf84fa18346d7821e9c0b1ca47024e998e523a62782c1271ce60552781c4c31b493c0634d80589dff00ec02f4efd812e3b8c0f34efb8e4219b277cc1ab03c11bb613d86ed04653bde1f18ecc9deb17a43ab4ef385420d02778c36b07ba0eba777c73708d13bb634d805c9d530dac1d64e9b81c6109404c4e9186d60eba73bc66d1c4f1c841a64e2386e20dbc3174e11808209b421580989c1f01546ff8e0c9c030a841a14df781da120a6c3c7a10269356e0a18e0c8f43193c170479d80da389a3bec0510ef91e560288e108f270654707423180e208c23c7c0d51d511b9e21e86e68f1b09fc70043f980e60fe23c3c0eb1b0d1dfe0ca8e908ef7065473b477380da3a6a3b8c2831c450166026805880ab013402a405b809a016a02bc04d00ad1626319858882a701bc0a9408780da021a119c07104650556037815482af01bc0ab408380da020a1fac07307e9088e0288222843f014410f422180a20882096c04f0259049e02781268253013c094412b809e04aa092c04f02490fce03983f287ef01cc1fb408580da0212255c635095508d603882348ca718c4329476f8622356a2c5c6330b15161631985848b0f18cc2c347058f0e1c123aec7870eb91d5e3ca87928e6b1e5439a46cd8f2a1b3236ec77f0db91ca63c68df68e471e3439447218e461c82388c7230e211b4639186d08eab1d5c3aa47458eae1d12367c7570d9d1db63bd876c8ebf1dec3af47678f421d9a38bc7170ee51d9638b87648ea31c5c3a847498e2e1d223a0c7170e811d3e3a787708ec71d3c3b1474d8ede1d323a3c76f0e8d1b663b786d88e4b1e3c39246db8f1e1b6a336c79d0cd91e6e3cd866c8f271e4c33647918f2219b23ccc7990cd91e5e3cb866c9d6b014475a4e0d81f2013c70640f7832603da775c6451bc13ba6323865e9b8b01e46e24dc780f2371a04dc0750135026603a8098880301ec200424580f2091211ec079047908fe03c823e848301e4120424380f2090a04bc075012d025603a809482cf01dc0b34d9986e636626c1c03b1b053b9e0a781ce9dcb06a470140f780de03dc0b581528deb1dec37a4ee38852157a6b4c6851ad13b860d481329dbf17e41384edd8c8e196a76dc27f01ae0d241534e39835238e276cc6851ad53b5e1238dec9cd7067402882c91cd53b5612482049d03152c6f9c4990a191c563a787148dc70a24028819d1d021b8c6f94e338ce2) (ReplayFast.packedGroup 6 0x193c75650ad938e42ae2e289f8a1530e141c189bea14f1afc09550a583de0a24111403781ba00da851c0391b1d42860fb821aa13f124c284509d8c5e388c84dc57f004942661b58f14a12f0da420283f29b8b07ec6e24e218352037c7105095820237e2739ce7302ad36063088d80a127135426d84e116e142460338065016e005c1e1508f8bde35c2840c531031d1b760ba9080840f1a9c36e8206a11b07bc828508b858e3faa844c3510685421e25d877ea10b17d46ba508388261212840c255010541fe1528311069d41f60ba80cb010941ee2968491096d41e6164877a8d1b0954043446d8d1a11b283bc1ef044541d61178d5ca0e707cc3be4e29850638a234ac6950e3141c671e821ea0df05140ca81d0a0db057c182506b857a4192834c5750bc6161a833c5770b3541962ea85770b3d418e1448ea2a0c314b47d7505f8d7204927dcc4910a5a3ee2815c6390cf12f562fc8093086d2efe0cd902a976b148433a4bb397662f045d8816d177d2ece5d98bb502e62f525d9c17502d62eca82ec02d00ae416e1c487250d312f360a28bcc825b088c35f812ca0b30d2c82bc7210f51415610a82bea0a700541154f7f832e3dfa828c27d0ef941366e6834ca09714940c7504983de0a2c10f4f019e021cea823c43b080a0e1e1f983870e4e1cb281dc0c1016e07a27bac281019a38926e4c1fd045535ce0cd80f90259349602781a30d6934861a98302999f0dec3174cb183023f52645c1a10259319629183fb1ee93136317845306f6100240ec4911037193c317481780720192409c4950759203e1c188098aea1612403c1ab1fe91fce339818b031200fc04c47d58aee1f523b5c5e90bfa15d43b585d88fdb044416147eb8bf2024c13947e987220e8401247cd863e40323e2cd091a22175c68c406b80d61f3a192c6df00b101ae3e983250d0a01ac3d5c6450cbd01ae3e6806b017a02ec05c80790fda207c1a286050f8a2072192cc9700d60c943f6881b0f9a1eac40a47d58b9e16623d5c81d0a2618d43d543258d061f4c05d80b901620d1415a836085ff01ec03b85250a1501fe05e80b900f601dc315854b0a1d01ae03d806b00fe1fcc64b87ef1eda134c3f8407f992e1f5403587d3064a01fc05d80b90fd20bfc1a28327017a02ec03c88130c0a34923d5c2bb0f550bfe11785e705760c3403a8019002201e428d82ff189a05cc08d8c8a8fd3204427687be8fcf11e42b847c79ac219ea3e2c3271a491eae1938cc88eab042425543259ac630f4824880880d701ac1928d6309e61eaa2adc53108650c962a684e5208d01fe05e80bb017201e41a286050f8e0c9c69287c480d713940358c970fdd01ae27285170faa0c343e98c7300d617c464b84d9100e01ec03b84991ae6143a035c5170a9a0c34318807b00ea01ac03c80770fce1e6c3aa84f309b2205c15d8517045e33246678cb1189a3484192832300fe05b4815843b0882156a3f3c07b00ea177c2f985e71b921f9c408852d074610d23f3cc97101d1f5664b87e709ca1fac26987e88fa731cc17787e30fa61f3c3e487cd209602ec00d822b06b20d4463287c320a61f52620c07500f230de2fb903a8fab30dc62082f70fa9412e03a807904e609bc2ef85f70fc2080c3ed87d90f9a15d42df863d1ae1319663282bd00ea01e403b8187031a0d6433982728fa71f4c3e74d6380ea01dc2978117031930f603a8077209930a62938fae8da318c41938d6282f319b436881788fab01d403b8c2918811f4e17787e3187a412c828807b0f5a3db464b87d509aa1f4a629c2510492314a828c0b90162078a61ec2ef0fc6412c61e90510f8630dc829cc971e19414611788169a0302f405c807b00ee40fc2a5850a902f1efc2798816988f311c1268d00a09f15d42c34c77845e30da61ec685048e02ec05c80b1056a0d141b24c3780f230dc61e816d02e631da61ecc3700ea01e460a816b1879412e03a80772096413629581dd0315412e826852f2095413603a8077031a045c825d04709ca412627687b6a08f1ecc27988089b93179c4014c9780f601dc2908c968c87190c6e44f0d8032004408d4c9789261432632c07500f201dc137827506b230d6339818a985330d41648c65192e05d46144cc78e0a331608e82cc98df168c3174c3580ea01dc6628c6f02ea30d25d1c7990d22184a17fc07900ee0bfc5d18f0c8e1f1db43874c718f321d7c2c24c3780ea01e403b8c37198e05d4638504584e6410e05d80b1056d40ee10a82749f3b3e742ed4693859a1a4c32950338f3e19ea664c30d20651fae03d8f6d0fd531ee2df87e0988301d403b8c39987240ec63d817318811a3e34787a4987330e466446938d261e2a820c489086535ce29983271ae540fe03d80771be540f601480571cda1dca639c019017204ca61ccc7302ea30e281dc16b02da306a81cce1f206f37fc092503593be273c1c089c0a067179c11787910df20be2818c1ff0c5d40be31781ff061140b6038827b0d690ec61b784910762173c1d5502b81f2384a814c4010a463f5a813c07308821ca2812c289034a3892811c1ef040940860d581a91979407e0a3812aa03b06c41808166a03703ac80cc1ab0189405e0759015835a0312809c4490909404614790109d3b091c74e501184ba403e0fb823c9adf35bc329500d86220d32805c4991f4d))) (q (q (ReplayFast.packedGroup 6 0x152a121c5250a16090c7d390bd018245ba8c0c30506120a646dd82bf05d646541a185d3016606ac3f99180a3ab14940af833106aa0d4c33a87f3016e42f474090bea3a713c4592471f8d221c7a241c0c10905474624d8d76a39f040c09b51cd89da212a8e5c4e513c1472632391c785d619828e2c9f109ca13bc59051c1893618ba8c7d1c1231d470e2fe915ea383139427789c0a31f463c4ee518b8bea46040ad91b7230a462c2cc859b072a35da8dfc3f106fa10b28decdbb057d46c617582c0a32b0c146dd9195057e0bac8d851bb89a213ac46251b989ae13c445c51b7822646d610c82c2a36717f488251b19f9202cc0d587f29f930c247e48304a35f0a9430a51ad874216728d5c51916a546a64bd91a7854a26d28d2d0ff03161fcc05a80b7060a3cac7d38e809d4b1d5c75251a38932193c52651a188a210028cac309060a0a648ca519f8bfa0a948af519d8aee16728cdc22d06114666152834ea32f06240c680df01314656877823f2327005401183aaa30346046dd859aa32315dc7f74a1fa32217942f38a1ea3232d442f98a3ca31b463487b518f89d213b445050b5a16a17842f38a30a31b139c2758b30a31715ec2bc9170a3073b946bf51818af6454287bc8d51152138c461504180ea01ec05880bd208143568c190d521ee46028c4c5c510a1461e100823b0189460e8c49187230546265b18b7109ba2c728c3c4d309d22c9a8c2c077003645428c1cb3109a22e128c0cb6b09ae2c928bfd17b074e0e5c29781171eb20b0c1089170a2fb06ac0c4517b822e45e629784b8a2ef21a426d8a38a2eb01dc03c8306a2e713cc26c84ef113d45c6012815b22a1353e6a784e109ea2c9a6a7c8a109ba2312676d1711a9e156467651718aa615446754f5980ee3d628b7c1e9031545b60c4818d01be07a28b5c63b0c7a2a128b4c36d0801459e2fe902a949b15ec3174a23944617942f385e11449292652485e70bc229328b2c5cd0cc1458e0ec8364a0b3416433d51618bc2179c51f515fa0021c628aec5bb22b7115c1e150ff83720c125aec5f521fd292e882831f20b11dbe30e867a8deb1dbc37a871f0695103e2328081081d29265cf85ed1495288e5118b5d0be629225ccc5170a2a251a511c5eb0bda288a521cb990bda17a45214b99973217c45245159807e02528abc1c502ed4556326857f0c5d454e01f80e1012945461848305229f0a6411f514d86fa12da8a5c37d1add45261b69147808e0eb28a2cb0d0a2e24ba8a1c64b0c5d450619b83028aaf155c4a5851512c5155e28e851716a9153e18f85570a9e375e6eb834ca27b44f428a8517128944fe28e88f0a27b2d3c28e895ea277193484e51398a42124c89bc049008a12da89ac31f1af143be877823e9adf178c6b78808a26717c43ab50ef8af643ba33cc5350cf13e962d0859b074a3e926eec3171bb944c682c9104a25f19341724ccf86f2333a5abc4d309ca2dfa4a1c5e31285288651085f10bde288a510ca430be62d5a4a1c5e70bca28824a0c943225e250428a894ca25f145c28e8b3a92871464289851b128544b64aa851d168544ae0e48e76a2530c7c1a65127888e15a2892c5e50bc62d3a891c0e3012d448603e8276a23f0dcc22784009c4f389c3d4511d86720c0a88dc5750bc644666ce8586a22f111c24451158392070c46751138b7e170c49e50d9a1b224aa888c0c10685443e0e48834a21b3dac2b6510b81d2018a884c47b0189441e24d80249f1f178c7c751058c820c7c33d510382b2062a3b0c7450ec1440687487a4a1ff0e6c3ea50fd81da122287dc76921f31ddc30950d389ce434a87bc4d909de2c6a87ac02521e712743174e9981b63a62878c0bf03d12b2618d8ac8a1df07dc2cf50ed8b7617441e150eb88f215a23d3c76d0f4e19ea874c7850e31439e0d380c4a1cb1d5c3c18718a1c717a433650e18aea43721d9c3b30b0d437e2f08b9ca1bb18e46b850db851e0ada86cc1c51129203e2e0880ea1af02d40598245003e059a86ac4e309ca133c59750d389c6133c44f50d189b222e2867c1a703cd43362fe86d0a19717842f18b7497372e7c2f48b9a9cc306647304f1d81aa3c7236ec0d70db9411e072806698a70da48234c4798a6311a7bac06d1ee9409602890249dcf034477350b78bc642da346c0310d1943260cf8156901f178c4074f6183463d82811c02b20453c660678f18a03703bc8094f818526406a7a8c02f1f013cf606f8f50850b033c79e4231850a08c2373c0d90dcd1e3606b878ca18f110c1fc50bf8a4a42fa6b6c5211ad9425e21d9096a0fb00bc83e4bd58a622f5203fc64700fd43160d481348b13178c2c450c3863e374a700c1b91c01402e292900a9ee304047b84f33835a3cca763c0e71d8d1dce0648772a1831a047744fa7a17a430404c42438802008c1bc8fa70485430600a8017047e030c20050bf82be142a85ec0b5016e08fc01184009adb057c84f425b9ada096a85dc4931fb142e60a190629f970d4c7e54edb84923b6a48dc91b06160c3c4924d4986160c3c4934d459a8a35242eb8d22a16f0e142c44b5996b242dc2f585e916ad42de5ac8b990bde2d725acc5e10bca178c5ac50b5945e17b45bc50b3905a20ac27488388f83149c25947b58f821ecc26987b4a163236445a8385118142be07780eb0ad542ae2e090aa9d5b) (ReplayFast.packedGroup 6 0x10c4339842ea4970f2c0168056a4931b9434e8055248f001c10f4bbf80de2efa899c6332265491615782ad018936f60238dbd0235490e01c8062a483011c1d5523f8406162a7cccf990ca5471614a9016973f2cac29e91c496bf48fc5cf85eb16bd48fe2f085e516c148f613b8275055a09128b7c07700ea45ba91dc31b20b148e603a807b086948de09782e4a46b0b4c3174f2b80ee01e405c80bb1e5645d2919c579072e1662918c5a10b3615e41d547ff8e421f323d8c7ff09de13cc3d847ff8f6e13d43ff4f7783ba3dda435c31b10d548be7d081ab0362062a916c57b041e166a878c0b521e148ae012815b0609470632791c0a4530c140d58fc899fb063c0c5810d19f92cee2798b3aa44f14f47eb5177a2ee2902879c397092a12da68ec64b21e533f603b8024989f06ac78781e896e301dc03c830896ab2d545b8851516852d56289851916a9311e6238d1d189e095467e516f816202e48b7520f80f6483a912c15b021a0632911ca0b0a26283a6f9cdf30a16112c2a54ae58a26145457242b1816202ec158522181d607a290fc10d02ba063290ec4991035486e740850aa43300f403244838166120a90bc3171d6d48560d78134a4270b4c18252118622416278cc0331e31483e1b68024a407480c55484e91579480e2729202a41b049c0048728911322242728884a4170c9c55242338bae08ca904c2e505c206d409a51d1903647a48e8520786160c6c1a6520587fa10b26c3cd8705bd45ce8d0850c94bf45cc6bb4a5594aa297a8b9c10d05813a0e18d8a4e9337266c74189869a9f45cc6a7520389de2a92900c2e523d7040c31751d38b3615e42bd82c3231b04340124e9b80863a6a4cdc31f064e266a78ec14f1e39297e551832714bd43de8c690f723a62dc2579c89115e547a632790f2821f14bc6af8025021e12ca8c0c21504ed156e049855aa1a7434c8c04a9b808e3d5252cca9b064e296252ac31f063629528c2c0ff0c5d440631c91ea9f4714c47d150ff835a152a2b7c5310add40ae044818a9e4f44048154b07865e3c9a57ec52b1f192bce5838afc91232bcc2698af309da22420ffd1e903fd129e31c8d6e883f18e43198d6f094e43920ffc1ff083d42168c284d309da2322579caf309c2223a23ad205240613ac26a8b2e83ff090c0af9085060a022c6dd8475067207fc15f4b7d96fa237c26a8b8c960f2c1c26a8898a10b057c18290ff066e42128efc6811bb5107e20f865123ea477c20f920110b3481c27484ed10b1481e50a84f510b9477e121841f23e2477a8ffd1ff09d213b445251ff964213d445f51df848647fc23c8b2b23be481c45cc4e909ea22e2903d1df240e13b444f51df89a613749034a299452134c276885e945328a4270885ca30b2d9c27088be9657461427484d31655461659084dd16cd43fe12190ff03aa15aa20fd1df2402107c8f88242883f107c51c92052406461427584d51655461627584d515b62cb48c28a64a40f2b64591918514c548165b588c309be2c92901c8a909a22332900c24308f247fe12191ff0ad647bc8fe51ff848607548fec15f1f9128e65198a3909aa21a22eec22d07e217728fdc0b501660d0a8fcc5750bb147de2e185bf139547d608b90b6a3e719342dd4767870a1d9a840c685210147c629e900aa1f31d6c87c51ed8d0a461e0ee852b0ae146161888641063e47b20ffd185060a454418482cf03fe461a8f7c15921fd47b62fe82a520b147ae31f86411515389e335831f1c4e44126f0c6450d0237828f4c15f060a0cbc1989084a3cf1e8c33d5085a30a090c0af808b018a0fec29f90be8ecf0e0c58c424384861d9c84251e58c9618bc84dc57d2135090e3b3824313e1478e8aa80248487090c8f181170bc615d431c82c3040635c42df876713e5478e1218767239a27728f0c049075a476e011821a8487090c3b389f4a2cf16fc88091668ecf477c3b384e523b5477e08b82c302be36ea8eec4d909e62122783c0491e0d476e3b391d989e6211a3b3c2430ece27d28ebc49b0afa450a3b3c7670486139c429511b89363fc2827c4e710d11d9e12189e4849f080c3e3424b8be218cc12587570f22446c3bb87670c2a09248dc424b84961ddc3ad8769209e093c8dc48c589da134c46250b785e20b023e3c2f1057d1d863b090b68eeb1f1c3ba51d585d60eca8dec31f069544c618f85fd2261421684289ee8e9b1acc3a6853aa3770bac8ccc5d11b2542062fd8674811f023c8404b27964e27728c5c68305de3ba2121c24302be462a77dcb4709b622c21d9c1170581094e1888efb0f99092e2ba86150496094c1d991b8948b1d5c38d91989487290c2f085e70bc629123d3c7a7237315d42ed502fa05e4542121d1b902be0c246dd8243057e43fc1758fc89b3b367440451b982be107c6dd90ed85d60afa20fc41f02be0c148a883091b763f240118dc5053207fc15f80c121fe181432b900b21d9107e29286750a4a057c1828fc921fe06ac285841f03153f4629881171fa144262399108a34b12ac3b088089443388c1d64943928628828d1c6332235462e17791bca30346e458d84db113945fe2998694a10b057c6dd82bf22fe42148c58659060a0d543434b27a3762c9c26a88a0a2ff45fc0af8dbb057e0c248a883050a4a47548c086870cea090c87f91a51f9207a48d19195816e)) (q (ReplayFast.packedGroup 6 0x3dc4606506f87ca019a827c3c3207b131c7d9c67718453b5603f860b0c1a308460b82931d8931be0f88ed48b4f169c6374f598b9e17dc83240898112063a780d18f21ed20b6416883109ca20e271bc2bf05823296022811a97b32f640a38c9a953f29741938a9e98cf051c0a6814f18cd30be0688e36883310647a74c2b985609441248c2e985730ac1268ca4945728ac8274e83826237de32784cc992b37dc64a8409184137de2068405183d1cf606a8f0118ed0c7606c804f028a15641e9846f0e761cdc39e8e190e521b64706831d20dd33f621f8bea98f7032481e4c77880a49ba623c28b1d612fae06a83d508de3a1c02b4be182c60c12564c30903620c0a529c5651bed21ae435886c8fff22443ff4a1586360c7c52948fd8a26145c47648919122072c0e288e6912326d40e188f08fff212c42081c910411ff668080c48fe30c7c74147ef9cca26723e7ca150a3623f23e4c0e700cd1f0e00a8023075d1ebe248914280ff1ebc67e807f18821f3c3d7807500ee061c3e187c918ee1f6a367c5f50fdd05de3cd86cf02ed1fbe29683a324711f661ce8f528f6b149c7d9407f8fb231ec03f47af817202c400c8011192e1ebc0f0811b16e249843e982c08f5f01fc97481dd05fe1494299903f192e06f497587b50fde1fc43fe84e10f5d1fc686187a90ffe28a23f7c7f109a61fba3dad2eb0a4a3d6405d80b925d20774795834100ee01ec286862b003240fc09a8c9705c60af472e8be10162004402f807f0ca22fac05d80b90682194451487b51122311c27082a515912fae05c8019026a01e46578beb028e1ed2975c07700f6149428692e91eb202ec05c81dd1e560d043158019207e04d405e807500f2181497582e3057a397413752eb8c5a18ac05d801b0b7a08ac2dd52e98a4a340267ecc9700ea007400c80110036046c2928cfc80ff1f8c2de807ea2df19c48b748158a322052972c5f91ae9400e2f69002a5c733840a18cb88f9f2dc43e74be380ea01dc0c380b9016207a42958f58977702ec05c92e2977317d4820839b24712ede5dc8be3176e09245dd4be3849a09445f14c4780ea01e4623521b9822160c60e407f817a02e403d807700fe370432d8671243501fe03d80770c564b9403f52e78a964b9628f850c902b325c40a52e396e20d02970c16d039d2f863ed9259045e1f3a5dccbb917c209545f54fa58bea3e922ccc5f50b314b7e2f2851d0ead4a2e94585068ed710dc219837d07e21daa96dd2db25bb08e418152db804a059418252d984ea038404b52d7862a145c3ab52d5870a2022969ce6d0ee54b461a98e00a59f08dc18152cd83ba15b2965c27d043d4b262128f84a49703549254d9d8bc636727ccc63d1f314b1e27688c6815f036c05752c58c9a0b9a961c641064e0c3c81947599fa61d648344ddd84e237741814d79861635e22c3c2a30b0d4b0602382c2a57f0b8417281b52402207409a52bd84720c22785c0151e15026e01f809aa57717dc10a9066a57317dc2cd52b781ca078a95ac52d074612c28e2d1e90049116622c91c4a56714bc93152b19852149c957c04709614ab619382bb05f14aae2fe85daa553116472242058dc21b6c10252a78bea1682952c0fd01fe1422951c52f096d4a861448220a53f18ac170505b805a0da4204905b1997032402c4c7d85360912621c52d097130ee2b480ed0ad92c1631a851b0ead2b265648b0482d730ec0b9816b188530ee61d8175199531d600b80628c2f31d40b68c7c827f04fc30b42078062095410380cc979b053c5e64bcb829e05145e5529d803a0eb294dc02901054a6607c8126a06303e40aa423da06208f294bd03104890dc61b883aca52b03bc242529387b64262948c02900ad4a3e2239168a50b004c94242fb85760bea946ceb306054a2e0d98166a51306dc09c52878d161e32057c281015d4a1601083ac9d73065475c8124a50709ec1554f1381b23c4a940c5770b9a166a93fc1fb052e08aa93ec0fb1ca604ca8b6d16d0352062290ac101242949ee767927985d201141605277a0921ba43b285c6a4eb0db48d052738c26425c8dc527181f604da893c53f224e141a937c43b08d549b63408edca4d7191c330437b8c5a1424286837b234144a61899128a4d3045c7e04a2b94562184272885ca09f28cc8278a40945713cc2768a2a947328a451c52678bfa43e4834521fa43e3f4a932c5fd1ade46e42028612a43f0c5c90f52639abe12c2930c2e9058149361878756a42f18c4187851d21c91d7e17482be8b0f15d43af876d249a161a8afc5fd242e0d94151915ea1f743ec2ec525f8092483a92ec30502020092347c6410d1e374a92dc5f905653af606d8ebc9d270134749525980f201d413787c89d5f03a40dc8eaea4af01e414b80c4a4ab0f6c78d4f3b879e102479d4ee78aa6066477352538336049a84fc521213d4946069805887131c9c1c4524fa0ae481a7ffc5150ead04fe7ff8652827b04fc09e8bde85970aec18c82caa49b3eb4101822d04e1487e1518360a1d70e743ea46dd8a5243aa017c02f0db947e6292921e8adf024c2b751b98bc647e27d6c5e3237120262f188088d1b17d47d640cd819a1a32916c3e120353d460658f509e7b0d4c79e52278a3e489a862c5f724593f1e2908fc69ef703ec8624efd81c63bf237ec04f0df910c60cb8f7a885f) (ReplayFast.packedGroup 6 0x4cae02e932387b20702828d047207305146074f1f981e06ac60d81ad184616dc991409f97623bdc25e8c23013e07062d78c24813f06dc0dc81ad1816027c607403d816602fc77b8bb1208e303c02f8145002a302c60c803d18260b54115403d9dee2ec48238c0f028a302c0d78c0d00de061c059805f0076304401e8191051207bc78f8c2524361df40e0919d11e53c7e0a7906f17613bde7fe814f0352303a3c9c7930286302c0da8c1b036e3eca3c9cc0f0356306c0d68fb28ecb0b1c358c0bf25fa08aa0fec4ff1845027e04f8e7f184d027e5d880d11836027c60681b31f6506ee93f80711829047612e82b4813f06f408e8151037601bc04f8bb10d6207d460885b90f2607f422184ff183d1ac607c809f017e2ec4358843f0886308460f87651ded201e30682aa8ecb0dcc0c880c1017e2ec46f382c72072307402483db241e16cc8f483c28d6303e40378191017e1ac204fc0c1016602fc5d8809f050e0a341408c151836305c0fd8807036a06c46078c0b181a050c3b28ef7982200ac7458e0e8ecb394419c90108e2f01fc0628ff504f20a741498c151826305c03881f3043e034c82886e90eca1c5c1eb8f1f1842175c77b8c1e8a6f0a2c21c84550892113c6118c21183e0f5c06a918f0a6e11ba98dc2871c8316dc61347b9a4fe305218ec0e700be302c8238c0f2636309401d803d2436467460c82cf1836390482380e70522019c6108c0f184a01fc2ac81450b6e0ee446787b9184e03142b5843f0c1606cc18e8c0c9c83039c720532981d63b42993c43b264b0da41fa52f987ca3092829cfb3184d411e8238c251ec203948298c23035a01fc22a80c5053e309c7558c170c1a495c60a8ec9182209bc1248980a0a74be482953238cee309a97cc5b71ec1414e6138f6120a649de33b8c1a9ec3304c8238c2501ca3d8461392f9182e36d4033805f18220f1401e921b24ee182c990c3e318414be68238c250c1a03940338ec9078a0f7c8d0cc11243649da7b0cc13208e309407291a1182e3d8460a80671d920f8c608826f184209243088980a3430a5407292f9056d414e60c829d059e414c6c8504787ca411a7b0c45701ca01e4403829b183603147688289035a069c6058c23059203d47b086c11bf641dc7648c109d330a5c60a80710522305c14f8c27009e09e406d843f0c1e1adc35787170d8e180c2eb8677183e308c2818c0d01ea0bdc0ab4d73984e183c21f80db04f2030c25d83bb1d32302c02781a1209e304c14b8c15205a1d3c30185d70cee307c6b98c22a09f068402782c9025a389471a8e3d001a088a096c009001604b274cc3bf209d35ce1df931f184e12ec263853d181646842818c0d1ae6305c0388279016a100c74c8d89184135ce13c82910526304c60d81f3059235ca74cc19b009e183c06d8e9908da13c45df4d7384461afc6b94e998c1e3a6298fcc27016a10fc2228c2118460eec29e8d88a63b4c5c0e8531b832a065c60582d9183507c60f88283043d3a9e753854aa6330d44700531782864c560998c0aa627131c6114e89887a3a227a6c3c5018e30847fc80e9181e453c5d84f37887e3082344c3010a0206e422a8ff5018e0a643448c1701ce40445d88c1102864c4c6098f4d058e3cdc60c5313a4fe19342d9862ea62330646fe8c10a1af039460780e91842039c60b83e5184a18440a288508d130b6c22a81b91fea013c18081450d1205a486b4c6f897603a41f1844926221b8437286db1b4e04ac09382c9000a03d460d80771d9a06c47fa8c11018a30541498c6f182d4c468248ecd18214c3e006821ea41b1cec39b8e1924194c3607380c4a6170bcc0b48166a613065c13f8728a60f0ddc6be530586e635f27f9ce231fe54c0e13e8281182616ac613530180564bda97fc43f184d4bf60fa82c2a5f730546088c1704de09244be52f986b2306297bc0d500b14bd606d861108dd4bce12482a8a5e30b5460c52ef9bce3042975c3c51b314a3e1678c18a0e70da460e900d87be01a2757c07120e538fe60a8ddf9fd630326d7c413251d2e7e06b8199048113f62258e44847b08f460a8e290dd21c5c30185d705b7140c60f423d88aa06e414c8ff5060203942808c0f032a302c2638f731fda13f416d808904791d9604e8e290dd21c5c3b285d725d6307a3b2c3170c1a01fc13e8f1f087e11142218c211846307c0dc8765000e07cc60a82991f063abc6078bb125de0164110869f058e1a2c71f83428ecb0dcc611860d04fa2e846d7821f0dd238f43b286fb0b96171c15586390be20c4471885111bbe2ec41f18d7d097e12cc5cf4ddf8dd21d942e58ddf0f521c8471e86fb05564034977ce0b0d2e453e0a7805c848318346f8807100de002c60a8c0d1b5e0c0414c8247048137c613e80510efa37c40f681f3048e453c60a4c47864a311a975c19109f6116c77b8ff9181e064c0cc92ea9def113c7fa8c1503e638a46d78e0b04921a5c608911f082630747be8ef7176113ee97684fb18354bb60d2819d25d7308c974c503181913ee61080ab032209f49748c0d0336067c6058c23098e13fc27d8139058e3fbc11086e906f61d042018ebca5d3140c61181a3181649be84a8c18864b000c0058324a31f01cc21d8eb09d47302c7fe8ea2a1ef15442374ee1a1ee303c7708101181a067460d8fcb86a647ec7e550f78326)))) (q (q (q (ReplayFast.packedGroup 6 0xa2c613860518260a2c22b8c269dc33d248644ec79ffa053c60c8c0f05a23f2a75cc1a51dc20b4460d474b8e9614ea74fc1a3033e06946058c0d24de306a730c03d026914de145821f0dd21d0429b474f87c23c52301c01f007a4c5421f86b10046013c7308e9f18260a440fd85af0b72372460a8c2500e20a1c30586b50e521d3c39b86030bae307c22784010932100c975846a9d3f398435881ed003600f41458e9f00e201cc60a8c1f051e07dc2278c11261a03145d880eb181e087c0a18e0b0d2e39e274fc28b009e10fc35881ed007a389471e82230592306460d82932111398600d81a3032a06846118c0f183611547c04e47887e110c6108e9f183d384e0d0804f0d621a5c0048729051233f62db8c12992b068402786b1000600140928e190b6e309c63ac43f051a3892637cc1b034a065c6118c0f01d6306c0d08c0b033a30340808197181e00f41ac81350a7a07a2373c3c50ab21d24611843d0dce4bd45abc60f205230923a4cc1d0ab21d241f285a91762309c016814f0c1e33f23a4c3c50ab2309497a843f184e13fc7ad4725898a18ba344c6b108b6307c64a843b08d1172622b803d052a4c34008807f1d8e309227ec4bb0a7513de14a8e4687d30344119c14f00ad07f61438232825703a4033409f813e005c0958c251b1a005c7638c17208e303c06b8373183e0dac60e8c21192a10ec2ac83c702df11a439c872b212d04ae04f837306d630740958c21085e32541e4889a8257027c0748c74813f11548238c0f078612ec2638c0b013e304c2db85af184e309403f8191025605bc610412b887e04aa0c8c03d04f20a040c8416f984a01fc01e80e907d23b3492b8eab233a486c97d412b832a013c35885590c160f4c906846e813f411c607809f184204ac0fe8c250b52309c145816e83fb04ac04f8c2108aa411c607803d00fe05bc13c827d03234c3460b416f88aa0f0c25d84c7181606540528c1b0d623abc5df8c150d123032095c09f184211541e184bf087e3d6c61340a58592429c950409fa08e303c22a83c3098e302c0ca84bb007a03a404f8c270b5213f46128c1b00fe0b24062812b05361b0460a8dfb1d69027e8238c0f18160654637403d813e2ec401e83c50b91027e01e81fd07aa308201ec09f182607f4610803d087a308c0dc8c1b036e302c16481ad181e06cc07a86b10ab2051477b8eb8807b07f461086b1013e304c0c88725181e029401e8c1b036a06c40dc8c0b181a03d46118555028a12f47308e13024e05bc14586c30e821d24373846909f213dc2f58b050c72479a01ec1fd18421ac40528725181e027c609805103220a2435986d916ae302c0db8c230aaa3bdc01e81d09def02cc05f834706920adc60b4b57813e304c02881fd18421ac405281910512389471e82c9044600340a286fc814b07f461086b1013e304c03780a5181a06bc0d881b31816306c61184bd209d1c960fe8c210d62027c60981911ec2069c0d58bb1181a306c03782891d611ac606a80d90d6107f60fe8bb107c607f45d885c98166019a0fec09f182601440c881fd184a2d5c60d81ab036a06c40dc8725181e302c60680f51846034403783e1214a17246d3877f183212ec7ab9099182e307413e802d1bdd17260fe8c2516ae306c0dc8c230e4a06c40d58c0f01a24294606806f013e304c02881910d3a39e460886b3013e304c05f828304fa17225abc1fd184a027c6098191017e0a245ab8c0b035e06dc0d48c0d1846303c03780d11dee3d7c60b902521721b4c80f50b9813e304c02881910e52429622290298b52309a812c3471e953d7e77b8b57181606a460780d1036e308c0c883491ebe407e2a981d09ebf3bdc5ab8c0b0352303c068809f18260a24735c6d924912d5e77b809f18260b240c88b571cd604ac60681b3097a308a5abc6c11bf6027c60982c9032202fc83190a51d6a034c60885c9982a305c12e8f5e83fb027c60985c901a2303c0d481ab1816306c1648ef703fa1b046fd92a0900f37fc02e45c99dee1722392c1ab036a303c0a18c0a8b93172460f8073203e027c609880718460f6402e86970d361ae48128c1b036a06c46058c0d097a03d492945c9813e304c80f9029078a0f6c77b8c1d00ba00b434b86990d3e1b14392876316ae0a0c2e48c1496af3bdc04f8c1300a206446f7806f181a06bc0d890b88b930eec1ed8c1d078a447c201847916ba4cb40fb921b0b922d5c1c5532d832202fc12282f302c630340ab80f9060a06d4605502986e6027c6098807018202fc6cc8dab265a307401683d100b21a5c7058e29182a40a424c8163252d4cb606080b32105407e06080b30142201c6118441183e407c1e283d12106307280fc0a1203e1a5c77b805c900f027c6098191036e06e40d68c0b100e306a85ccea31835407e70586c50d7202b404f8c131c52087c1108c1503da003480f8c0b0592306c0d581b9181e308c25e877ea03f064405f81af181a091478fc2f302ad201e85c8c0e8ecb035c06986b1981e411c5d8431d8502201a0fec1a9034e302c7068c0c813f027c97886b0813f07f43b2809e83fb16bc61286b10b6e309c605804f063a19342d98c170c1a30646138281208e303c06b8191059e306c317878d0dee3e2c60f867703f91e4e9478c1a813f16dc6138c0b03222ec43c98f1f01a2027c80f8da70d3a) (ReplayFast.packedGroup 6 0x2ac21c810318161e4c079802100ba0f141e184bb024e369c9249323182513ee27d8c21087613fc60f44fb804210e407980ab0206302c34b86b9024e12ec1e18007007a0f8461284bd184613ec60b868908fe152a344c69f0d161a5c70580a10872001c00c803d018a1a2460985b7053a495c6138c1b182a0c7418c815c8d13001c0818c0b007a0b24714860198363fd460a44fb8206302c00c803d1e4a03bc60d8eab0592304a16dc02d0e7a0b6a110c807024d04a63008c0a800f040c605879301e6001c21c8455089e11246118c1f1842068c03986b1097a38d2003c0130442001c610812922162ec2094c4fb182e1d9401082210786040c3c98ffd0252369c34e92492656304a27dc0071842008411083c3003200f427d80ef1d8a13dc98f4007804208841e1810318161e4c358868918461b9c5d886b302523ff41ea8c170d82369c35f8dfb0d3a304c00380568dcf411c81c809e8d67008411083c3020604a46d38ffd07aa1a7437346898d62008411083c3093a12ec0818c0b0f2603cc0d1843d1c6a04b474e422182060f141108da70d3a1a245d886b318261afc60b8ffd0dcf1d9402e46c987c20f6c7fe8c251c3e307227fc103087a308c28184ff020d1afe01e84fb052214e2359c689176208846d3869d0d8237ec1e2879306561acc60b80a109f51a2611086c30e820f1482383e307be303c6108c1d0ab21a243738c1709f6172497f46b3878a1e4c003805886574944003c007044508861e28103181600f435f8c1b0d66027405581a3032a066c6118c0f181a411c0828bb10656304c09482211eb630847fc8c2707c21c5c61241298206302c07984bb1ffa04a2110c4fb182e1e4c01e8f5b0442309c374860f0e823a9a359c103181603cc35946bf8206302c07981a10d670494300d0511ffa2ec227dc1031816013c3c980f3004213ec1488293051e304c60d8c15034201c43598e250d6230843008eb51bf60f8c3608bb11ffa3dba300c3c30976322c35f8eb489f7040c605879301e6006401e80c51d8a4c3406380eb18422ec46078143032a049437e8da700de000c34e8c0d00ae04141eb8ee08657040c60581a30336308c60685010b710576038810318161e4c0798019007a06840ae8c170656304c14886f11d564c340758bb1181e050c27d86fd0a73391c72044fb8522007c745432b8de2040c60582c903e6057460b81a100e2013c3c98019007a1acc3778e25046a180461382950b9203145d880eb181e050c10e415d8206302c0d08071009e1e4c27d8c0d0a72307c3648c1305921acc3898e2506563dfc21d8441068e303c6108c2302ba3cca378c45508ae414a364c4fb181a04142dc453989f630340828e9d09f630340818c0b034201c4027879301e60b243598e250a063ad461186e50a72369c64546b39c7a3ad227dc1031816068407981570206302c0d08071009e1e4c36486cb0d36386435984fb18261bc414f8c27087e308421c810300424c7c6be83c317620f147fe805c8de310e40818c0b01e6008400c803d018a16dc613843f18423fe47a68ec3181e0f0c8438bb089f71b2471e81f30592088a081c1031e92309a081c4fb0206305c1478291182a304c37886e11c511bc60808c0d09f6040c60b829318360a3c60a82f71b6e03cc36381568207040c3788e9d8b72304a378c7651b6e13ec0808c0d00de1e4c3788c23088a3a745d89047181e01443b286b50d1602d48468eaf1822305414c8c1b0f1a183497c8ecc9d3b36dc0808c0d00de1e4c0818eb11b1b36941ec8c248de31d943c980210026007c378843f0886308460f84c71e2a4954982874f078a30745d88c250c1a3df48d0869f0d161d8c1548e9d0b8d1bc602887651b6e13ec0808c0d00de040c3c980130d6a1a2c3788c1b1dee2ec48238c0f0f1a18343078c251b1a308277bcdb702023034037879309f6030c01084c70786381e1e28eb08de31d9406180b50482309483786f09b6f13ec06180b50202303408180190156067c0c9819d1846303c60d8d97208e309c378cbb1007a1c5c77044fb820230340108019007a3bdc6098f57018a3d846138db7183e381c60780ed2652305c378819f1846131c1e183c509f53b866d28c248de3006401e8f57018a381c6078ff91ec2309c9948c170c1e10fc06386f118363bdc6098101181a01bc6f84e079b6e307c7b08c271ebe040460681931dee304c0288101181a01bc3c98019007a3d5c06280c70d661b2c3788c1b01e61e541638f1f068936de7b08c270886006401e8f57018a031c3788c1b1dee304c0288101181a01bc3c980f31dc204bc6db834518460bcc0cf8e0721913b867b08c2708860fc400c803d1eae031406386f118363bdc6098101181a040c3c980f31dc24b9c6114f619eae1812770c05100de067c3ca86b3058e1b2c7704f578202040c22a844f0a1d1bc63788f4982063d6a378c019007a309c37880c70d620314610844b1f651bc66138101181a067418b8ef718260144037879301e6007c7a48c1503e60bdc37882350bae307c7af8f570d653d7e0808021003200f421c8445087e10046118c21221236dc78a46f181e61bc47abc6cb02ad3d2618282449def4bc477b45b98b6616e43174ec3803203a47614ef7803e08aa3c9cef704f2007c1158ef71e92309c14687929e9316dc77bc2791826)) (q (ReplayFast.packedGroup 6 0x4b43708e2d03fa08c460f8c0d184e140c7d9412d856607c46088fc3042a1752057c053184a11241f0812d0206309c01e8eb3182a0a1c2d6922d080607cc15a8293015e306c20a8423183e307422185d706d20fd4396872f1c7a1bcc79f8eb4825b12142d684890bf23e3208ec3e7210502be7a78c18814b4c5c607409d87aa1b92029c0af184e01fc0288bb1007a047460980531d66031460a809d052638a460d8e0b0d2e029402883d9176104760578c2700fe00f47558439052201fc003803d1d8a11541de8c21184604740138da3044e180a08ec05117620a4403f803d1d8a30841eb860b0d621b92052c05d014a3ff2029c28b00fe01445d8803d0186014c7628455089e30846118c1f0c160f5c8c78537033e06940f98c0d18363054180901103de3042029c05100a62ec2057c07f007a0a5476540a7a626302a028c12d184a014461385c9182e02bc0748c210c221d9403f80070b6e304c13e80a70df61bfc71e8741043e07b40f78c11007600941b58373183a307c1e48c76814f014461385c9182e04b461285b7182602bc0748c210c22411c60783ed1816156405340af80a2309c2e48c1708ae04b4612807f208e303c01e80c504f20a7c14d82a11826305460d81f3043e38f437d8edb0f1a304430893211d99027e147811c80a3014404f8c17089e307c2248c21016e04b461283b91b0601a490d842f200a46744e9409f80a2113c60f8073208e303c22a8c23033211246108555025a309430586b1087202dc14087dd077211b4034900480a304b4612807f007a0144609809f182e039c755409f80a2304c97e9047181e027c60d81970692390c610843f025a30943068c210fbe1f74057405180a2308c93b8445025a309403f9047181e00f45cf8c1705264c32028c12d184a01fc0c89047181e00f402880ab032e064c60d8c0d1daa08f2028c12d184a01fc0c89047181e0fe460b87650c1a01443c683ed1836302c120843f18420f8c373405180a204b4612807f000e1bec37b8e3d1f16087c8248c1f03da30441b9803b00490fe60968c2500fe064401e80e71d664c3460a829318360fe416480a518150fe671486e10e56039c1fc83471c521b8471681f30636399c12382b287f31b8c6068503183e110c83983f889fb1afc0b343eda08e303c003878d183637e460c40a7814e411c607819504fa01440968c250c221d9403f83d31d12308c37390d707be0fb421f843b184e307c6cb874918364a1c39f43ed84fa01446c040a784fa04b461280a700160f4c97a90710e7504b681483ed184210fc37e8c1726061ac48238c0f0dd2302c0ca83e50b5e304c27e807100e601bc60a8c1f181a366425d812d209e306c1638e4a89fb0f943748c0b09fa1b9c61144fd87da3084358843f0dd2302c02786fd182e4c0c8238c0f032a1adc3a883e50c1e1554236873d183e13f46cc473d87da308490c900487db0fb40954713800e398237ec0e720dd1ba61f28f0321211b9602c86a10e8243da35fc2f31efd0cae13e8765000e00f434d8e3d00ba0cac7fe82c702651ace97a8b5708dd1a2660581a11d4516b624285290911014e03f8765182e1ac4610803d00a63b1404ecbb10eca305c14a8c270526306c04e80a5800e00f481e8134813b302c7fe8765182e0a44609829318360b241478c151c52382c34b86e51b4e1ac4610809d014a049425d800500b60f141e89099183913ee01e869f0d161a5c026807f018a3aac14f829d182e309c60d87651f160c8418e44f78332409a1a2c3e1184a01fc01e9109223d057607784f681eb047c01e80f5052a3b0208fc07f020716a461240f5981e2ec460b8cfd0206050c05080ab015a001c01e877b20f20b1c60d8e01068a0d1c179811f01ea30340ae854d1cd64c720aec0ab0872152c25d8e730efd047e2808f5a82070a7c1508c1320f2306a04fc29d251e08aa003c4fb1762001c163810318161e4c0ae8c130592306c60c809f013a06540cd811f181e30341a981051fd630540f9821f1c161a5c6c6805c813f040c605800702ba304c60c82c91836027c1638793007a1a242d69089182d16b60818c0b000e30641648c1b09f62ec404f879301e600843b285ad08ae1acc1a98c0f028649246d3812709760f0c1e283251d611ace2d685b10b6a115c3c98765013e13ec5d88eaf182a040c60580070592306c16380210026006400f8feb21ea30341e1806f1c0d16b63c98765013e3abc60a81031816001c1648c1b058e309c1208c250b5a37c4359806f068e377a2d6c5ad0b4a309c01080130032007c3078c2121ea1d3a359c7651be20aac00590710df51a261498299182e305427fc7651d5d057604f8007058e040c605804f003e16dc2d78e5724fe08ac6138c25182e305414e860d0eca306c0d0815d205a0c64345928289f7001c16381031816007c8238c0f032a13fc60d82c9182613ec11583e31d32308227fc4fb0206302c8238c0f032a027c00c803d07720f8c1f290d71842309406286b105420a4c14e8c27182e090460944fb8026019204fc103181613ec5d884ff1836414404f44ff89f62ec40558007058e040c6058021003e0b2460985b704564c7c74c8d7d1841027e27d8bb10872040c6058021003200f404f80c505424c7c6138d7d1e6d027e86b80e9013e308421e8c2289f7040c7fe84fb0142) (ReplayFast.packedGroup 6 0x11ac1548403048e42f208fc05102062ec2057c2c7001a302c0d0800b018e01445d8804d0e52389434b86d31c32047c05781031839047e0068c0b0342002c063805117620134003803d18423fe40778c0f182e356c1a48431181a4c2c61740af801a302c0d080511762002c06380b1000e306416b80af182200ac749811d87ae0702057c1f51fe5029e0068c0b1836068400580c700a22ec4831800d0251027e12e82b2801b002c00680eb181e1c4c26380ef184215640288bb107aa42bc1dd89c480a70f548a7400d982e0034609827d00a22ec400580c7013e0f546108ff900a6303c36c814f2491027e38984c7184601445d88c17001a304c00580c706561b5c39d8053184210f42a886b280a71c4c2638c23182e01445d8800b018e03b4607814f0332154c0e88c19068e0d2460d82d123f50036003803d25e204ca005c00b001a115474f8c22801b01445d880a71ffa027c609800b014e302c0d08c1b007a3fd460a800d00a61a5c7058eb502462122053c00d0e25014e00680af184201445d880530eca040c02e8c1d078a39f2006c0af184201445d88053013e304c3b2803d001a306c7fa8c151c52382c34b8ec71e11003600581a1034a029a005c0af1842047c029809f182609f40288bb10eca001c01e813b182a003460e802d0796040c749869700e6002c7058c1f0446113c1638ff50259003609d8c1500f202bc610811f00a6027c609827d00a22ec43b2804d007a0dac0068e2500e6307c2278ff5018a306c14d8d7325d60c92006c13b182a01e40578c2100a600f408e800d1fea03141e18c1b053635ca006ce3d00a22ec402680530eca047c04f8c1304fa113c60f80730d5e1b1c22a8c23204e1bdc0578c2108ae309c30782ab068e030c09d8c15007a1bc460d83431f420b1c17983010446303400681568277047c029809f182609f427f411d80a22ec4029809f18260f141954103805a0f2c97b40af823e014c04f8c1304fa1d9401e8449015e040c03f80c50536305475780af089200f4081807f018a0a840c840af823a307c6138449007a04ec05781911fea30542eb809f1826047c71486e10e56121420183f6815f047460f80730892047c029809f182609f43b2803d1d5e180408f8053013e304c13e8765000e00f43ca82c7015d064660d8449007a06840d281971816308c60784c70ac2152a09dc11d183e01cc6138449023e014c04f8c1304fa01445d88765007a0f141f0832b1d62309437d8717063a0c8460d411d813e014c613811d1836047c609827d00a22ec43b2813b078a0c949768eb08277027c0298c27023a306c08f8c1304fa01445d887651b3212ec8278c0b098e308c0d2813b184a0f64623413b823a306c6cc811f00a61d9404f8c1304fa12ec8278f0318150476224811f00a22ec4029809f182600f47fa8717182a309408e8e29183a382c0168697079e494208fc13b023e308209dc1911846014c04f8c1304fa1d940288bb102761a2460d843f0876309c60f807b1b2d047e01e811f184e110c60f8e1b0872014c04f8c1304fa1d940288bb102761a2460d8ff5182a4c7c7148d991c161a5c364411f8322308c029809f182609f43b28051176204ec3448c1b023e365a0c8c053013e304c13e876500a22ec409d8689183600f421e8445088230846138c1f0542386a09dc0511762014c04f8c13000e00f40998135058e130c2638c23087a11142208c21184e307c081811f1c360f6414d8c151d6a382c34b92511efa009c89d8c1c813f16bc09d8191053e309c029809f1842183c0288bb1184a0f5c4e5413b8322027c610829d1836001c01e83bb045204ec60581a11d31027e0c88053013e0a7c61381f104f20a7c6138297182a0a7460d81fd078a1d940288bb1000e08c411a86970dee01743c68c19181e3b4c7fe423580e21d940288bb1009a1bac3918729034a06741948c23181a08d4281800f218e307a118c279053e309c14b8c15053a306c0fe805117621d942218445183e308c1f083db184a30747be86970d3e1a2c3c682ab181e0d1c79981691e5a4ba20fec05117621d941e28071009a001c2eb8c1f1b5e307401680590d2e1a7c34581f105521e341558247045e306460783471da6302c0d08729088a308c2b08f33048626a20f8c60d07c2309204fc191052e305414f8c2700a61d940288bb10b5e309430681f118221bb404f85d70df6307c34d8daf1efa30720f8c05303220a7c61385af184a18340288bb1000e07d40f8925f183a0f444e541f183ea014c0288bb1032209e406180bb000e307c27d8f7d183a01241b5802483230644610803d0892031403f81c0832300f42d78c2500fe03140288bb1184a0f5c02986110772272a04fc27b25e5014e60b8053184a027c2d78c12825b306c057c2c92629027e0578c210d62305c01e8c19025a3acc04f843908aa113c22b8c111846307c61381ef00e641241458dfb03e21df2096cc19015e30843588c1700a630940288bb1009a00f460a8071050638a471e8dfb032204b4062843908aa1ad461181f19d723494605412d982a01ec0968c1e8323305403886b100a22ec402682950526309c60d8c6f18e904b62d48c270bae1f6a04fc09f182d02be60b803d00a6309422485af182602bc7598c1503e60f8424485ad0206309c91682b70566496c14982471836))) (q (q (ReplayFast.packedGroup 6 0x36bc7cd444d862a17b43cb403d889a00f2301d0c320ae44a2300cc3b090a15a22e4d2e317ed081629185f507fa0e5421a403183de095401882048b6f361c09945898c6618d458f455b8afe09122aac5f325ad14e62f485fd21f2202229bc7750c2513fe27e84dd117113f627e84e109da2c6a27ec89d09a6227a27dd0d3164d01f603e8c2b185911ae2498c97185214f49138f6d256203f46d78d7f0ad644ec7724441a30615b221cc577228510c614982b501663f8a14ed27f06060c2414e81b106850fe619e8d2687ef0bbc15f43f5808e3aa21f9c2bb0c4d0fb618d867c87cf1de433f43bd832a073a1b0c3150626283a1a9c315061e2822180c301064a274a03ec07d1856328c12a8cae868b0ddc1e1432b802a007c08d4329816a3cd2192d03506020dfc4e343218226043484d431d808e3c82180d0a920690b6e2918436855717f47d642a1879e3b9c71d83e8853f11041f94297808a01040c64291870a4692145c0ff220d0a262ed870f05f10a1e7f891e285073e7c10a80f4848300fc891423d81be08d601f80968463007c009821a844700ec032421f8aee173c8d6421da4f21d7a0fec21303f7044c16141f1857e3edc109812f004906ee84981bb09da13cc5b141ed80f6114480a400d801a3154624824918a107ae33783608377424c0dd8b84838311e40f541bba126139c5b541a1834235643068d328343182c3078d348323069c95b417982f2235446184cf119905e60bc88c5117505e627290d0827722ac45784e5116d04b60d381e2825317e42424125979a2f62091c4912569047e0868fba823b0e6462140f58bee167a078c6290c5636fa057c0f91e0902a61be83f10add029e11782bb064e0c3417c40a585860df491f40a38406162204fc311226501ce08c9139058501c6109811905850156071809480a717e42ad4051887a0694394403d85424062015c86b063e0c9c440400d801a347c1288d02801b09541268cfe801719c40c7400981b23d1a003c007058e01c4609800926361ee2003c03d00e2304c004800726363052003c055183601c4609800d181601445d88053181e050c00580c7000e07ec0398c0d1c1e00ac9884055801603bc61080711826003460580511762014c6078143001202b405480c7051a325461380550d2e384c82f4073a03a3fa4292808880e330640068c0b00a22ec40298c0f0286002c0638071182239e434c86db00120a2460d827d182e0d441598247204501c60048289183609f460b83510506027c60a4053801603ac01ecc1700120a04613827d19f90026006800b018e01445d8800900a600f47fc843d087e01cc6118c2718261a2460c92d1183500f60048051007a002c0788071183e303c0068c0b016a2ec40518c13014a1a5c35c8e0b068a366425d930f0efd01c60068c0b00a2110c2208070814b303c0518c13001a302c0288bb1028600f400580f100a6031c02a80a50d92001460e9099097649246d3877e8147014c00580b525de003460580511762050c00580c71cf21a7c345803d182e014c00580c70b6e16bc6138c250c1a0c743c6834723f6306a01ec053001202ac0068c0b0016031c05a8051176200f407780eb1c8e30846078c27087a01cc0a18c231826306498c90631835014e00482c700a6304c055800d1816002c063805117623ff410e4073887e3902029c5af184a00340288bb100a6305c2db8c270c1a3ff44284071984e03d46114053801602d401e85388013014c6098009183237f4161405380a630440f786df00a630440288bb10056003400580c71ffa0152029c00d00a22ec47fe8009001a302c00580c700a22ec40268ba100a6305c038834700e61a5c34e869f014e1b643458c0f054e0aac0ca8c2f03a217b43948517062a01bc0bc40738016031c0288bb100aa028c0018072814f0d4c60c407180a6305c004807100e6028c34b8e0b001600346058195181e3fe40d18c230336303405880511762001c05380af183a0b6c3088b56815f01241b5802503da087a053c00b001a302c0ca8c0f1ff201441ea8bb08147002c0068c0b032a303c7fc80c700a23c245d840738016031c0288bb1009a38946f78e3d248d01c60068c0b0016031c0288bb100e201bc0518c15181a422c10e405380120034605800b018e01445d880eb181e065410e8c19058e0d44029807100de38fa029c00d1816002c0758c0f032a03bc61080c700a22ec402687290d2e014a004c00b018e00346058c1b034201cc0048c1305921e52004c00900a22ec4053802b182207d400580b50455029e004800d1816306c0d080511762013400580c700e61ca434b8007007a37bc98b8c0f023a3fe2052c051176200b400580c700a22ec4003803d020601547fc80a480e700240068c0b183601cc60982c90f9501ce0dd80099836029c60980af023e30740038071182a07ec0398c1f0016497c6088009058e003460581a1018e01445d88ffd024504760288bb10016031c08e8058824704946ff8e78823f02bc0048003058e003460581a10016031c0288bb1023e305c07780eb1842303c1e58143206e015a08fc0af00de30340398c1f00e2305400482c7001a302c0d0800b00a22ec4003803d023e3fe460781430692049473186c102d21c5427e411f8016031c0288bb10796047c34f86a10d161d042d78c250c22) (ReplayFast.packedGroup 6 0x2c9432083270e1a1c44247470d8f5238d2247c3270c8239240a8870d0a262cc49138b2f166e123c7e9857507e61e8a386c5e90f22358471a41719892382c58585890c721f2c7168b1f14c62c8c49983270bd205c438687110f5238aa386c933255a1c34606851716222c743428b210e7a08bc3e7470d96464b0c2fe8b2082e3298c1938ad91f3236bc0b8870d1c911f2e552920309a6147c553853d0f95382e6248e0a9c5b2c2c7168e468e1b43a43864e2d883e47fa585cb0b1c5a2ac4187893e9c5b2c2c72045878bfa161a585cb0b15620c2c5718f010cfa14f423a4b0b989238fc5858e31064e38b2723cb1f09da228a720ce3f061e24cc27690b29c7f2a9427688829c7717f449d4a4f949e0c3c48646af83ba30f4357867c9c6b3f4c59b4e0b9c1638c475d84ed241538c653184ed10dd382e7058e2da2fe19f47804cf799ee1a52715cfd31641382e3f8833d189217541788d3a96172c2c71584ed1c1538ae446830b11052c2e552830b15b12a5e5378b0b14ad1fc63f88a570fe20c9c54b4c718c6631c2714c4550689389628b8c169c3f01246af4e1394de13845324d438922479269ecd5f0965317649f882b09e624da498c9310a3a145c58a4931926e145449845ab896e0b0c24b84950426083401245a38b56168c95f4c5b816e03040f04c5998ba316c203840518b1316e69e840d18b5317662e8d43081234fa409c1171f2a45e43e0804910252ca659988a309c22ca2589c4e11625383e18c81cb209a1aca705cab106162b8a704cf7122d92abe5578ab09c0f0acc6944d039a060b9a700c25512e537fe0d8917c9bfb0cac1614dfb83be15c26fcc31303860d3a6f8d21505c5377e04882749bb3178c2f48b349baf362c0ff4c5398a6184a285cf670a1537562fc8fdc955f2aac2df8aae9b6f17e404982748b0f1a442f485870c2929b653685bf14dd36be31e8c169b3b072c73b4d8d9c1209ca0bbc1c302ed360e02082c29b03080c08482c28ecf2c943b38b329afb0a944b94d7383fa35ca38fd07f0e3e1e52523cbcd148d35ce7de8fa90472308a6adc1a702fa07826acc3930e0d34d6089918c9a6703ac86d4d25844e47ca68fc0fb0269340e8f5813499ff17d46b44cfd8d0a38aa67bc5330cf9337e31f875884db0af41368f7699b718e428e8c169933046c1614bd797ae051c64c407d976e051c03e4ccb9b8218ac3e04caf86fa3f1a651c093192b17e413b4c8b9bfe1ba263ec199039d07660ec902a98ef0c34187890a98eb0e6c2cc4c6f8ba60e7432d866f0ce23f3a205c40b0c25293652690f498ab461425686ec98a301dc8734c49989247dc85689f6989327fc85589cc8e930ebc1d585f520cd175e2eb8748988f18cc31a8b76987710ec20384691cb6021a617c65102f130b615288e09857149c25c4c279abe12da612d1c12389308e250849f0049308627289e290d70eec344437986f23fc20ddc62d10d505e60dd8178838317e40e04c1f99da23c260ec31f062639da60dc9ff13060a944de4a09887e183c237468981f6394c09a45db8a3e1a0424c86470a7a282426642498ca61e0c3b486890492176a60cc515227d08860a38220982f18c472a445388a6100260ac1650942041a609c4bd0dd1304605980c10911102e20584050bb1303e1808d40981b147428c893295071264266494ba25a146c28c894a94f329e4541887f09a621d2541c4d509da2a2a53cc87314f213845414c0b8926128408d4be39f920cf237ec38d0df92f660778488979b12ec6a78b3109b622a20bbc31302ed291e6a788cd165e13c45c24a27944e2d6c2f98a46944f17c42f78a26978717c45dec5ef12e91a3695a862d0d192ec631985e924990bf611682fc974318cc6ce470986321c225cfc01125392dae18d8b0a96c715dc07a4b578a8a3a0a59dc4ed09ea24ca593cbc3028e31a258dc14517792c2e1a68e590e31283e0978106941315b40d488b6925b01242ca8ef0918b0c7c6eb48c381923d0a3cec4070f3922ee2488fd88f3b10ec3ce48b9878a016245bcc3b03c215b23dcc7b9185122ae28b912a90d7041c84d4807856e09ba3f3cc81027a3282305c60b19b6183467b460b8c22182c66f43e78bfa0f9a3efcab309ca2ad23eec4ed16751f6e3ed88d90bc6236a3edc5e90bc2235a371c6e3161625840e188d08f9712647eb8f731afd1ee6913853d22191e9e945850c8dd7064c37547958bda46ba313c5210c4d00f6076803c854300b415046798c7e19e23c9c2ef17c51dfe2f092aa8efb034c02e477b835a3d023bcc51f224d1dd621f8ebc8ecb17d47d14749880a4c9a39fc3d7260119f6342867c8e7b17e46e5472f84c23752396c0c925211c5e0148cca8dbb1a0436e47158a423e6a11ec18304791c4e24892b08e1f038c964441f8bc6107a37fc5e30f4d103e28b840e8dfb148c902447589fe11d237bc5290fcd1bce6cc909908651bc61ed8f108ddb01146ec46eb81964b82374c19b25311b9e126929a835f01dc0d78d648dcb06c47fa429b85363e4a371c6e3038a072c49646e3a21e225a36fc3190d651b4e97282428d9314d4301442188423d3a360c535064e38c235fc1f718f91ad62978f528c0707243014201844e0802359c2bb0c851ac63ad85730b091abe342852b1fc23eaa344d0010ca519fe31890e48cfb14ac96646279f8e)) (q (ReplayFast.packedGroup 6 0x36fe2fe8678968f47744f749e992b214745a345c39e6a170c6df85bf13d1225646b91b3112936fe6df8e109cc7398c8ec89dc9d13044424a8d769c233ac42e14dcb873216aa15cc1171f2a4a8c10c8dca811314bc08b91f51f2a30ac34281dd1eee3a6c33a80891c21099e13382b89b7f170c1ce8e890422086403f8d5f0b7a0e7425a8dbf0af22c2a79ac8510b860eec799c4e113d53aee84d8e408c4f14f47b686271d761002796cfc71f9a124c3bc8ed5071e1002592cb2513c521f654084ed10f93c9610c821e886f148c2fc8437085a024404683fb160e4b6a43bc87709ca13cc4394ef39de6254428c89469de7146c28e8b3e9d873b0c7794f1f91e614744e94f11950e138443c4f09929e134c4ac4f0596ea134c5c44ef7a59e0312458c8330a3a22c2779cb410a3a254a72acb0b05852cf61cf804509712b261818ac9068529ee178905482c30c0c182823702c203124a2c945167921de43b84ed14f52cf659e894e94233954508892a9de305948a84c998046008400b821b19313b8688f850694e734d4160490f921e145c28e8a729db721cc28d88248a9f19ac2a74c199832274428b88ea928b146c28c89449d8301140124231857e08c41604ca589da2532118c2311949244e1988302921f243c28a89129d332e644b049cf939e146c74c48fd9d8223f44ee4ecd8a7a110274ec5770f5d372e1088d5e874f0e9c1cb8024892f14bc08b90f31f2a12cc24b8d768b87170c6e58edb0b860cfc3288a4f1b9601fc74e84e11d9a270a76dc33f0ca2293c2bb87af148d2c5e28e8b169dab39347e04ed3938613844214ecb89e6210a2e2c5f91e5d170e76585c50b86372c03f84dd13ee27ac766c5770c96124438988bb072e2932765c5c509ea13bc4694ec78a8a1102762c0fd1f91284618a8a108cf718e433d4dcb9b9627046e585c513c5372e27484ed10852cd62fa8dca943b0c7c7e94a1b94362cd42f38a1c9d37461c74d8f76943717842f68a1a9d87146c28c89489d83146c28988f091c30c3c18688e09d7b426c2dd4e9f9d3e210a75dcc5b0ad53ae61ca85989d6b461408d418f808201140c74e7986220c2c4b74e5b8bea396a3cfc5150f3e19e25b7c5f71f192c4688f8f6c90cf236c2f3886695372a6c5b7851516812a6e28991aa867f0cfc588859b8aee13f63268e40867f13f45888a9b0cde19cc75885bd0aee01fc2cd91d11cf2112419f44fd89fa3ac61dd8ea289fb2c442de906700fe15dc8e88eaf0b8a13f2757c9e309a627aa755c3631fbe15b2753c7690efd3a8e75189db09c2211a751c4d309da212274fc4ed09ea270274ed1891085273e4e7851d11d93a6628c88ea9d27419c339866f233a0f6c2b84e8b8bee4602610cc2113e53a2603f85bd0b3a0b0c72cc5791cb13a0e05a8f849c8b03ac15a4c2f93e6144c4f14a9b96222a6c2de8577077619341dc8c2f1c8a16ea617ca9b162230bc1ce85bd0aee167403f8227043238ea617ca9b077630ba722c64d1cfe39146814a9b9a9e2c442bb921c8b3715dc326859b233a17d454d82c29cf319341a24e738aee0e9c71d4e7196163eea735cb0b096d2d5e2488b568b43168491880471f75392672485130a2a273a724ce4913b9398e27291cc9cc306c47794e5b80fe16f42d083951f4939662bd8b0a9caf02dc06081e696cb04d417148bd917a4b1c5b24e5586220c4c482410f871e043a729c5ef1ffd2cf628e8b3c88a3427c2288e4d892614843d3c7a701fa1432709ce1305c93926289851913a1391e0599194923b0c4c48e4e41892618ba71fc039096d38ee6af8fee9c6b0c4c96f42998532156a716c33706720312715c2e105ca0cdc7a24e1385a239c409a4e0b8c5a15f458584b29bf7137427a8848961704645854df19be20c12606d03b08012e0e69a818e96674abc2594b2f88920d12588cb110ca20eec6244b2589da2142591c9f309e62142590cd651bf60312588cb110b7e2c7e4f584e110a12c7617483b29197232c5c184e111a5232e27984d911952c463288c4913d30eec4f44b0b82220092558c51f0ae215b42a08d64917b138426988bc93d327a4270884c955f308c1434aad93de13cc4264aab866a0312553c90d0a3a2982552c3131609293e6248a4e85170a2c8a1449b89364792527ca4f13952a5e3c08d610f061da41558a6d9fce3f4a531c0fd0235293e0b889c70e321e046b087830ed218e45278303062e3f4c4e44a4f845a0aac4e4493da48a1cf209fc6390a560774342893d0e7a0a8c09f845b0ae124f618b8cf692732c1c181493382be41b46b981b91f911106248852708811f3e1be88ba8883110461447cb8a3e3e323dcc31522651c3629485708df312647eb8f711afd1a3e04985310315190e09082bb064e1a3c32142fb864e358437c82fb1ba51a3e38187cb0d1d0bee29982fa82e305c44e6448f918a1c2429987b882e33124386899d091e05c419387190d2a1e0c3e5c5330e160bee17d87b982a2427a386c70d091e05c453487cb10de384c2798a670a4e1a143dc47cb921a29b43f88a5710de070c54b46d18d0e35d2247c70d091e1f2c187893d1272444c71d86d08f9705c4247863d15562abc44184f309c22aa455388bb06fa35bc556473d8d0a3932386d26902e1123e0b88a4f0a5e045c4378faf1c2505c62c48b0b02e22ccc59c8a6f1562) (ReplayFast.packedGroup 6 0xd8608e863d0b8618c41b087db10ae1ad441486530f062254248812310b636bc28887d9096211ac3e7854f25be22ba42dc5e70bca216a44ac63d0b86194c3c188290c621ddc80092df115a1b3c34692b507463a2462148938bc2219a42bc4970fb520a6189831110451f6e1b087da8d6b21041b0c11d0b8613d4279836110520c6435a8857111f11ac45d4857823a138427a88290b8618f4329878b0e42194442b8a1723ea24d40e1907f1659215e3bb8360905f19448fa46b58c7a170c32987830c6220bc0918a1f0d6a28645548b150622090c96f89368d6b0e743ec86b50a2236bc1898311120520be3bb8d4e90530d8427a84e11d3a2b6c3bbc39d1f8d0d8627a865123ea1ddc1b08627149d0d8632891f50c7a170c1b086530f161c84270811d1ffe28dc4ac81c320fe2e223bbc65123ea18f42e183610ca61e2c39084f309ea138408e88290eee28647f08c5c8eef170c7918943105e284489e8776905f18f432987831ade0df47a98511013e36bc1898902905328d46a788290bce243c7e3436189e613d4270811d0c7a170c32886310ca61e0c3ad836123ea20bc45d837d10120eec56f482f95ce2b6a1b0cadd15fe3c8c6e88ae906c24b7c494482b911e1394449411d8ca229ec31e85c30ca61e046b0811d1ffe22523e7c83109de20aa127c83109b220ba08ec11d0ca229ea08ec5c30f9e18f4329878b0e4204742768ff91f46170c328824f129d1f3e08e865110ae0eec579411d8ca229ec27a8a4f0c7a170c3e786530f161c847d1863d023a13847fc89270c4f22ec791838f0c4d249e2e1865112b2093e2f1824e8f9f13d427087cf05063a7456d47cf89ea293c2e1863d1ff2138408e87cf0ca61e0c3ad863112564b7c49388bb1e460df44048aea924f138431e8b010bc6249a495c6690776249e2e18651049e2c023e7c9270f9e24aa08ec4f309da3fe408e8af509da13cc4a683130386170c18f8f98823b13cc27a84e11ff218f42e1863116120c643298783023a08543468283162a38d449b411d8c7a194c3c58721023a3e8c49b411d8c7a3ac408e8f23224a36bc288913d22963d4a08ec6530f161c843c18631158a255c5bf92df0bc615d46b88b45040617e408e82391bb93ac63288669049e3ac2584c4f309ea138431e85c315fe2b741418ffd16110a0e10a839d05053ff67918ae90bca3ff2456c8ad09ba226a800c82f09ba20aa7fcc65114f63fe43edc63d0b86194c3c08d610fb6225431e8ffc9ff3194453d863d1ff2170c27686530f02358432891f51ffe28745ba4fff8b8618f42f18ffd8aea35c41018dfe849f15d41278d709ff3210432891f509da26c27f5c5e50cfd0c6631e86530f021c0418582bb06320b340a28f988f9f1f3c6b748d986fa23627f1c04521413f860e187cc9fbf088c40b82c29a6708443e3492586d62492460cca31a6636da41bc8c1154a20da6ffc6510f8d2206270888091b312347ec4895912a23625f1c15b1bfe2f8a7eecde924fe0c0a5eacbd5241e014a7e7cb3f0a2a2db2738cc410bee39c27c4c3291f113f2e101837d0bb93f0e8368ac29f4b0c4c18888fe9ce346dc8e94ae7924e282c96f8fcd15cd0a0e3f680710505383e62085f72466431473848339066445486c8b08953b032454e416180320582527c651149d35ce1858e0e85ff0bfc6b94dd78a62375a504c0db14111b9e06486e69d8f3ae47d242b99ac60ae25abcb571d8d125e6b184969a4b15fc69240f18ba603c23bdc0ed0ef53ae62bc8eb8988f18c46234fb38bd249ca79dcb07251937be31987969a9301346f742918bde0a4204ec0d501392b662f090fa953b00cc79d432588060c9254cc0d7261100260cc800894bf17a49334a0da2ea4972207c5f3081d0a0e620828292bf45d496d492594be0afa491d2711c1117766db85dd0add20ce49588330396257a48ec315145d22066a4891d1249215e42b84ed09d2223242bc88f09ea2b62413c88106260c2c41348299246282c2708829062a215a1b0c3611251282e5068315124d2206414830f110124966a48a9c92470c44189882309c22402443ca0b062a2492442c88509a613b44434885910a138455d491992322a6418789229f5718ac1a24fa989ea1374464491986260c2c48c4fa3838644a2726c8b30a3a20d2228ce4d080203047ea84509f3708f41b34f8b8c7219447578a79210a28745794a2180e228827c0c62f1c4612b49204f7f9e923f627bec49118521c4c08891e49edf2dc416081111a853d9e27484f511813d8681f849923c93d7e5b6851712a13d5e10182bd229a162a7a6c5fd0dfd2a3653e851315191dde6d78a8c8c2b17f43bb87a3243e185274ccb67024222fa3cac5fd0f292a1e60b863b0c7a45ac2798874921f170c1be8399150e243c89e863d1ade2e665cc8e990a3a2d427a4c39f071e2c2c6af87c09e8f170c33f4a878c621e5c60b875d0c3a18ec31e8585150d3d162588f450971047629683991bc6047491c8f45892a2c2a7a1c8ed062a25da470c8e111ca0c544b74f4183ba14ac7bb80fd03152bee4a9831315f5384627689e2944b252418a8a249543257c18a8a3a945b28b418a894e923f384448f831315413cfe0c0826e9e6f0bc43e382c1041a3cda57bcb0109a62bda79bc32105153cd6419831510c53ac64af831316113846185830f1255))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21540f58873086621f41d380491abe0af425c489b914e226c23288a0874f21540f5887305de0ba43f683a70b2d21f60f582ef08c112e617787c1072510ce0f5885510e610cc43884b890f314743dc4871892a395225cc1eb05de21547ec839288c70464931443383d60bbc42a82bd0972147c1c941eb858a07aa16fd21505bd0cd621988d308c622ba0f5c2bf03d6215449b8335116a21c40f5885510fa24dc29391e11f1a108c43c4597949e273219ac93710aa21f429383350b2e3e3219ac1eb24f60cd245acb7100d521f6436839290e3084442ec39710ad07ae0f582be88c337ec43e439390e2291a0f5cd99042608540f583930bf23aa2219c46108ce22d21c9c8551fb621541608213041a08547548269895e0e4c8208b0a83d709a4109820d10aa10cc337867303d60d9c0d5885d058204447ec862b112522261e4817090033514400485d842608340f180b124c510ce42a8fdb04d2084c106885508660b0442e80751abe12c438386711f35217610a885d0baa3124109820d040624ac13980791abe12c47198317119a0f24444443390aa1204296923924c509a642a8e2f126e4a4c16082690426085425784331d5124de7e3885490e3353c438492b8a5a10d2494c147195522a652788a8924f351c6a0840d18bd24460238eb4921f011c64c83ae921b011c1d7490384c20c22480c0451b3618bc37685790435094667d8c4b04a2342247fcb2b17162dec2688b3690cb236c2f68864919b31644ea48c7a3b60eba452c021002e046a44bc0b5017e078a19ac64d05c20cd43268e12912b3a340f1489386ee368c1a248899396270c66f89c683a303440e8487d90a6137c4f648799f62115473e48758a4e17542c98f8c90e70ba45b887d287a303bc7b243c987a221cc1eb83c917f121ce5fe83cb1a8114de2fe853690e321c427884d7119921c646a84df17090b1640b8223058921b6177885d8d061eaa42dc57d0afe215e58582c090ab13ec342847505de1eaa41bc999024227b2417c2bf058220ae0228d8e905316cc17247cd873a173c79290eb233a19cc15e87cc886336b487e43d19a8e2fec1e88d3e86c70d9c2188362904b13d426e88c690471d6c3b48809237e46e20e3c493038e0db428643879f1e3eb41b48443070d1f6e41584f309da2bd204ec43d01391f66500851314051f3e7af85130a3625823e6c211184d1efe7e785190a262d423dec07900ea41123a1c75b0e86161431184aa8f7701e403a82748ecb15d46b78fcb20d11b8e29087d88d6b0c4c1888fa509a62402313d22b17c60092304c5151565153e75c8d771d8d107e6158f4906c3083416143198bea419495341c7892645cc84f411d823a071c43d84e109ea2a241dd8a6a838f04742e1863d0632225c32987810f16358439081c7117e0d8441a83130a3644142a791bc86c3047418c81c7117e139431e85c3112e194c3c587210f0235843dd87bd02d20c7c88290c3088a0d848de8f9901ae0a040cc8e0486c30c6408e87bf06c2225c328831110ca07f479b41c786c212ec31e811d0b860c6444b86530f161c843c08d610f761ef432891f5106a0c4c20f854d2252441486191bd037e071c22282810e99153e46d86090cfd107e44b88350c7a170c329878b0e421b8c89443618c7a04742e18319112e194c3c290851f5222941b0883506263f3420f877711ad107e45985ef1c9a37ba1b0c11d105e421218cc31906c213d408e863d0b86107c329878b0e420eec7d1893a883f04741dd8ae086330d8427984ed023a170c4178af916da0c648f88ac086c313b4270811d0c7a170c3288b0316ce194c3c5872123ea3e8c4ad411d8b8604741b0886d0a9e107c43c8627104a3b6c18986b48c4f21cc274886f10ee194453c86270eca1ad635a867e8ecb146443892270a7a11e43b2817f0ad5189e436831114f6215220fc361023a153c439886d0b86189c4128313083d189e1b0811d0a9e21cc43685c30c7215d42f18d6f0ca6107c6b8837d070a1e0c188820310e21da42ee88548a9f04741b0886d0b86153c313812310e2179441788250626336a313c54f023a0d8443a84dd0eee21ba2a7c11d06c2170c43c846b8c7232bc6b74361823a194427a836114f20eec71843618a9e13cc27a84e1023a170c23586270f9a048c1b085270fb224345538a6106263faa3e6c4f509c21ddc532462794b6295c52e85270fb111ae2a784f309ea138408e85c30c4e1f3423588bb06fa1f3c2538a688f9f22ec1be86311e4618e43298d6f0f06245471a8a748f9b13d4270891114ca1f3428e8fcd14e11f361898f110bc619fa313ca5b14ae189c52e454f89da20bc2a746b58bc221f22a7c11d131911ae54283618776299a08ec5c30c7a04741b0846b0d6a153c32987830f0235843e685e7143a20da3e6c63d0b86194c3c18829104621744498b048d6b11ac1b0811d0c7a170c2a786530f061c2c35a87cd0f9e41d48f8883e8f9f0eec42c47cd8c7a170c32987830e161944515824320ea22222a7c84108d7170c08e83610a9e11ac31e86530f161c8427687cf0b8618f4329878b0e421e046b0831f0f9a3f4c0e189528f9f13b47d188fe8a9f170c235811d06c213b431e86530f02358427983190a9e1ad48f8833d063e3f4c7e146b586c2170c31e86530f0235847c5454f84862af2235c4ed1362) (ReplayFast.packedGroup 6 0x24fa1c6cf711f9206d418241c181260e340e049599f262b2212dc51d0102096a4a6c94d029e05145e7494d97b6051c64e490f91962d1c2df8a8692030e3c58548df9d5e2df246ec4550ad5231e42a88dd0bfa237a3f3c8711ab22c2a210c421107104f63f3813d178d22fe6008cef0292324a454c8a5121922267a98392910f11fc2b848738232150a42ece5721f920de88b84349003030c888456d8ada20045ce46b58d6a0c44414c313121520062f485ef16c10e0696c827086ff0e041bf8b768e4b296418d831f14a10dfe1bf838316b50e061c0838316851c1e7d288868d9f0c54188892e8b5b07140e18b0c8adb17ac2f48b5a8a87357c7bf4441828a32e2210c8d50392226220dc6810cbd1066319911887a32d4c2728b40866305640f542e58ce20d7c0c541eb86620c120b8d29704dd01ae7ef806b02e21abc0f54269857e0834539423194be22fa0f5c23102e207ac20d8f00846301ac0b883b280d701ac342817103d608c43af9261043a09a43278d6b042a11f451088ba84d307ac118864f043a498413485770f5e3ad2134c2310ebe07ac327817100d609a493d82e484d307ac3af864f043a20bc24888bb103a366c2c8821a846301ac342817103d643041e882311ad608542ea8c49119a09a2118c171058205c40358685116a0f440f580450462084420c811b01fa489a20cc85d117508c610d823103f21244392844084d30ea4607406b82e207ac20d806b03d6087493081710a8601ac3af8421041a10642fc81eb24c212441348706884307ac035821d24c21d7c20c81710c9e108411885771d69108624881111b362404367821a86a731dc1a9892080d73c0420c817103d614b42b68b71084201aa2b6c85b0f5d10862fc9040883305c40f5841b03d605c424084190ebe498410e84210a87193c23eceb5105e20a2210c64f06ee124440e81110dda15dc03c807b00fe2e7c2ea8f5b126e200220cc17103d6106420dc6831dd110667808171058205c40f58481023204447b78d431d3a2e7c2ea888887a305c415f431986320f3c1ea8d2e86332fcc1e38bf082e30c640b883d103d61a140ee8531143d0f460b882ef03d6374478043559d3e273218cc17105de07ac6e8831923da3c0218cc1eb02e221cc24081dd0a561a142b6844b097e12140718f771e82044c8f2417186aa0bbc1e881710842106418c8dc314310c661aa83d102e210841ad835905de1c3418c817107a207ac20d82bd00924184463441b86aa0d641ad83d102e21084386887303d611f40f582ef142e0f4220cc41b083111f6023890f0fda350a210c423084105c61e8835506b62cd41e8835506b60bbc0b88d6b063317e47978f0082e30f4418c835506a20bbc17481eb0b5a38bc23e8937085e05c41828f710a8516b6161835505d216b47478e028b5b0d548a9831907a20d4417782e903d611f449b842f02e20c142a1c5030c962a0a23ec35507a211241ad81eb08fa19d420a8f6d17b111f6224835501de16b21e8c87303d60f4423e854307a207ac1618e9d1b79150e1e8831910e607ac8ce847d843208444ea43d183d611f415e83d1075201244b0447d858621cc1e883a91e160dac58543d186320d541ad835905de0ba41e88937086231244548a4f106e2cc449f81c519e910c628f857087a3406c1aa431990e607ac4ac82c30a8621cc17781eb1d3a37f418c854303d60bbc1aa835b1d3a36f41ac90651eb219cc1e885711e010dc63258db286ab0dc423e82bd05de07ac50e82ef06aa0d744a6837108fa0af417481eb20c2165c2188d691ad6291c49b8049118d291e20a8f6c886336b4218893700923c841b58daa943b3ee450cccff1e011f9e52b87e686ab0bbc1aa83650d0a0dc423e82bd14310d561b881eb06aa291c50e4a578292050c6364a478a52287e29e856c943b11f41b882bd05de28660f58a17a0c23c0249bc93707b20f341e98c02929b11f42a18211043207ac43989d486e325341b84a01879e2eca1b8c2ef06e23c024eac57709dd0dc623e81eb09220af43258e9d06e125867548fb492b3150c10c82110b1e13ba2a1c2ef0ba90dc625a862f00920dc2277cd1d0936009223ec4ef08fa33fc4ac447d858613bc177868512b235ac6b482e903d6258423e8ee5093214f46bf447d8a5231242ea868506ca15b42b885450a8611f421485971fea00341d2496190e607ac3f687131a852566277894d962207aa49bc937079e0f1c6044937980a0f546aa48cd8e263aa445d4859801a0f645db43a590b228cc275886886330c641ca83a5004a15dc68e457b80420eba277c57b058510ce219885309de212a42accf1180a050c660457b85de3c0408c87ed03d6124443991e4886713d427889f483d707ac21982ef0d5e0b0408b84fa886707ac466857b086621540f582bd072607743428fe51d3515ee0f58f9508e910ce42a81eb0af610cc1d48b9f1e16045c7ca8e1f0965233635783928af7125c23a4579858615ec2bc8d348a6b14d44e2487d8892122242ac1eb22f611d241bcb391632119459844338a5e14c41d4413d827a2f4a1d3c83710a507ae219893710fa21540f582e9074e0bbc2cb90c507462334469c5c31399233650d8874886724dc43e81eb05de215421988af939a210c27989c490eb26fc4b989cd11d2147425cc3150cfd10ce1778874874f)) (q (ReplayFast.packedGroup 6 0x8e41db8b0a8bb31c6431c824118422a5c285d1cb13e10fc65ca84e516f10906342806b04823cb407a8b5908321a1438c87830ed2147c58890850aea457c8b385fd0bb2075c29983f10a15106638c87830eb618c476186f90832485c56992d5158510664b492d512a50906342824f05861ee4293824108311ee638c86390f722a5c58890848f732c447574735821a0b0a37cc949249a2ada346cc532371102e2fe840a8823170c3af841101ea2ab22aac5330df1104620880f513a51046342824f01ea194420784110a4e02241618241083215544d29217122a43344b2455592ce485c568441980d60b0c08c82bf16e221cc011823912be0d44137441181ea2c4445e440f81ea2d6212bc419182d093e3af85c304ae01ac2078f950776104431887190f0615542f8868d25ae093a346c9d110f223c22aac06b0776217a208c63901ea18c4329878308221a3477d855511e51a3689e8b4f15421a32208ca3b10c6136c51b440f84ae104472480f500d6103c432830d0f72090c50e441184ae392407a897d081e0c3418a89a5048623ca12bc0f5142601ac07a89430fd221943dc8257027e275a12bc0f50f721c643c1875b1286104412b88750b15104628c886684af03d43dc87190f061cd44a1840f04ae104443ac38510cf04fc4f144118822116c8f647b98e321e0c4e7840f0f723d0c27688208fd303d44be87e9116a03d44338a7d10ea28b44a2867e90cf1fa445a80f510ce21fc4ea887599ee0c9c43a487f916a1fa443380f50cfe0c3443ac06b19ee47b433e813f062e112c23f8ad10e7a0cc479d486781ea251433f84ed1e6921961dd8a28889b23ac22689748fd303d44a147a7960e1fa23cec0b706891cce0678c3a8e2b14840b281c68d1b17cc33f45cf818637922cec22705cd143e61e8d6523d90b7e32782de86db3b547e08fc706da1142146c28d009a03540cb879c8743152c20087148703400427a84e112690d4e45684f516250a0e2e78e92843f4b4c46141b38366031207ac21f18820914738857901ea0a0c1ee806a8507087c62082450af203d47388f95023a46dc14185cf0c9a3d52141d1b71882047c2988093194636dc460818b051e3d2c52d8286848b087c5b1821f0bee170c1a9806b050641541d0839b07220b0c08d8a6301fe0914182831706a209dc7c280b708021a54299850e848b087c1a9806b050637f42fb83a107360e0491e8e8304890d4e10f85c30586011c1a982bf1bfe1a3408d8a630b3a03ec18283170ca21a5475b85331b2a42142fe88de8d1b310450584ad22a916760238a63242624421a9c5770ca2087c16192b90b9e0d4c346886686a70b0c53d8dbd0c9a295a10fc21f1f2a170c1a98b710af21e9c2ce85cf00d61cca3f4cf3b0e791e9e10f83531f2a170c3d3821f058604345b88dff00d60cc43f482430a561a140ee91ed142e11fc23b823b847624e23d3c75f0e650d4e10f83530ebe3e542e187338f4e1ccc276883b10a2213c8cf88408e6727844f189b1233e25da1a9c21f1f2a19442e1811d00d60eec53c88df210a4334442421f8aee087c32683530e66087c1a985770ca2487423a47cd9ece272a3d3c86509da42d21a9c59b043f0d4c6ff87a71bfa01ac1619151043e298a3d3c2bf0f4e19443e387cd00d50d4e3288353023a21865ae806a8f4f22d408e440f8c721c6460b8783081e44cc5de435386a6118408e47339e4a3ad41614461877601aa207c97d0be6274a1a9c353081e0d4c430440f93da279426a885286a70b0c23088e11356289c1a987a707e221d450985570e66103c52747339072226448b440f90fe0bec39987910c662e4c5ad840f173921fe545887f09b62a4a43ac33d05e20acc43a48e1858611843e38a131286238460c890e94271a14509446188c2297a43acc1b14aa349a230c5cf0b7a288c230887494bf4674433c39708a1218651186390b86273c4304379821a083469a8ff306f215ba432c8670bc2219252ecf4b14b714140294a31947e144c5184a5992f6144c4bb4a5180f201fc03a8a5094af17d42bb89110b3d201e03c8075016202ec4034887910e205a528c00d24b1293e42f9176948f03042004a15942a214c4f684db13e911964288465108922ae18988aa946b0a5c8cb4a2196d2048454045ab9ac6045c2d5839f071e099e1b08024808301041334a1f96da119459f470986161c2250ec9a109ca268a416c82d09e63292349c63d05761a4a50cc5cf2575240664b8fc712023f024abc97f13e24b5c47a424f849e13cc4ab4359855a0d6450bcd650ae1215e15f820d10ad255e270895690c3238460b485f90c213cc26c885e90c321842708a34942b47744f384e11095284e2fd8bb4910f397c443805e91a32e0427088d0925f04646a146f98a4a1be244dc89b125e0c3c55147679736178c86f4617854644821bfc37f0ecd05ae0b58617000d090611e82410ae1226e189830b12410cd619a889a94170e5c58546018c02030445b4707807e046a16fc2df06091ad632888251651118e0888119004a388c231442d8ca21c1c35a84d31415106630e841880ab0154216482388b6208a3d3c4930a42045c3d349d594fa146453a49638a262b324aec51915792266321895c9053285454f45ad8b5a22640e589628d9f1b3c50986cf1051226644c85ad125d25865718a6f183a) (ReplayFast.packedGroup 6 0xaf47bb809900820b3209dc271034a49a42c089430276308412b850a84e319440d283871db201ac207817904e24b941ae835f19461fac106821300f20d445394271812614c40358fe5031601dc13883b504d1103e2988d63022e372a1c3c1a500d60e1c34281dd0ded0e1e38c8781034a01ac7e881a504863584328887702f2287419385551ba50bee2fe8fd30a6e208c3d142cd9bd6458a0aece7f02ba3a5c02942718bf214c47a782bd194504ee32887dd0275095e38c87890d221e0c3b4863924c9093e73790950311069608e85c3049e069431c82571ade0b3438c87830eb641a401a82030ed217e429684a300d60f142018387045a0afc7a78270859b093c0d282570e321e242fc85871ad2308212bc1a5049e01ac76c82cd0a160e645b8806b0bf2095c5b8806b08e611ec5838be11ded0b3612781a511ea3b64166806b0e321e042078f2305f62b3c44584db158d0bee18782fa881f1f3c38c8783134e2ec44fd42cd9db22a3c279887a84af1bf421b41a58e3218e412784030b02290c12b806b078a0b342078981152e459c38c87890d2217f4309843d0c721e046b08fd3034a470c13f80db0f061da47c88d6f0c6610647d985170e6249343f286b6883318e46b787190f121a443c187690bfa459c8e186131f66036c21e87231ddd103e4bf82cd80d6095c2c08a430e321e0c3ad824f062a2c14207857520d20b347e689e2881f095c2c08a4300d6093c7e687190f060c5458289e0859b18e4166425784ae1c6447a8639152e23da166c5fd0491095e38c87830e16239412b88f5014e238a12bc90711f64334484424f8b020b3424d817b0406095c3348581081e084c10682cd049e18e46b885730aea200c5a884ef09b22d2212bc58102f6080c127844d0832095a226c58116b1103e2c082cd09361604166824f081d10660bd820321c22e62207c8eb183225d45e184b8859b170c0bd82cd040617bc1278639211e15cc2ba88f5242e103c106821316e213bc20c440f959e13cc44542cd82f6093c10185ef0c6218e438c908f0f0615d44ab424f849e126c08e806b02f60b341068901049e05ec1018b590c7235c42ba8b3f09da22ca166ca13049e18c438c8785059a19ac2268a24859b05ec1018943139e095a127c11d0b86093c31e806b0bde05ec101908f0ca615cc31285750f061d6c2c5837d070a103c12b846b041a2404109820d0f021c0431e895110220c3c56084ef0f96098c18183171d320b32235d0bb123a2542207d0bb1de5093e035817b0406093c1068213081d0d460108350881f17bc31c8719211e1e0c2ba875b0fea162c2a1838514fd093e2fd87ca82f703d412789d3081e04fc07a824f02f6247c5088b710586047424b831308d63c2224bc11d05862dc457b846b8fda01c46058286881f03d41278f1f027e047419f840f0cfd05ee0bd846b01ea093c09f84970b860b0c3f6867f123e2dc44974497911e44f2235c24f01ea25140bd85c308d619fc18988f282f7170c235824f01ea19a42ef86670bca250c4b2871905861e0c3c588d702121b3439081c31bf2185c0bd446b827e03d44db824f849e143c09f8497067e246423583130e3218e42d1446b8c72179c38c424f892e143c1278669195e141a127c50f049e125c2a2846b16e20b0c08c87ed0bb111ae287846b027e2204413454588d6194409f8af288d7143c24b833f0c3e0c4c2a2846b11e91516287861f049f0c4c24b82c302120cfc09f85450d26093c31c8719152e2bea349c95109da20d230fc497067e04fc30f846b1371187e588813f0fb5093e1c2824f0c3e35ba2a2c82709da246a255c3850955143e2a2850f058604643f68b710bb2125a2f3caed152e2bba2d1c5a3128d17663268eba8a1f143c47584970a1e04fc19f89af133e2dac0e188448a8b125c20785448b472a5c4a44545867e273c33f450f8a8a306428745458a8a125c19f87190f061d6c2f785a30b0a15cc27e45a386fa42ea2a2c545092d143e28784968a8b273c287c5ef067e19fa283c33f0e3219343c186b11c81126e2df89d6892f04fc08e43d18bde17a41e841c78a42071a100c57f0401104610a8e70881712546ac40f181e231ba124c5e704910e8632685a286b718fc36043598bc2457a1a8c01d09350bd65b88932852315fc705428b892e204a127c519052109067258c34827f170c20880f504823e54145813f049e1c643c1875b101215d45ac87811ac21e2434887690c72392433f8c2105563f4c20582f5133d093e2088241027e3e54285413f851601ac7ca80f516b21c643c1875b0ebe093c34281dd027e20248af90b106a20d6496a84e116950d665618a8114420c9c3494351987a47b467b867d08ee0c5c2a2893c827f3e5407a8b59027d0a2e7ca824f057e0b0c0fe835906a208e45b8865106420a2c0bc435185860afc181830906a23cfa1acc33116e201ac29586850a1e0d64197873c827f04fc5bc84ed11b5090607a841104820d6c1b683a08833234426c84f311910e865ac87190f0235843c486910f061da43ad86390832250433f83a10aea20247e982ab08160bd43ef43a192821c643c18651105a2ec456784e515810d6e12784110bb20e8415f835b06a20c0c12f8bb48743093c20885d904820b0c230806b0926148437c826f122608d405b8e4707420dcc28346f996e2))) (q (q (ReplayFast.packedGroup 6 0xbe438887a90ede0a222aac64522c914062fa8f9f1d0a48aa276cdd123aa01d41d944418c8a13b21f6d24f07d90d9610a80f485ab0bac03a427d8c9a39cc7aa42238b86437210bc5e10b86470a107c0750cb907be315859c838b085c107802481af26b430188e880cb01ac178400b937a0c6c4d540078d7a07bc00581c506ca019416387b90f9e0b543c9827d20ee1b8471e86a50df6035c0a5800680cb01941f2822286cb01941f2881681af035c12a86ad03860a9a032ce430882002c03281bd06ca35440a2833f197a1a242638ced0ad627d2220c1c50016019422087cb0a02205a220c611067e27fa1c3ce230dd907160e28e4f1b6a0b0a1b2c14b192107160058065037a15540a58c8d102e387434480e91a5615641f284c71a5a15ac19f89f480171104005927d0aaa07bc032800b057a0bc40e28f95037a11041b286bd0cde09dc93e86850c4e30c412a8a2a838b06f40f7806505e211041b2866f0d7a002c15e827724fa1a143138c310aaa09541c381a5048a24140e28a3a8aab051465a400b8d7a06f43dc8f71187204dc0f7806505e211041b2800b0d0a01ac1f184c7183d11060f7806505e201ac72787b9077604da0f7c14b028a323c65c886b102d019603284410296323c40b868907ca49aa032c1ef00c914061dd814b028a324c3448cbe83df088c6f085d10c8a1af40de865b0d06224415e800a80cb01942de86450d7a06f432d866f0ce21a0434188910016062c70e8e4f016a03a413b855505d63dc493f8dc9159214045418ced03dd155603285bd0c8a196c35e81bd0d021a0c448800b1c3a02dc05a8671031603f401c807f0c0a3af20f7c9f30aaa18f48d38cb480cb1af40f785d100ca205c03387b901ce0b543c9814b000e32340188c848f27052c64441ef8d7a318468381ef1a5a00c468d8793028a0b5465f41ef9c9e1f2a018c1ef00624b2a3e7c14b19091f2e0a58c9280cb019c03288170166004c09987b9828a052c6344793829e052c0a28c01192649f465f4761998e1332398c4e3108d1c7e0da8d1e8e1b2dc41434701828a051c5ef46fd897e36922eec5e30c662e848d1879906fa080c3b685dc899313042648d9a8de72e7c9428f0b1fe5189e0a2814b029e329c642927d17c90d563798355138a189c4e187d10dfa3ba42488671096212cc59992190ca603ec6a146fd90861be627389c08de70d5445746c19d962732329c12510850d5620d89cd1da60d5438988bb1852124432587d1102e210c09280fb21390d561aa84ff139a106e322841a86ab43041aa462789b6210a202c43b080a1e3a305c4c71fd9162601680572496034466a4137826e04e400980b300bd151663384df0282052c5e444df98ce2c6c5e0435b899e212204dc4d509b6277203ac06b05e201d404d85770b9a182c161409b8ad249a403a806b05e215a43c986450a8a026c1ad865b0ce23f7426f857f0afa01ac31381fd0ca50d6e03582f10c8a1514804809b044615a403a85890cb61a4c338892306b5162603582f10c8a370404dc06b05e2196404d856886b70cf42c487f10c3e228444188a710de227c44e88a3111a144c18585e906b5182e32284df0c16379a358c1c310851a4e59789368ad301d47e0856909f5194e4ac860b81860d122b4c06b05e219140358569068a2cbc46e456998b60d122a2c0750585137e317837522b901d603a811700d60bc4322854500d60bc403a8659022e026e27d86450a562cbc714856880eb205c93882bd00d6026c05d80b100ea01e440382b70fa2137c3d6460185663d2c077860a813701ac17886450136196c338860105230a44720460180d60bc43228544813701ac17882bd0c8a026c3f681191d75026e03582f10cb2026c27d452981863a8204dc5cd0c8a0c7445286010a52362c78a809b1b3210ba300c8a500d6147c300853f078518f64bd897912da25c46b9896e89bf137c03e89788c3f2c9c0a68141179d185e91080bf1cb9182e06181288bcf0c046a645df8d0235aa2bdc0130af50a4e181829315911766410851b108d168e319863513bd15564c8812113cd151632d868109f5026e6f6870d0135143e4e589ad0e3e25ca285c0131e41141e19f8eb689e7018c1f58e3e84e73e84734827289db173432e44e58c1633d467c860f19b91366428883b054a210225cc239040112d68628025042e3b1a255c5231ba9122e299848a8937193c91b43e793fe0f9c4fe44978a4e285a239c649083511ae4de831311f11136088892e886f130c40d44358c66394a176c9f50a262792138c64904e212446d9866084e30bb43248270815314e40548ad8876f0edc13444199362144c4da43f1857e0b04089810d1d9e48221e8c83709010e7e4228385108d0e1e5208869038a242a08ac115073e4a8a1b1c76109550d7e78b83ad09690d766cc86f308690156296805512550d4624e8a0e859b01e403a827284e3006405c8bbb16c909b628c8af484af0cb4170410f821e4aca047c3af121a023a118c099023904ee73687168133170c0d28271027e026409d818f8d0a14ac13686ae827709c409f8099042608340d2813b1ac614bc08b8d3c827709c409f820307a218e438c8d710f0615d43ad820307a2162c1f8813b16da287c2798230827713941c28b50813309c40d28581027614ac84040418a5607740c7868506c6) (ReplayFast.packedGroup 6 0x15a02cc087005e04dc6894001805e344c68a843d018e01b40008cab009e068c35b8751097a14ea000c02f1a26345421e8087018e02dc05a80b10002334c072932917ce342c01480590d421d0409bca0902034bd407bc0f71a310006036802f1a26345421e8087016a06f408084bb02ea0024026800117ce039c68581371a221ccc0dfc24704aa093467d8f931a1104de0268be7005e36641f2856b026e345c6c9833f103105d6043802f1a26031c34b873708d210342038d0f1a2236641ef8be7005208ca080cd15033201b40178d13087a031c3a681bd005e15ac3eb4087805e344c05b83c507aa0f1c1e98be71a1e345c07380dd01ca0dac2d48d0b1896334c1e18d190ab212ec14081011a2a06646d280870986013c6554101805e344c1ea8be701ce342c1e98d17078e343c2d48d19050210fc1e280e519a6156406e8c4b00da183c0638f1b1956013c0a2819508da381420380e985fe3442043c02f1a2610f403680c70e9900be07180e918962f9c08088c3010e34640748be7005e0f6407bc5a91a2d00be0438d1901da334c0178199032e34549548d0c805f1a7436c86990d4a1a5c362810101d22f9c0768cd301c6312c0778d0b018e02d40df8c8702ea00bc7a881cd0dce33ec12383491a12403c0fb8d0d05e63fa407b8ccc837f09b40df42ff82da140c66642f998f60334123824d19f60a6e14d8d0884db021c68c80e901da02dc058837304da36642d48dab24d616c468b9185139a194c19f84c30b2e1bb407a426d86e6021c68c847b08a506fe34c86a501d22f9c0718c4b01de342c68881bf07b6343c2048f7920b60334123824d0b0233ec7f18d08837f344434e86d90d321a9408080e917ce03b466980e3189603bc68581bf0a9a07444e582a51ef23db49498d0e837f021c68c80e901da06fc6698653138a131c2a98d14837f16a44e185b50cc22f32080c0e917ce03b40a78cd2810f09b468780ef1a160a040748be7009a038c625802900da03b466980c7079e0fa434b80871a2a11140cc8728810f031c07780e901c6312c0768cd304da343c5f38029079e0fa40df86990d4a342c05a8087199a05b437380831a12091c7c940878d321a9434b826d1a1e03bc685828101d22f9c02680e3189600a403680ed19a6031c17c8a990e5234340ca8cab0202021c17dc409054d021e0438085049a05a480e8d0885f3110c153c5031a2106fe34f868b0d321a9434d8d0b05022f9c0268cfb019a1ab412a840902da0a9c6888ccd037e3dd428184451a290bb683e8c8684db4a4c1ed80ef1a160a040748be701c6312c014806d01da334c0a7826d1e3632ac17684431a22104c29e848085db06540638d4884db03a45f380ed19a612ec0778d0b050201340718c4b00da031c68a8553088a06643a641ed9fe237a2054c57501261dac22d80a882bb0bd483682ff062e14cc17d40a791fa07b41238243014e199c3358c2f04da10641a582a5063608bc2fe859d0c424162053ce4910c2029c32685111a0223f40f6824705d20b04190921d07e1029e176809902ba21840538a8c82bb0bb404c8861072a17f42bc40a791fa07b4123824302ba0c9c176867b0f460e5438580a685db21b417642898bfa199c33582f905121c4430e87a91fa50e565c7851316e50d2e4f8851313c109b64d18513134107b60518f01077605e2029c1ed1f06014a0aec963157d028e52c8e49095623f4051815d072a0d2c5aa826d20da0c5c34a853305fd09b6051815d072a0d2c1cd87811ac209b45aa86090f7e18e418d8fd315350e6e38c8b548697028c0ae85f90da223f217ec71916d60c6c3c1878b037a1c2c390868f06960a8c0a882fd0fd50e5647e85c316aa17e4368415d8146057447e8243072a488c18d84a50fb2141c1cd85fd14611296163811c85f70cfc34a415d9466144c52040a394b223f4724811f0146057428989de82bb047c4f740a38caa23f472485111a0215bc17a86670cca19ac617899b02ba144c4d182bb0c8227c42ba85fd1fa616743d1822d0eb60fcc6db84a50145057647e8e490a2234042b782f5133630bc32a809323f217e4333866b1342190415d815d13c217f417d859d0b7a08b46db87eb0c8a084c7288ebc8cab23f472485111a0215bc4c68513132115be04991f90c9243b4175820d1fe609a41fe856e84db2b941368ae88c1318244ae8ab48c13144c304459f8b76115c74a457996ea144c5c844118aea199c33586ff0c420a220aec411052a0572208cca30d7e1faa1cdca3d0a2628ba1caca050a26281a102cc5b065231447688106838b0144777411fa5ca15e408f84111fca1a3c07e8077040a07141ca8ccf0add0816651828f08221a3c08f839b02be297494b411f88223f9434780fd00ee08147638655023d08162088fe50d1e03f403b8093040915e62088fe50d1e03f403b80931b6e081610281c488230e6c10a88c0873710441cd811f0ba601aa1cdc07b016202f461e80530ade0e6c244411f812617dc10a8fbb023e3a2c2bc859f02260e6c1ca806b004a14a46998fef243a3eaa33bc6770ea509662f690031fce096239ac15b244a240c39a4709847207fa2d0c2150b411bee5d58d788dc347b4198c67d089601ac198847f0f4d1a260a887088cbb0c7c4c4463d8d8e40c216fc16d18bd095e19682df04ad189e2e18eb68b3b)) (q (ReplayFast.packedGroup 6 0x1cb4625818303c503a6023807701fa4272073c09d01bf0004921406380020f1c1ea8d0f17ce011c03140cf813a01446898001019e0f1c1e983d51a1e345c5f384ad095e13ca067c0511a26027406f8d150aa2033a06fcf1b1f8d03769218be6819f000c450409d813a0f747e3409d9a2e014468980031f8e0e741dd8d93077202742ac855119a643fc68a409d919e23542df88ca810f38745f3405180a23f1a02cc001088e121a028c05100021bc2028c0011f8e0e6443e403b87c62f9a001c05919a6000c68980510076019e22490fc8077000402c8cd300762f9c49481a9029a321c07d8ee500f2356c0be825702cd014602c8cd300762f9c494814d190e3b9407d81a90006344c000806708ee0144043807702fa38b40b3408780b2334c01d8be71252019c0a68c8700f3489c7bd406780b2334c01d8be7125206a40a68c871dca03ec6c3805919a600ec5f3814d190e000449481a903c605f40c281e91dca000c68983331c3637ca028c05919a600ec5f38929029a321c07d81a90b6d00ee0018d1307c6021a008ce5f19a5000e00186bd00060164669803b190e37b40c1823d000201440d48e211db2078a001c003002201464948be68023004468780012019000e02c8cd300063dec643803b00b2334c0d481350026017a001c05919a606a40088d0f0002000c0998e030026321c0a68ebf17cd00ee0a68be68007000c02c8cd306ae1e82001c0111a1e312c0008d0b201a2f9c014836b0076345c3088002807700ec00080111a1e40345f3814d190e0f541ee8051022e2432028cd0b189616542c98cfb04ee380201dc0111a1e342c01d860f0c22346468b8001201a2f9c02c8cd3125205346438ee5008e0e846c7403b80020044687900d18962f9c014800397ce01646698929029a02746438d1500063dea008c00100220f141e5806717cd0046625840d06fa116c02c8cd3002200ec028835700f101465f38051048e04ec7b4405180b2334c1ab8d0d018e2f9c02680cf00da000406e81691e321a8c391805081bb016466983571a1a031c5f3804d081a033c036800101ba1ce439b872b00a30ad413c828f052a1ca40288d091a32067468a85d7001103763c7854d112901e6686807700f201ec8ba8ccd1a1210bc17b87f8807700445f38d0b189605d420686a70e761dcc0668775048e093467d829b1a310046625840d0066017c008803b007233ec64380dd1a2e160c06f8d0b019a081c353800f0711037e206803300b2334c06380df0e4e12a41c540df881a033c02c8cd30d4e1cec78c846902d205cc2a6819119990376000906e818f10fc21e8d1908b2345202fc00100bd016602c814b190d021e000806680b3053c5f3804380023872017c077196206047168c650469000e2638928800300bc689800101ba312c02c8d0f01ce000c21f843b1a32344425f84c5083a3132001c0e701ba312c02c8d0f0086000c5f380df19a6053c0178d130ab203846858087018e03a41f48beb0d42183c30887411a32345c23484030762169a074c00501ce12ec06e8c4b01be334c0018be70002021c06384c71956065411040e780b2343c0018be701ba312c06f8cd3029e00bc68980e11a16021c05b836b07860f7468b86110efa1a7c34587630f1a171c2e58d0d067e02648fd405980062f9c06e8c4b01be334c0a7802f1a2615640708d0b0002021c1be85890d3a1a8436c87411412101468c8d1100b202ac0e88347069234348fd8ead1b3216a41f740dd81ce02c405b8001016a037466990171a16000c5f3808701d206fc63d40f788763442074c00100062f9c0598929029a321c2638d1e81cf00040178d130806101c2068d1124ea343a06ec00317ce00a40008087005e344c2ac83e9029e1a6434e86a10d4a1b643a086eb199a037420382a681bb021c0178d13018e0214234843b01d1000e0008087005e344c06380dd01ca312c66985590006343c20680e705fe344421d816e81cf0374625802f1a26000c687840d01ca334c2ac80e71a16021c0638f190d561d0423887750c2203da001c0e71a160004043802f1a2602dc1b583df07861bf40018d1680130a9c66640038c22272a000c02f1a2634542a8802f1a26345421e8001000634441b98101189603740708be71a160a0402c8d190e76114c34d841d0011040668a802f1a2610f409b86a70d561a6c3a080591a1603ac073810117cd04de68a8001000634441b980b1026e2f9c07380e51a16334c140827b1a3234242298403019a41f42918cfb190e4a940fb8ec0826f00bc689843d039a342c0758136839b021c02c873b02eb1a6c38b4137800634440178d13087a021c0638cd302021a7435086d90e8211bc2ff8d191eb61414773810382da3332080ccd30052021c1f44003805e344c21e808700061cec39c869b0e561a940808d0b01c203ac0738c4b19a62f9c01483e88203021c0178d1304fe0a0413d8d0d1a3234240808c4b080e033467d81f7212e343c024871717ce039408182ed19a5040e05b80b106d60f7c0128dab0b624612080cd09005e344c06e8be70202345c39f8cfb04c236e2080c5a91a3100260818d0e8007021c0178d13018e11a42038c4b01c2342c1408100800300bc6898d15087a000462580dd01c2037c685805917ce334c0178d13010e031c0a7804d0e761cdc34d80090006) (ReplayFast.packedGroup 6 0x344c01d8d1700ba1ae402c8127087612ec68883dd1b3101766898be700061a5c1ea872c80b3066c00186b90d8a1ca4706815304f20c8c16382f30676343201dc19b00060f5c39686970d8a40c2019c00f1a1e004600080471d7d003e00780c9019600445f3400f8002003c6558033010e3334002854d00060f3c396869d0db21bac03c8cd2806705f4669800f195600cc0b480050a9a000c01d8403010a1aa436c81cf0332065c68a8d0d098e1c7a01dc17d19a601dc0198169000a153400180010076021435186a90e461b640e780ab0332065c68a8d0d08aa140c3728d971a221f14992403b881a1024689803b1a21003e0198169000a1534001800f097a345402c817d19a60ef436a86a505f6021202cc03302d233340cd80f900b2100c02e4059999a03e40cd803302d2016402ec0850d461b140aa40598812014688f8d10801f00cc0b48003001e1aa478c80851a26100c2048d11007633340cd80ae807711240b480010a0605f468a8cd3054200ec242400f82d200142a680031b4e1b6437483bd199a05f46694005800602741e2800500ba343c050800f02d201442018417189600cc01d872d01923ce2028c00500b20282007c0a1000a000400784170469003e0008087015a027462580050142111c007805101fa3334009801f013a0f14001872d0d321a94064805d1a1e00cc00280a1088e00042438081080610546858c7b010a0934123816d1a12086c669889721dd020607e8ccd013a0f14001872d0d321a94064805d1a1e00cc00280a1088e0004243840318f60214123816d1d1e078c669400f9a2e003c6254051878a312c001872d0d321a940008cfb090e100c63d80cd048e09446858e8f1d65003e04e83c500061cb434c86db01920174687803300a2046c0228cfb1042160c10582090102003c82e40a180ba343c0008e1d17ce00b404e83c500b603746258001014238745f3805d1a1e34441b486970d3a1c8c36c8101036e06a468a8cd31dce0a7c0b484030469040606e8c4b00a202840808001000a028470e805d089203746258be71a1e05a40c18cd3054204b468a4101807e363a06ec0ad1a2e000402880a11c3a017404e8be71a1e34441b483c500062a74064840902d241742c1882b19f502b600283e101390286002809d07c2344402e8d0f013a0f1468b80a1007e00e40228c4b17ce33ec2c1905a8143014405084bb1b2605e2050c005013a0f8c6558d1100ba343c04e83c500a2000c5f3802d0142016c34b86b90dd2298c666405b97ce000c02d40a180ba343c016809d078a000c0b48a9d1896060c0c08cd3199a322c1f4405d800a0f6c04e400580a2344c06e8d0f008e017468a80050ab2334c0d680a101f6363c7728f7b02fa061432782bf0992388c92f8da31d01028606e8d0f013a028403f8132814332ac04e8d1301ba343c002855919a6028402e8d1508aa040425d90fe81430f1400180ad014210fc22e845f018e346468583df17ce1df434c869f0d4a1a2c17c82a91dae312a002c05d1a2a03746878d13013a000c002813b195604dc21d8d1107ba01ec68b80c71a1618444f9413b81f63b947bd87b70c9e0afc2608386826f017468a8005026e12ec22a90fe826f0014080c05d1a2a06b406e8d0f008e344c04e800300020dac1ee83df08aa345c5f3807f01aa031413c8bbf199a03f40be8f6b219e08ec012400581ba343c04e83df1a26334c06e8d0f008e02741e28be7000a04dc0808c4a826f03640018001046a040e201841d1a2210ec06f8468800b2f9c6898cd300ba345404e83c502d200240028c4a80130364001872d0d321a7435286d91fee1bac004400582d22f9c689809d078a000c0c08ccd03263c4c36b86d50d361b1c1f4800502a901766898001026e05a470e8be700ba334c0cc8f1c80bb017465581370a6605f40c28fd71ef50176689843d0aa2027409d8be70206017209dc0dd1a1e0f7c04e41379a2610f42a880dd1a1e011c04e80511b1e32ac081805d07be2f9a02ec3c500060172099c3dd1a2d040e25e81a30e95017606a869700b90406028800314c6040c41840df9dda1cea06ecd13000600040808d150aa210f406e8cd31c3a2f9c92582a10d4205a43a080e90f1d037600080df0202345468980dd195612f421e85510006067c60986c30ea214ea06ec0010352387406e41018202334c72f80010202334c0d68d1301bb2f9c06e81e2825b131c2a541019a261564001884a81d30004201840d046a312a06ec00302d2060c06e40df999a05f409640dd850a312a067c5d51892345a04ec0511e02014427d80cf0ca202746878003000212ec77486831b12344c1e380df17ce492c34b869d0d721d1c27c8559098e334c65581ad0dd2079c0be8ccc819f194400080cf1dd219bc338868301ba12ec68a809d1a1e000c000802d079e03a466981010aa2344c1e88c11007e060c77e41018006027468783cf114103a62a98ffb07d1033e02884fa813b011c0288e91013a018c2bb8d1d230a191486a40639e1a011c0318e90813b0144023836b07563a442988bb900a2011c4928e9080c70dac6bd405180060144689809d00c6033c45040e7897612f41e184551a29033e7e3836b095a014468980e717ce02740678cab00c6000c00085590aa2334c68a8455035a0f0c6d584bb01d233343748da70d3a)))) (q (q (q (ReplayFast.packedGroup 6 0x944868a63105e03cc6688cbb0336055c36586a90ee6020c49380ab0101031e5b8806b004222945da8687111e2abc06340d5857a34a45b882f306060c2469180fd04f600940f6800103e6399c83886ee81a317e4651870704ed033e5fa83cf1a61032e4e58d7d1359031e035838d0baa312465d811d074d02be16c82dd223637c2013c06b0566009c15f825d06120a4c15f82c1008a2dc410680fd155d009e03582b316e20194013830305a202bc15e8213041a305455740af80d60acc5b88e750a52019406380e1004e30dc2ea8303059e0b4c18480b5058603f430280af02323af2057c06b0a522dc473a8065018e02d415980e10c0a009c13a85f906120b0c07e8c371892175418182d1059e03ac3e480dd015e05ec0fe80de815f0ea41bf88c6804f019403582b316e2097c12e82390586032c18280fd004e17548328e73008e09f4280811a804f01ac159825f04ba0b0c065830501fa033c2948b711cea019406380b50c0a08e407080eb015e091c3e480d101aa03641d480e71a6a0094200817b004e0dfc6aa8d4b19e2318c6028d57051a354a073cb7100d60acc12e82c301960c1407e852900ca39d406380b50c0a005c06f82d706ed037e3268ebc81bb0ea41808d5681b301ac1598b7104ba08e416188711fe22c2a06ac2c316e21f9c06a801717aa229206ac90d05b5034670785a11d7212d2067c5bd1892396c70785a0819701ac2948b711cea019406380b50566181412e82c30472097c07080af05a60b3c065806b0a52419c2dd857d06420f0c58588a905b61004066cf6d1e01032e1618b710baa41942c68047184a1e72063ce2d251902be2948e7501de3d2c7599140815b14a494a40ab80d6157c34390fd090235d472b4079862a01e2054c683105102860bf8f88813b1e8c6df4087a3da19f422d848a810b021459d90b2810b20e449f84eb12a9020666882df19d101e628e85f30f2d01be00f8ef080db153c1d74069974227f2031cf87257a308a030c15f23360aaa02ec5fd0a6217e4054405b845e0a24664400381c6000a02cc237065e0c1a02bc5c31add013e1178410809b0bac2aa40438c92471a01dc10b11e500ce12e8292805b0c6c283402b854a0c441a38247057e0acc1018ba904b100467b89289239e1422007c6f9138900268b08a3d0bda2e52002c72509ce00aa001c42902523f12000c2c100120044687800f195603ec0008d1301d23f1c8518be7009e1c1c62540018022343c00284490002000c29388bb096218ac983834517ce0f14016805a8007003c65580111a1e00248518be7079e00ec02e8cd2800311240078cab0022343c00480050a9a000c34e87470002010c1e184bb1176428c5f383cf09f200cc0078cab1e060f0a021c011001200141ba8fd9114900061f18be7000200240028479046a312c06483e11a2e01fc026869d0db21a5c224800f19561534001804319a61bac6668f73035e09e402c8d1500ae13dc2828d1080b3182c3268e2a80af001428f84791dc1010e22481a91ef63b4477285610aca159c45b84cb06660b82007c0111a1e0024002854d0006000402c802101fa333402b804317ce00b40078d1300b61a5c34e86b90db21ba460980e71a2a11e42b0823519a61bac625400f80862f9c02c80111a1e003c21f8f5d1a31015e07f80111a1e0f3402b405f8816215a02ec0111a1e002400280030002492c3968d131896159c8ac8d6b0469016600880091f8e014608d8045057d00ee01683e88067170c68b4011806600445f340338076002400280331a264a4c1ed90c100c612b402892b5019d01461ed844900021212019c0331896013c201840700a1013e00183d50e5a1a843a0869d0db21a6435280c9000a1534234843d087e10ec68a8d191a22140c03d82f9199a342c37580c719a500ce00480030e1e344c0088be701aa0f5406f803280770dac00480050a9a000c00080f301f603f46558ccd033600ec62582350e1e344c02780e7024e1b0c3a0803300d22f9a019c0090e1e344c0008235000a153406a83d50065013e00183c507be2f9c06a8102807703ec65580fd199a066c037804f00320dac001800100b20f141ef83dd07b62f9c68b8d1301921cb401d869702da1ae46698c131a2a06b422a8f5d018a346413c8f3080b303ec65580fd199a066c07f80f3000a153400180e7024e38646d386d70d3a1bac6698da917ce1cb41ec80579b4a345a007c009000a153400180e924963a1c3c74009800a153400181690012312c01f81830302334c6668193001e343c02b8d1301b2073c36b869b2496017c5f34057801e343c0048c4b0306334c0c08ccd032600140b4854d000601645f3802d01a2073c36b869b079e015a02cc009189600fc0008060801f00246258001001e1094036400f8002003c8068be6801f0024625818319a606046668193000a153400181691a2603640e786d70d36003c73d40338806107407b8468801f0f546894009800a05a42a6803317ce0164669800f1a260f5406480030e5a002434e8d150db231f2007c05919a600cc5f3800f1a1e00140b4800100ba01b61ed901280bb00a40648403084602142ae86a91a2a1b6477340598066003c6878169000a05f40ea81dd199a016403c8caa80b3000c0cd80590ac23454609863d0d75016607c819b17ce0324026806d0006) (ReplayFast.packedGroup 6 0x3662f0861481ab1a1459040cb9d560d9a04cc0bb047501e601c888680e7178429b4055878a0e92021c04323be0154428404380e6278c021885080e70ecc0398041932e01044dd806180c22142039c2eb13fe2c941758dcf163e27fa020c0730d5e0ba403c89ff00e6077434287e1013201944fb86e10dee03d41b2804080f301cc17786ae80e72144436805593fe38444ff8f3313fe01544fb81a501061e0c3ad833f0c7227ec8348d6f04060df40bd88bb0a5a3c8c444405593fe01542e1871880ab0d944c082450422086431888f70fc21e1403c89d70bea0e8c03983fd00a9018603081cb038627cc47b804313c6032c6e789ea8197010c4f180cb21861e943828061039627cc0e188f70a5606f418f8347058e138435989ff13521a04276838d022e45ec2b8814b08fe332c1f584de8087035402140d389d6003a065c53300c2070c47b80cb13d635b44d4830b0c85032e03081c311ee072c6e789f280c301844f980cb01a6278c4d4830b091d035627583bb001d034e06989eb0a9a032c4f180d50a6614846b6909f11ee054418991290a2e1c6c366915702123eba06ac6031ba223da069c06109b627ca030c347058e01844f580d301ae26a406a854123f9035e9038dcd0dbd0356069806113d635b426a89e281a701844f5851f063e0d1c47b83132252231438e85330e0a135427086b313c627fc4d4909f0d02058c45b4061868e0b1c29e80610bb604744ff40cb89ce27ca030c52520163f5c34489a8808713544f5402b85d637849368074801f018403589ad0056271c06582031396034c4c4865d0c82035403a800f24da16f43ac89c8801f010c06980d500ea3744007884281ab010c06a83b31381035642184a3001e106c03040d38196080c01589c7008601843e8864923aa0bac8d889c10212044c0868287091a034c1f88379137e14641b189c881a70184175804323aa210c860800e815f0b8417181f5015e2832065c9cb00c243b4069897301ae26fc065802b138e17a44c4864100d626b432e80d5008627242fe903306160bd44ce40d781a625cc015804300c243b44c4864100d626b432e89c71b6e08b47a689c881a70184876898900d626b418882a522622722065c0430a323e544e0402b80c200ac87680d2805701842e687d10422010c06b8a7300d626b410a89730622018406389c101aa3ae44df85190be619b439089cb019600ac3f740d780c20bac06940d5808601843198635138e2704063c2b91f2a0ecc2ca80dc8087031c4c4804321da0182063c06b135a23a406389c503920184320831f01b2270406f89c30c8e124406a80d7225222ac299871d0c361d8206fc8e9018e271403589ad0a6a180a06cc06b135a23a406389c50392145c31a8c1d01ab0b1c03089cb0bd2034c4e340c79086010c06a80c700ea0afa06ac0d51382149c030806b11d226b40e1868106262d5c45b8533118a376c4c440d580d6018426a85db1385031e8ef80608087010c0638dd9138d031e10a8a1a808701ac4748061018e16f406a80431382036406ec2eb057a01d406dcfaf0ce23b7206cc9ad139623a4189806124d636c41aa89c3138a1e1c42e8e5721fe18fc29a851703422ebc75240d580d61ac44d6404380d626b406385bd11d22a9438d80612252010c4c440c780d626b447486b100d626b44748313040601840638215138e27248d185170a3a27142ef89be818f272c063850e80c3273403089bf00d626b44e485e501aa23a4189851d1e8d035603089bf139217944e685c300d6047406a820301061e0c3ad9069138e0d9406591c31395035603089c9139a170c07a89c70c7235bc7ca830080c301ac4e6806111a625cc4e580cb01a901864d680d911d20c4c36089c5139a0d9403089c681b3273406c85f9023e271c118833f01061e244e58587139103664b989cd0196170c4e580d58bda470c4e4406180d627342c08c490e321e0c3b489cb0bd219fc06c89c10a3623a406a899d00c2272206cc9cd111e3b4a06ac9ad0e321e2c39082fd01963992069c5cd01a64a043378edd0b9a191406992810cde083a069c9890c82272c063806b042a26b40658973063e4842063c5fd139102ae5b89170811b036c21e81c481070cfc38c408187221f52039c3a30a5a357c73540698406290c2c54063827a0b4445f4027801a0b0c2ea8211236a0b0403291910b1e08545b88c250c9a0b0c6dd8105112500360068117021a044c2928f6108e90036013806b00c6004c0398045007e00340688e8b02f6252c1bf8c4908d601a44fc400d80c601cc006849908e90036031801300e6014403280450c9a00fc023802700d6464431785d5189215cc006822d010602043e640839892175460d89e513f227341c18d3081031c643c18ea723fd0036181800d062e25fc4c089830bfa189a031c817004e01ac605806300de020415e8083071a256408e83291836335c5f68cb30286214a041cc0b00c601bc386408196e201ac14387c680c7302c04082bf00ca45547f88081057e0194605802716e22c2c4af8a63246a46442ea8c49121a018c13b86730bf20dea031c06505a2298c40b8f3d0106018c0bd89d880c7018c04683fb1c59020e201832502f621544294081848e302c40b802716e20bcc15e8215041a17546248bfd1a52034c06a872f04c6317c01480c71616)) (q (ReplayFast.packedGroup 6 0x20c3c486910f061da43ad863b09a60f1433385c300ae41a401a8eaf0bfa1a32081c10311de146c4ed4103992e3f047e38fcd018e011c1c7839d02f61c5401281f913d2040627e81a48147028c3288393014e3f1c1be84931f82325c7e6838f073a031c5cc817b0e2a44f4376863700ad03e66618c07028633ca07bc0410ffe1392028c0fd02fa0142079c647063a01341b840a1814205fc62d40f18c663bd2070c5271e923d12063c4931bc60db204ec21521d902362f085c30e3218e42fe82171e8e1e247128eb71e4e09fc28e8691011a184a02fc1250055013e0d5832906850136315849105aa197a015c0e110a603c41fb805f01c2214c07890ed107a031c0278041013a0184015884d0bd201343198841109e15d42ee866d1076090c3889075107d03c6063804f0056213402682032346213a070c0c701c20102063c09d00be028e93480a6809f0104015884d0b7e214c43688410b82003c2de809d109601842f4805f009a18cc4278e15009e091c20780a30eae1e8c33c91b31092472441e404f909e3854020802b109a16fc429886d108202742f4805f0c6620ec121883f0636013c063409d813a03cc32280f081e7010404e886d10820184015884d00be1a046eb883f109e385402e831b1076013c125409d80562134427857500c201042f4805f10a616fc70a863900ba088c124883a80c3010402f884501ee213c04e884b00c203cc08b8ccb0ba20a2a079c04d005621342f486330f2e1d74423880f01e5027642280f9109e010442080f7009a00ac42684350f46027417591b310790276026802b109a01042f48633108a213c28a87970eba03dc02f809d1092374442392d50b7a49aa04ec04d005621340208845109e10d404e40f990da03da030c06100bd03de015884d008217a402f804d0c66214c2df87190f061d6c3ab85110a32211c08b849307663d5c16140618a3249a4423405f80be211c020806101ee212c07c918b06b503e607b87ff10820104015884d0bd2017c2ec88210c6603e460e883c81f3010407b884b005621342f48821009a017c4238b050e361ffc42080610bb218cc3d682eb099e39dc83f8849062e20ec8eb82bf041a07c2030c02b109a17a402f85d9009a018442940f78056213402085e900be1764423804d01c2214c3228de1001e0e0c07886330f361d146cf8c710406188c3aa82c281e316f46e040e1805621342f4804d00c316fc33f405f805621343d6805f034a124c8aa8ff116163f0202fc05f00d62104410885300c20384239884b0ffe145c007804d0056213431980410bd217042338e770cee2e8a070c85300c2017c0358841107a0104007802b109a170418f86410f561a04425846700e6213a030c2eb107a017c16a806b10822084015884d0c6601042f4831f1156212c3408ecc80bf018402f80e110a60bbc175883d008200ac42685e9108220843198c1d1bc21ffa070c061009a00ac42681a5067e19fc052c5e90081017e015884d2332214c0d2833f00be0186410851d1f9a211202fc7190f0618e4026802b109a1eb460b91330bde20ec02f8844809b00ac42687ad0cd20184423804d10a603c438c87830eb6029441081a5061e0c4c41f884105d20cb407040a5a2f6045c052404d809a018442387ad01ee20842978f950766045c59e82ef021e21041b08311107503de189886d1081018603080f110a601343d6886d10820c4c1888821107603dc17583b681ef0184078885310da2104185883f062220ec18982f5104103c6015884d0b7e0102030c04d00c2214c26983bb10910186015884d10da21041898311104220ec020806100ba213a030c4a300820184425802b109a0e7c2328539109d01866f0804d809a003c015884d0b820102026c02b109a003c03588410626208402684ed108e0e0c335866900c21e8c07884d1109203dc8d8883d1c2e441207bc2bd2182138c42540f180d62104185883f062620840268311107643b417a40618eb61d0c6c0858a809b01ac420830b107e0c4441d831310420574429402b81ee018402680410056214c1b2883b062a0c44410884103ba1a1442785c306b100ae2e9802a80c303dc030884901e2214c02687ad09a6211c3da839d1fb203fc24a8d7701e903de078885300820d9403584d9042e213a015c04d0d0200ac22040f39bc2003a078c04d01cf19142e68dc080c301343d68061092222ec389839701ce214c323926d0b1a2932073c04d11760e5c61487ad01ea16443258c5480c3039c423806101e2211428c8f4710a503c642780e710a6170c02680610082385433f82170c4e17641518317023e1cf426c406190a601042f6806081cf01342e6926c818f20ec4278243107e0c341178cc90c4a3e72026c84b009a211c1ad884b0776003c398804d81ce03c4007884b09ae21240918845008217ac28a833509020134063918b107a208442087ff03ca0c4c18f8ba71ced039e0738a1508661b8c00740e79cc6214a030c3651075010e0e583ec8083010c4dd804100c2265a021c04313fe462c07389ea8083039c4f5804313fe1924175804113e61f8432f90ed0ce246c407489e309ce2142074c4911b36118a073c04113e6136c42840e186060c1416082bf03ee05940228aae80872c8c020c043008102a634080a88143069c05040df963a022206ec52f0b55) (ReplayFast.packedGroup 6 0x193401f83c32122030434985af0b4a340a01fc003009600be7ef89368007028c17584491e2a04ac02b8003005e012c01f80bb04524b14261812f2322455401284851892033c02a82130122325202ac06b183613d426c404b9b4a16bc26192c4807f028c78a805708920bac01f80c50fc613a427a87b111761eca01fcf15000604c40b992c4805f01ac01780bb1e9500be03582b300d6000c78a8057005e206c26192c504520ada017c06b0c023c54224857f0b664b140978131004a3acc1098ddf0159000e03580571e52015c224806b177638b40518f15000600bc01f81b10096015401e857f24390156035812904e5012e2248057007e1b940358bbb005e080401280fd058500fe0518057000611240358bbb1c5a00fc02582bd1a6a08047d0922f0a6214ac241404ba09606342b28c4e807f028c02b806b02563be40418057089201ac5dd8e2d0146000c02a8ef905a204ac78a82eb00c61134195803f005500be0518057000611240358bbb1c5a0b440958f1505d60054017804b089a00ac01f8055825209da01fcdc700fa0152017c06b0146015c22480030c9a3c5416782d1177638b4017803f1df204ac041c2bd00c70b440aa403f822607ec14b81870a62294a017c013002a2eec0d88e6102ce14940ae8b830ef637da001cf15000606c401782eb202641ec20b80cc807b13bc2bb821a800711240358bbb1c5a0b440958f1505d600f40018063007e0af469a84ef0532020a031c2eb025601ac78a82d1007a000c5dd83511b060092001c44900d62eec71682eb002a34948098003084e41ac0318ee3189d00f60358bbb007a16c42d490130b3200ac624808680c70d840c4809480af03b40958f1501460bac035817500ae12740978da523224b1418b8f0f010a031c62480630055015e0588f1501460bac0358057004a0a1c26181ef1e1e05b4042c00d0585015e07680e3016604ac78a80a305d603bc15e816f20963ed40b38057010905be10982bd002a02d40b780ed025605520b7c2d1047e0c0a077c17501c602c40958f1501460bac326806b0096113400680ef01c602d41758f0f258a130c40d8da502e2156c0b741759e2a05ce2d9921c82df216402a416d81da04ac15e81558a8a00aa051c16d02de193478a815500d62eec05182270b6600943d78d671c6d05be3268f1502aa01ac5dd80a3225e130c16086ed057d05b6162816c82ab3edc0aa82e082db0f243268da50b4a16bc900929f225e06d42618134809b1a040268fd882d711043379280813f027c915416980e2357a0aec62d09321d3c2dd415783f607820aac4c30b71054e13190a08287112c0d9413b987a0cc209bc1c3005504ce31990e2825b0f3c00741279aba1dc416541239f823f34006410d86662aaa01bcfc107760fd401b8dd11176079201bc0e905e23f041dd83f5006e374407488bb021900de7e08dd1077603a45d28037229222ec09389c71262048c0d285ef12c1049e1dd9149117612040964037806e30fc7e08dd1077603a4672812719ce101c091812d99ce0fd41e38ce2824f0eec46684808247271c0d28b18806f374401b80e9024608f411a80b3024e380c02f412781d20bc2091c0e9216d01ce3208072821b032c0d2883282134af401240e9877603a2081cda5020503a629080e88207312409e802a81d3124407484b7192e1132074c1090922040c89b806b1fe20eb42fc8d8b01d21ef422640e981d230a4343410987760b0c08485f90ce6040c327849106ee451c2584109a2361eec585857f1039040e7dd881d0bee08543dd8e5881d3040c7d7864f05d643b413880e88207193c24886711b4a196a080c0870055032e2d68420818f0af405140878e02021a051c49d0b72126a04fd2dd0485025e3b38b5f023e2922046c685092d021e5e9814f1941020e04a8edf012d01a62ca900880af28040b5404784ee0904137403589b600aa016cea300d200d464b8fc11f8e0df40e380fd005a3b4c31c8057104a03d41cb8d76805b3f0401a8fc7038e03f40238493192e148401685c3071e0e740128083168e49a4063817b041a0af452190a10cfe284434280cb03be1de449c40839f8e0df40418069806a42147d48fc71da60e740348b8709c2235a034c5c30e321e0c3ad92691f8e3f040238c97071e071c07e8025073a0df42e1817b041a01a201ac0350b86021c3288475011a2d7445e408d811a18e4328802d0b8606942f185750e323d1c6b887890406027c2fc858711bd027e3af842c811b18e4328817908ea11e401685c323da1c6457987830f121d6c3b48691011a22f42f18765013e28e2046c65102f211d423c91ed15e6047c75787951471021e2498fc71f9a4ad41be8ed3094e209201ad0851f523f34769402d811a028c01a86670b86194484286390e321e046b08eaf0bfa3f4c0438317023a2bcc836802d110902369348034810718e402b40358ca200d404688ff1f8e020c08084dd170e256c1d1851d169104064e3893b07462c5a041c1a50ca200d404688ff1f8e0df433385c301061e0c3ad85850ae60402046c035011a18e402b837d1f8e13fa046c03509fe3f1c1c0851d06a60e8c35a40358206138431d80351f8e3f341be839d1c9a015c4584035820600d44e784d302120f143358b5d101a253c405808d1e0904265b98b5d1de500d608181a5210a))) (q (q (ReplayFast.packedGroup 6 0x3cac295830503fa1cd41848109046e127c286850907fe06e47cb902b200d00660af80190bf2024c369868705ca0b3402940198a4a057c085805903b2018c88f90bf0a1a006407d410b8a4a057c3438675060a14940af8fbd04ca062c91481ab021642fc81d8e80821719346678c0c81f7127c25081fd0211018e24c80fb0a11014e298809300c6057c347805903b2014c06283fb217d03ee2a485470ff903e6041807881eb01ac3bb85fa81bb007c06e40dfa3f62004244400f87a6003a06bc467001d03361ea800e8197138c00740998b82003a04ac36f0129023e43680de80b7023c1d44025804a0c6c30c862100b50226001812a809f29b43bf4027821600aa008c027023a03cc28e80f90112032c64b85110cd6035c01580fb0022190c09080cd013203d417881c3063e32e40278c9a81af124c00191551201009e06b80cb1f9a01ac001811d0056031c07980bd015e009c056411d8196223c04440d78246032a066c0d50a3a0332065c0f30a3601e2044c16d00e617f408e80a71f9a01ac00180cb0276389c04480d682db03bc28b80e28113145c04440cb80d6032a09ec13d17be087c62241699bf200aa0b3c1371ced005600a89f8805b00540164097802a025a065c0150195002e00a800a82c300541f3415d802a11aa0a9c0151135050e00a86ce827f00542b6413b802a451209ac015074d04c600a8c1a825f0054513412b802a2952094c0151029047600a8556822b00543b34113802a2012087c0150fed043600a881e820700545c64101802a2b2a07fc015161d03ee00a8a7681f300545a640f5802a2bc2079c01511f103be00a896a81db005448540e9802a27d2071c015172d035e00a8a9281ab005455c40d1802a1fea067c0151529033600a8920818f00544d540c3802a276205ec01513d902de00a8982815f00544de40ad802a2662044c015122d01e600a89e480e700544fe406f827647b2023c75f043a01ba01fd1a9147d006e5218756802b005400d40218d0a14ac01086bd00f23dda010c03f0a5602b40ee873d19fa093c010403f815a1cf433e806b10da0c5c76c8c3d007e16f40c7813f23da116c225847f021a01044cc807313f900fe02391ed0cfa14ac03580ad03ba21b439e8cfd049e3b6461e844b08fe040408685c3011200fa023c0ad0e7a19f4295806b03ba21b49548f8d19fa093c61e802b077247b423f8545021a0af404480470856010442a860d01f102b615682af187a07742958f8d04d6062c8f681430cf900fe5b7803e801b01ac001800d216d028e34385c4813b000c2b4409989261a1428f806b1efe1de404c8ab103ae035204cc0b501310256256890c80a301ac1608051245102460038ce0810b19146e0408389ce00aa03ec4f1001d01d608a810e80df0ba4196864d015d01b6001807480c7074c88140578706003a02ac00300ea22ec61482d50cb203ca025d1bb000500fe4fc89e5070a2762016cad70bfa2b52013c1c301ad0096152923a803b196c331864705a9006e03580030239006605c80bd0a95005e26a802a802b0eec0164003801e006c00a800306d619340358019003a2eec00b401d8006193400a801b003a006417382e3009616cc17587af004a3fcc3f184f509d21eca012c36b25821d2200ec0190c9a224c02492c080330074326806b0032004c0128e7d0b9e0b9c17185b305d638ec23a4025a3d2004c00c85770af603a401e87ec8037000c326802523d610dc00d40258c5a000c1b58025003615dc00980fb06be15ea012c003002a16941b585770c9a01ac01285770c5a03a47838e5505622942012c90d20120b0a00ac0030afe007c90c864d002a006c261862e803739f40608134802b006c00e836b00d6009400a80270a5e374408b84b31cfa173c0f7402780d6316c0f28f7d0785005600f801b002a0dac3269193075e35dc013803f01a20d8201fc36b0036007c00a83af1aee464c2fa803f003a0b0c6fe8ded030a0d741008df50095009e1ab80eb05ce37f4112811f05690096015801506d6193403581250a8a18bc7c082bd095a37f41d78025023e0aca012c02b024a151415e801506d6193431784ad075e03d41758f81003e01ac01080d1183500860158bcb17ad00761b5864d00420094037801c804b009c01284571a4900fe00f801500da464a013c36b16e2193401390ed236207e462a892c804b007c00a8b7106d60f0c8aa82270922130c8979193075e0bac013854e80430dac3268025016e0f0c010802f841a12e2010c0e9003a008421c850a804b0dac326802501820ce488e816104720072012c36b005e2dc490c864d00d600941818309007e0b041618fbb06c20b447f9810502b60814081403f86d60034017cb7105d646c404e826910ae22a2012c36b16e2193411c8237018a0074009802505d646c4539885708f900961b5864d04720074006801306d60b0c7dd872f02a615ec1d683c10a5a0d72010cb7102d203fc7dd850a803b2dc400bc0251fe64b02001c003004200741ba8017050d000e0518003005e00fc1758055018206ac0dc83c31b4a15ac2488f0080ab000c0178da500aa028c001802f00d600fc5dd82eb093a015c2ea8d770585015e0518003005e00fc1758817057a01ac2ea802716c603d47348c1b063101560518003005e00fc03582eb0786030c0138340807f) (ReplayFast.packedGroup 6 0x3a42018c01f18ae349c0188d04805f002c6f3822b02d61f0a016c023003e3f7c0968bf6804f033469c40218026008401180bf016a0074878833d057e0b047e4838d02ca3bfc022815f02363f340928060804701ac001833c8043004c00e80bf21e200ac00f809100f5007e005886d0016012c4cd800b2332000a00ec41b001500664cd801390da002a008c00b0d0210c2001c00b00220074337801900da007c009926d1fbe000c035838d008200ac043809920ce01f44f7401f8016004c1618011003201b4936806b000648a400ac17d03c9004e005801900da191c1bb801124da01ac5b882bd0026005400f824303c9007e0358019057a3f7c001838d02a9004e005801900da191c00f837716e2004c87a82bd000601ac24e801124da3d6c2bb803d048e008c010802701be0c0a013c00b00d60044036926d00060e3424e82bd020e056c0f280371fbe1cbc24084030ffe04f4020802b0132013c01d89de804701ac00180328043002c035801100da49b4001838d093a041c0ad80548033002c008926b00160afc1608045002201ac001829d16e219141bb834522b603047628ebc802301ac001838d002201b400bc4991b490056109826680230054008800b0582025415f8b711b0a191442d806880233f7c0084015857e3f7c2ca801180be002c035800300a213b402681e4801b0af413b400b801600dc008800d0eee01b482a400d801600443bb859b002e04c4159800d05e2008c1fc401180c604fc00c801700b2050c00a8633002219b4390802701da011c00b802e8033005c00c802100b2054a010c02d0022002c249802100c601bc03a802d0022002c06e8020805b00b4074800b24d2002c01084931fb20e3c3e080170032018c228402d802e00640058063002a18cc01b803501aa0404016879e806b011c18d802b008e00543198d9c804f018c0238015006a009a010c00d002e000c19e85d51892008c00580370041018e0318071002e0064032800b1f9a00dc0118c490baa027469d4063802e01c400c800b1f9a018a038c00b1f9a00dc0368017026231242ea8e0680cb002c7e68037022e01b4160406380060cf202cd2690015011e00b80ae806b005c0978143002a04c407983170c660c6c06380c3060608b412d402f826205a2013c041002218cc00b9003015d008e00b8088804301b469d4017802e002c01084951fe1008600b82e900160ecc023926100d63f342284017802e00d40054017801601ac7e6808f0a4e00840398027002e038420f8023092601dc031401780421a140058037220201ac3bb801500fe043406887d3021e005c06c402780d6149c3bb8fcd21010086005852700d63f347c680f500162dc4070820d005d005e2ba86330eb60fcc46c88088017002c03580790776005c05e400b808201e401080f3015e008400880270016006402c8635200602da02cc317060a0544010801100b218d40bb802a80170164552871b00160c4c09b834c8043008403c802b000613541dd80bc8043019401080c680cb02bc056806500e2030c28c807880e30aec18582f3067a04ac02c802b05e22eb43ab8e770e0606f40038641198a1722032c2f3067a04ac02c806500e204c415986fa80e30c2c02c8247023e00546238641008203c409990330e061c442fe812680cb0bcc19e812b014e01942fc811f0f7a0bc413481c10baa312469d406582620104185913100e5016602085e100e501560f280f6809f3204641860d18f100be00c802f02c607aa017c019005e0cbc967402f857e0064017804f01d201c40358543011a08e4690404f8a9a00d601b8a14805f03e400c802b01d23b64588807909aa02f200cc035006e00bc02c801500e6045400c815d0aea18cc00c80110f321e443b68d61009e18fc05e4035806a00bc02c8015003200440ae80f0806b00d44d8802b00aa13544d94035803200d418980f2806b016400a8633022a006400887990eda1e8c01780730aea013c31f8055017900be032810d000600bc045803700e2150c081803501c5022e00183bb11bd019602c81150032004400a863301fe03bc18980cf063e059a02cd05505e2286400140218042003202ac3bb001900de02a8e9d002a0eec01b8099008100de23080371d3a0eec02a805900d6175409882b300ca34a201bce9d00aa00dc44780a280f733845fb85c90292380c647407781fa4a2c5238fd480ab124402a8f530ce2369476e405580b2191c04983c109220eec0888119011612bc8f2807700f602e463984cd1d02370402a90c08127022c3238fb520c2024c37982c281273ed41ee80da8117191c24885770c5d01be094811280b30eec00140218032008402c808b0486024c5b8806f02be0c146dd8337012e031429f911f217d025e0ed828280df0064121806f011646dc00c802100b2090c049813105661f1c10880ab076a04e417881351965024e05981d502b21fca045c059003217ec01040638926427c2868fd90a7e45a202cc01903fd014e1528309060a08b418b86f48043057c00c80210c5a18a481740218042149402990bf0a1a0c1418480191b8a0c5c3158533012e2bf42cf85bd02620582029c02100a6149433a801900b214248f7856303160c247d3808b1fea0c1202cc02100a6006424f830922a21c2420040538a7e113c85f4021848600660af80190042)) (q (ReplayFast.packedGroup 6 0x3dc400a83050032000435e80071c7249f461c818719b230b402440018056002400a802d1ee20c1400c8005000600840008cd9029e2fba000c001000600ac0058013001d002601680090032006c0054009801600340148008801b003401580051299003600580291fbd000e0058029001616a401580d30002002c019802d077e00bc00180190046010400682030b7a00444ef89e100ba016c2fe85e6801b002c00d802b001a0b1c0238017063e002c014800b1fbe00cc0028f031299005e00580010056012c009c02901a50036020801d002e19ac00f851b005a00c44b688e30026261400680251329007e000802d13190076000800b00aa005c288802d131a14646c5898a802f0004020800b005a00ac4c68017132600740694017805a00c400b830b130a006e0148002802f00044c685bd1b4200a402b400b801600aa00ac02d00e1002e0058003002a0eec00b80010136139c4f340178002277426d89da8017005c00580010036007c1dd800113ba13544f3401f89ce0eec000801f09b62aea00fc0010086276a00dc04b09ce007a00bc001006601a401e401382be014a000c001006e00ec0194001806a3f3402a80510772000405880bb1ac601f424386050025000633880010521003602085fd132900060278000801300b40114005800a005c0028029006500160008005009a017c028866f007201d4004818300190026016804d00be014403d800506c208ac03a803900da002402280630cde18142dd81fd06ee0b0c0dd809f02fe3632002c005009a017c0288039022e013402f80050ce23efa004c051007219c4032400580120014041804a800b013402f800500a200e4036803f005a029c0de801b12ee263401385a304a5006e026805f000a014401c802d014e06f400d82431cf1006e026805f00a201b401f801b148618d473b831f12d9006e31a806f069e006c38d403f800219c4337804d00d615dc03980811aee0af40308a348013013402f805100f639140168045014e06f44ee863500ce01dc02c803f009a017c028800904a500fe51f803f14960c7c89a86071a5901de188897a80cf013402f8051003d01665488a030bda2912007c04b00de25da002c04d00be0144033802d009a017c0108051008a000c00280591a5a003c6954005800a010406b807880e7007463a407180e2011a037c2a50081016e1d4807300b50196772806e808b01940224061820a18ba02cc0770196018202ac0590001004e0098054807f004c01f400b810a002a03ec013208501ee00990f080f3004c8d440778152002a03ac0130c2d01ce00988c080e3004c1c6406f80263822036c01322dd01ae940800a80d349b40054065802647ea031c01320750186009872480bf196c00540598cb2002a028c6810015013e32b800a809b1914005404b802626c2024c01311cd011e009833c8073004c0f2402f8b9a002a014c5d10015008600982b2803f004c4da401d8ba6002a00acde10015004600e88ec800b004400f80290042001418280150072057c5314015802615340148021000a0c1400a802d071a00bc0158147029e327a017c0130a9a00a40108005060a0054016838d17a22f740a2802a802b004c00a4021802600a40168049071a011c015401f8022007c0244005802600b4002401f803e0eec001401f802600a4017802d071a1534009802b003e008418f861e805f004c1618ec9005a0e34015804b005e327a014c0130056153401691fb008a0cf41c6804d0052327a026c0130056012e0e584e7136101160098f62805f05040a28c7e8023004c022802d005601241c68011062e47ec014802f193e053c0a58bd11c3a31aa017c013005a40849148d5b009a31ac0a68bd08053004c0168141028e051401481ab2452356c0268bc480532f7470e8c7e8023004c016829d00560c140238029028a00bc66a82c900222642017c02b028e050401681a7009a2fa45e282c902fa26344c884d5005e263a014c0130056011c182802d053a0004656804b034e0284619804d17a20534064802918d622e415e8d5b0d3232a407586db196e0954811404d802636440728ec902ad012e009802b193e053c0a58bd118d6393c0088cb7069226d2023c04719790126009802b005a0cf44cd804919d6053c0038bfe8093011c65e802d1c723b945ff814d1921011e0a08147028a32445ff8e5f19d501160098fdf005a008c001802b13362ffc0a3814f029a32f46758ee5192100f6069807d13b900ee775800a806b00dc019c06d000100c60098986803b004c4d8801d005a00c44ee86c9131900c6016898d0026002c018863313620c7c00e84bb06260004036802b038602944628e770a661b744e740318016039c4ef401d803a029c01789da805b012c005401d805600744ef89db0016173493689dd077601f200ec013001626c4319802d13ba0074175802b131a070c0528c1c805f002c00985da805b004c00589b1039218cc2c0800105d600b4540802f183900b600989b1039218cc2f4802c805f432c5bc402d983a2632013c9770be2277a000c00b00960002010c9b11366133c4da401f931e2644267898c8003002c8cc80010046007c0168d372526007c7ef802717ed0006011801f1fbe2fdc013800b004200dc00f8023005a34dc017800100d600747a58481084a00c42aa8049006e) (ReplayFast.packedGroup 0 0x41005a00ac00180210012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29018 : (runProg 6 (evenMask 217) (s29018,get4 s29018 0) p29018).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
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
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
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
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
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
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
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
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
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
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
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
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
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
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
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
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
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
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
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
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u45 := (R u109 Z2295 109)
  have u51 := (R u115 Z2613 115)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s29018 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4500 u117 117),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z859 u89 89),Z5212,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R Z1920 u117 117),Z6854,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u63 Z2839 63)⟩,⟨⟨Z267,(R Z4813 u76 76),Z267,Z267⟩,⟨(R u7 Z1139 7),(R Z5470 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2077 u120 120),Z7080,(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u65 Z424 65),Z4928,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1487,Z5619,Z1487,Z1487⟩,⟨(R u109 Z2334 109),Z7513,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3572⟩,⟨⟨Z683,(R (R (R Z5070 u20 20) u84 84) u120 120),Z683,Z683⟩,⟨Z1724,(R Z5798 u117 117),Z1724,Z1724⟩,Z2560,Z3858⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4733 u20 20) u76 76) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z942 u20 20) u51 51),Z5262,(R (R Z942 u20 20) u51 51),(R (R Z942 u20 20) u51 51)⟩,⟨Z1961,Z6896,Z1961,Z1961⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z306 7),(R Z4842 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1175 71),Z5515,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z7200,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z3359⟩,⟨⟨Z503,Z4977,Z503,Z503⟩,⟨(R u63 Z1563 63),(R Z5668 u117 117),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z7646 u28 28),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3619⟩,⟨⟨(R u7 Z722 7),(R (R Z5105 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1754,Z6029,Z1754,Z1754⟩,(R Z2612 u122 122),Z3881⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4755 u20 20) u76 76) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1073 u117 117),Z5296,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1992 7),Z6937,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u71 Z331 71),(R (R Z4865 u76 76) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R Z5547 u117 117),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨Z2228,Z7270,Z2228,Z2228⟩,Z3428⟩,⟨⟨(R u44 Z550 44),Z5002,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R Z1603 u127 127),(R Z5714 u120 120),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u109 Z2431 109),(R Z7746 u28 28),(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3696⟩,⟨⟨Z769,(R (R Z5128 u20 20) u84 84),Z769,Z769⟩,⟨(R u115 (R u99 Z1808 99) 115),Z6733,(R u115 (R u99 Z1808 99) 115),(R u115 (R u99 Z1808 99) 115)⟩,Z2678,(R Z4044 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R Z4777 u76 76),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨Z1108,Z5443,Z1108,Z1108⟩,⟨Z2041,Z7007,Z2041,Z2041⟩,(R (R Z3121 u108 108) u122 122)⟩,⟨⟨(R u71 Z363 71),(R (R Z4904 u20 20) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1389 u89 89),(R Z5594 u117 117),(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨(R u44 Z2252 44),(R Z7444 u28 28),(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3500⟩,⟨⟨Z637,(R Z5038 u117 117),Z637,Z637⟩,⟨(R Z1654 u94 94),(R Z5750 u120 120),(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2489,Z3782⟩,⟨⟨(R Z805 u76 76),(R (R (R Z5153 u20 20) u84 84) u117 117),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u99 Z1850 99),Z6794,(R u99 Z1850 99),(R u99 Z1850 99)⟩,(R u62 Z2774 62),(R (R (R Z4180 u20 20) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4564,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z888 u20 20) u26 26),Z5233,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1931,Z6876,Z1931,Z1931⟩,Z2882⟩,⟨⟨Z287,(R Z4819 u76 76),Z287,Z287⟩,⟨(R u7 Z1146 7),(R Z5477 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2081 u120 120),Z7098,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3318⟩,⟨⟨Z440,(R Z4934 u120 120),Z440,Z440⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z5632,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z7568 u28 28),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3589⟩,⟨⟨(R Z701 u94 94),(R (R Z5090 u20 20) u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1735,(R Z5804 u120 120),Z1735,Z1735⟩,Z2585,Z3862⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4738 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u115 Z961 115),Z5268,(R u115 Z961 115),(R u115 Z961 115)⟩,⟨Z1966,Z6901,Z1966,Z1966⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z314 7),(R Z4847 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1205 u20 20),Z5525,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u44 Z2151 44),Z7210,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3376⟩,⟨⟨Z517,Z4984,Z517,Z517⟩,⟨(R u63 Z1569 63),Z5674,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u126 Z2388 126),(R Z7695 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3661⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5112 u20 20) u84 84) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1759,(R Z6493 u28 28),Z1759,Z1759⟩,(R u115 (R u99 Z2645 99) 115),Z3886⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4759 u20 20) u76 76) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1077,(R (R Z5307 u117 117) u120 120),Z1077,Z1077⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6957,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z335 7),(R (R Z4872 u76 76) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1358,(R Z5556 u120 120),Z1358,Z1358⟩,⟨Z2234,Z7298,Z2234,Z2234⟩,Z3445⟩,⟨⟨Z557,(R Z5009 u120 120),Z557,Z557⟩,⟨Z1614,(R Z5721 u117 117),Z1614,Z1614⟩,⟨(R u109 Z2440 109),(R Z7768 u28 28),(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3732⟩,⟨⟨Z774,(R (R (R Z5134 u20 20) u84 84) u117 117),Z774,Z774⟩,⟨Z1830,Z6749,Z1830,Z1830⟩,(R (R Z2690 u20 20) u51 51),(R (R Z4124 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4782 u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1115,Z5448,Z1115,Z1115⟩,⟨Z2052,Z7044,Z2052,Z2052⟩,(R u62 Z3192 62)⟩,⟨⟨(R u71 Z367 71),(R (R Z4909 u20 20) u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u90 Z1421 90),Z5601,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u44 Z2256 44),(R Z7451 u28 28),(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3506⟩,⟨⟨Z652,(R (R Z5051 u117 117) u120 120),Z652,Z652⟩,⟨(R u1 Z1666 1),(R Z5758 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2501 u108 108),Z3803⟩,⟨⟨(R Z809 u76 76),(R (R Z5159 u20 20) u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1857,Z6813,Z1857,Z1857⟩,(R u62 Z2783 62),Z4220⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4576 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u90 Z899 90),Z5241,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1950,Z6887,Z1950,Z1950⟩,Z2897⟩,⟨⟨Z292,(R Z4829 u76 76),Z292,Z292⟩,⟨(R u71 Z1161 71),(R Z5491 u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2112 121),Z7140,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3335⟩,⟨⟨(R u90 Z476 90),Z4957,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u62 Z1515 62),Z5653,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2348,(R Z7591 u28 28),Z2348,Z2348⟩,Z3596⟩,⟨⟨Z705,(R (R Z5095 u20 20) u84 84),Z705,Z705⟩,⟨Z1741,(R Z5840 u120 120),Z1741,Z1741⟩,Z2596,Z3873⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4744 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1044,(R Z5274 u120 120),Z1044,Z1044⟩,⟨Z1973,Z6908,Z1973,Z1973⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z318 71),(R Z4853 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1229 u84 84),Z5530,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z7228 u28 28),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,Z3385⟩,⟨⟨Z538,Z4991,Z538,Z538⟩,⟨Z1582,Z5691,Z1582,Z1582⟩,⟨(R u126 Z2394 126),Z7710,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3670⟩,⟨⟨(R u71 Z745 71),(R (R Z5117 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1763,Z6713,Z1763,Z1763⟩,(R u115 (R u99 Z2651 99) 115),(R Z4004 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,Z5421,Z1082,Z1082⟩,⟨(R u71 Z2018 71),Z6980,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3071⟩,⟨⟨(R u7 Z339 7),(R (R Z4885 u76 76) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1373,(R Z5574 u120 120),Z1373,Z1373⟩,⟨(R u44 Z2244 44),(R Z7360 u28 28),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3458⟩,⟨⟨Z599,(R Z5017 u117 117),Z599,Z599⟩,⟨Z1637,(R Z5734 u117 117),Z1637,Z1637⟩,⟨(R u44 Z2459 44),Z7789,(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3757⟩,⟨⟨Z783,(R (R Z5141 u20 20) u84 84),Z783,Z783⟩,⟨Z1834,Z6759,Z1834,Z1834⟩,(R u115 Z2700 115),(R (R Z4144 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4802 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1124 u94 94),Z5455,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2056,Z7056,Z2056,Z2056⟩,(R u126 Z3202 126)⟩,⟨⟨Z386,(R (R Z4914 u20 20) u84 84),Z386,Z386⟩,⟨(R (R Z1445 u76 76) u84 84),Z5606,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u44 Z2260 44),Z7466,(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3522⟩,⟨⟨Z656,(R (R Z5060 u20 20) u84 84),Z656,Z656⟩,⟨(R u65 Z1695 65),Z5772,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2506 u108 108),Z3824⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1871,Z6831,Z1871,Z1871⟩,(R u62 Z2790 62),Z4336⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4665,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 Z910 90),Z5251,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1955,(R Z6891 u28 28),Z1955,Z1955⟩,(R u57 Z2933 57)⟩,⟨⟨Z296,(R Z4836 u76 76),Z296,Z296⟩,⟨(R u71 Z1169 71),Z5510,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z7191,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,Z3352⟩,⟨⟨(R u90 Z486 90),Z4968,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1554,Z5661,Z1554,Z1554⟩,⟨(R u62 Z2365 62),(R Z7596 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3614⟩,⟨⟨(R u7 Z714 7),(R (R Z5100 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1749,(R (R Z5857 u117 117) u120 120),Z1749,Z1749⟩,(R Z2607 u122 122),Z3877⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4749 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1054,Z5283,Z1054,Z1054⟩,⟨Z1977,Z6923,Z1977,Z1977⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u71 Z324 71),(R Z4859 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5540,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R Z2188 u108 108) u122 122),(R Z7248 u28 28),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,Z3422⟩,⟨⟨(R (R Z544 u67 67) u76 76),Z4996,(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1591,(R Z5705 u120 120),Z1591,Z1591⟩,⟨(R u63 Z2418 63),(R Z7736 u28 28),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3690⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u115 (R u99 Z1797 99) 115),Z6719,(R u115 (R u99 Z1797 99) 115),(R u115 (R u99 Z1797 99) 115)⟩,(R u115 (R u99 Z2659 99) 115),(R Z4027 u76 76)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4772 u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1098,Z5433,Z1098,Z1098⟩,⟨(R u71 Z2023 71),(R Z6993 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3115⟩,⟨⟨(R u7 Z343 7),(R (R Z4891 u76 76) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1384,Z5588,Z1384,Z1384⟩,⟨(R u44 Z2248 44),Z7435,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3472⟩,⟨⟨Z628,Z5023,Z628,Z628⟩,⟨Z1649,(R Z5740 u120 120),Z1649,Z1649⟩,⟨(R u44 Z2472 44),Z7846,(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3775⟩,⟨⟨Z798,(R (R Z5146 u20 20) u84 84),Z798,Z798⟩,⟨(R u44 Z1838 44),(R Z6783 u28 28),(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R Z2740 u61 61),(R (R Z4168 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4807 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1129,Z5464,Z1129,Z1129⟩,⟨Z2067,Z7071,Z2067,Z2067⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z398 1),(R (R Z4919 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1469 u61 61),(R Z5613 u117 117),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u44 Z2267 44),Z7488,(R u44 Z2267 44),(R u44 Z2267 44)⟩,Z3546⟩,⟨⟨Z677,(R (R Z5064 u20 20) u84 84),Z677,Z677⟩,⟨(R u65 Z1703 65),(R (R Z5783 u117 117) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2541 121),Z3829⟩,⟨⟨(R u65 Z847 65),(R (R Z5181 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1897 u45 45),(R Z6840 u28 28),(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R u126 Z2818 126),Z4380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4540 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z864,Z5215,Z864,Z864⟩,⟨Z1924,Z6858,Z1924,Z1924⟩,(R Z2848 u51 51)⟩,⟨⟨Z268,(R Z4814 u76 76),Z268,Z268⟩,⟨(R u7 Z1141 7),Z5471,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2078,Z7081,Z2078,Z2078⟩,(R u126 Z3303 126)⟩,⟨⟨(R u65 Z428 65),Z4930,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),(R Z5621 u117 117),(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨(R u109 Z2336 109),Z7520,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3574⟩,⟨⟨Z689,(R (R Z5071 u20 20) u84 84),Z689,Z689⟩,⟨Z1726,(R Z5799 u120 120),Z1726,Z1726⟩,Z2576,Z3859⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4734 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z943 u51 51),(R Z5264 u117 117),(R Z943 u51 51),(R Z943 u51 51)⟩,⟨Z1962,Z6898,Z1962,Z1962⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z308 7),(R Z4843 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1182,Z5519,Z1182,Z1182⟩,⟨Z2136,Z7203,Z2136,Z2136⟩,Z3372⟩,⟨⟨Z512,Z4980,Z512,Z512⟩,⟨Z1564,(R Z5669 u120 120),Z1564,Z1564⟩,⟨(R u126 (R u109 Z2382 109) 126),(R Z7650 u28 28),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3620⟩,⟨⟨(R u7 Z723 7),(R (R Z5108 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1755,Z6245,Z1755,Z1755⟩,(R u115 Z2640 115),Z3882⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1074 u117 117),(R Z5299 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1993 7),Z6938,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z332 71),(R Z4866 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R Z5548 u120 120),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨(R u99 Z2230 99),Z7271,(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3430⟩,⟨⟨Z551,Z5005,Z551,Z551⟩,⟨(R Z1604 u127 127),Z5715,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2432,(R Z7754 u28 28),Z2432,Z2432⟩,Z3708⟩,⟨⟨Z770,(R (R Z5129 u20 20) u84 84),Z770,Z770⟩,⟨(R u99 (R Z1813 u67 67) 99),Z6739,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,Z2680,(R (R Z4052 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z4778 u76 76),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1109,Z5444,Z1109,Z1109⟩,⟨Z2042,Z7014,Z2042,Z2042⟩,(R (R Z3123 u108 108) u122 122)⟩,⟨⟨(R u71 Z364 71),(R (R Z4906 u20 20) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1390 u89 89),Z5596,(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨(R u44 Z2253 44),(R Z7445 u28 28),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3501⟩,⟨⟨(R u109 Z641 109),Z5040,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R Z1655 u94 94),Z5754,(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z2490,Z3799⟩,⟨⟨(R Z806 u76 76),(R (R (R Z5154 u20 20) u84 84) u120 120),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u99 Z1851 99),Z6795,(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R u62 Z2777 62),(R (R Z4184 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4565,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z890 u20 20) u26 26),Z5237,(R (R Z890 u20 20) u26 26),(R (R Z890 u20 20) u26 26)⟩,⟨Z1936,Z6884,Z1936,Z1936⟩,Z2884⟩,⟨⟨Z288,(R (R Z4822 u76 76) u117 117),Z288,Z288⟩,⟨(R u7 Z1148 7),Z5479,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2082 u120 120),(R Z7108 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3326⟩,⟨⟨Z453,Z4935,Z453,Z453⟩,⟨(R u62 Z1504 62),(R Z5634 u117 117),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z7578 u28 28),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3591⟩,⟨⟨(R Z702 u94 94),(R (R Z5091 u20 20) u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1738,(R Z5812 u117 117),Z1738,Z1738⟩,Z2586,Z3864⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4739 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z964 u67 67) u84 84),Z5270,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1969,Z6903,Z1969,Z1969⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z315 7),(R Z4849 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1207 u20 20),Z5526,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2161,(R Z7217 u28 28),Z2161,Z2161⟩,Z3380⟩,⟨⟨Z518,Z4985,Z518,Z518⟩,⟨Z1574,(R Z5676 u117 117),Z1574,Z1574⟩,⟨(R u126 Z2390 126),Z7700,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3663⟩,⟨⟨(R u71 Z739 71),(R (R Z5113 u20 20) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1760,Z6497,Z1760,Z1760⟩,(R u115 Z2646 115),(R Z3976 u76 76)⟩⟩,⟨⟨⟨Z87,(R (R (R Z4761 u20 20) u76 76) u84 84),Z87,Z87⟩,⟨Z1078,(R Z5308 u117 117),Z1078,Z1078⟩,⟨(R u71 Z2012 71),(R Z6961 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 (R u115 Z3058 115) 121)⟩,⟨⟨(R u7 Z336 7),(R (R Z4873 u76 76) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1363 u28 28),Z5557,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u99 Z2235 99),Z7299,(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3446⟩,⟨⟨(R u44 Z559 44),Z5010,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5722 u120 120),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R Z2452 u127 127),Z7774,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3750⟩,⟨⟨Z777,(R (R (R Z5135 u20 20) u84 84) u120 120),Z777,Z777⟩,⟨Z1831,Z6753,Z1831,Z1831⟩,(R (R Z2691 u20 20) u51 51),(R (R Z4131 u20 20) u84 84)⟩⟩,⟨⟨⟨Z194,(R Z4799 u76 76),Z194,Z194⟩,⟨Z1118,(R Z5450 u117 117),Z1118,Z1118⟩,⟨Z2053,Z7048,Z2053,Z2053⟩,(R u62 Z3193 62)⟩,⟨⟨(R u71 Z368 71),(R (R Z4910 u20 20) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u90 Z1424 90),Z5602,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u44 Z2257 44),Z7456,(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3517⟩,⟨⟨Z653,(R Z5054 u120 120),Z653,Z653⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5759,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,(R Z2502 u108 108),Z3805⟩,⟨⟨(R Z810 u76 76),(R (R (R Z5162 u20 20) u84 84) u120 120),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1860,Z6818,Z1860,Z1860⟩,(R u62 Z2786 62),Z4228⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4580 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 Z907 90),Z5245,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1951,Z6888,Z1951,Z1951⟩,(R Z2899 u64 64)⟩,⟨⟨Z293,(R Z4831 u76 76),Z293,Z293⟩,⟨(R u71 Z1163 71),Z5492,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z7143,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,Z3339⟩,⟨⟨(R u90 Z483 90),Z4959,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u62 Z1516 62),Z5654,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u62 Z2360 62),(R Z7592 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3609⟩,⟨⟨(R u7 Z707 7),(R (R Z5096 u20 20) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1743,Z5841,Z1743,Z1743⟩,Z2598,Z3874⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4745 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1046,Z5275,Z1046,Z1046⟩,⟨Z1974,Z6912,Z1974,Z1974⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z320 71),(R (R Z4855 u76 76) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5532,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z7238 u28 28),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,Z3386⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z4992,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1584,Z5696,Z1584,Z1584⟩,⟨Z2401,Z7724,Z2401,Z2401⟩,Z3671⟩,⟨⟨(R u71 Z746 71),(R (R Z5118 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1764,Z6715,Z1764,Z1764⟩,(R u115 (R u99 Z2655 99) 115),(R Z4012 u76 76)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4766 u20 20) u76 76) u84 84),Z141,Z141⟩,⟨Z1087,Z5424,Z1087,Z1087⟩,⟨(R u71 Z2019 71),Z6983,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u7 Z340 7),(R (R Z4886 u76 76) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1374,(R (R Z5581 u117 117) u120 120),Z1374,Z1374⟩,⟨(R u44 Z2245 44),(R Z7413 u28 28),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3469⟩,⟨⟨Z620,(R Z5018 u120 120),Z620,Z620⟩,⟨Z1638,(R Z5735 u120 120),Z1638,Z1638⟩,⟨(R u44 Z2461 44),Z7806,(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3759⟩,⟨⟨Z787,(R (R Z5142 u20 20) u84 84),Z787,Z787⟩,⟨(R u44 Z1835 44),Z6762,(R u44 Z1835 44),(R u44 Z1835 44)⟩,Z2706,(R (R Z4152 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4803 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1126 u94 94),Z5457,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2057,Z7059,Z2057,Z2057⟩,(R u126 Z3207 126)⟩,⟨⟨Z387,(R (R Z4915 u20 20) u84 84),Z387,Z387⟩,⟨Z1447,Z5608,Z1447,Z1447⟩,⟨(R u44 Z2261 44),Z7467,(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3524⟩,⟨⟨Z657,(R (R Z5061 u20 20) u84 84),Z657,Z657⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5775 u117 117),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,Z2507,Z3825⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5175 u20 20) u84 84) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1893 u45 45),Z6834,(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R u62 Z2792 62),Z4344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4668,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z913 u84 84),(R Z5254 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1956,Z6892,Z1956,Z1956⟩,(R u57 Z2937 57)⟩,⟨⟨Z298,(R Z4838 u76 76),Z298,Z298⟩,⟨(R u71 Z1171 71),Z5511,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2123 121),(R Z7192 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3353⟩,⟨⟨(R Z488 u76 76),Z4969,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u63 Z1557 63),Z5663,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u62 Z2367 62),Z7603,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3615⟩,⟨⟨(R u7 Z716 7),(R (R Z5102 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1750,(R Z5858 u117 117),Z1750,Z1750⟩,(R Z2608 u122 122),Z3878⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1060,Z5292,Z1060,Z1060⟩,⟨(R u7 Z1981 7),Z6924,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z325 71),(R Z4861 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1248 57),Z5542,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2189,(R Z7255 u28 28),Z2189,Z2189⟩,Z3424⟩,⟨⟨(R Z545 u67 67),(R Z4998 u117 117),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1600,Z5710,Z1600,Z1600⟩,⟨(R Z2423 u45 45),(R Z7739 u28 28),(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3691⟩,⟨⟨Z754,(R (R (R Z5124 u20 20) u84 84) u120 120),Z754,Z754⟩,⟨(R u115 (R u99 Z1799 99) 115),Z6720,(R u115 (R u99 Z1799 99) 115),(R u115 (R u99 Z1799 99) 115)⟩,(R u115 Z2661 115),(R (R Z4033 u76 76) u117 117)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4773 u76 76),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1100,Z5434,Z1100,Z1100⟩,⟨Z2030,(R Z6995 u28 28),Z2030,Z2030⟩,(R (R Z3118 u108 108) u122 122)⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4898 u76 76) u117 117) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1386,Z5589,Z1386,Z1386⟩,⟨(R u44 Z2249 44),Z7439,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3489⟩,⟨⟨Z631,(R Z5025 u117 117),Z631,Z631⟩,⟨Z1650,Z5741,Z1650,Z1650⟩,(R Z2478 u64 64),Z3776⟩,⟨⟨Z799,(R (R Z5148 u20 20) u84 84),Z799,Z799⟩,⟨(R u99 Z1845 99),Z6784,(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R Z2741 u61 61),(R (R (R Z4176 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4809 u76 76) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),Z5466,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2069,Z7073,Z2069,Z2069⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z415 65),Z4922,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1470 u61 61),(R Z5614 u120 120),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u109 Z2323 109),(R Z7491 u28 28),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3547⟩,⟨⟨Z678,(R (R Z5066 u20 20) u84 84),Z678,Z678⟩,⟨(R u65 Z1704 65),(R Z5784 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2542 121),Z3830⟩,⟨⟨(R u65 Z849 65),(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u109 Z1899 109),(R Z6843 u28 28),(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R (R Z2821 u117 117) u120 120),Z4416⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4548,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z885 u20 20) u26 26),Z5225,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1925,Z6861,Z1925,Z1925⟩,(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨⟨Z269,(R Z4816 u76 76),Z269,Z269⟩,⟨(R u7 Z1143 7),Z5474,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2079 u120 120),Z7086,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u65 Z431 65),Z4931,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),(R Z5622 u120 120),(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨(R u109 Z2339 109),(R Z7522 u28 28),(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3575⟩,⟨⟨Z691,(R (R Z5088 u20 20) u84 84),Z691,Z691⟩,⟨Z1729,Z5800,Z1729,Z1729⟩,Z2581,Z3860⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4736 u76 76),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z954,(R Z5265 u120 120),Z954,Z954⟩,⟨Z1963,Z6899,Z1963,Z1963⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z309 7),(R (R Z4845 u76 76) u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1197,Z5522,Z1197,Z1197⟩,⟨Z2141,Z7204,Z2141,Z2141⟩,Z3373⟩,⟨⟨Z514,Z4981,Z514,Z514⟩,⟨Z1565,Z5670,Z1565,Z1565⟩,⟨(R u126 (R u109 Z2384 109) 126),Z7659,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3633⟩,⟨⟨(R u7 Z725 7),(R (R Z5109 u20 20) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1757,(R Z6309 u28 28),Z1757,Z1757⟩,(R u115 (R u99 Z2642 99) 115),Z3883⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1075 u117 117),(R Z5300 u120 120),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1997 7),Z6944,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 (R u115 Z3046 115) 121)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4869 u76 76),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5552,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u99 Z2232 99),Z7294,(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3441⟩,⟨⟨(R u44 Z553 44),Z5006,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R Z1605 u127 127),Z5718,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2434,(R Z7757 u28 28),Z2434,Z2434⟩,Z3713⟩,⟨⟨Z771,(R (R Z5131 u20 20) u84 84),Z771,Z771⟩,⟨Z1818,Z6743,Z1818,Z1818⟩,Z2683,(R Z4108 u117 117)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z4780 u76 76) u117 117),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1112,Z5445,Z1112,Z1112⟩,⟨Z2044,Z7037,Z2044,Z2044⟩,(R u62 Z3189 62)⟩,⟨⟨(R u71 Z365 71),(R (R Z4907 u20 20) u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1391 u89 89),Z5598,(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨(R u44 Z2254 44),(R Z7447 u28 28),(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3503⟩,⟨⟨(R u109 Z644 109),(R Z5043 u117 117),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1656 u94 94),Z5755,(R Z1656 u94 94),(R Z1656 u94 94)⟩,Z2495,Z3800⟩,⟨⟨(R Z807 u76 76),(R (R Z5155 u20 20) u84 84),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u99 Z1854 99),Z6797,(R u99 Z1854 99),(R u99 Z1854 99)⟩,(R u62 Z2780 62),Z4197⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4567,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u90 Z895 90),Z5238,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1937,Z6885,Z1937,Z1937⟩,Z2885⟩,⟨⟨Z289,(R Z4826 u76 76),Z289,Z289⟩,⟨(R u7 Z1149 7),Z5488,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2083,Z7119,Z2083,Z2083⟩,Z3328⟩,⟨⟨(R u90 Z472 90),Z4954,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u62 Z1509 62),Z5636,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z7588 u28 28),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3593⟩,⟨⟨(R Z703 u94 94),(R (R Z5092 u20 20) u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1739,(R Z5814 u120 120),Z1739,Z1739⟩,Z2589,Z3866⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4741 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,Z5271,Z1023,Z1023⟩,⟨Z1971,Z6905,Z1971,Z1971⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z316 7),(R Z4850 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1210,(R Z5528 u117 117),Z1210,Z1210⟩,⟨Z2171,Z7222,Z2171,Z2171⟩,Z3382⟩,⟨⟨Z519,(R Z4987 u117 117),Z519,Z519⟩,⟨Z1580,(R Z5677 u120 120),Z1580,Z1580⟩,⟨(R u126 Z2391 126),Z7703,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3665⟩,⟨⟨(R u71 Z740 71),(R (R Z5115 u20 20) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1761,(R Z6533 u28 28),Z1761,Z1761⟩,(R u115 (R u99 Z2647 99) 115),(R (R (R Z3980 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,(R Z5310 u120 120),Z1079,Z1079⟩,⟨(R u71 Z2013 71),(R Z6972 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 (R u115 Z3059 115) 121)⟩,⟨⟨(R u7 Z337 7),(R Z4874 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1364 u28 28),Z5566,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2238 u108 108),(R Z7322 u28 28),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3452⟩,⟨⟨(R u44 Z561 44),Z5014,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5723,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2454,Z7775,Z2454,Z2454⟩,Z3754⟩,⟨⟨Z779,(R (R Z5136 u20 20) u84 84),Z779,Z779⟩,⟨(R u44 Z1832 44),(R Z6754 u28 28),(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u115 Z2694 115),(R (R Z4132 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4800 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1121,(R Z5451 u120 120),Z1121,Z1121⟩,⟨Z2054,Z7051,Z2054,Z2054⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u71 Z369 71),(R (R Z4911 u20 20) u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1427,(R Z5604 u117 117),Z1427,Z1427⟩,⟨(R u44 Z2258 44),Z7458,(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3519⟩,⟨⟨Z654,(R (R Z5058 u20 20) u84 84),Z654,Z654⟩,⟨(R u65 Z1692 65),(R Z5770 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2503 u108 108),Z3806⟩,⟨⟨Z811,(R (R Z5163 u20 20) u84 84),Z811,Z811⟩,⟨Z1863,(R Z6829 u28 28),Z1863,Z1863⟩,(R u62 Z2787 62),Z4248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4584,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 Z908 90),Z5248,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1953,Z6889,Z1953,Z1953⟩,(R Z2900 u64 64)⟩,⟨⟨Z294,(R Z4832 u76 76),Z294,Z294⟩,⟨(R u71 Z1165 71),(R Z5506 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2117 121),Z7158,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3341⟩,⟨⟨Z484,Z4960,Z484,Z484⟩,⟨(R u62 Z1520 62),Z5656,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2362 62),(R Z7594 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3611⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1744,(R (R Z5847 u117 117) u120 120),Z1744,Z1744⟩,Z2602,Z3875⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4747 u76 76) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1049,Z5278,Z1049,Z1049⟩,⟨Z1975,Z6919,Z1975,Z1975⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z321 71),(R (R Z4856 u76 76) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5535,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2186 u108 108) u122 122),Z7239,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3388⟩,⟨⟨(R (R Z541 u67 67) u76 76),Z4993,(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1585,(R (R Z5702 u117 117) u120 120),Z1585,Z1585⟩,⟨(R u63 Z2407 63),Z7730,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3672⟩,⟨⟨(R u71 Z748 71),(R (R Z5120 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u99 Z1793 99),Z6716,(R u99 Z1793 99),(R u99 Z1793 99)⟩,(R u115 (R u99 Z2656 99) 115),(R Z4016 u76 76)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4769 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1088,Z5429,Z1088,Z1088⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6990,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,Z3102⟩,⟨⟨(R u7 Z341 7),(R Z4887 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1375,(R Z5582 u117 117),Z1375,Z1375⟩,⟨(R u44 Z2246 44),Z7418,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3470⟩,⟨⟨(R Z621 u45 45),Z5019,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1639,Z5736,Z1639,Z1639⟩,⟨Z2463,Z7810,Z2463,Z2463⟩,Z3762⟩,⟨⟨Z788,(R (R (R Z5144 u20 20) u84 84) u117 117),Z788,Z788⟩,⟨(R u44 Z1836 44),Z6764,(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R (R Z2718 u84 84) u120 120),(R (R Z4156 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4804 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1127 u94 94),Z5458,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2058,Z7060,Z2058,Z2058⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1449,Z5610,Z1449,Z1449⟩,⟨(R u44 Z2262 44),Z7481,(R u44 Z2262 44),(R u44 Z2262 44)⟩,Z3531⟩,⟨⟨Z663,(R (R Z5062 u20 20) u84 84),Z663,Z663⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5776 u120 120),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,(R u57 Z2512 57),Z3826⟩,⟨⟨(R u65 Z840 65),(R (R Z5176 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1894,Z6837,Z1894,Z1894⟩,(R u126 Z2815 126),(R Z4356 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4716 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z938 u20 20),(R Z5255 u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1957,Z6893,Z1957,Z1957⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z304 7),(R Z4839 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1172 71),Z5512,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2125 121),Z7193,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3355⟩,⟨⟨Z493,Z4970,Z493,Z493⟩,⟨Z1558,Z5665,Z1558,Z1558⟩,⟨(R u62 Z2368 62),Z7634,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3616⟩,⟨⟨(R u7 Z719 7),(R (R Z5103 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1752,(R Z5860 u120 120),Z1752,Z1752⟩,(R Z2610 u122 122),Z3879⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4753 u20 20) u76 76) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1070,(R Z5294 u117 117),Z1070,Z1070⟩,⟨(R u7 Z1986 7),Z6934,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z326 71),(R Z4862 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u90 Z1328 90),Z5544,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u44 Z2196 44),Z7260,(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3425⟩,⟨⟨Z547,(R Z4999 u120 120),Z547,Z547⟩,⟨(R Z1601 u127 127),Z5711,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u109 Z2428 109),(R Z7742 u28 28),(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3692⟩,⟨⟨Z758,(R (R Z5125 u20 20) u84 84),Z758,Z758⟩,⟨(R u115 (R u99 Z1803 99) 115),Z6731,(R u115 (R u99 Z1803 99) 115),(R u115 (R u99 Z1803 99) 115)⟩,Z2666,(R (R Z4035 u76 76) u117 117)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4774 u76 76),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1103,Z5436,Z1103,Z1103⟩,⟨Z2032,(R Z6996 u28 28),Z2032,Z2032⟩,(R Z3119 u122 122)⟩,⟨⟨(R u71 Z361 71),(R (R Z4899 u76 76) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1387,Z5591,Z1387,Z1387⟩,⟨(R u44 Z2250 44),Z7442,(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3491⟩,⟨⟨(R u109 Z632 109),Z5027,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1651,(R (R Z5747 u117 117) u120 120),Z1651,Z1651⟩,Z2482,Z3778⟩,⟨⟨Z800,(R (R Z5150 u20 20) u84 84),Z800,Z800⟩,⟨(R u99 Z1847 99),Z6788,(R u99 Z1847 99),(R u99 Z1847 99)⟩,(R Z2744 u61 61),(R (R (R Z4177 u20 20) u84 84) u120 120)⟩⟩,⟨⟨⟨Z247,(R (R Z4810 u76 76) u120 120),Z247,Z247⟩,⟨(R u7 Z1135 7),Z5467,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2071,Z7074,Z2071,Z2071⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z418 65),Z4925,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1471 u61 61),Z5615,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u109 Z2325 109),Z7503,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3550⟩,⟨⟨Z679,(R (R Z5067 u20 20) u84 84),Z679,Z679⟩,⟨Z1712,(R Z5786 u120 120),Z1712,Z1712⟩,(R u121 (R u115 Z2547 115) 121),Z3835⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u109 Z1902 109),(R Z6846 u28 28),(R u109 Z1902 109),(R u109 Z1902 109)⟩,(R u63 Z2827 63),Z4436⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4556,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z887 u20 20),Z5228,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1928,Z6862,Z1928,Z1928⟩,Z2879⟩,⟨⟨Z270,(R Z4817 u76 76),Z270,Z270⟩,⟨(R u7 Z1145 7),Z5475,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2080 u120 120),(R Z7097 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R Z436 u89 89),(R Z4933 u117 117),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5623,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R u109 Z2342 109) u125 125),Z7537,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3579⟩,⟨⟨(R Z699 u94 94),(R (R Z5089 u20 20) u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1734,(R Z5803 u117 117),Z1734,Z1734⟩,Z2582,Z3861⟩⟩,⟨⟨⟨Z35,(R Z4737 u76 76),Z35,Z35⟩,⟨(R u115 Z958 115),Z5266,(R u115 Z958 115),(R u115 Z958 115)⟩,⟨Z1965,Z6900,Z1965,Z1965⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u7 Z310 7),(R (R Z4846 u76 76) u120 120),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1203 u20 20),Z5523,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u44 Z2147 44),Z7206,(R u44 Z2147 44),(R u44 Z2147 44)⟩,Z3375⟩,⟨⟨Z515,Z4982,Z515,Z515⟩,⟨(R u63 Z1566 63),Z5673,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u126 Z2386 126),(R Z7688 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3635⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5111 u20 20) u84 84) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1758,Z6329,Z1758,Z1758⟩,(R u115 Z2644 115),Z3884⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4758 u20 20) u76 76) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1076,Z5301,Z1076,Z1076⟩,⟨(R u71 Z2007 71),Z6950,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z3047 121)⟩,⟨⟨Z334,(R Z4870 u76 76),Z334,Z334⟩,⟨Z1341,(R Z5555 u117 117),Z1341,Z1341⟩,⟨(R u99 Z2233 99),Z7295,(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3443⟩,⟨⟨(R u44 Z555 44),(R Z5008 u117 117),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1606,Z5719,Z1606,Z1606⟩,⟨(R u109 Z2438 109),(R Z7761 u28 28),(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3729⟩,⟨⟨Z772,(R (R Z5132 u20 20) u84 84),Z772,Z772⟩,⟨(R u44 Z1829 44),Z6746,(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R (R Z2689 u20 20) u51 51),(R Z4112 u120 120)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R (R Z4781 u76 76) u120 120),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨Z1114,Z5447,Z1114,Z1114⟩,⟨Z2047,Z7038,Z2047,Z2047⟩,(R u62 Z3191 62)⟩,⟨⟨(R u71 Z366 71),(R (R Z4908 u20 20) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1393 u89 89),Z5599,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R u44 Z2255 44),(R Z7448 u28 28),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3505⟩,⟨⟨Z646,(R Z5044 u120 120),Z646,Z646⟩,⟨(R Z1658 u94 94),(R Z5757 u117 117),(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z2500,Z3801⟩,⟨⟨Z808,(R (R Z5158 u20 20) u84 84),Z808,Z808⟩,⟨Z1856,(R Z6808 u28 28),Z1856,Z1856⟩,(R u62 Z2781 62),Z4216⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4568,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z897,Z5240,Z897,Z897⟩,⟨Z1948,Z6886,Z1948,Z1948⟩,Z2888⟩,⟨⟨Z291,(R Z4828 u76 76),Z291,Z291⟩,⟨(R u71 Z1158 71),(R Z5490 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2086 57),(R Z7128 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3333⟩,⟨⟨Z473,Z4955,Z473,Z473⟩,⟨(R u62 Z1510 62),(R Z5650 u120 120),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z7589 u28 28),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3594⟩,⟨⟨(R Z704 u94 94),(R (R Z5093 u20 20) u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1740,(R Z5839 u117 117),Z1740,Z1740⟩,Z2590,Z3868⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4742 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1032,(R Z5273 u117 117),Z1032,Z1032⟩,⟨Z1972,Z6906,Z1972,Z1972⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩,⟨⟨(R u7 Z317 7),(R Z4852 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1222,(R Z5529 u120 120),Z1222,Z1222⟩,⟨Z2180,Z7227,Z2180,Z2180⟩,Z3384⟩,⟨⟨Z535,Z4989,Z535,Z535⟩,⟨Z1581,Z5678,Z1581,Z1581⟩,⟨(R u126 Z2393 126),Z7707,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3668⟩,⟨⟨(R u71 Z742 71),(R (R Z5116 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1762,(R Z6557 u28 28),Z1762,Z1762⟩,(R u115 (R u99 Z2649 99) 115),(R Z4000 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1081,Z5419,Z1081,Z1081⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6973,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u7 Z338 7),(R Z4883 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1372,(R Z5568 u117 117),Z1372,Z1372⟩,⟨(R u44 Z2243 44),(R Z7333 u28 28),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3456⟩,⟨⟨(R u44 Z564 44),Z5015,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5732,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u44 Z2455 44),Z7788,(R u44 Z2455 44),(R u44 Z2455 44)⟩,Z3756⟩,⟨⟨Z780,(R (R Z5138 u20 20) u84 84),Z780,Z780⟩,⟨(R u44 Z1833 44),Z6755,(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u115 Z2695 115),(R (R Z4136 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4801 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1123 u94 94),Z5452,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2055,Z7055,Z2055,Z2055⟩,(R u126 Z3201 126)⟩,⟨⟨(R u71 Z370 71),(R (R Z4912 u20 20) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u90 Z1433 90),(R Z5605 u120 120),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u44 Z2259 44),Z7459,(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3521⟩,⟨⟨Z655,(R (R Z5059 u20 20) u84 84),Z655,Z655⟩,⟨(R u65 Z1694 65),(R Z5771 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2505 u108 108),Z3823⟩,⟨⟨(R u1 Z814 1),(R (R Z5172 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1870 u108 108),Z6830,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u62 Z2789 62),Z4332⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4660 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z909,Z5249,Z909,Z909⟩,⟨Z1954,Z6890,Z1954,Z1954⟩,(R Z2904 u64 64)⟩,⟨⟨Z295,(R (R Z4834 u76 76) u117 117),Z295,Z295⟩,⟨(R u71 Z1167 71),Z5509,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2119 121),Z7173,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3351⟩,⟨⟨(R u90 Z485 90),Z4964,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1553,(R Z5659 u117 117),Z1553,Z1553⟩,⟨(R u62 Z2364 62),(R Z7595 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3613⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5099 u20 20) u84 84) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1746,(R Z5850 u120 120),Z1746,Z1746⟩,Z2605,Z3876⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4748 u76 76) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1051,Z5279,Z1051,Z1051⟩,⟨Z1976,Z6920,Z1976,Z1976⟩,Z3018⟩,⟨⟨(R u71 Z322 71),(R Z4857 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5539 u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2187 u122 122),Z7243,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3390⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z4995,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1590,(R Z5703 u117 117),Z1590,Z1590⟩,⟨(R u63 Z2411 63),(R Z7733 u28 28),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3689⟩,⟨⟨(R u71 Z749 71),(R (R Z5121 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u115 (R u99 Z1794 99) 115),Z6717,(R u115 (R u99 Z1794 99) 115),(R u115 (R u99 Z1794 99) 115)⟩,(R u115 (R u99 Z2658 99) 115),(R Z4024 u76 76)⟩⟩,⟨⟨⟨Z163,(R Z4771 u76 76),Z163,Z163⟩,⟨Z1093,Z5431,Z1093,Z1093⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z6992 u28 28),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,Z3104⟩,⟨⟨(R u7 Z342 7),(R (R Z4890 u76 76) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1376,(R Z5584 u120 120),Z1376,Z1376⟩,⟨(R u44 Z2247 44),(R Z7434 u28 28),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3471⟩,⟨⟨(R Z625 u45 45),Z5022,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1640,(R Z5739 u117 117),Z1640,Z1640⟩,⟨(R u44 Z2467 44),Z7817,(R u44 Z2467 44),(R u44 Z2467 44)⟩,Z3763⟩,⟨⟨Z794,(R (R (R Z5145 u20 20) u84 84) u120 120),Z794,Z794⟩,⟨Z1837,Z6782,Z1837,Z1837⟩,Z2735,(R (R Z4161 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4806 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1128 u94 94),Z5462,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2061,Z7070,Z2061,Z2061⟩,(R u63 Z3231 63)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4918 u20 20) u84 84) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1461,Z5611,Z1461,Z1461⟩,⟨(R u44 Z2264 44),Z7482,(R u44 Z2264 44),(R u44 Z2264 44)⟩,Z3545⟩,⟨⟨Z675,(R (R Z5063 u20 20) u84 84),Z675,Z675⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5777,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,(R u121 (R u115 Z2535 115) 121),Z3827⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5180 u20 20) u84 84) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1895 u45 45),(R Z6839 u28 28),(R Z1895 u45 45),(R Z1895 u45 45)⟩,(R u126 Z2816 126),Z4364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4724 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z940 u20 20) u51 51),Z5261,(R (R Z940 u20 20) u51 51),(R (R Z940 u20 20) u51 51)⟩,⟨Z1960,Z6895,Z1960,Z1960⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z305 7),(R Z4840 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1174 71),Z5514,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z7197,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,Z3357⟩,⟨⟨Z499,Z4973,Z499,Z499⟩,⟨(R u63 Z1560 63),Z5666,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z7641,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3617⟩,⟨⟨(R u7 Z720 7),(R (R Z5104 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1753,(R (R Z5869 u117 117) u120 120),Z1753,Z1753⟩,(R Z2611 u122 122),Z3880⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4754 u20 20) u76 76) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1072 u117 117),(R Z5295 u120 120),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1987 7),(R Z6936 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u71 Z330 71),(R (R Z4864 u76 76) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z5545,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨(R u99 Z2226 99),Z7263,(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3427⟩,⟨⟨Z548,Z5000,Z548,Z548⟩,⟨(R Z1602 u127 127),(R Z5713 u117 117),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u109 Z2429 109),(R Z7743 u28 28),(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3694⟩,⟨⟨Z761,(R (R Z5127 u20 20) u84 84),Z761,Z761⟩,⟨(R u115 (R u99 Z1805 99) 115),Z6732,(R u115 (R u99 Z1805 99) 115),(R u115 (R u99 Z1805 99) 115)⟩,Z2677,(R (R Z4036 u76 76) u117 117)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R Z4775 u76 76),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z1106,Z5441,Z1106,Z1106⟩,⟨Z2038,(R Z6999 u28 28),Z2038,Z2038⟩,(R (R Z3120 u108 108) u122 122)⟩,⟨⟨(R u71 Z362 71),(R (R Z4901 u76 76) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1388 u89 89),Z5592,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨(R u44 Z2251 44),Z7443,(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3498⟩,⟨⟨(R u109 Z635 109),Z5036,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1652,(R Z5748 u117 117),Z1652,Z1652⟩,Z2488,Z3780⟩,⟨⟨Z804,(R (R Z5151 u20 20) u84 84),Z804,Z804⟩,⟨(R u99 Z1848 99),Z6791,(R u99 Z1848 99),(R u99 Z1848 99)⟩,Z2772,(R (R (R Z4179 u20 20) u84 84) u120 120)⟩⟩,⟨⟨⟨Z261,(R Z4811 u76 76),Z261,Z261⟩,⟨(R u7 Z1137 7),(R Z5469 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2074,Z7077,Z2074,Z2074⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z422 65),Z4927,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1472 u61 61),Z5618,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u109 Z2332 109),Z7510,(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3551⟩,⟨⟨Z680,(R (R (R Z5069 u20 20) u84 84) u117 117),Z680,Z680⟩,⟨Z1723,Z5796,Z1723,Z1723⟩,(R u121 (R u115 Z2548 115) 121),Z3854⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5190 u20 20) u84 84) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u109 Z1908 109),Z6851,(R u109 Z1908 109),(R u109 Z1908 109)⟩,(R u63 Z2834 63),Z4488⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29018 ok29018)
