import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s27451 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 15301959780) (lf 90117) (lf 90117)) (node (lf 1315075282931302404) (lf 15435874358) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 101553901350691461298454544) (lf 1008926170815397978) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 811091) (lf 7305703374689027883040) (lf 811091) (lf 811091))) (node (node (lf 1155211) (lf 119854284357643) (lf 1155211) (lf 1155211)) (node (lf 11745452199) (lf 15301738596) (lf 11745452199) (lf 11745452199)) (node (lf 122610245066907) (lf 8191210127429340741640) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293449) (lf 104465013653546) (lf 3293449) (lf 3293449))) (node (node (lf 14161207443) (lf 7516815384) (lf 14161207443) (lf 14161207443)) (node (lf 35738356162593) (lf 125351036977206) (lf 35738356162593) (lf 35738356162593)) (node (lf 1153045214564843680) (lf 8560054939110678544396) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3457353) (lf 127557308317776) (lf 3457353) (lf 3457353))) (node (node (lf 86322065875085) (lf 9150422815860589019164) (lf 86322065875085) (lf 86322065875085)) (node (lf 44535120453641) (lf 116555749425216) (lf 44535120453641) (lf 44535120453641)) (node (lf 66528037642343) (lf 8560226080294565445652) (lf 66528037642343) (lf 66528037642343)) (lf 3539325))) (node (node (node (lf 1597579) (lf 9060319286) (lf 1597579) (lf 1597579)) (node (lf 126455515504774) (lf 14227767360) (lf 126455515504774) (lf 126455515504774)) (node (lf 14698586323) (lf 792723702222815268) (lf 14698586323) (lf 14698586323)) (node (lf 974951) (lf 8191210140623480274976) (lf 974951) (lf 974951))) (node (node (lf 139275) (lf 1035913683047514136) (lf 139275) (lf 139275)) (node (lf 97318457409680) (lf 900814488306450476) (lf 97318457409680) (lf 97318457409680)) (node (lf 6241820749) (lf 130851011411976) (lf 6241820749) (lf 6241820749)) (node (lf 3277079) (lf 12752191550) (lf 3277079) (lf 3277079))) (node (node (lf 1237015) (lf 126451354222616) (lf 1237015) (lf 1237015)) (node (lf 8338874188302428700867) (lf 981901273039798326) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 59930430971973) (lf 8560181039900245147660) (lf 59930430971973) (lf 59930430971973)) (lf 3391835)) (node (node (lf 6375612447) (lf 900805694897848348) (lf 6375612447) (lf 6375612447)) (node (lf 1044949476249747652) (lf 963880278936961096) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040960227) (lf 7010555464011580047382) (lf 16040960227) (lf 16040960227)) (lf 196619))) (node (node (node (lf 13221568645) (lf 119852807749643) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131661) (lf 136352864600136) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510330785941) (lf 7305577260705321746440) (lf 121510330785941) (lf 121510330785941)) (node (lf 136905775456441) (lf 8560289137286418513952) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1433759) (lf 16643981336) (lf 1433759) (lf 1433759)) (node (lf 34638576050203) (lf 963864884029259820) (lf 34638576050203) (lf 34638576050203)) (node (lf 6376087631) (lf 8781325796003048243212) (lf 6376087631) (lf 6376087631)) (node (lf 3227943) (lf 107764890763326) (lf 3227943) (lf 3227943))) (node (node (lf 18143619751945) (lf 6862963500321660567580) (lf 18143619751945) (lf 18143619751945)) (node (lf 1026937276696404162) (lf 1035930175722225722) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1044961022799544484) (lf 6125012668180596998164) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3539301)) (node (node (lf 8191210140627843104918) (lf 8265123215508996046876) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 100344827939109294114947140) (lf 1008923970718318668) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315693613) (lf 108861718052886) (lf 7315693613) (lf 7315693613)) (lf 10470088732))) (node (node (node (lf 1122313) (lf 9060614220) (lf 1122313) (lf 1122313)) (node (lf 792728653582860428) (lf 119861129461846) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 135804653068439) (lf 90169080578056) (lf 135804653068439) (lf 135804653068439)) (node (lf 210014640652382) (lf 127554355527716) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 11879456909) (lf 125351036977176) (lf 11879456909) (lf 11879456909)) (node (lf 4094009373) (lf 1116987273641852972) (lf 4094009373) (lf 4094009373)) (node (lf 1843297) (lf 8781370831999322030092) (lf 1843297) (lf 1843297)) (node (lf 3506491) (lf 7674737355146901635140) (lf 3506491) (lf 3506491))) (node (node (lf 6862900449933387776138) (lf 954848888547098652) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 127007083520195) (lf 109956263641152) (lf 127007083520195) (lf 127007083520195)) (node (lf 135805324288199) (lf 96766955749396) (lf 135805324288199) (lf 135805324288199)) (lf 3252619)) (node (node (lf 123156108132508) (lf 117659287601196) (lf 123156108132508) (lf 123156108132508)) (node (lf 14966989007) (lf 1117019159478976588) (lf 14966989007) (lf 14966989007)) (node (lf 62129856946225) (lf 936849887898239002) (lf 62129856946225) (lf 62129856946225)) (lf 13422911560)))) (node (node (node (node (lf 286739) (lf 1106032) (lf 286739) (lf 286739)) (node (lf 15369281699) (lf 109963645616186) (lf 15369281699) (lf 15369281699)) (node (lf 1008921229322158224) (lf 9150621013826612281444) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023651) (lf 8560081971703559094304) (lf 2023651) (lf 2023651))) (node (node (lf 1155085) (lf 1117018060974129252) (lf 1155085) (lf 1155085)) (node (lf 16040452263) (lf 16643981424) (lf 16040452263) (lf 16040452263)) (node (lf 999920078253867162) (lf 107761266884616) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293453) (lf 7453340386469849055280) (lf 3293453) (lf 3293453))) (node (node (lf 46731190542357) (lf 1008923970718318616) (lf 46731190542357) (lf 46731190542357)) (node (lf 1441187619047604256) (lf 954873077803057206) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6778806339) (lf 7674638245168773726220) (lf 6778806339) (lf 6778806339)) (node (lf 3490125) (lf 130857453863016) (lf 3490125) (lf 3490125))) (node (node (lf 121506840682645) (lf 963856087936139292) (lf 121506840682645) (lf 121506840682645)) (node (lf 57729259970569) (lf 1035951066443415616) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129454227529) (lf 5903651740395191353366) (lf 62129454227529) (lf 62129454227529)) (lf 3441023))) (node (node (node (lf 7158066364012550996100) (lf 123151745204235) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994520702001000833034) (lf 15301640256) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 14430134467) (lf 1507445) (lf 14430134467) (lf 14430134467)) (node (lf 7986798647) (lf 107762877497376) (lf 7986798647) (lf 7986798647))) (node (node (lf 81605370723245044590002182) (lf 442392) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12416491669) (lf 1008900880973955116) (lf 12416491669) (lf 12416491669)) (node (lf 14832853205) (lf 7231790286609372577804) (lf 14832853205) (lf 14832853205)) (node (lf 3277083) (lf 891820490707484740) (lf 3277083) (lf 3277083))) (node (node (lf 47832447049751) (lf 10469507100) (lf 47832447049751) (lf 47832447049751)) (node (lf 46734412161093) (lf 1026943867054456886) (lf 46734412161093) (lf 46734412161093)) (node (lf 107598678058756990325784612) (lf 8191264172823892541452) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3318163)) (node (node (lf 6375596055) (lf 1008892084881031196) (lf 6375596055) (lf 6375596055)) (node (lf 1044949476249731208) (lf 8412724213885960978504) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040681643) (lf 855785094336987158) (lf 16040681643) (lf 16040681643)) (lf 3624075275))) (node (node (node (lf 11074183301) (lf 7516717067) (lf 11074183301) (lf 11074183301)) (node (lf 90673421238059478307651620) (lf 15033172044) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 120960574963860) (lf 8559955857719852957704) (lf 120960574963860) (lf 120960574963860)) (node (lf 140754200477880) (lf 93469494558756) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1140957193) (lf 94565516541976) (lf 1140957193) (lf 1140957193)) (node (lf 11584834533905444192282) (lf 94565516804140) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 123710025195727) (lf 7010456379322219577356) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391789) (lf 108864402407486) (lf 3391789) (lf 3391789))) (node (node (lf 1261025489527668744) (lf 7822194192156302082076) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1026937276495052932) (lf 981886979388571706) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61029942616135) (lf 6272613642368306118676) (lf 61029942616135) (lf 61029942616135)) (lf 3285391)) (node (node (lf 53328528777241) (lf 8412724189696705167388) (lf 53328528777241) (lf 53328528777241)) (node (lf 1695823) (lf 1008926169741606988) (lf 1695823) (lf 1695823)) (node (lf 15906676909) (lf 127553416003606) (lf 15906676909) (lf 15906676909)) (lf 11543085067))) (node (node (node (lf 9740205138888510980100) (lf 116555749425163) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1062946280693858444) (lf 14362214486) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1108003719927611542) (lf 7010555456314998652936) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17249009888) (lf 104464745218086) (lf 17249009888) (lf 17249009888))) (node (node (lf 14026940553) (lf 109956263641112) (lf 14026940553) (lf 14026940553)) (node (lf 35738356211743) (lf 954865381221548086) (lf 35738356211743) (lf 35738356211743)) (node (lf 12986944728738600452128) (lf 6272640659568023879692) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3408193) (lf 8560226106682844512324) (lf 3408193) (lf 3408193))) (node (node (lf 1286173) (lf 1035913683047727132) (lf 1286173) (lf 1286173)) (node (lf 127008023044291) (lf 1026930672914726976) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805726941383) (lf 12349243412) (lf 135805726941383) (lf 135805726941383)) (lf 3449251)) (node (node (lf 1335331) (lf 126455380754476) (lf 1335331) (lf 1335331)) (node (lf 16040714443) (lf 8265123246295321624660) (lf 16040714443) (lf 16040714443)) (node (lf 62129722695761) (lf 8191210137324945391642) (lf 62129722695761) (lf 62129722695761)) (lf 14228185172)))) (node (node (node (node (lf 1138821) (lf 16643981323) (lf 1138821) (lf 1138821)) (node (lf 15369281669) (lf 119859250413626) (lf 15369281669) (lf 15369281669)) (node (lf 123159329702032) (lf 792710508083281932) (lf 123159329702032) (lf 123159329702032)) (node (lf 991349) (lf 891813892027105312) (lf 991349) (lf 991349))) (node (node (lf 95117487743109) (lf 837755296490422296) (lf 95117487743109) (lf 95117487743109)) (node (lf 62126769446959) (lf 94563100704812) (lf 62126769446959) (lf 62126769446959)) (node (lf 1810525) (lf 8560181037701221892104) (lf 1810525) (lf 1810525)) (node (lf 3260687) (lf 107763951239216) (lf 3260687) (lf 3260687))) (node (node (lf 10537312403) (lf 1026940568519524376) (lf 10537312403) (lf 10537312403)) (node (lf 13624713411) (lf 1117002666804314166) (lf 13624713411) (lf 13624713411)) (node (lf 15369789603) (lf 1044936278015803404) (lf 15369789603) (lf 15369789603)) (lf 3391829)) (node (node (lf 990879889489084564) (lf 1035913683047809052) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 128106595147973) (lf 954873077803089992) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108608659657) (lf 7010483406417541988374) (lf 128108608659657) (lf 128108608659657)) (lf 9059893259))) (node (node (node (lf 2483101701) (lf 102259682131979) (lf 2483101701) (lf 2483101701)) (node (lf 11611234467) (lf 13422395464) (lf 11611234467) (lf 11611234467)) (node (lf 8043744303020015894674) (lf 5903588682303826657288) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577781975) (lf 108862389141536) (lf 16577781975) (lf 16577781975))) (node (node (lf 1433745) (lf 622616) (lf 1433745) (lf 1433745)) (node (lf 34638307680295) (lf 1116987273641459756) (lf 34638307680295) (lf 34638307680295)) (node (lf 14832803997) (lf 5682272791614206427148) (lf 14832803997) (lf 14832803997)) (node (lf 3490077) (lf 936857586492899398) (lf 3490077) (lf 3490077))) (node (node (lf 118208171532435) (lf 117658213859356) (lf 118208171532435) (lf 118208171532435)) (node (lf 55531042021381) (lf 136347495825462) (lf 55531042021381) (lf 55531042021381)) (node (lf 128108474425509) (lf 8781650055176219508748) (lf 128108474425509) (lf 128108474425509)) (lf 3490145)) (node (node (lf 12819112095) (lf 1116978477548535836) (lf 12819112095) (lf 12819112095)) (node (lf 981897982089117834) (lf 1035937872975020104) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 130857723052202) (lf 104463671476246) (lf 130857723052202) (lf 130857723052202)) (lf 9060319256))) (node (node (node (lf 73735) (lf 117653516156939) (lf 73735) (lf 73735)) (node (lf 97318390292645) (lf 16643981388) (lf 97318390292645) (lf 97318390292645)) (node (lf 1761367) (lf 82472499068936) (lf 1761367) (lf 1761367)) (node (lf 892989) (lf 8560081973902582349860) (lf 892989) (lf 892989))) (node (node (lf 2214731785) (lf 102258876825624) (lf 2214731785) (lf 2214731785)) (node (lf 104466155389082) (lf 8412670155297269645356) (lf 104466155389082) (lf 104466155389082)) (node (lf 122610245099727) (lf 8191048000041778364428) (lf 122610245099727) (lf 122610245099727)) (node (lf 3178801) (lf 8560199081786545356862) (lf 3178801) (lf 3178801))) (node (node (lf 87421711769747) (lf 8412490002516081475612) (lf 87421711769747) (lf 87421711769747)) (node (lf 47834058006599) (lf 7896161328929044070458) (lf 47834058006599) (lf 47834058006599)) (node (lf 61029808136231) (lf 7453205263087864905748) (lf 61029808136231) (lf 61029808136231)) (lf 3408241)) (node (node (lf 53330676293649) (lf 8486529180390187106332) (lf 53330676293649) (lf 53330676293649)) (node (lf 5302214727) (lf 1026943867054456908) (lf 5302214727) (lf 5302214727)) (node (lf 7584210991) (lf 6272613645666841002010) (lf 7584210991) (lf 7584210991)) (lf 1138742))) (node (node (node (lf 109960357789828) (lf 1008923970718318603) (lf 109960357789828) (lf 109960357789828)) (node (lf 3154468903) (lf 126458467762266) (lf 3154468903) (lf 3154468903)) (node (lf 52233044189211) (lf 855785093397463048) (lf 52233044189211) (lf 52233044189211)) (node (lf 3449251) (lf 108862791794726) (lf 3449251) (lf 3449251))) (node (node (lf 1543675923) (lf 1008916274136809496) (lf 1543675923) (lf 1543675923)) (node (lf 105015844126878) (lf 1035930175722176566) (lf 105015844126878) (lf 105015844126878)) (node (lf 141302345490641) (lf 8560036924712169029644) (lf 141302345490641) (lf 141302345490641)) (node (lf 3522881) (lf 111063962566726) (lf 3522881) (lf 3522881))) (node (node (lf 18143888187405) (lf 837755297698627612) (lf 18143888187405) (lf 18143888187405)) (node (lf 8486466154191170060422) (lf 116553870311488) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8781695141208057757862) (lf 8191210134026410508308) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3187075)) (node (node (lf 11208532131) (lf 524342) (lf 11208532131) (lf 11208532131)) (node (lf 1712209) (lf 981902374027870294) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510992432) (lf 8560226083593100328986) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 14630469639)))) (node (node (node (node (lf 1204359) (lf 1008900880973791243) (lf 1204359) (lf 1204359)) (node (lf 10847144912192639614982) (lf 12483166266) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5704933395) (lf 792721503199559712) (lf 5704933395) (lf 5704933395)) (node (lf 991351) (lf 1044936279357980704) (lf 991351) (lf 991351))) (node (node (lf 702640716170477700) (lf 954848888546885656) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11216124826914795126800) (lf 1008900880973873196) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6241869853) (lf 114358336749576) (lf 6241869853) (lf 6241869853)) (node (lf 3227925) (lf 122057602613296) (lf 3227925) (lf 3227925))) (node (node (lf 117108525670533) (lf 1035951066443415576) (lf 117108525670533) (lf 117108525670533)) (node (lf 14161600707) (lf 125351037075510) (lf 14161600707) (lf 14161600707)) (node (lf 1859779) (lf 8191210129628363997196) (lf 1859779) (lf 1859779)) (lf 3359063)) (node (node (lf 1302559) (lf 7822320292945868685340) (lf 1302559) (lf 1302559)) (node (lf 128107132035269) (lf 8412670170690432434248) (lf 128107132035269) (lf 128107132035269)) (node (lf 136355080093924) (lf 8560009908611962896406) (lf 136355080093924) (lf 136355080093924)) (lf 9060614155))) (node (node (node (lf 4630683653) (lf 1026922976333217803) (lf 4630683653) (lf 4630683653)) (node (lf 12550758563) (lf 123158724870216) (lf 12550758563) (lf 12550758563)) (node (lf 12544308438262509879316) (lf 76974940848136) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1693419988264583272) (lf 8781587015776552484896) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1695883) (lf 15033171992) (lf 1695883) (lf 1695883)) (node (lf 11437512784544503578646) (lf 8265042159511796252716) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510338135) (lf 7453160222693544607756) (lf 6510338135) (lf 6510338135)) (node (lf 3244321) (lf 1044949475108126800) (lf 3244321) (lf 3244321))) (node (node (lf 117658348609670) (lf 126454307012636) (lf 117658348609670) (lf 117658348609670)) (node (lf 125908377182403) (lf 963872580610555962) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108474179749) (lf 7453160227091591118868) (lf 128108474179749) (lf 128108474179749)) (lf 3391845)) (node (node (lf 14966579355) (lf 954848890426392604) (lf 14966579355) (lf 14966579355)) (node (lf 59928820162629) (lf 1008922871206674508) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584194661) (lf 7674728322658879438870) (lf 7584194661) (lf 7584194661)) (lf 126452897726488))) (node (node (node (lf 1122439) (lf 123151745384455) (lf 1122439) (lf 1122439)) (node (lf 130303739125925) (lf 125358553464916) (lf 130303739125925) (lf 130303739125925)) (node (lf 122609976631495) (lf 7674566185375712411656) (lf 122609976631495) (lf 122609976631495)) (node (lf 2105565) (lf 108862657576996) (lf 2105565) (lf 2105565))) (node (node (lf 5436088337) (lf 109955995140120) (lf 5436088337) (lf 5436088337)) (node (lf 4094124077) (lf 8412724198492798189612) (lf 4094124077) (lf 4094124077)) (node (lf 1008928926708973726) (lf 7010483400919983849484) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3522871) (lf 127556100358206) (lf 3522871) (lf 3522871))) (node (node (lf 120407060603027) (lf 837755296490635292) (lf 120407060603027) (lf 120407060603027)) (node (lf 98531217785703672605851654) (lf 963872582355566650) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608643271) (lf 7453250299084138692628) (lf 128108608643271) (lf 128108608643271)) (lf 3539313)) (node (node (lf 123705863954589) (lf 11543248940) (lf 123705863954589) (lf 123705863954589)) (node (lf 7449731143) (lf 1035953265466703948) (lf 7449731143) (lf 7449731143)) (node (lf 16040911023) (lf 7674611231267590848538) (lf 16040911023) (lf 16040911023)) (lf 1105984))) (node (node (node (lf 106507) (lf 1117010364392734806) (lf 106507) (lf 106507)) (node (lf 11879702699) (lf 126458870415456) (lf 11879702699) (lf 11879702699)) (node (lf 12765570287955624935450) (lf 12349145096) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3383707) (lf 7010555475006696325162) (lf 3383707) (lf 3383707))) (node (node (lf 10134659219) (lf 116553870311448) (lf 10134659219) (lf 10134659219)) (node (lf 12819218590) (lf 116553870213174) (lf 12819218590) (lf 12819218590)) (node (lf 141302345375905) (lf 7305676342096147333132) (lf 141302345375905) (lf 141302345375905)) (node (lf 3211591) (lf 122059079008326) (lf 3211591) (lf 3211591))) (node (node (lf 85837127663781805736230924) (lf 8264979100320919928860) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 44535120453701) (lf 7516815424) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 7674737328758622568468) (lf 1908841) (lf 1908841)) (lf 3416479)) (node (node (lf 15235080355) (lf 14362001462) (lf 15235080355) (lf 15235080355)) (node (lf 62128917192781) (lf 1008923971792142422) (lf 62128917192781) (lf 62128917192781)) (node (lf 958515) (lf 6494001599448057430048) (lf 958515) (lf 958515)) (lf 15033491552))))) (node (node (node (node (node (lf 155653) (lf 15436144742) (lf 155653) (lf 155653)) (node (lf 10773348923200854310916) (lf 917558) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 123709085573321) (lf 9150593986731289870426) (lf 123709085573321) (lf 123709085573321)) (node (lf 811059) (lf 7674638256163890004000) (lf 811059) (lf 811059))) (node (node (lf 1269899) (lf 1117012563415990362) (lf 1269899) (lf 1269899)) (node (lf 12819226795) (lf 136354743648356) (lf 12819226795) (lf 12819226795)) (node (lf 122610245001371) (lf 7305793433487435923464) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178765) (lf 855785096081817648) (lf 3178765) (lf 3178765))) (node (node (lf 14161240211) (lf 1026937269984591896) (lf 14161240211) (lf 14161240211)) (node (lf 35738221944865) (lf 126450682822710) (lf 35738221944865) (lf 35738221944865)) (node (lf 1153045214430625952) (lf 8781415867995595816972) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3375437) (lf 130855843250256) (lf 3375437) (lf 3375437))) (node (node (lf 121506572230805) (lf 900805692213428252) (lf 121506572230805) (lf 121506572230805)) (node (lf 57729259986953) (lf 1008926169741606976) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129454243913) (lf 122055723565076) (lf 62129454243913) (lf 62129454243913)) (lf 3359103))) (node (node (node (lf 1335443) (lf 5100716043) (lf 1335443) (lf 1335443)) (node (lf 1035923583015338118) (lf 14362001472) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14295916739) (lf 101166881873968) (lf 14295916739) (lf 14295916739)) (node (lf 974935) (lf 8560145022098342395936) (lf 974935) (lf 974935))) (node (node (lf 90119) (lf 85769423388696) (lf 90119) (lf 90119)) (node (lf 11879694480) (lf 94563100786732) (lf 11879694480) (lf 11879694480)) (node (lf 6241820701) (lf 8781650052977196253192) (lf 6241820701) (lf 6241820701)) (node (lf 3293463) (lf 999903583229689918) (lf 3293463) (lf 3293463))) (node (node (lf 30238247673875) (lf 94568469331996) (lf 30238247673875) (lf 30238247673875)) (node (lf 1613893) (lf 1008923970718318646) (lf 1613893) (lf 1613893)) (node (lf 57731139018789) (lf 8781541968785162420236) (lf 57731139018789) (lf 57731139018789)) (lf 3440987)) (node (node (lf 2080595991) (lf 954848888547278876) (lf 2080595991) (lf 2080595991)) (node (lf 936859236700815496) (lf 8265123239698251857992) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040960171) (lf 96767089967126) (lf 16040960171) (lf 16040960171)) (lf 1138712))) (node (node (node (lf 10000375941) (lf 123151745286155) (lf 10000375941) (lf 10000375941)) (node (lf 24741897609229) (lf 14227767372) (lf 24741897609229) (lf 24741897609229)) (node (lf 117112149942421) (lf 7453151213295266594824) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303956185273) (lf 8781650066171335786528) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1695903) (lf 94562295316504) (lf 1695903) (lf 1695903)) (node (lf 11584834534455804051498) (lf 981879282807177260) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 6376054863) (lf 5903651734897633214476) (lf 6376054863) (lf 6376054863)) (node (lf 3309863) (lf 8191237178713918963774) (lf 3309863) (lf 3309863))) (node (node (lf 1261025489527685140) (lf 774704902110019612) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 954873085387358340) (lf 1116994970222854202) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1062975421309026468) (lf 6272586620770541846548) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3359079)) (node (node (lf 1318945) (lf 8486484144393913319452) (lf 1318945) (lf 1318945)) (node (lf 100344827939109294114947084) (lf 1026938369496236108) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315497005) (lf 7674755344256643710998) (lf 7315497005) (lf 7315497005)) (lf 10469212171))) (node (node (node (lf 40133852209157) (lf 963886877550231636) (lf 40133852209157) (lf 40133852209157)) (node (lf 1062946280693907620) (lf 123159664394326) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1108007568553951430) (lf 828753600028393480) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 210014640652350) (lf 855785095410728998) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 14026940557) (lf 126450682822680) (lf 14026940557) (lf 14026940557)) (node (lf 1564735) (lf 102258876825654) (lf 1564735) (lf 1564735)) (node (lf 53332689952801) (lf 7010501415318493364236) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522875) (lf 108864805060676) (lf 3522875) (lf 3522875))) (node (node (lf 8043492070650799079562) (lf 981870486713974812) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 118211393167559) (lf 954873077803057216) (lf 118211393167559) (lf 118211393167559)) (node (lf 128108608413863) (lf 8191147083631627206676) (lf 128108608413863) (lf 128108608413863)) (lf 3375481)) (node (node (lf 1008894837821505680) (lf 119858310889516) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 16040730831) (lf 136347495825484) (lf 16040730831) (lf 16040730831)) (node (lf 62129856913489) (lf 12349292570) (lf 62129856913489) (lf 62129856913489)) (lf 622599)))) (node (node (node (node (lf 548899) (lf 917515) (lf 548899) (lf 548899)) (node (lf 11611185285) (lf 12482871354) (lf 11611185285) (lf 11611185285)) (node (lf 114912791167120) (lf 1117018059967430756) (lf 114912791167120) (lf 114912791167120)) (node (lf 2023635) (lf 8781442900588476366880) (lf 2023635) (lf 2023635))) (node (node (lf 42334217805837) (lf 136348502524016) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040583343) (lf 837764092583657516) (lf 16040583343) (lf 16040583343)) (node (lf 999920078253801626) (lf 8560172030501967134728) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3162383) (lf 104465416306736) (lf 3162383) (lf 3162383))) (node (node (lf 10182728842672787832836) (lf 1026938369496236056) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1441187618913386528) (lf 1026930672914726966) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15504023779) (lf 96766418878476) (lf 15504023779) (lf 15504023779)) (lf 3178833)) (node (node (lf 121506840682637) (lf 981870486714056732) (lf 121506840682637) (lf 121506840682637)) (node (lf 57729796874249) (lf 123152819290176) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500738633) (lf 7010456384819777716246) (lf 66527500738633) (lf 66527500738633)) (lf 3473791))) (node (node (node (lf 1089541) (lf 136348502523958) (lf 1089541) (lf 1089541)) (node (lf 102816082665643) (lf 15435874368) (lf 102816082665643) (lf 102816082665643)) (node (lf 14430134419) (lf 13288513606) (lf 14430134419) (lf 14430134419)) (node (lf 7986667575) (lf 8191237162221244547104) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187979) (lf 12482723864) (lf 1187979) (lf 1187979)) (node (lf 1507492) (lf 1026915279751872556) (lf 1507492) (lf 1507492)) (node (lf 14832853149) (lf 7453151215494289850380) (lf 14832853149) (lf 14832853149)) (node (lf 3375389) (lf 936856486981271620) (lf 3375389) (lf 3375389))) (node (node (lf 84022336846697872777953286) (lf 109961632350236) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 55530505183301) (lf 123152819290166) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598678076771388835266596) (lf 8560199054298754662412) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3375457)) (node (node (lf 6375858207) (lf 1026906483658948636) (lf 6375858207) (lf 6375858207)) (node (lf 1663051) (lf 8486529204579442917448) (lf 1663051) (lf 1663051)) (node (lf 15235375275) (lf 882806692101259286) (lf 15235375275) (lf 15235375275)) (lf 9328574488))) (node (node (node (lf 13221666949) (lf 136348502523968) (lf 13221666949) (lf 13221666949)) (node (lf 90673421238059478307651596) (lf 15301640268) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 117112082825364) (lf 6493929528659879837704) (lf 117112082825364) (lf 117112082825364)) (node (lf 136905708339384) (lf 8560054952304818077732) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 2214731789) (lf 102258474139672) (lf 2214731789) (lf 2214731789)) (node (lf 105015911211163) (lf 1116987273641558060) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025195679) (lf 7453178237092054122508) (lf 123710025195679) (lf 123710025195679)) (node (lf 3457325) (lf 8191246185913173721150) (lf 3457325) (lf 3457325))) (node (node (lf 1269787) (lf 7895981168451274506268) (lf 1269787) (lf 1269787)) (node (lf 1026937276696404100) (lf 1008908577555447866) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 61029942616103) (lf 6493974571253223391252) (lf 61029942616103) (lf 61029942616103)) (lf 3309935)) (node (node (lf 35736342732817) (lf 8486511165991677591580) (lf 35736342732817) (lf 35736342732817)) (node (lf 5436465223) (lf 1035947767908483148) (lf 5436465223) (lf 5436465223)) (node (lf 1957999) (lf 130851950936086) (lf 1957999) (lf 1957999)) (lf 11543863340))) (node (node (node (lf 79174032212100) (lf 1117009264881107028) (lf 79174032212100) (lf 79174032212100)) (node (lf 1433647) (lf 136353804124246) (lf 1433647) (lf 1433647)) (node (lf 1108007568553853078) (lf 96766150443016) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3187075) (lf 8560145025396877279270) (lf 3187075) (lf 3187075))) (node (node (lf 11879587985) (lf 954873077803057176) (lf 11879587985) (lf 11879587985)) (node (lf 4362592311) (lf 963872580610506806) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401457250336) (lf 7305658327697637818380) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3440961) (lf 122058944790596) (lf 3440961) (lf 3440961))) (node (node (lf 18143888236565) (lf 85769423601692) (lf 18143888236565) (lf 18143888236565)) (node (lf 127008023109831) (lf 1035937872303685696) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805189808295) (lf 1044936278552674324) (lf 135805189808295) (lf 135805189808295)) (lf 3473785)) (node (node (lf 2617548835) (lf 11543642156) (lf 2617548835) (lf 2617548835)) (node (lf 14966972615) (lf 1026937270790029396) (lf 14966972615) (lf 14966972615)) (node (lf 62129722695729) (lf 8560145018799807512602) (lf 62129722695729) (lf 62129722695729)) (lf 14227767307)))) (node (node (node (node (lf 1204357) (lf 16644137080) (lf 1204357) (lf 1204357)) (node (lf 1026915284114751620) (lf 123157785346106) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1728595) (lf 909808496441638932) (lf 1728595) (lf 1728595)) (node (lf 958565) (lf 936849888300892192) (lf 958565) (lf 958565))) (node (node (lf 95118293082253) (lf 85766202163224) (lf 95118293082253) (lf 95118293082253)) (node (lf 62126769446957) (lf 954857684640120876) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510321755) (lf 8781541966586139164680) (lf 6510321755) (lf 6510321755)) (node (lf 3293455) (lf 108863462883376) (lf 3293455) (lf 3293455))) (node (node (lf 117108525670547) (lf 1035947767908483096) (lf 117108525670547) (lf 117108525670547)) (node (lf 14161584323) (lf 116553870311478) (lf 14161584323) (lf 14161584323)) (node (lf 1892579) (lf 7305766414088694906892) (lf 1892579) (lf 1892579)) (lf 3424597)) (node (node (lf 990879889489084556) (lf 85769423683612) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 110514274869385) (lf 1008916274136842312) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835915977) (lf 7305631311597431685142) (lf 136904835915977) (lf 136904835915977)) (lf 9060220939))) (node (node (node (lf 1409392645) (lf 963872583899070522) (lf 1409392645) (lf 1409392645)) (node (lf 12550774955) (lf 116561655005256) (lf 12550774955) (lf 12550774955)) (node (lf 1744981) (lf 7231754255613330292744) (lf 1744981) (lf 1744981)) (node (lf 136356019618006) (lf 8560181050895361425440) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 1695889) (lf 14227767320) (lf 1695889) (lf 1695889)) (node (lf 34638307581975) (lf 900814488574951468) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826911) (lf 6272568601973985820684) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 13289062470) (lf 3522845) (lf 3522845))) (node (node (lf 86871553228934) (lf 119857237147676) (lf 86871553228934) (lf 86871553228934)) (node (lf 97926090784102505085681668) (lf 900822184887844922) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 125909316706469) (lf 8781695091172493295628) (lf 125909316706469) (lf 125909316706469)) (lf 3514795)) (node (node (lf 14966595743) (lf 8043735265026314502172) (lf 14966595743) (lf 14966595743)) (node (lf 44535388921925) (lf 9150620998433449492552) (lf 44535388921925) (lf 44535388921925)) (node (lf 129757540335786) (lf 8191210135125922136086) (lf 129757540335786) (lf 129757540335786)) (lf 116557292929048))) (node (node (node (lf 188423) (lf 119852807847943) (lf 188423) (lf 188423)) (node (lf 97318390292621) (lf 117661971955796) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232641372183) (lf 8559964864919107715080) (lf 52232641372183) (lf 52232641372183)) (node (lf 761917) (lf 1044936279626416164) (lf 761917) (lf 761917))) (node (node (lf 3288473609) (lf 900822184887795736) (lf 3288473609) (lf 3288473609)) (node (lf 12550750362) (lf 8265105209906579554348) (lf 12550750362) (lf 12550750362)) (node (lf 122610245099679) (lf 8781343810401557757964) (lf 122610245099679) (lf 122610245099679)) (node (lf 3359031) (lf 114361960628286) (lf 3359031) (lf 3359031))) (node (node (lf 102815008792731) (lf 8486276978811053899804) (lf 102815008792731) (lf 102815008792731)) (node (lf 56630151028807) (lf 8043735281518988918842) (lf 56630151028807) (lf 56630151028807)) (node (lf 65427854647335) (lf 7674566191972782178324) (lf 65427854647335) (lf 65427854647335)) (lf 3441009)) (node (node (lf 87045020344130017658339344) (lf 1116978477548830748) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 6375989323) (lf 1035951066443415628) (lf 6375989323) (lf 6375989323)) (node (lf 7449927727) (lf 7010483408616565243930) (lf 7449927727) (lf 7449927727)) (lf 12483354682))) (node (node (node (lf 109960827576454) (lf 1026938369496236043) (lf 109960827576454) (lf 109960827576454)) (node (lf 4228243495) (lf 14630649946) (lf 4228243495) (lf 4228243495)) (node (lf 52232909840411) (lf 882806691161735176) (lf 52232909840411) (lf 52232909840411)) (node (lf 3482023) (lf 114360350015526) (lf 3482023) (lf 3482023))) (node (node (lf 1812111379) (lf 1026930672914726936) (lf 1812111379) (lf 1812111379)) (node (lf 12819316910) (lf 1116994970222805046) (lf 12819316910) (lf 12819316910)) (node (lf 123710025113761) (lf 8781397853597086302220) (lf 123710025113761) (lf 123710025113761)) (node (lf 3547567) (lf 114362497499206) (lf 3547567) (lf 3547567))) (node (node (lf 85835946946058649289785356) (lf 7822257242551085383708) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8486466157489772093574) (lf 119852807848000) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9076843046387410583718) (lf 7453367392674450538516) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3219847)) (node (node (lf 11476967587) (lf 13422362678) (lf 11476967587) (lf 11476967587)) (node (lf 62127843434569) (lf 9150566962934502342742) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577312605488510795824) (lf 8781587012478017601562) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 14630469643)))) (node (node (node (node (lf 1597575) (lf 102258474139659) (lf 1597575) (lf 1597575)) (node (lf 95668720124038) (lf 136351925076026) (lf 95668720124038) (lf 95668720124038)) (node (lf 6107619411) (lf 909815093511405600) (lf 6107619411) (lf 6107619411)) (node (lf 8121147495) (lf 7231979448788838760480) (lf 8121147495) (lf 8121147495))) (node (node (lf 774698310208405636) (lf 963856087935844376) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318457409680) (lf 837764092986343468) (lf 97318457409680) (lf 97318457409680)) (node (lf 6510321749) (lf 8560226073697495678984) (lf 6510321749) (lf 6510321749)) (node (lf 3162391) (lf 127555160834096) (lf 3162391) (lf 3162391))) (node (node (lf 14295474325) (lf 123152819290136) (lf 14295474325) (lf 14295474325)) (node (lf 15235342531) (lf 126450682921014) (lf 15235342531) (lf 15235342531)) (node (lf 1859747) (lf 7453376395475658784780) (lf 1859747) (lf 1859747)) (lf 3424599)) (node (node (lf 2214846491) (lf 8265042150715703230492) (lf 2214846491) (lf 2214846491)) (node (lf 114912455598217) (lf 954873079682203720) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108541542600) (lf 90170020102166) (lf 128108541542600) (lf 128108541542600)) (lf 136348502523915))) (node (node (node (lf 9463472261) (lf 102262098051083) (lf 9463472261) (lf 9463472261)) (node (lf 6862972516324592599178) (lf 125357748158536) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 102762974726246480931749908) (lf 6124985639985762959368) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 206716307161204) (lf 122056528871456) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1302663) (lf 15301640216) (lf 1302663) (lf 1302663)) (node (lf 11437512784544503480342) (lf 8412616112101741101100) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510338127) (lf 7674521151578461880332) (lf 6510338127) (lf 6510338127)) (node (lf 3195173) (lf 14899675230) (lf 3195173) (lf 3195173))) (node (node (lf 18143619768341) (lf 10469900316) (lf 18143619768341) (lf 18143619768341)) (node (lf 125908377215173) (lf 981886979388473402) (lf 125908377215173) (lf 125908377215173)) (node (lf 130307497435301) (lf 7674521155976508391444) (lf 130307497435301) (lf 130307497435301)) (lf 3424613)) (node (node (lf 12819095703) (lf 8043744272225569259548) (lf 12819095703) (lf 12819095703)) (node (lf 44535388872717) (lf 1026937269984591948) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194637) (lf 107762206408726) (lf 7584194637) (lf 7584194637)) (lf 7516389387))) (node (node (node (lf 1237127) (lf 123151745384459) (lf 1237127) (lf 1237127)) (node (lf 130303739125901) (lf 126458065109076) (lf 130303739125901) (lf 130303739125901)) (node (lf 122609976631447) (lf 87970057289736) (lf 122609976631447) (lf 122609976631447)) (node (lf 1941725) (lf 8560181053094384680996) (lf 1941725) (lf 1941725))) (node (node (lf 5436219409) (lf 117653516058648) (lf 5436219409) (lf 5436219409)) (node (lf 4094124061) (lf 1008900882047959084) (lf 4094124061) (lf 4094124061)) (node (lf 1008928926708908190) (lf 7453205258689818394636) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3359035) (lf 130854635290686) (lf 3359035) (lf 3359035))) (node (node (lf 120409073885339) (lf 85766202376220) (lf 120409073885339) (lf 120409073885339)) (node (lf 98531217821735768159698950) (lf 8265123232001670463546) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608643239) (lf 93468420816916) (lf 128108608643239) (lf 128108608643239)) (lf 3359091)) (node (node (lf 123705863938193) (lf 109962706092076) (lf 123705863938193) (lf 123705863938193)) (node (lf 7449862223) (lf 125351842578508) (lf 7449862223) (lf 7449862223)) (node (lf 131407076245678) (lf 93468823470106) (lf 131407076245678) (lf 131407076245678)) (lf 524299))) (node (node (node (lf 221195) (lf 1008926169741606923) (lf 221195) (lf 221195)) (node (lf 11879702695) (lf 15033303136) (lf 11879702695) (lf 11879702695)) (node (lf 12765561280206010400794) (lf 1044936277747367944) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3178761) (lf 96768432144426) (lf 3178761) (lf 3178761))) (node (node (lf 10403094675) (lf 119852807847960) (lf 10403094675) (lf 10403094675)) (node (lf 105015844126878) (lf 117653516058678) (lf 105015844126878) (lf 105015844126878)) (node (lf 1153045214564942032) (lf 7453250294686092181516) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3227975) (lf 127556637229126) (lf 3227975) (lf 3227975))) (node (node (lf 88521223397525) (lf 8412553052910864777244) (lf 88521223397525) (lf 88521223397525)) (node (lf 57729259987013) (lf 136347495530560) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129454243941) (lf 108861583835156) (lf 62129454243941) (lf 62129454243941)) (lf 3441021)) (node (node (lf 15235113123) (lf 14630469686) (lf 15235113123) (lf 15235113123)) (node (lf 62128917192777) (lf 9150593984532266614870) (lf 62128917192777) (lf 62128917192777)) (node (lf 974947) (lf 828753601639006240) (lf 974947) (lf 974947)) (lf 15033171979))))) (node (node (node (node (node (lf 286725) (lf 15435874315) (lf 286725) (lf 286725)) (node (lf 11611185315) (lf 16643981366) (lf 11611185315) (lf 11611185315)) (node (lf 123709085524113) (lf 1026943867859796064) (lf 123709085524113) (lf 123709085524113)) (node (lf 679987) (lf 96767761055776) (lf 679987) (lf 679987))) (node (node (lf 1400971) (lf 1026943867054456843) (lf 1400971) (lf 1400971)) (node (lf 16040452267) (lf 15435956326) (lf 16040452267) (lf 16040452267)) (node (lf 120410684874907) (lf 7453367386077380771848) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195149) (lf 12349472816) (lf 3195149) (lf 3195149))) (node (node (lf 945840594210685075) (lf 116555749425176) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1441187619047702576) (lf 136347495432246) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1859683) (lf 7010555458514021908492) (lf 1859683) (lf 1859683)) (node (lf 3391821) (lf 127558247841886) (lf 3391821) (lf 3391821))) (node (node (lf 121506572230797) (lf 85767007764508) (lf 121506572230797) (lf 121506572230797)) (node (lf 57729796874309) (lf 1035947767908483136) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500755017) (lf 127553281785876) (lf 66527500755017) (lf 66527500755017)) (lf 3383707))) (node (node (node (lf 1597587) (lf 116557292929078) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 14630469696) (lf 1400875) (lf 1400875)) (node (lf 14295916691) (lf 855780694075883568) (lf 14295916691) (lf 14295916691)) (node (lf 974903) (lf 8781505950983259668512) (lf 974903) (lf 974903))) (node (node (lf 253963) (lf 1116978477548142616) (lf 253963) (lf 253963)) (node (lf 11879678096) (lf 954857684640202796) (lf 11879678096) (lf 11879678096)) (node (lf 6241755165) (lf 6272559594774731063308) (lf 6241755165) (lf 6241755165)) (node (lf 3424537) (lf 1044939579503476798) (lf 3424537) (lf 3424537))) (node (node (lf 30238650343447) (lf 10469425180) (lf 30238650343447) (lf 30238650343447)) (node (lf 55530236715075) (lf 117655261069366) (lf 55530236715075) (lf 55530236715075)) (node (lf 107598678076773038304280644) (lf 7674755338759085572108) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3473755)) (node (node (lf 4228112411) (lf 963856087936237596) (lf 4228112411) (lf 4228112411)) (node (lf 1044945627757707400) (lf 8486484168583169130568) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906463915) (lf 8191147084731138834454) (lf 15906463915) (lf 15906463915)) (lf 94560952975371))) (node (node (node (lf 11074117765) (lf 125351036977163) (lf 11074117765) (lf 11074117765)) (node (lf 33538393350181) (lf 14362001484) (lf 33538393350181) (lf 33538393350181)) (node (lf 121510330671253) (lf 7674512142180183867400) (lf 121510330671253) (lf 121510330671253)) (node (lf 140754200477928) (lf 8781695102167609573408) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1695919) (lf 1008900880973791256) (lf 1695919) (lf 1695919)) (node (lf 11584834534455804051482) (lf 1008900880974053420) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6376054815) (lf 6125012663782550487052) (lf 6376054815) (lf 6376054815)) (node (lf 3195179) (lf 8560172060188781084734) (lf 3195179) (lf 3195179))) (node (node (lf 1261021641035644936) (lf 7379472334386467536924) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1026930679425286276) (lf 954865381221695546) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1062977070777794724) (lf 7010456383720266088468) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3424615)) (node (node (lf 35736342749213) (lf 981870488190664732) (lf 35736342749213) (lf 35736342749213)) (node (lf 100344827939107644646129676) (lf 117655261069388) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941733) (lf 114359276273686) (lf 1941733) (lf 1941733)) (lf 10470121500))) (node (node (node (lf 9739988966106397196292) (lf 963886874261880843) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1062946280693907596) (lf 125358687682646) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 999917328870719638) (lf 91268592222216) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 210014640521278) (lf 12349390886) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10805715081) (lf 7516717080) (lf 10805715081) (lf 10805715081)) (node (lf 35738356244535) (lf 900822184887795766) (lf 35738356244535) (lf 35738356244535)) (node (lf 1585320401457348688) (lf 90169349013516) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3350935) (lf 8560181070686570725444) (lf 3350935) (lf 3350935))) (node (node (lf 8043618171440365453450) (lf 1008892084880850972) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 127007486189767) (lf 981894675969933376) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143526599) (lf 8560081965106489327636) (lf 131407143526599) (lf 131407143526599)) (lf 3408249)) (node (node (lf 123156108132496) (lf 123156845821996) (lf 123156108132496) (lf 123156108132496)) (node (lf 13893198023) (lf 8412679184486756958292) (lf 13893198023) (lf 13893198023)) (node (lf 62129856913457) (lf 1044936278955327514) (lf 62129856913457) (lf 62129856913457)) (lf 1105996)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1138800) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369347237) (lf 116560715481146) (lf 15369347237) (lf 15369347237)) (node (lf 123159329751184) (lf 1117019159479058534) (lf 123159329751184) (lf 123159329751184)) (node (lf 1859795) (lf 855785095008075808) (lf 1859795) (lf 1859795))) (node (node (lf 80999653353768227677749252) (lf 10469212184) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8781505959783715651750) (lf 94562295398444) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 990912328639266970) (lf 7674737322161552801800) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211535) (lf 8191210149419573297200) (lf 3211535) (lf 3211535))) (node (node (lf 83418980732527781374738436) (lf 1117010363385823256) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4765294659) (lf 1035937872303685686) (lf 4765294659) (lf 4765294659)) (node (lf 1876195) (lf 8560081960708442816524) (lf 1876195) (lf 1876195)) (lf 3244369)) (node (node (lf 121506572181645) (lf 1008892084880932892) (lf 121506572181645) (lf 121506572181645)) (node (lf 12101532530700077023300) (lf 1117015860944044096) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 66528037642313) (lf 6493974572352735019030) (lf 66528037642313) (lf 66528037642313)) (lf 3506559))) (node (node (node (lf 872488965) (lf 102258876825611) (lf 872488965) (lf 872488965)) (node (lf 11745468587) (lf 917568) (lf 11745468587) (lf 11745468587)) (node (lf 14698569923) (lf 13959602256) (lf 14698569923) (lf 14698569923)) (node (lf 16712130791) (lf 8560172043696106668064) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187975) (lf 524312) (lf 1187975) (lf 1187975)) (node (lf 1507476) (lf 1035922479140831276) (lf 1507476) (lf 1507476)) (node (lf 15101305045) (lf 7674512144379207122956) (lf 15101305045) (lf 15101305045)) (node (lf 3391773) (lf 13154844740) (lf 3391773) (lf 3391773))) (node (node (lf 84023517438318590189256710) (lf 10469605404) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 55531042054213) (lf 1035953265466703926) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678076773038304034852) (lf 8781559983183671934988) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3408225)) (node (node (lf 10805829787) (lf 1035913683047907356) (lf 10805829787) (lf 10805829787)) (node (lf 14698537163) (lf 1026930673720262728) (lf 14698537163) (lf 14698537163)) (node (lf 130857723248842) (lf 12349259798) (lf 130857723248842) (lf 130857723248842)) (lf 102263909990424))) (node (node (node (lf 13221798021) (lf 109956263641099) (lf 13221798021) (lf 13221798021)) (node (lf 90673421238057828838834188) (lf 15435874380) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 990909030104334484) (lf 7305586267904576503816) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140754200363192) (lf 7010555471708161441828) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 3288473613) (lf 4295409688) (lf 3288473613) (lf 3288473613)) (node (lf 12752216234) (lf 7896161321232462676012) (lf 12752216234) (lf 12752216234)) (node (lf 123710025162959) (lf 7674539165976971395084) (lf 123710025162959) (lf 123710025162959)) (node (lf 3506477) (lf 8560181067388035842110) (lf 3506477) (lf 3506477))) (node (node (lf 50031738724379) (lf 8043555121041219354652) (lf 50031738724379) (lf 50031738724379)) (node (lf 1630279) (lf 1035930175722324026) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 7010483405318030360596) (lf 57731273252903) (lf 57731273252903)) (lf 3342703)) (node (node (lf 53330676293661) (lf 1008892085954936860) (lf 53330676293661) (lf 53330676293661)) (node (lf 6376005711) (lf 119854284357708) (lf 6376005711) (lf 6376005711)) (node (lf 7584211047) (lf 8781650060673777647638) (lf 7584211047) (lf 7584211047)) (lf 1105974))) (node (node (node (lf 900799099506311300) (lf 981902372551442443) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288719399) (lf 123159932829786) (lf 3288719399) (lf 3288719399)) (node (lf 9076798001593970114710) (lf 8191147077034557440008) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195139) (lf 8781505954281794551846) (lf 3195139) (lf 3195139))) (node (node (lf 14027071633) (lf 963880277192015896) (lf 14027071633) (lf 14027071633)) (node (lf 4228341815) (lf 1008908577555300406) (lf 4228341815) (lf 4228341815)) (node (lf 1585320401323032608) (lf 7453232280287582666764) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3473729) (lf 127556503011396) (lf 3473729) (lf 3473729))) (node (node (lf 18143888236557) (lf 837755296893321244) (lf 18143888236557) (lf 18143888236557)) (node (lf 7896134315035445444742) (lf 109958679560256) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076870068535266394310) (lf 7231979442191768993812) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3506553)) (node (node (lf 2886000675) (lf 136350985551916) (lf 2886000675) (lf 2886000675)) (node (lf 16040714439) (lf 8412697199984778100822) (lf 16040714439) (lf 16040714439)) (node (lf 62129454063665) (lf 7674755346455666966554) (lf 62129454063665) (lf 62129454063665)) (lf 14362402902)))) (node (node (node (node (lf 1335429) (lf 837764092583575563) (lf 1335429) (lf 1335429)) (node (lf 10846928735012479320070) (lf 125356808634426) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5839167571) (lf 909809595953266710) (lf 5839167571) (lf 5839167571)) (node (lf 958549) (lf 12349341728) (lf 958549) (lf 958549))) (node (node (lf 95118293049477) (lf 900805692213133336) (lf 95118293049477) (lf 95118293049477)) (node (lf 62126769446929) (lf 963864884029079596) (lf 62126769446929) (lf 62126769446929)) (node (lf 6241869909) (lf 7674755336560062316552) (lf 6241869909) (lf 6241869909)) (node (lf 3326223) (lf 8560181059691454447664) (lf 3326223) (lf 3326223))) (node (node (lf 14295408787) (lf 1117012562409111576) (lf 14295408787) (lf 14295408787)) (node (lf 15235326147) (lf 119852807847990) (lf 15235326147) (lf 15235326147)) (node (lf 15504007363) (lf 7453340366678639755276) (lf 15504007363) (lf 15504007363)) (lf 3490133)) (node (node (lf 990878240020267148) (lf 1116978477548437532) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 128107132035271) (lf 109958679593032) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835899593) (lf 7674566193072293806102) (lf 136904835899593) (lf 136904835899593)) (lf 117656804573195))) (node (node (node (lf 2483134469) (lf 963872580610506763) (lf 2483134469) (lf 2483134469)) (node (lf 11745452195) (lf 117661166649416) (lf 11745452195) (lf 11745452195)) (node (lf 46734814781461) (lf 7453115184498247565320) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 114359947362336) (lf 2039929) (lf 2039929))) (node (node (lf 1302667) (lf 14362001432) (lf 1302667) (lf 1302667)) (node (lf 11437260579116744491030) (lf 7822320301741961707564) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 53332690034775) (lf 7010438364923710062604) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178785) (lf 1044943977549987910) (lf 3178785) (lf 3178785))) (node (node (lf 963857191810515078) (lf 123155772080156) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 117111478853827) (lf 102259682181178) (lf 117111478853827) (lf 117111478853827)) (node (lf 130307766132933) (lf 5682272796012252938260) (lf 130307766132933) (lf 130307766132933)) (lf 3539297)) (node (node (lf 10671579287) (lf 8265096193911231774748) (lf 10671579287) (lf 10671579287)) (node (lf 44535388921869) (lf 1117002666804641864) (lf 44535388921869) (lf 44535388921869)) (node (lf 130857051963562) (lf 7305793441184017317910) (lf 130857051963562) (lf 130857051963562)) (lf 117656804573208))) (node (node (node (lf 319495) (lf 119852807847947) (lf 319495) (lf 319495)) (node (lf 130304007577771) (lf 119860995244116) (lf 130304007577771) (lf 130304007577771)) (node (lf 12618104422856248672278) (lf 6493974564656153624584) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1711431637323710524) (lf 104464611000356) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 5435957257) (lf 1008908577555300376) (lf 5435957257) (lf 5435957257)) (node (lf 104466155389082) (lf 8412679162496524402732) (lf 104466155389082) (lf 104466155389082)) (node (lf 1008928926708973774) (lf 6272613637970259607564) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3408183) (lf 8191291221909447508030) (lf 3408183) (lf 3408183))) (node (node (lf 120407194837147) (lf 774704905331245084) (lf 120407194837147) (lf 120407194837147)) (node (lf 56630687899719) (lf 8265105217603160948794) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563847118798918) (lf 87970862596116) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457393)) (node (node (lf 87046200935750735069642768) (lf 11543167020) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 7449731147) (lf 123152819290188) (lf 7449731147) (lf 7449731147)) (node (lf 13503521126143398363182) (lf 87971265249306) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 12482723851))) (node (node (node (lf 109960827576452) (lf 117656804786262) (lf 109960827576452) (lf 109960827576452)) (node (lf 7449468967) (lf 136354072559706) (lf 7449468967) (lf 7449468967)) (node (lf 12765570287955625001034) (lf 891813890416492552) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3514795) (lf 122056931524646) (lf 3514795) (lf 3514795))) (node (node (lf 3422740499) (lf 1035937872303685656) (lf 3422740499) (lf 3422740499)) (node (lf 12819316894) (lf 109955995140150) (lf 12819316894) (lf 12819316894)) (node (lf 141302345490593) (lf 828755799320117260) (lf 141302345490593) (lf 141302345490593)) (node (lf 3178821) (lf 8560226107782356140102) (lf 3178821) (lf 3178821))) (node (node (lf 85837127663781805736280084) (lf 7896044218846057807900) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8486466157489704943750) (lf 123151745384512) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266164902) (lf 7674728321559367811092) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375485)) (node (node (lf 15235063971) (lf 622646) (lf 15235063971) (lf 15235063971)) (node (lf 53331750395977) (lf 8412724221582542372950) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577312604388730732592) (lf 90170691190816) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 14630871130)))) (node (node (node (node (lf 1204363) (lf 4295409675) (lf 1204363) (lf 1204363)) (node (lf 1035923583015338118) (lf 13422362688) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5839151123) (lf 10738376736) (lf 5839151123) (lf 5839151123)) (node (lf 8121147479) (lf 7674701306558673305632) (lf 8121147479) (lf 8121147479))) (node (node (lf 774704907479523466) (lf 1008892084880637976) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11879694508) (lf 837764093791649836) (lf 11879694508) (lf 11879694508)) (node (lf 6510321741) (lf 122054918258696) (lf 6510321741) (lf 6510321741)) (node (lf 3211543) (lf 130853695766576) (lf 3211543) (lf 3211543))) (node (node (lf 14295408773) (lf 1117015860944044056) (lf 14295408773) (lf 14295408773)) (node (lf 14161633475) (lf 7516815414) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 108861046964236) (lf 1876069) (lf 1876069)) (lf 3490135)) (node (node (lf 2214846487) (lf 8412616103305648078876) (lf 2214846487) (lf 2214846487)) (node (lf 128106595131529) (lf 8043744296414825070664) (lf 128106595131529) (lf 128106595131529)) (node (lf 136355080093896) (lf 828753600967917590) (lf 136355080093896) (lf 136355080093896)) (lf 85771235328024))) (node (node (node (lf 10000343173) (lf 5100797963) (lf 10000343173) (lf 10000343173)) (node (lf 1417261) (lf 126457259802696) (lf 1417261) (lf 1417261)) (node (lf 12544308438262509764628) (lf 6272559592575707807752) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 141303956300009) (lf 127554087092256) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1433735) (lf 15435874328) (lf 1433735) (lf 1433735)) (node (lf 2031801) (lf 900814490990870572) (lf 2031801) (lf 2031801)) (node (lf 6510338079) (lf 82472767504396) (lf 6510338079) (lf 6510338079)) (node (lf 3162407) (lf 15570763880) (lf 3162407) (lf 3162407))) (node (node (lf 13745439023113) (lf 136349911810076) (lf 13745439023113) (lf 13745439023113)) (node (lf 117111478853765) (lf 1008908577555349562) (lf 117111478853765) (lf 117111478853765)) (node (lf 1062977070778040516) (lf 82473304375316) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3457381)) (node (node (lf 14966579351) (lf 8265105201110486532124) (lf 14966579351) (lf 14966579351)) (node (lf 51132458639373) (lf 1035944469373550668) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584194605) (lf 8560172038198548529174) (lf 7584194605) (lf 7584194605)) (lf 136348502523928))) (node (node (node (lf 1368199) (lf 123154631229516) (lf 1368199) (lf 1368199)) (node (lf 130304007577765) (lf 14227996756) (lf 130304007577765) (lf 130304007577765)) (node (lf 118211661586583) (lf 8191075019440519381000) (lf 118211661586583) (lf 118211661586583)) (node (lf 17181802716) (lf 114360215797796) (lf 17181802716) (lf 17181802716))) (node (node (lf 9731940489) (lf 119852807749656) (lf 9731940489) (lf 9731940489)) (node (lf 4362575917) (lf 1026915280557473836) (lf 4362575917) (lf 4362575917)) (node (lf 1008928926440472734) (lf 87970325725196) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3391803) (lf 8560289153779092930622) (lf 3391803) (lf 3391803))) (node (node (lf 120409073901723) (lf 900805692213346332) (lf 120409073901723) (lf 120409073901723)) (node (lf 113812943986883) (lf 981886980865081402) (lf 113812943986883) (lf 113812943986883)) (node (lf 131407277777095) (lf 7010555462912068419604) (lf 131407277777095) (lf 131407277777095)) (lf 3424627)) (node (node (lf 88521290514576) (lf 11543347244) (lf 88521290514576) (lf 88521290514576)) (node (lf 14027448523) (lf 1117018059967332428) (lf 14027448523) (lf 14027448523)) (node (lf 62129856946281) (lf 7010555466210603302938) (lf 62129856946281) (lf 62129856946281)) (lf 1138752))) (node (node (node (lf 352267) (lf 1008926172627337306) (lf 352267) (lf 352267)) (node (lf 12819243183) (lf 136354475212896) (lf 12819243183) (lf 12819243183)) (node (lf 122610379350171) (lf 7231979435594699227144) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211529) (lf 8560081977201117233194) (lf 3211529) (lf 3211529))) (node (node (lf 14161191059) (lf 123151745384472) (lf 14161191059) (lf 14161191059)) (node (lf 35738356260913) (lf 119852807749686) (lf 35738356260913) (lf 35738356260913)) (node (lf 1013431976714698912) (lf 93467883945996) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3293511) (lf 8781695123058330501190) (lf 3293511) (lf 3293511))) (node (node (lf 88521223397517) (lf 8486340029205837201436) (lf 88521223397517) (lf 88521223397517)) (node (lf 40136939708425) (lf 981901273039798336) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500755045) (lf 7674755343157132083220) (lf 66527500755045) (lf 66527500755045)) (lf 3473789)) (node (node (lf 1017906985415508131) (lf 15033172022) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 62128917192721) (lf 8412724223781565628506) (lf 62128917192721) (lf 62128917192721)) (node (lf 974931) (lf 91270202834976) (lf 974931) (lf 974931)) (lf 15301927012))))) (node (node (node (node (node (lf 548869) (lf 917511) (lf 548869) (lf 548869)) (node (lf 125905692565667) (lf 12482773050) (lf 125905692565667) (lf 125905692565667)) (node (lf 123159329751240) (lf 1035953266137808996) (lf 123159329751240) (lf 123159329751240)) (node (lf 13651122103079349665842) (lf 8191147090228696973344) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1663115) (lf 123152819290123) (lf 1663115) (lf 1663115)) (node (lf 12819226791) (lf 136354877866086) (lf 12819226791) (lf 12819226791)) (node (lf 999920078253867210) (lf 7674728314962298044424) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244301) (lf 1044936280431722544) (lf 3244301) (lf 3244301))) (node (node (lf 1220629) (lf 981902372551442456) (lf 1220629) (lf 1220629)) (node (lf 1441187619047702560) (lf 109956263641142) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 6913040483) (lf 7453277316283856453644) (lf 6913040483) (lf 6913040483)) (node (lf 3457357) (lf 130856782774366) (lf 3457357) (lf 3457357))) (node (node (lf 88521223348365) (lf 954848888547180572) (lf 88521223348365) (lf 88521223348365)) (node (lf 44535120437257) (lf 1026943867054456896) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642341) (lf 8781650059574266019860) (lf 66528037642341) (lf 66528037642341)) (lf 3408255))) (node (node (node (lf 1597603) (lf 117656804573238) (lf 1597603) (lf 1597603)) (node (lf 10994466657705893576714) (lf 15033172032) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14698602707) (lf 104465953628222) (lf 14698602707) (lf 14698602707)) (node (lf 7986798679) (lf 7305793446681575456800) (lf 7986798679) (lf 7986798679))) (node (node (lf 385035) (lf 11543085080) (lf 385035) (lf 385035)) (node (lf 3959873587) (lf 963864884029161516) (lf 3959873587) (lf 3959873587)) (node (lf 15101305051) (lf 7010429357724455305228) (lf 15101305051) (lf 15101305051)) (node (lf 3522841) (lf 1071961177267748926) (lf 3522841) (lf 3522841))) (node (node (lf 47832447000599) (lf 102265050841116) (lf 47832447000599) (lf 47832447000599)) (node (lf 55531042021443) (lf 1026940568519524406) (lf 55531042021443) (lf 55531042021443)) (node (lf 107598678076773038304280612) (lf 111060070252556) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3490139)) (node (node (lf 4228112407) (lf 981870486714155036) (lf 4228112407) (lf 4228112407)) (node (lf 1044949476249747592) (lf 981894677446475848) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040878251) (lf 8560081966206000955414) (lf 16040878251) (lf 16040878251)) (lf 9060139032))) (node (node (node (lf 13221601413) (lf 9060614208) (lf 13221601413) (lf 13221601413)) (node (lf 26941055082509) (lf 14630469708) (lf 26941055082509) (lf 26941055082509)) (node (lf 120960574963908) (lf 81372987424776) (lf 120960574963908) (lf 120960574963908)) (node (lf 1153058410315186360) (lf 7010528450110397169700) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 7600842271574581133446) (lf 1026915279751708696) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11584834534455803985946) (lf 1026915279751970860) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 123710025195735) (lf 6272586616372495335436) (lf 123710025195735) (lf 123710025195735)) (node (lf 3309867) (lf 7674737351848366751806) (lf 3309867) (lf 3309867))) (node (node (lf 1261025489527685128) (lf 774704902915325980) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 8412670170696942895236) (lf 963872580610654266) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 84672327663636) (lf 1892455) (lf 1892455)) (lf 3457383)) (node (node (lf 35736342732825) (lf 9150566931048665137180) (lf 35736342732825) (lf 35736342732825)) (node (lf 100344827939109294114897932) (lf 1117010363385823308) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941677) (lf 122055857782806) (lf 1941677) (lf 1941677)) (lf 11543830572))) (node (node (node (lf 79791760533807327459983364) (lf 981901273039798283) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1062944631225090188) (lf 126458199326806) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1108007568553951382) (lf 93467615510536) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17249018081) (lf 7305766428382346068006) (lf 17249018081) (lf 17249018081))) (node (node (lf 11879456905) (lf 136347495432216) (lf 11879456905) (lf 11879456905)) (node (lf 4362592315) (lf 102259682132022) (lf 4362592315) (lf 4362592315)) (node (lf 1585320401457348640) (lf 8560027917512914272268) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3375425) (lf 114362363281476) (lf 3375425) (lf 3375425))) (node (node (lf 8043618172539877081226) (lf 1026906483658768412) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 127008023060679) (lf 1008916274136809536) (lf 127008023060679) (lf 127008023060679)) (node (lf 127008828350631) (lf 855785094202769428) (lf 127008828350631) (lf 127008828350631)) (lf 3424633)) (node (node (lf 123156108116112) (lf 125355869110316) (lf 123156108116112) (lf 123156108116112)) (node (lf 14966972619) (lf 963886876006727764) (lf 14966972619) (lf 14966972619)) (node (lf 62129856716849) (lf 7674701303260138422298) (lf 62129856716849) (lf 62129856716849)) (lf 1138764)))) (node (node (node (node (lf 1106053) (lf 16644104312) (lf 1106053) (lf 1106053)) (node (lf 125905692565637) (lf 117660227125306) (lf 125905692565637) (lf 125905692565637)) (node (lf 1008921229322158224) (lf 9127763976) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16510632146) (lf 882806692772347936) (lf 16510632146) (lf 16510632146))) (node (node (lf 81000834017446539126980612) (lf 774704900767711256) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 900814488306368556) (lf 1450033) (lf 1450033)) (node (lf 999919527894007962) (lf 108860778528776) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244303) (lf 8560145030894435418160) (lf 3244303) (lf 3244303))) (node (node (lf 10182981044251920580612) (lf 1008926169741606936) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 13356277955) (lf 109958679560246) (lf 13356277955) (lf 13356277955)) (node (lf 15369789635) (lf 855785093665898508) (lf 15369789635) (lf 15369789635)) (lf 3375445)) (node (node (lf 720662262378037388) (lf 1026906483658850332) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 114912455614661) (lf 125351842578496) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835916005) (lf 828750302432985110) (lf 136904835916005) (lf 136904835916005)) (lf 3539327))) (node (node (node (lf 1409359877) (lf 102263910039610) (lf 1409359877) (lf 1409359877)) (node (lf 102815948431523) (lf 16643981376) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698569875) (lf 5460866824533992112136) (lf 14698569875) (lf 14698569875)) (node (lf 16712130775) (lf 7674737335355692335136) (lf 16712130775) (lf 16712130775))) (node (node (lf 1302673) (lf 13422362648) (lf 1302673) (lf 1302673)) (node (lf 1343636) (lf 94565516705836) (lf 1343636) (lf 1343636)) (node (lf 15101304989) (lf 81373255860236) (lf 15101304989) (lf 15101304989)) (node (lf 3440925) (lf 1044942878038360132) (lf 3440925) (lf 3440925))) (node (node (lf 84023517546408279781031942) (lf 116558702215196) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 55531042086981) (lf 125351842578486) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108474425541) (lf 122055186694156) (lf 128108474425541) (lf 128108474425541)) (lf 3440993)) (node (node (lf 10805829783) (lf 85769423781916) (lf 10805829783) (lf 10805829783)) (node (lf 14698504387) (lf 9150611991234194735176) (lf 14698504387) (lf 14698504387)) (node (lf 130857723248810) (lf 1044936278686892054) (lf 130857723248810) (lf 130857723248810)) (lf 4295163915))) (node (node (node (lf 1105927) (lf 117656804573260) (lf 1105927) (lf 1105927)) (node (lf 90673421238059478307602444) (lf 917580) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 120960574849172) (lf 7674521149379438624776) (lf 120960574849172) (lf 120960574849172)) (node (lf 893021) (lf 96768029491236) (lf 893021) (lf 893021))) (node (node (lf 5435957261) (lf 109955995058200) (lf 5435957261) (lf 5435957261)) (node (lf 12752216218) (lf 8265096202707324796972) (lf 12752216218) (lf 12752216218)) (node (lf 123710025162911) (lf 84671790792716) (lf 123710025162911) (lf 123710025162911)) (node (lf 3522861) (lf 8781541996272953114686) (lf 3522861) (lf 3522861))) (node (node (lf 85231410240267290920763402) (lf 8264916049926136627228) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 56629748359235) (lf 102262098198586) (lf 56629748359235) (lf 56629748359235)) (node (lf 56631493189671) (lf 7305631310497920057364) (lf 56631493189671) (lf 56631493189671)) (lf 3375473)) (node (node (lf 53330676293657) (lf 9150593952646429409308) (lf 53330676293657) (lf 53330676293657)) (node (lf 7449747535) (lf 1117012562409111628) (lf 7449747535) (lf 7449747535)) (node (lf 7584211023) (lf 6125039693076896153626) (lf 7584211023) (lf 7584211023)) (lf 442379))) (node (node (node (lf 900799099506311300) (lf 1008923973335646294) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449485359) (lf 125358956118106) (lf 7449485359) (lf 7449485359)) (node (lf 1794139) (lf 8560081958509419560968) (lf 1794139) (lf 1794139)) (node (lf 3318163) (lf 107763280150566) (lf 3318163) (lf 3318163))) (node (node (lf 14027202705) (lf 981894675969933336) (lf 14027202705) (lf 14027202705)) (node (lf 4228309039) (lf 1026922976333217846) (lf 4228309039) (lf 4228309039)) (node (lf 123710025212113) (lf 8191102043237306908684) (lf 123710025212113) (lf 123710025212113)) (node (lf 3506497) (lf 130855037943876) (lf 3506497) (lf 3506497))) (node (node (lf 15944730714125) (lf 7379535384781250838556) (lf 15944730714125) (lf 15944730714125)) (node (lf 8486430125394151096454) (lf 1117002666804314176) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266394278) (lf 104463537258516) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3539321)) (node (node (lf 3422904355) (lf 12482723894) (lf 3422904355) (lf 3422904355)) (node (lf 16040845519) (lf 8486484176279750525014) (lf 16040845519) (lf 16040845519)) (node (lf 13577312605488510992464) (lf 111061009776666) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 14362435670)))) (node (node (node (node (lf 1597573) (lf 94562295316491) (lf 1597573) (lf 1597573)) (node (lf 10847144907794593103878) (lf 126456320278586) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6107603027) (lf 765696606900404250) (lf 6107603027) (lf 6107603027)) (node (lf 2023543) (lf 999900283084193824) (lf 2023543) (lf 2023543))) (node (node (lf 6346382602072256233604) (lf 85767007469592) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11215908654132681342992) (lf 981879282806997036) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6241869901) (lf 111059801817096) (lf 6241869901) (lf 6241869901)) (node (lf 3195157) (lf 114361021104176) (lf 3195157) (lf 3195157))) (node (node (lf 10537312389) (lf 1026943867054456856) (lf 10537312389) (lf 10537312389)) (node (lf 13624729795) (lf 123151745384502) (lf 13624729795) (lf 13624729795)) (node (lf 15504007331) (lf 104463000387596) (lf 15504007331) (lf 15504007331)) (lf 3539285)) (node (node (lf 990879889489035404) (lf 900805692481929244) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 128106595147913) (lf 8265096218100487585864) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117020816129425608) (lf 87970996813846) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 123154362793995))) (node (node (node (lf 4630618117) (lf 981886979388424203) (lf 4630618117) (lf 4630618117)) (node (lf 12550791339) (lf 119860189937736) (lf 12550791339) (lf 12550791339)) (node (lf 12544308438262509879364) (lf 7674476113383164837896) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1693419988264583272) (lf 8560226086891635212320) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1433739) (lf 14630469656) (lf 1433739) (lf 1433739)) (node (lf 11437512784544503578662) (lf 8043681230626878980140) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510338139) (lf 7231799293808627335180) (lf 6510338139) (lf 6510338139)) (node (lf 3211553) (lf 13960151120) (lf 3211553) (lf 3211553))) (node (node (lf 117657878806662) (lf 125354795368476) (lf 117657878806662) (lf 117657878806662)) (node (lf 125907571876035) (lf 954865381221597242) (lf 125907571876035) (lf 125907571876035)) (node (lf 130307766132901) (lf 6493929535256949604372) (lf 130307766132901) (lf 130307766132901)) (lf 3375461)) (node (node (lf 12819095707) (lf 8486457122796149047324) (lf 12819095707) (lf 12819095707)) (node (lf 42336231399437) (lf 981901273039798348) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 7453367393773962166294) (lf 1941613) (lf 1941613)) (lf 125353654517784))) (node (node (node (lf 581639) (lf 119856096297036) (lf 581639) (lf 581639)) (node (lf 95119232770189) (lf 123159530176596) (lf 95119232770189) (lf 95119232770189)) (node (lf 12618104419007622332438) (lf 7305631303900850290696) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2105581) (lf 8191210142822503530532) (lf 2105581) (lf 2105581))) (node (node (lf 3288604689) (lf 102262098051096) (lf 3288604689) (lf 3288604689)) (node (lf 4362575931) (lf 981879284283686956) (lf 4362575931) (lf 4362575931)) (node (lf 8265145767599913156766) (lf 828750301761896460) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3424567) (lf 122058542137406) (lf 3424567) (lf 3424567))) (node (node (lf 102814874558611) (lf 9150359765465805717532) (lf 102814874558611) (lf 102814874558611)) (node (lf 98530627489893313900199942) (lf 8412679170193105797178) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118798886) (lf 8560009907512451268628) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3482023)) (node (node (lf 87046201075363972919820304) (lf 102266124582956) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 6375989319) (lf 1117015860944044108) (lf 6375989319) (lf 6375989319)) (node (lf 16040911055) (lf 7010528444612839030810) (lf 16040911055) (lf 16040911055)) (lf 12483387450))) (node (node (node (lf 1138699) (lf 117655261069323) (lf 1138699) (lf 1138699)) (node (lf 7449600047) (lf 125359358771296) (lf 7449600047) (lf 7449600047)) (node (lf 12765570287955625000986) (lf 936849886690279432) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3547567) (lf 127554489745446) (lf 3547567) (lf 3547567))) (node (node (lf 5570224147) (lf 109958679560216) (lf 5570224147) (lf 5570224147)) (node (lf 105015844126878) (lf 5100798006) (lf 105015844126878) (lf 105015844126878)) (node (lf 123709890896033) (lf 7010528436916257636364) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162439) (lf 8781587036667273412678) (lf 3162439) (lf 3162439))) (node (node (lf 85837127663781805736280076) (lf 8043618171436002656284) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1646665) (lf 126450682921024) (lf 1646665) (lf 1646665)) (node (lf 9076870067985174806694) (lf 107762072190996) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391869)) (node (node (lf 11476983971) (lf 14227767350) (lf 11476983971) (lf 11476983971)) (node (lf 62127843418185) (lf 8486511197877514797142) (lf 62127843418185) (lf 62127843418185)) (node (lf 958547) (lf 8191093047033168429088) (lf 958547) (lf 958547)) (lf 15033171975)))) (node (node (node (node (lf 1335435) (lf 5100716039) (lf 1335435) (lf 1335435)) (node (lf 126455045701766) (lf 622656) (lf 126455045701766) (lf 126455045701766)) (node (lf 14430150867) (lf 999887086058979360) (lf 14430150867) (lf 14430150867)) (node (lf 8121147447) (lf 104464342564896) (lf 8121147447) (lf 8121147447))) (node (node (lf 774704907278172292) (lf 1026906483658555416) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 97318457409680) (lf 7822257251347178405932) (lf 97318457409680) (lf 97318457409680)) (node (lf 6510321693) (lf 127552476479496) (lf 6510321693) (lf 6510321693)) (node (lf 3227927) (lf 891817192172601406) (lf 3227927) (lf 3227927))) (node (node (lf 954848892909928580) (lf 125351842578456) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 15235375299) (lf 136347495530550) (lf 15235375299) (lf 15235375299)) (node (lf 57731139264549) (lf 8191246158425383026700) (lf 57731139264549) (lf 57731139264549)) (lf 3359067)) (node (node (lf 4228128799) (lf 8486403079600620503068) (lf 4228128799) (lf 4228128799)) (node (lf 128107132035209) (lf 8265105225299742343240) (lf 128107132035209) (lf 128107132035209)) (node (lf 136355080077512) (lf 93468555034646) (lf 136355080077512) (lf 136355080077512)) (lf 1105944))) (node (node (node (lf 11074084997) (lf 117653516058635) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131685) (lf 13422690376) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510330785989) (lf 6493920521460625080328) (lf 121510330785989) (lf 121510330785989)) (node (lf 141303956299961) (lf 130852622024736) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1695879) (lf 917528) (lf 1695879) (lf 1695879)) (node (lf 1531963) (lf 954857684640301100) (lf 1531963) (lf 1531963)) (node (lf 6376087639) (lf 8191029985643268849676) (lf 6376087639) (lf 6376087639)) (node (lf 3211559) (lf 15973417070) (lf 3211559) (lf 3211559))) (node (node (lf 18143619768329) (lf 774704901438930972) (lf 18143619768329) (lf 18143619768329)) (node (lf 125907571875973) (lf 1026922976333267002) (lf 125907571875973) (lf 125907571875973)) (node (lf 1062977070778040484) (lf 8559964871516177481748) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3506533)) (node (node (lf 14966841503) (lf 9150548916650155622428) (lf 14966841503) (lf 14966841503)) (node (lf 59928551661581) (lf 116555749425228) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315693645) (lf 7674737329858134196246) (lf 7315693645) (lf 7315693645)) (lf 136348770959384))) (node (node (node (lf 1630343) (lf 7516815367) (lf 1630343) (lf 1630343)) (node (lf 130303739076749) (lf 136353669906516) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609976533143) (lf 8560009900915381501960) (lf 122609976533143) (lf 122609976533143)) (node (lf 7449862207) (lf 122056797306916) (lf 7449862207) (lf 7449862207))) (node (node (lf 10805715085) (lf 123151745286168) (lf 10805715085) (lf 10805715085)) (node (lf 4362575901) (lf 9150611975841031946284) (lf 4362575901) (lf 4362575901)) (node (lf 1004422578034032798) (lf 8191075021639542636556) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3473723) (lf 8781695118660283990078) (lf 3473723) (lf 3473723))) (node (node (lf 120409073868947) (lf 85767007682588) (lf 120409073868947) (lf 120409073868947)) (node (lf 118210990497987) (lf 1008908578629353530) (lf 118210990497987) (lf 118210990497987)) (node (lf 131407277777063) (lf 7453277320681902964756) (lf 131407277777063) (lf 131407277777063)) (lf 3506547)) (node (node (lf 1008894837821505680) (lf 116559775957036) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14027448519) (lf 126451354222668) (lf 14027448519) (lf 14027448519)) (node (lf 62129856946257) (lf 7674638252865355120666) (lf 62129856946257) (lf 62129856946257)) (lf 13422878792))) (node (node (node (lf 614411) (lf 1026940568519524363) (lf 614411) (lf 614411)) (node (lf 16040468655) (lf 126459138850916) (lf 16040468655) (lf 16040468655)) (node (lf 122610245066955) (lf 104462731952136) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227913) (lf 1044936280029069354) (lf 3227913) (lf 3227913))) (node (node (lf 10403111059) (lf 125351037075480) (lf 10403111059) (lf 10403111059)) (node (lf 35738356260897) (lf 123151745286198) (lf 35738356260897) (lf 35738356260897)) (node (lf 1153045214564941984) (lf 8191120057635816423436) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3424585) (lf 122059750096976) (lf 3424585) (lf 3424585))) (node (node (lf 121506840682651) (lf 837755300114546716) (lf 121506840682651) (lf 121506840682651)) (node (lf 57729796874311) (lf 1008922871206674496) (lf 57729796874311) (lf 57729796874311)) (node (lf 57731273498697) (lf 114359142055956) (lf 57731273498697) (lf 57731273498697)) (lf 3506557)) (node (node (lf 1351717) (lf 15301640246) (lf 1351717) (lf 1351717)) (node (lf 101553901283135817486237712) (lf 8486511200076538052698) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974899) (lf 7010555469509138186272) (lf 974899) (lf 974899)) (lf 15301640203))))))
set_option maxRecDepth 524288 in
private def p27451 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25a04ec081013904de02d8136826b016c09a406f80b201ba78ec0831e39058e041816282c3020c0b04165810605921b8c05f06e10dce02f837286db017c1b646b9862e3d82111c05d0445074e35c81d2a06306bc7e6c05b1f99053e03d80f302d6053a817c519005140b6334865c8d971d5c36546d181a61b42815c05b035e04ca814c62f0c893c9e02d81af1e4d0dd602f8374a04f06cc26f502589b61374811c427091940862e38264a03f03b42054009834e002280ec0fb0051406e0f88212a0330d9c234501780b200fc037501587d615da348c5831f0502a634880a880d700ec02c806aa02700fc7a95011807e3dd2807c0ef07c2031a806c95905d625b2793c13300263c9a03ac04100e9402e13f82a2a0131bdc33d47598eb21bcc378830a8d1f02a4347812c9faf1e1c330470b81660a8a1ffc70b07fd19ae335808c8d2b1a54054468b8d1602a2575cfc3042d1b0e17389ee8d470bac575469b827e034413680088d03138c438400980a21a0439486c3042a0024002869a8d03014434086a31fad401e05780c105454016176882c9fa300340548fd10cd9400e062840e8cd719ac054468d8d1a02a2800c02f00a203440b580670d2e042a33fc67f0d0d3ffe249841b096a11da7fec1b704fa0bda7f8c6111fe13fee16b82e706093fe63c386dd8ef21b727f5c059007a3c9a363c0591fd51a2636387290d113fde3b386ea9feb07fc15746398c7219543b287790eed3f5605780bb1fa918ee3088417092a18ea33ac6750e293fce20884e69fe3186431c4fef8f0e1c863bc87209f6b0e5420546db9fca1b6c3c28fb48ecf1da43b346938d2602a27f6c10705591c7638e87330f191c463bc87109fd7039c7ea4fe98c4612e433242fb836e0bea7f3c57d1e613f9615382ed05893efe06f8fbe9fc7084c15746978d2e1dcc33e4fe187de136a7efc05b037604ca362c22701523f4436246c18ec21b027eec6b90cff1d8433f46d180aa1b42035c0dd00d504be02980a90d1e04ba7ecc7850db51b4601780648d0b1dcc34242998da20a627e3c7830cc93cd63088f990f07195479a87828d7b3c8439b46838a4e181c7e387368cdf01f402a81ed1fb2089c35f87730d8919ae34587710d05001e35e86c30cd619bc33d86fd000e01a237dc7610df53f6e36187290df93f660f682169faf0194001812a9fab00f40354fc1810e0f7406346a18d4202a234fc7610d3d1a3e34f87610d1d1a8634886a10255001e00383589f7f02040c38fbe8e93014c01880d1027e01940548fc10cf51aa63a486a89f973f2c35e4fd38ee21af237bc7710ded3f463b9868c9f9f1ad40ea4fcd81f204ca34dc12b00ca1a6c7e5c7710cf51ade35b8fc98ee61a5a7e3c7850eb53f1633786c2853f038414f4fc38d8602a4337869282cf020c07f8166852f0a5c368c0a90da23f063b8868a9f7f010c04b4fbd80ba0a1c0f8821a80e3016403847558be219ce33987549f7718643318f230c6d01b6020806c9e4f039403546d98106059a17ac6191e4d0bce17a80c105e519de33b86d883f307e43074fb98b26191231dc4390e2a18ec33ac6750ed93ede24f81c909cd3ed637383069f6705340ba46798ec619e43c18f998c321992338c7670ce21bac18244e98caa13a47cc87769f631cc433a8faf8dde0c1a7d6cf6300513eae37386790f063e9a7d4c1f3008a084a7d0c41f1f413e9e31286649f4b107c7d1c4b11f43046c2244f9f8dce1b4e3c286d29f3b13947cdc7111f331de43964f978c2218ea7cac12705711abe35787138ed21c4a7c9c04904253e4639387330dc11c7e3c2871e9f1f19c436b82b88ebb11dc30387230ed21d727c6c70f0e331e1438c4f8b8c563e2609384549f0f0a0c11d4f858cce19127c1c6610bde1e0c3c2874e9f031394208c7670ed21cba203c407016610427bfc53d0cb6111a7bec62505d60ada7bdc615082a10da7bcc013004a0d0a7bbc1f305a53dd602c80e700d53d0e18b8f4297c315643074bd997b23dd42bd858717c13dd65f1857d17bd2f665ee8bdb0b022f627b9cc9906fe323a7b8c6670c993dbe05780b309b51a863a486a09edb0dbc2b0c5590ac2183a7b5c0b9017e00a27b4c5b91ecf184c2968f658caa1cec3b4877a9ec707d430744658c62119402f83e506dd3d8602f83e506d93d7e31784d49ebb017c322862d0c5e0dd27adc0fd08613d66304860d08cd3d5e316864a9eab12dc2744f5381ca3d4602c806a83cf03e408f41e183ce02bc0f04f4f80b20e7c0374f4d89e60f842074f4b8b3e166c7a4c62d0c1d3d1e07582a29e8b09fc2ed4f43810e0f941d8446b88d6182c2324f4189e213bc32e4f3f88ce119431884d89e7b021c1888f3c89b30f7c02f838f061e0dba26ac4d901861352036c05901d20e6c0364f3d87ba0ec279dc655060a1ddc3bc86e89e73084410480289e6f11d432a871f1e6b1e143ba4f3383ee08ea798c6110c72149c797c7650e731de439c4f2d84923cae32a86cb0eae1df2794c403080a031a793c6391e4b198c791c7631e431e143c14f1f8c22187431d4f1d8206058a78dc60d0c1615cc2b6828904353c66308861f0c753c5e16f82e1155d25564c982dd12a93c56211842500513c4e15382e51e230b5c161422383ee0a041114f0f8b7612741e04f0d852616f412446378c2218da785c3550719) (q (ReplayFast.packedGroup 6 0x15f45d64d9f9e1239dc2a88efa9ab7105c23b4d098b0e14b4797863699530b7418342bb80b60aea633c427216d30f62578fa09877013482c4c2f876a0ecc654402b80560af234bc2dd05263cea344c5f104d719cc3b5402ba1d618bc17981b103ba0afc169808302f605f40ad815720560be405e80c504d60a1c13e828b005611a4306842900cd08a680982ae819f3fbc23b4067876216d2015c62f03ca199c81581dd095e19140b48c6709f61164307855906360dbc1578377072e3d8c014802b019e34243448c2f045203c409e810b0d2e019a114ccbd0452367a617ccaf0452356a344cd091ac21a24033867d1f92042c0788da28d1304f46d140cf98d6033c6174229819a09040468689045130be6178c3d187603340f6904498cf0794333862f1f6a1912067cc3918ca319c06680330482033a15dc05f08d50ad615a85ff0575444613e82f88cff19fc046510f8e621dea886c4f30811442e0428283018d1a3e029868ea21301340145107836a03fc09a50e387d60dca7b0c3e521c50a961658f60853b0a94058829ca20b0bb478c8f230cc9440e329874309721c3c880cf210cc125ce4b982df166d43fe28385268e87105421c45578aae1d0c39b50f7882a43da341c5070d0543f625c8fe921f7139c87cc7310f1943de7f484390e261e2287ac4ad088d43ce30c863aa1e3109c24450ef81f60582876c4470c1a14f2875c1b121d30a0c17c50e78842111a864c2d721914396071840ca1c70c5c1b7434ba1b610f21a0c341002e0d2a870c75f0ce617d286fc3110685437632286090a7d436e38a877aa1b313fc1ee901ea1af199c32e50d5896e124c27350d38952108422450d180fe01e42258449064612441e250cf82b60b4a866c7110e7214943008436a197108422650c985ce0b1a863c20d055d431619d90c3883e112a860c41f089142fe11982d2a17b14342d650bb85c60b3a85cc4ab216f056c2444f7f86763dfa23cc4b708f142d638a876d1f2d42ce3898438a16318647cb50af85060bda856c1cf09d90f0e1fc85bb078542ae288850f005142a62108486a14f3fdc18350a58ece3c62851c11b055d4286149824aa13f16dc32e46ab9fb21aaa84ec2330b5d426e393847aa13308cc166509780fe01e41fc83c2a12b3ffc849c72321231d9c7cb42c9854e0bb4164500985060b2c17d46f98102037c06346858d0a1be2684c0d50192034c684435986b24024034508f8a2616b2846c4af032d34b669685511a35422e01d809889a313442138486a11306d407f8160a10f120478e45018a02196427e5085836a04ca841c427094e131c243422781f606b40bd8160819f09c40f68226811f033c01b83bb011d413e2e2904ea05f06c40f245698a3640ba2b2c5650ad2183a840c46f09bd41fe0408194a0fb12c432e507b86360c64307507984fa41c283bc315068541d61ef836ea0e7107c223507181de0a8a837c3eb06e941b607082a2a0d713cc0f25069837a04ca833cf9f060941960088f50a0c7143429e50618182077282fc5db20bb144c2d94357861a0d5a82dc0f90269416618a8346a0af128432a5055842e002c1ac505387de40e2828c3eb08be0dca827c50d0b65413628985729fbb3f740ea504b87d60db27a7c0e91e9d41261ce8070a08f03a47a84d2b9a36153469550458482089a821c3df06d9097e12f865c831b038c0c68098a0833f643ba503f861e0d0a81ec027068940ee7b182129f9f1a2c7e743ff8d160ffa81cc28b0bb540de1878374a06b11743ab5001861e0dba7edc03f1ea13db61ef83749e2f171c1314f0f8de21952786c1b103b92bae2dc870492ab0a2c17b47858a720d1a3c0c0e30135089e0468689044d1dfe32a877d8de20c1a18ac3150626183a3bcc28b05f11dde01e8f508ee71dec39884e48ee303b420447699fb60d623b0c05515d51d5e02f8f6c800f015c0034749833a1d22232c46508cd03ce07990008d37067434d466f84e219ba034c05100d10196028806480cf014403345298c2614a2295c6130a55085602a8214811f01e4047422780fa089a1acc05706b1023603c808c86af015c1ab435b80ae0d6a10cc0550431085e02a8216825b014c096412b80a604aa3a6c3f91e1d10f630a843c8877185421d44398c2a10e221bc615086d08a603e82288e973c5c4aa474585ba3c32296c6130a59149630985248a4f184c293473b8ed21d1238dc7690e351bfe3b486fe8daf1da436b46a58ed21a92399c7690e751c163bc87768de71de438246c98ef21b22356c7790d591a663b086988d171dc434546f18de61bc2371c6f30dc51b3e37986ce8d671bcc35946a78de61a9a398c7330e611c9e39987268e2b1ccc38a47098e661c22358c7330d611d1e3ab87468e0f1d5c38347018eae1c0239ec7570e7919b63c2866c8e871e143a146e58dca1d32394c7290e9500363b9800c8d771dcc35d46558f0219523bdc77f0ca91dde3bb86548eeb1dd432a475f8efa19523adc77b0ca9181e3af86068cdb1d6c303400d8cda00320a7c19b029d40ce3168fb89f0f18bc3244f61810a3e1a7a6c0ed1e990ec604383b0813f020404f409b8102026a10dc05d0435087e02e821e843b017410e422180ba088211dc08504753cce0428f3286df017c1b7413380b604ca09cc05b027101ce02c80728133020404c40978102) (ReplayFast.packedGroup 6 0x13d4423888b1c620c0417a4fc381ea15d402f80592202323c8d4805f00b23dcc8e083770036003c64c8c9f06f20f2c64491c5055231847e191e78cba478e29a83449f87017402c8c6503d6016c62880bd017613d48db8c5b18d603643c982f918fd1e4e136819d009e0acc18082150f263f0a8e3c6791fe1471600d800f088a0d0a8d4c05918f144061bb8c95817e02b42054c37992a0edc61b4fd382b60b3a6bcc495228534f600d800f06851ef631b8693a2021d8a346c05f00ba39c2336cef307163bea07ac0f50ff115d602f8d7b01ea1fe42a983811b0635fc02d84f31a7a47146aa455380b2311a2a7c377235103d627080f489d70dec64340f589d60ddc05f80ad081e03d2091c50b0a7d03de306860908d103d6430805919310036136804f0d1a1a4c8d3800d1f8a154c2a780f501ee085433681230ec618dc3de44eb9af215e42ba91e310c20ddc8f38ff10eda1cc427582a901a202fc05e80ad00ba016c2078dc51ce6397409f803103d6019433d8fd3238e0a8c74b51c780ba39cc02d8dc504da1a6c8e38216a3cf313c40751c980b6371405d80ad027e079471a4d818c6247226bcc86106ee02fc056805f1af2103c7794d79870621841bb80bf015a103c780457590c20ddc05f80ad23ce15d41c1840f1b0115d64308377017e02b402f8d788ae315d430485709af3103c6bc51e790c215e4627880f0fca3fc424e8f80a3c721841bb80bf015a478a8f2cdab027e383a8f1c40f1d6d47861be8eaa8f0b006c00787849b6b36d409f8e26a3bf02ec05681e49b2704fc69e4d4f80be016c6c9813d1a9d4776299860ea3b7186433051d98906136a8ebc059191d21861fd83f510c147561738f98a3a712a432e51d19d5231d21acc7110e5a002e24d84e6800b002c0028358a39f0e1c6da412589263f1a091c12502463f42754c381070e3aa28e6c5c90cb9472e02f8059193a0e0477c51c78176017c02d8dc51de60acc2a88ed30ef23c0a627cc4f238d366e6cd8c61027e37d28e4c05f00b6107c23451c780b6371c8e080bb015a079471d91c5827e1e7a8e1d0711d31470602c8c9c989f02fc05d805f00b6137426d862f084e11a2622cc4f027631128dfc05f00ba18b482651bd85d63e9c8ddc30523731bc43c751aba3563e2a69dc13f028234ea8dbc0bd015a0a8a8dac251053546ce255865ca3631e7c3f681270f9946be10682aaa35b142c2b951ab8e321caa8d4c0bf015a103a8d3c26d0ec1001e0038216a34b3e7c18351a38c1a07f28d0c1eb233f09d410b51898962111a01dc03b2311467600b801b0042009c78a844aa3373dac1b7519987da0dba8cbc0c3016607928cac3110761464e24086d8a32307e410d518f80a606a4349518d88520c7e18f860ea317012c1d38344a31303740375065a0ca17528c3d0a71fe1461638986eaa30713ec15d8f28a3031d9439c85248ebb1264153814d0eb91abe04582e10d5d45fe30d8636a2f316fc8bc4f6d874a3db41d4517d807a01c28bdc423068945e6195858b0a49442e0d8910a886b180421a852aa1ef126c87b517385c245ca8bbc65b03260644021809aa2c3142c8b051758e121cfa86fc53f0a7a013486f51738b86022c8b8c75f0e0e0f1a8b7c115055d45b624984b708e945ae19b833f00511abe0bc86af087532a61758ca8a0bb021c042905ca2d31ccc3a951679cfe34441208e86a2cb02e405b8087010a18243169152a2c7128c0848742a2c3164429e4db987ee17ba65dc087010612ac2454cb79b7232ec1d98cb69b730ed41db8db8a2bf02e405a80870106182c26e848ea2bb443c273515b9e42198a8acc1070875181e30391578e2a10da8aac4a11a0944ce05c80b7010e021432b9132a2a7176c2da51518b96198a8a7c705229b1d947f85137810e02148274cb18caa1b8c7f242c1810202142e4913682df05bc6a282c11961452e04080852041452604080830962046c0ca50198c624062848c4ad2181419639486929c9b02ac8324d498c220bb417a4d4385da1f42658c081010632c46a24d05a1221d6a671c243047e3412652cce3048239320b7c0851a8632940b6816f1a9132966a18081010a32940b58cd4a28f1d6c8a2c7672161450e20b84389a6b021c04184a91a693e563158f94a283128c3158127021211547c68438a27f0074008811e9a6b10842464cc58cb6064a658ccc5056634d46c481711961373e36b8d4182420ae2662c0810106373c6a08171198944f63af86730bdd1d563aa875e9ba31d7c39e85249a8702040428083198e37440b88d42a277099489cc0b701560a8a89bc20d04cd44d605c80b7010e0214899d05f0b6144c63c186628be71d7c33985f2a25f161c4064d458102020c653cca71a89353630f912e994f329c6a6816f19b13e3e7c787889a8b35146e9512f85723e5c33b876ea25b12dc23b512b803a02d409950b3a1661d6a86dd0db086d18e630886389a8b35140b88cc8994f05ac0b68ca6a25305bc66e51278712148c51d511f84f6447a892ca5914860cac519512387d61d5a0fdc1fb0c1d4486390872d09cd447e0f8821ca23b1374057840ca23703bc206511981d60a6a618c07f07a61a2a066c0cd01ae30c288bc6210cc5445607591138362031a87fc3ed06e543ae1ef840aa16f07cc11d4bb18b16161c5d850458b7243fa7d0c5810b0a))) (q (q (ReplayFast.packedGroup 6 0x125d7c3ef12e70a14063488b87f2139243ac15b0d19218e0f8821a84973cac1254861884243d213dc27b0441213e00980250689211e0f8821e8fdb16e4292409d8a1a171429f400781c60272002c005000d1ef64b982d705b6261a3dcc2d705b626223d9c495094612844d3404f809e44a46ea47b1895a11223a4c5890e911e662c485830b1a30223cbc3810aa51e56520858114790fce1f98f728f23039c151466d993e0fce1f9866c8f0b28ec3a4c58d15051b46197832d14611a862bd85890b0e2eca032cbaf1f422eaa016c02d00c91a7608191928d27037484541e7807a079a347c1f304251a3621084888cff06e4877467d89323eca33dc517005119d630c87bc8aeb0c3c82140c98aba4662032c0c90cfe01922abc103090a1b622a7c3e723b113ae0dd82f887a308cc13143538a0e41142e6855686a301cc03880b3002e0db217ac5bf0a49080e30d8507230218da0d4c5bf1e6100be2a8919e8007000c01783770352016c1c08c951b8906a602d805918a105c60b8868e82d714e4157412f892a105c21b412b83d6469a087d10f09d9003623784d68007003433a8002809f05c40b58cce801b000c017810706ee0164097800d07960d4c1a883d119321ee43da8c971b02080c3d98c8906521ec2006c12f00b2000c0878c5b00ba31940068791033a01640788377009e04ac35080d9192a3262095c05d00b2319413691b718d5043e097802f00060ddc02c810f19320de41e58c890cf619f417a81a901e20164027812b0d421a7403c80011f92153c61c42f580b202f406d857483530ddc02c802f021e32641bc8c8923be13ac0018107017e02ec0d482f5239519f602c805d001a319233dc05d00b2319405e826d0aeb3d1c635410f825e00bc1bb80bf015a043c2074555861613b427ec7310ddd043e02c84f30576043c64e412f80b200bc0018107017602b409d8c5b025e32241bc8c9903ca13dc279844f0576327422988630652213a097c059000604ec62d80bb015a04bc0f242f59a7a434c86084de825f0ddc275802f00b2000c09d8c5b192a15d400d800f23c600bc02c8c990796017c7b98575181e0174632800301e213f432e91b70c8613d463582bb193a09b406d81a908a621d43ca88790bce04bc15982f489fb000c02c879f03be04f463c41df80b636b2087c4530f6900be0ef805f09fa3a4c1bb855503be000c3cc802f0d2604f4078810f0d1a1b4433e8fc90a9f02b400d800f01320d0c0b4854e821f1a4c083837700be043c3368203027a034c05f80ad00be01740278e711de209b4368867b221a1d2477c42038036003c79e90d30685043e34980f1027a00bc1bb805f0d1a1b4433e8fc90d76043c72c8d1d03d6006c0078247040614741a24749835230c2087c7850866043a347c247011915563cc80032202155433ac13d0f3d19ae14982dd0615155602f805b239e36fa2a9c553070e0e2477a45539dc20e2c77244fd817a3d1a0efc0030f32077c0838d4f0f3d077e02f805b220213f40ef819d1b81077e02f8ef30f32000c0a080d1005e21840ef454f8866043227ec00309fa05c402f8d1c89fb05a4056800f013113ae00d800f095a0d0a1ebc37f09d50d3e159869a842b04fc0efcfdd00c90626285853c81eb17342aa40d58cea3fc2031c5cd05d6445a001c00306ee006c00c800f00c612bc2568343023e0352031c54f00c5035602f8059188e35ec1be8d7680c7000c07a805f0aa6018c06a81891de638c427187f88313018c06a84b30576016c42383810fda371206ac0bb015a06240ef40638032003c25784ad023d000e07a84b30576017402d8059236e4404445855300061e641eb8c6b1932314463280db04da114c3ca82a9231e31847e281eb042a0036159868f18fd000e445800300be1a34259805b1de63a4c6e080d5079a09b40d482a91cb200c400691df1c62138c3cb8748801b02ec056805f009e13f40ee8169030e347403c82470cd5000e44584b30576017402d83d707e60e0c1c08e731b8a30b474b82a90352114c06980031cba1e5403181eb2392469c27d834f0c860032347c0bd01760be2001c3d7009e06a4229879501a609b4345868f0cf6000c032455380be154c6bd83811afd1fb622987ec9117017c8d48eb307023ada2bac3f30ae921be77183891df5212e1be83831dd9211e25982bb00b6016462d8c9918a2138c229886e8f33017c8eb457580be01647b98c9e87e70e041c18f0081eb0ddc2ba80f51f861e641c0837d07e6471477584ef1dcd0fce7e187990aea0fcc07a479b83da1d821f9c3f322020e0c1be838106ee006c0078f0123ce3b9a3ccc57501ea3f0c1f9910100be19b41bb801b001e3bcc1c38ee3238a479a3c9c80905261f62278c2251e250fce1f984f100be46dc74944f1817a0e043c984f1236e3a5a3c9d1c31dfd0fce1bb80bf015a01741f983810f261e642058efe8f3302f405d805b09ea13c471a8dc50d360acc17c8ed28f2739d42788e7287e7017c759868d07e6017c1548e5887e71a4c333805f07e630ac0f5826d01a61a6c3c987490f361e642c68ff11e463e9a349c05f00b637021f9c66707e63b1c4458847109616343494ec780be30ae77c84f51c61222e05e80bb00be0c0417c8ec709e23b2a349c84710963fc430c85cf0d250fce333805f0716472c1e783f31856) (ReplayFast.packedGroup 6 0x4aae8dc86629f7318b43338fb8819f188c25f841b019e1982954c0b309bd1e0e17587831dc94a9e22b855105694a962588448a5471834211921ca54318c4307867b8a2a19ea94fc02704254a763118127192e1c7638e84549f33105c3b287630e423c847cc84768cf3186433c51459fd245143c4529b809a40ea7f7c49b096e44b47f78fa68ce3161c1498670849308941245299857a0ab294bc2bd05554a56197832d1725456e8ad874ea527185424a91f8a5230bac182528f8c46106c25f80cf0cc94a36524849714d94a2e3998ccea513052c0c850fba1f61992943c12713a9139e7f482ff09cd4a1608d82ac9e1f0b747878ca8821f0fe4087523d8e0a1ba491e4bf1896e12e45f84907896e12e448347598eb217d2941c1271b4d4a0622c9172a4ff046c0cb44d787ce135a93ec2dd1e753ffe0ad92368e37106c25a871b1ffd49ee83d8374a4f30cbc0979277a12614b293ac46708d20fac26d527387ee0f02938d185087949be05984dc9e4b3c947cb50958c3a4252936c0c308110a8688d80ef018a0a82935c595205149a60808136a35746ac272526781da0794932c0c30819498e1498a20a4c30b8c11282cca4bf10a41af8320a4bb04ec27345f385260b742f9525b852628923aac2930ea9496638f8476a4af045c92ac211055d494e7ce812ea4a32fa4927c0470329493619490daa497325c58950e985a643a41675249852617c2923c9e5248b0a4c513524383e215ca7ebc7051fad441690f826b2209490628591a8a3df18c48f7523f8512086a8d4c367235147be1b38572977347bc5dc523d85260c2a7c0cf811f2d2fa60c8819501be026a5dccbb9093a124c5db4bb99772125c5f4523b8bfa436a896c41722593cfe8188f3e9e0b0f9c26e44e3893610f2139cf011c7a138c782400984e60acc09e80d300110d3e6d68e6518f23a1470a834f1d4134163088d04a473195c29e52378d6e0b3c91ac1b1032148ce13c829ea463046c917c4b1089d0b46041808505a148b670f8ed309c63b5a83fc08320fd48ae7cb861f0c3a2bea914c1e503251ade0c8819501be07920eac2cd0b4e183a086c10d0d6e0752913c5110c1d44a625c912923b548963058644a37746ec33152238a22142c8cd52218d123fc290fc5cd0b0217ba90ec5730ade486e1f6836ca433443c17591ba9f1712e433a46ed8e8a1b2c37683048e471c14374830a8e371c8c38d8f8aa42f107c84b5215826611b2909c1c902e93b1e24f8ec697db12dc5f6521185d63fa25fdc4bf096e2fea907c3f509c948362498932a41712fc5fa4ff39fe63e5a904c3230899481e2548421088e434c188804b0689451e3089146a40b18c43074faf8d623eba901d203136212744e75203894a127c5eb51ff81ae04aa7d5cfab060d26ae8ff849d093e26aa900c4a5126947fe5e884a5139147f62548421009a012422651fb896e1c8c3c484791f333e6485dc14b217547e61758f3a8ce319c431b51579f023fc239fd1570e7d47de2df832f21b547d61968436a3e701341a351f1865e43328f7c4950942126c5e451ed8c5e183a8e2d1c50e7d47ae25c86609fcf141c30d8fe69ee712e47b950db8c2a436a8bac63106ce118a1e2c3c522ea14aa64ac61b192947a6022809e863f0c7418f51e7882610e2126cf2b049926d6045877b0e120f124d1d1e723d2268c24e89b4a3d3127c2528bb8a3cf128424d84a31351478e0228098930f2dc42528986a3bf07343bf51d985d60c1a8ebc28f04c5473e1ee84faa397038c04c51c99e5e3fc28e2c7150879470e866914ca38310bc0af8488886b10d421b4c958afa18da101c5bf04050d6625c8359192946a6318856ca2bb12e48ae51a79da63b241bc8ec0a33f0e8402083a68efb1df43c751938d5a1ba28c6cf650a4d4606818846aa2e718b42bb515f839a071c48b51418c6215da894d0f909c92386470898ea23b030c17c501d810e111c224831120392fb625c8beca22f0b9477c511585d63be2887c62505d6198a886c5fb0c6d424e38a873ea10b186484990849de316048538ef10f1144162c0917ea20718343048462a20317342c08fba81ff06d407f8162a1df163c285908aa17b141c2bd85b91ba106262c78188a14f18842e68660a12f18bc231508b8c5a15b2843c62f2319421620b916ca08b00a4336c42b0c1d0fce1f9866c97ef12fc5fb4fdd896e471a7e4c58b238d3a8e25f8ea29f8742d421e4fb3818207927d0c4ed082310447f846798cf23e5a7b9cfe921f2002a7aacf211dc93cce2c9856e9df3429c78c4ef18ece3fc2772c5cd222d3b860e6810e9d971d9431b48e183922382763c1cd02e93ade06d82989ceb3fe4331421581a20852357c4a30d5d397625291729cb3189488243538af60d4a101c57d040505c606b817081eb188407a4ce381ca01ca652cce319493756311910290df0f8488e479787e21e5a33ec2db0cf90f462e383d087af0e0c1eb484b909621ba5d8c57d1761370613e91149b7f10548a04479892611e26c0c5bb212d03ce0a080f29a9f124c7aa4875895221d22a7c1b90a9d34f6317915e9a3b06bc09a40cd81a60332667c57b2089325e1758fa6992b126c3a14c678956319a630c0ff210930c62e290bc8d3b06e434e4c2b8cce3e1a607c1b9210d0636021818c98130a047994bb38926127442a40058aa2)) (q (ReplayFast.packedGroup 6 0x41c15753a18b7e4e7e2c591c29c9f06e4727539d884e4c128edc0d301ae036c62c471d896e476a086c4150c463fa425c871c81e303c40ce810ca737129c2578162a73301143c0425584aa0a729cbd091095a1afe02584468d770bb415382c284031afc35d820081fb03ec07e84889f0712c42264b418af617343108f8296072d041768b02800b0f64002539587be0dca9c9c32b05e94e4688791b919514e3e27d80ed09fd4e3630a84a30e09413682685da9a8f32bc6a3816d1aa94e2e9c48a83151215ec543426b84d617d29c4d3891502160453f53898afa161c5424dad98f204fc6d653879b4604fc635538580420d1211ac5d9046a16ba9c1c3e7232908560ce8214a70311bc0b14d8b833e362a2bac38f0ae94dfe2de85b915754df605780c308154dee0808134a69b12b428142c5854e0b12625c1bd027130fe9a68c4b187d4de603e807b198d4dde2e392d89143272c45081cf13214dd633385028503142c2c7853e83ef07dc140821aa6e703e47ea8132a6e31adc0d78190a6df03940f248db87ca0c5c1ba489b91b6073c0e6889a91b7236c0e48988879f0f6c1e784e4a69317149a4536d8cae098a9b5c0f9026d0a261448220a6d306ec09c51cf8992473c2435367894634129b2c66720514d8e317864aa6c3042421e518d8c2618e42fd918ca6bf0f9c1d851d985be47629aec11b21a54d6e2e685811a914d661fb832b0bde45a417a47478e8e1e2a14bc3af090d06ae0d582ef052d4d5e2158468a6ab3b9435e8ccea29f0b6c38243cd8c220b6c252914e852f036c1e68296a6a7184425282df229d31460268c508cc31cb43c384e50bc61982990d32121613e3e3128f8f1f4d4d460d68160a69f06040b147cb810a020413087caa69b050409f8d36a697381c70084531b194d2628685ae8d1b12a434653478a2642729a2c6231f1e3fa29a1d1b925f90ffe1e781d107fd4d0624e8704883b03c420e84549fff12ac7ff402f87b207ac017533f875616b2445c49d11153ba61be8ee88f6b12e43da533d8972209a99dcf6505e93fce24d8ff284d709ac31b5339827a04ec62f5337854e0b9415b533589423dea990c7650e223dea84ec5c721393b1e19d876886a70b7c76341718c420d4a019c03302e104b609d812c9b0312746c05315894e4c52966c4ab2599439e2e493208ed312a4873402f8aa21da4017412d833a04b2999c4e521f21992998c4970eb53de60258f79023d01be01e806ea65f012c1a1532d83fe14b26b4cd6918f204f46d6532b896e3e9a97dc0470096063a73dc083010239ea425c84b19124bec64f532988d24c0c23352d18106020405580b525a14c9e28783390a79134625584d09897050409d8c4aa64b105c21d48cb85ce232a991c1bf05ed1346969848d09a206e406350afa15e06c40db8192a46f12c491b8028a6431444103853ea63f02c47d952e3835a1b62601cbfb25c6300a98ec1b1031d4c6e0148157059d4c660bd9317859e06c48744eeb832e064c0888eeaa62b131c87852298672108c226466d8c6219b2775c083005139e6041808505a5391e7758ec0994b329473c8cf7048e391a73dc0ab016a48a2628c08718a1397e72a8e8b048e345a727c1bf059d39260ab8111032933966728e7b1a16090c7274ce599ca08fc1238cfc99cb33941208e489a5f397c69782471d314c4e17582e715154c4617382c4a047408c24583e109b94c3e24d84eca61b03ac0f24eeb9dd6197c777530b8ae24b0c35c52cd82b24b3214dc0c5053509fe13c827f0b5d4c260208070a4db02bc9365307809a14f26c9c2dd23750a6e059829a98a30c440144c4798a235546c98c46825b03c40964c51a60e31440a08d96a60f04ec09e8c5aa60b0c741d8500b8a1a402a954c0af25513c16782848ca6070fac1b753019c7a327c74d8dc90d3639da0a8c151032206bc08252ff8c22453a97ec2d705ce0c1a7f2c2d71fc90c0671d8ed706023a6297dc37b191d3afe7508ebb0cbe3afa97cc155091148de0898157246d4bde96e8d6e960b4bdc79c4af395e62c1297bc11105592b961738ae4a5eb0c3c8cd46c3a5d61b0c4f84e819d16395411f8e80a5e714fc2878511055e4bc60888028a5df030c1b752ed884e4b4a805d00b0b5d4bae17582ed140d4ba600187dea5cf0a2410e4f258c323c92972c49d25c94b5696a86b6960b2d0c1768b04a5cb0fd427652e389722fca7fcc2e705ae19947fc82c6a5c312c478a80290226112296fc20d04d139d617382d71cea0b1a351c2e70d454b7696e8db09e170fdc7854f1185ce3c4296ec13d18fd241e483890f097e242296dcb3705da2be2579c2eb05ce2bca96cc4af21ad4b5e07e860ea5ab06cc0c847958f2a28fa969c4ab090d4b460f2818ea017171c106900aa59f0b9c77250e187ee4382966c42f091143862dd90e0a59716ec31c500b84ce098c049900aa2ab18448aa52c98466433c28685c7046616bc2d983e907620c4410685428037003c00d805900be0d241d142fd85fa3eea963c3eb074d4b16790910ea58718c42b752c188d241a4231519f874e467c7a852bf8c16111a95ec0b1015e0be295dc30f06e130362bf8c0ca573162c2c38a3e9f1312fc7c452b7882a298295ac49509422c52959c1271b593e2620d8f88a563076c0155259a4b21dd2957c4b309fd4ab6311871d0cc1) (ReplayFast.packedGroup 6 0x7ac1238035040132b63188468833f06840cf91c689a313441d680c709a7134c6564f2b85c2022c2528f2b049d2e663098615173150b6317939d0c1d50ae2e18f2e8e8f141c853874701e950a62d985ad284f0a142ed5425a2b617ba8b4c5cd22d11b1603e86c49e7f13ec79f84fea40b142c9024dfb88d203e496041fd847207f26cec1271b61318e6fd8d9d027e318a143c1f7059a0b4c14381b705f1508e1798e828d57053416d81c705ca19f435582c4a843110432e4f559eaa1cda9f0c6430cb9454620f90c1088e012c1a28025061e4b020a3c5c527c1014e28285fb22a216ba028c05300a2051aa0fc2e71fd1483e258819698731274907455f827e30e2144c55f051125b64b6894305ae25024b6c2dd05b225b2a0ac2e105be2aa21a5c6150695321e0b081650372121a642cc87076a32126dbccb71b6d4496a0a91251495507683d836ca8370054011811ea0c302c48305125a24a50541948a3aa833045c088867aa82f012c82c54158da24492a09cf43074650461ee83b0a81f064c0218190a81b0124022819483c702ac05a81e2a8170f7c2355409a15608349f3540781f6058a8e5c0432395501607d81ad02c5500e06f9401808602629ffd07b06e14ff6217842d1e712bee3518afaa243124c25b912108ed3036606857b0b0628ea606ca3d0b1229fa3ccc57f150101960328799181a162c2c28c06981b1e64605851d0f3230329fdc5871f754fe6011801304254fde01f8070a7eb0b6c6824df59bea148c71453f38b8e08cc13353f1865e0bd29f7c20b27db045c15752e7838e0c1c37884a50ca949362fe84a3216546b628a83690ad9373625285bb0eb534361b391ac99cf16ec9264241894609025ffc2932755090608490b2847f09046868ce7047e34025f7cbef09722ffa600cbf11801135e0dc84d69b0f4b9c2d74ca39b9a328c09e8d86a7d735f41c38c8ea2d316e42bd85070bde45a4292470d80ba1c323cdc2710f3536b66d68e14a7d3044486349b585c2170c4da424d85c2170c04584a504994f9e2e485429eff18243058f7ea7cb172c9a453e38b8a08e48b590629cef39dc1598dc89a9b0bb415381271a994d3e305811b1f060abc191932ca63b026c0c751fd882a0cbc2508436a36b162c2965113802604445f44e7d8b8e08cc2d94e51823a47f41574e4b841604741574bb58516444a465c0fb269d090e46582eb05da2342120c2411cfa090c7284241848e09047254bb18cb2065a350c1b7263901960328bb10d422ed282ac5db07d216ca386c1f11f891bee128829c88fb11f40b1421984f246d2034c219006201a2360c0411ea1100613683cb06fe1534200870d0df61b0482a51a1873e4682824c04120914f862868542a5f30c3c97c53df8b8e09a29eec46f00cd15ae289860e8acf159c2b5860ea6270e5482151a181d201ca1abc37906ad442628985a90add3f2e1f6837480d33f2c0344fc5862a442237ec0b10166176a1ecc3d90aa21bf47e291a08803036c2f684008f3701f43cd43d98aa20c341ec835aa5f30e4406451e58126065a6becd7d19120e047734d7d86f20df464c4aef95de2c041768b3e95df0bac1738aee96072c0c17582e715e12a369898a8d05da2a6a6bacaff05da2cf2656c4ab25f132ae8f28c72985f30bc6ba43b7995635f41db8cac99570eec1d98caaa7b701341a4511f8446447c1334ee185be3b82466c2d3036e0b32465c8cb11994f569eb93d4a7b30b9c1758aeca7af4f5c0e781c912514f5e51381c712694f5645c88ad039a2232037c0e900dd2b961758ae492df0b7c16b896ea7a73fec50453d1956a128c4a253cf85ba0b7c4a253cd87020de464553cb870a3bca9e4c0e700e54f1e86f8340a78b128c2528bbca2ab107c9025133a1f2353a897c61d22a9043e24e810e85ab44dc16a4d478ef61ac40ba487d882e042421c404f809e351a42ec33b20e5215e43e885d0926215a43ec497093a21f283fc6550de24bf216ac801225e0b52751c5c70cb9351632c8e7a9a7b129c32e48138b8e417234bc5bd0d2d1f5e706813f1b51154e2bc83830aa50b5640982d51cf21f5a16ac2d51d461f143e887dd016e02d415f82e505e234f483f82a91a8941fe05a80ab03b934f605b80b5057e0bc43ee87d105ca02ac69e4ea38fa21f7405b80b501561fbc73c82a905e21f5c1728d3d85464f143e547ef8102020c0c780b501560794257907e85ab02d405b8085010615e417c91330c8e18bc69e82d5016a02e426f80b705f21f743e887d70fea1fbc1728ea29dc3127c77053c5810202146524d3d810e020c3058d3d094e12329e1c60922a702e405b8087010a454a247c427091d4f064c98ee513214efe129827d05a606dc06353bd845e0b329ddc02902be0b3a9dcc49d094a25e29dbc23307a24d6613380e101314b0e2c49358a5570b9c95592fca0730aac156804927613cbe170849f0e0934261f49038999f3cbc667421983d6086237bc5b91a11085e13682168deb1bdc37a4bc38a0e3742075c0eb04d1038e2dc85bb1785037607180dd074d4506961914106ce167a9dac62505da0b6c89853b38b8e144c2d753b1846608e410951d785ae0b947898305044a475a9d7c2e505ae3cea866d0cd1d9540f600a903ca75b010c04f53ab85ba0c129d4c5c9041a048a9d3c5c90a7d4e961c38e90a747)))) (q (q (q (ReplayFast.packedGroup 6 0x16c9b285db236217346e545359dbe39b42a68ece89eb000c3ef879f236e186c3ec88090b0218dc3b786f109fa13d43e3820d028e0f4419d87d30fd21f9416b85bb094218e227ac4f50ff913f63ec805b00b20a4c9c3866a89eb202400187df192a1d9439c85070afa1fb4191851d0c6a151c02f80590b320e9223bc4531b450aee27e8308852b16fc7db41df8b7e141c99d4005800a077c3d34291892a11da0efc7d9017a02ec17582f91d41001602d80591b5a0a449748005017602b402f805903ca077425787b5020e05ec14a886b03be21e498a82bb0556220c83584f503fe125420b83a3074e1974191853b0af216dc21d92771111077e002829503be049c41542958ff214d405d80ad03ba1ed40bd81c30fb202f417c82cf052a049c7d088328ff314d430f87d9015a4ba402f8059057612cc83583a70af218dc3b18f21192d14d605d80ad03ba0794257829125d2017c02c87f9057641ac27a83a3074e197429a801a8ff31ed408382911dd2209c4128f970eca1c443a184a110411ed602d80591ad10a5602d82eb1b510a4605d80ad00b6016414881dd023635a2148c05b00b236b2002c00525d101763168648800b1f343ec87b50b2602f405d82f9101202fc2ed80ad05460ddc175805f00ba01647418ea71d3e31c47318291052a00123dac7d9017a02ec056805d00b6016417c8f7126c61fe4627933d0f6a07940e78c630fae0acc6c75475839a3dcaa39d3b10599367e02f805d1b3d51c625684faa8b351646d8546f8a0e15ec292546d82b642faa35c42f28d308e4169524f8096493a8e7c779213942f630990bc9deb108478e4ee98c3a187c41347978f2e326c7748ef48f2f1e5c8e78c90a5731ae461850ed8b2a0cec32286570cb243b26dcc5bb1b71489e91390449d3b4b5c2218fac8f0b178c2f68e9c8e931d2495c878515011d26544874914814e761f2939d0d714f2e1bd93caa8cf418c9d854659dda3bec1bc8f00999701e403f8cca88ff11fc1f39304a8c70b3436c5461829a4a3aa2fc2df127551761498922a8b712b422754599dae114c7644d179d823b2468b808f1da5370e307842f885e10b40144db78206183a65bccb71b6e32e41dd8dc2a8930bac16f877ea88f2a244f68293145d4fc683880c527e148062538667084e18bc2638dd3a892119a6c8c503036613ea6c5c50d288e50a26c4ce7d07d242720d3c49d2401068e2e3851b046216ba0cecd89034606740d38dd29b1336240cd81a51b2136266c58d88a89708cc8105435a86a26bc24f8bd4811f0d5c342808e975f02145d74f239e323c8c8874f59a8963d62a2bc4a5094226622cbc42708cd019603285971d79515625288f8a8a73c0c2f28e96a8a343a417953f181de103a67cc07d00f233e28e2c4a1065e47149f84d4785be351a3bec77d1dc92b7ea288bdd0b862b7aa28c5c10b7e2b2a9c2c5c10b7e2772332c621096e1992981c59d20c53e467c884788db70b9436d4faf861e4c0a33ecfaf0cf930e62c585bf187147d6008938481ab162c06a91f4a89f0fec770544d87d20ec2a25d30301ed512627f81af2881511e2ec908ea88b3d0c98284689f570bac7d5500da01a0b9c176895aa887107c87a5441a71e077427f52af83864aba8efc49f23bd50fe172877e8bff0b9c3ba8fc71fb217fc8964b4b9696127c4b85435893a12944e647738cbe1dcaa02c2a304c138e60e691d89b33073c97e4d579aae4ce46cc4e03a80a380c2f28e38a80b17b42f18e0aa113109c8445403949616e45274979839e071c4bc5089a112121a9e6c4b302423e3a47fc8ff0b722402451c91b11ca07344515089884e43c484484648797131c1e5942ea6a30b9c33c467f8cfe4d442804c87990e12329cbc2ed1fd14de61768fa6a49316f492453118b7e50d243ec49510f91d1e2bd87468f33160c3cc51f5893647d28f5c62323d5473e1bf93cc968316e45a0506b836641aa1e5c4a7239d0d5e1e58356a467094c91951ad8c6246b27d4c2571f5108d628b8234a1cb0f7487250a9895242a293cc1872805488e0bd9404a0c7171483151d180f24de20dac41f272d059e0da81668c0f185430345f38b7a17ca1e2c5bf07893e263118f88a2f316fc93c512d85ae4c421e1c49d07852e8e2879222973b12548964973973a12e45d144d78b5a16cc1f689728907120c26b4fad80923eb2779c04706220d1223ec1b901f6060c23e4d7d9afa3bcc7714eb1a3a23ac2886c4ad219b199c27d4ff79fea14b27dbc49d065e4332208c4111f6d30e6308875b0c721ccc2fd91788e5f30e4396872f0e721d9c88691789f434bf47fb90b086070c0c7d050938a0e47f42bd909327e150f61798ea4a87712e4999542585ca4a227f9c4b923711a6625c82ed1f8d107625b933283a712c4839410b8b9a509201cc4150c3a126c7cb8ff30eca1d8c3b687110e321cc43a18f7b08aa10742728039033a04ec08580d90d32074aa1cc3a9206e0e9a8dcc1cd2371002e0e7800aa5130a9c7ca50b38c2a42ca8a1d37b20b61122344c6890c6d11de20b914308ee041c9445437838e4bf2a1ac4a123e1090630a8240a8670d9c318841f08c550c62f08304a7d70b7c3ad4f3f9e7e43d27b2c6130afe141c2df8f65272546e664b91b923b11abe197841502121aba779d3eb1de550be9c7840b09f51f5e3eb8c708403) (ReplayFast.packedGroup 6 0x2dae26e81b909192da616f896c96cb13d40cb4b0d85be2c3235fc6bf08912cce30c8493096e3e02587c3df28392c36084924c961703ec0b24039897200e2584d1fd149d2c1e2e18f2a95eb04540144241882a090255dc4a70a0613fc2658888956f1264a304ab5894a292a559c5bb2661267e24d84b90e86198638886608227044c01445e9897218444cf410f8b76043a2aac5e90bd615524cfc6610e0a17a42ee9128933b0b7c9c6499988523a7a4c1c4b710ea2ada4a2c0fb023d200e258900e8ffb0b8c02945fd8bfa445c4cc473f8e7e515c5c847f9875e39f217ec7f91d4a0bf45b487fd16da16e44c18803104a4bfc2528b609007200c171909885fb1d2475282fd0ff226747f8876f0de225144d091d9038e23da4a2cff10ede1bc417591c709663eec2e587670eca18442dc85cd156a194c248929105262aec4cf91c115ea25142528ab295eb394473c8826933f267c4a28499156d267e4cf8499268e2e9255dc65327a2267c9c68a32956b1a5c9f58945133f4d1c4cf499d975a267416f874905d63fc47dd876f0b9617343788bab25224d1c1498aba90073fc43b18f211f763b942e5934716d503c609d80f08ff33a9473c87f902b6200a3fccf290e923a9451d82fd0c3e1fe45b28b632532041c31d47f99fe21d8c7908e79221e172c3fc8ba7173612544ae8821157a0b7497f47f98ec63c8488785cb0ede1bc403187f9174a4d1c55b82dd16651fe63b18f210b72443c2e587650e221ce473c8ab50ff212545194ab58ca60b744ae8ab5082e2bd41978ab292bb4fbc4ae4af5a2b23fda4aed0bf02ae209a401cfd321d206fc3e042fd961e2c2c40185b905fa2bd44ae82df25fe129458342fd9e522c2c4018b0f1d4a2c242dc82fd234a2c1a17ec61915ea0b745478b0d05fa1a22586c5cb0b9a4d1c58651b18efe4abc7e34f3f883e12b479f9090a22f17f424f8b96973f0ebc2d6497392e612dc25f8b9e88cb109c87892ed18c211ac23283691ec10b1609382a705da0b147ca4cb1824e4d12162c6d51f1e1b742598cb10589049625b81249cb33eac36d84b31963052c346479b829a126465842b785da0a9c30c8f231e32445c3b287630ede39640d086dd0da61bc41ed86bb056e3fec06b879aa34b128497f4ea5842a0bcc3a4859f057a3a92599c29325212086410937f17592b962eb85d9018d08565728b3315e900c6018821496672b941768b32805f3b6c7608e691caa00bc764517b9b6231fc09f8e1e9ba3184c6e8516b87d65072885c49f0c71432e0268882a17b107c74f50ab9106112284ec65b04d1113622682af12df1094211820b040a00a23f6c96f0fda2cca836c1af0271411605980c303b930de25890d30892109429d4333866630dc1d983bb186914ee29d8194a03b398c15744e9896a13a2807c11b214607fc2968323089d3f1608d90a3245e1ec47e0c04d22f53ede9c38e0485cb0b940e791a525113ec690390a89f5b098c83682669e7331849b84f2982364a6278dc1b724693c56a0d82ae9dd7058ca0393f9055d000e001946a9d3b000c74e4baf80062eba6e1c0031b8510be001842e9dd3000c9134edf80063eb226bc00309ad134600184d09d9f000c9f14ecb80064ff2753c003281119ee001867a9d3f000c9504e8380065062736c0031f81398e0018fc498a3000c6284bb580062ed26e0c003277d367e00193ba9ad3000c8554d4780064112682c0032635321600192f298c7000c91b4c4f80063baa582c003160930ce00192e09813000c80e4b6f800645aa588c00322152a860018dc08df3000c37c499b8006403a4cbc0031e71031e00180c69113000c7944029800600a2441c0031e2921e60018f1a90d70b7c0e3830a90670cbc474482b85be4b9a413c569213920969e7898305c22a82410c5c10b722af23f6c2d705b6260a39fc4a30942265a2fec4a30936266a2fdc5870ca60cbc40785fb0bfa1cfc3f642f5a1b617f4682429589420cbc14a85fb0bfa1cfc17a480fa6223b2a404c2250b5d200e587858716211ff65b6858716dd1fe630f86388fd3073c3bf47e5a62245323efc1c71a8d1f6616b90bc8fa708e416647cd8086011415747c18956000c0ad87c12172045ca3547c783fe4e8a14bc003085e0a5c01447c1855e056ca0690bf17d11ed63078569800615a23d3c29313b51e7e11293e48f273ec4276453ba5c6065a27ec1ad02f60772047c453011d13d6001811725e111d628985c70b6a30248b94333990a30ca186c30d066500be186802e82c3105485940bf8b7e4cc205ec3b308e902ee39c932c815b189417690fa80bf0b8c7e9405b8b8e16ba00dc2a9188d006625490ca801f3e1430587b0800b11bc1d840038032000c0078803000a164c3ef4005857a001200cc01b003101660938d96803700148df82bc8033200c007c53b0ffa003c05e8547017e176c6cf857b1011003e27a880f25d215e429d87fd0a0e006400787c6803320242dc80bd015a0a8c3cf87d900be016c02c82dd0f2613f49c387590dd20fc439c83a306461fb2007d2e90a76001432187cd017a02b415180050fb202ec00c800f0b8e006c0ee87c10132512c13487d302c20bc415482e5194d006e2e380bf015a4ddc206907d003514ee27a80030a761f7c2ca880e8a7713d440792e900be01641d380ad017e10344048547017a)) (q (ReplayFast.packedGroup 6 0x45e447751e7a74a3a5a737c25705a531966328e6f070e39ca738ce7118c9478694f8346a1b73bb464f884b070e4e547804f09804a005c08f4eb1820e479a738ce6f06fa39c2757ce791b851e5e83d8f6b28390f5e1eb87969d530f8427f4c778c1a182c9214c738846111a3afc75f18ee0e2c1c28c7298ef31ec1c38eae98033ac475491e118ed1e163c28f091d36179c7804bf197e2300228ac5150a2e3ab657a82ac9d573aac7564c0197f212fc6004ea99d520de46394eb981da1032755cc7906fa3aca3afceb918ee0e2475545258c2a1d7c39e832d0a4a180486d52b5895a4d9420f90c10c5e41cc1c88dfa9fef0424561c57b0a0e47124e0cff71359261624e8497094a27024a4c949094a2afa4a6c985094a125c4a64985928e12645614977930a129424b8976930b2d2424c897090af215c5b98499130947fe4998495125d26a624c84971351457e49a849914d92dfe5ba832f16fd2c8630e863892c74cb44af849712c52b8e95a8b2092b32564571513b810a020489d4d0d810a0204133498b8b22343242bc4a5092e262a135c65104d50c0e682915f00510ba669a885684d70fe4135412985d204a415c426b860609aa0cfc19f23fd5216117940785a62334a035483a8b64d9ca40c205055d2176256885ca8ff0b7c16e888ea8fb18d4794547b85ba253aa37c20d06762382a28c635252d092615582cd03fe0922554c1c915514ede0e38992a5874fdc920d17d055d457e0ab8f1b28a13ef67de81f7059932161fd8ac4953b0b5c16e8a9c970f2a8c16c8b3485830b042e48b868df3418437c48978946225a5c3d2571909272609c910726d602bc0d7931c92b30b7c16b89589327264c0e789cc91c345bc72589c8913f227c8af88e1170d0c661b88319088d0bf631a82fc92bb39e44ae42e585ae0b92752c6351d491f0665d87c08e5f162c3974e17a292385a914c591248141ae8a49228a01716e4a374f7f8b2a3dfa767c0ed20d5332e03d8cca9d6b18bc8a843038ca60c0a4dac4a5136937060408dc089a3109c2684d9f810a3b3a168c2d11b3d3a9e2e393b6960b16fc9614a9f8b8e402a4e4c2c11d4d263e58282aa8a134dac79c4325864a1424292489f931e227c0e789c892eb3abc75a83791d711ee63dc897528f523464688aa505b22cda468c2dd05ae2a7a448c8d105be0b5c448489391260b844614aa7a82a26324c4caa705c22622571cae305b6256a468c89305b6234259ec98d05b62cf2a3dc7b9167151e6a3c898505c22a8aa3cc2dd05be251aa3bd477166a0b6c4c2547785be0b5c4b84eef9dce3a442f38eeea8d70c541a4c04b069123e6196832b11f15186318836728af107c96054538c1e0c54221932ea8334d9c87a53d1827a3722904c1ff0552482429653bf9e3a43a21b4c02506d24efa9e2c2ed25114d9e19e833515ea220c3d85341888e498c22752f186ce18c420f8dfb2185498e2118af4a47f0e9482383a09f8724bc17089de8f0b1e14a294b3f8ca63f0a4bdd23f12f60b7c59f414f9af243540a78b9ca3cf479c307523f85ae0b6c4c74b0d8c222c349b34d0d9a1a48fc9204bc597f212745e24e178236428c7c182112681384e0ad90e890f3009c18c88789c23498c4ef48978942225a707ce0f125a125c4994e0f894a12645234b69a7a24f145b44cd7a5e2335a55acab5126d1e6e16d879a99af2efc25289b8811f385c7098cd71c1e38440478d8ea8130cf4024844ea7fb0b3446682f8a7df18d415e40918416024413453e5874e0ea41b08348a7c7393c8744bf785da28425f7cbef096e2fda9e8d3c5136d4c6e894931b131d2ab6514857d14552646974892905ba248a4a9caad12a60b744c84aad85be0b8455653cf924a0b844ea521589a6109c9669214a77f10a496053bb89ea0aba9c6c4f505594dfe9bf849f094a2c5a4c3c987094612844c241a7834e292424f892ca487490c43c53878c620d9c07b8572a6ff257c24e8964a46f48dc58984a512c148de25184a112bd48d691b84a3246934363188d0ca6e324e42528a4ca68b131c79f51b7a36e098a9a0c209110548a6258811b2452428c2248425132d323617091469907320c4d784971389320e25284991799154e2678f3e87af154c1eb8c83070a323299eceb3070631e299dc0fb21d14cb6252849916294c6e1708aaaa623186433152f3a7da41da978c4a3094226ba590cb21092e2c4a974c2e105be2762973c4a114954b8e1948bdaa5c319ec2b752df808a1e040cb42b785ae0ada957c20d0a894a868228500a4ef4b5c08f4045808a01240cb526f85ba0b5c4eb45e9893e17a2926c883088d48de52184a5125d48d6250892ca44f0aa4225520b867646fa903c5c925bd478e05880c5081916162c286350f2916162c68585150946fe2bc90629fef12642528bca9b0f088c6c3495592aa126c24e8a4292ab3fdc52b49199142071c0e68918836f06dc4aa51b7a3c609928d2d3f726121512894c2dd05be25425b4c4a113592a6e2df934092db25b45b482db05c22a6a88bc027002e084a5fed20b17f9134e21384d2990f10842548c8701f61232807c4950942291a7fbc49b09422922795c0af24dd25d616f89749ca310843074bab867a2eac1d44c09867a0ea401e844e975700f42254ba7a20e0b3a5d2c6bf18112e46306851516db112457ac11d15e9) (ReplayFast.packedGroup 6 0x1ac8088264a98b0c541a454c3a3c641c2a60c8bf07f222c2a5fc2df23bd315662a82aea97b2a245438583148152ee46d8fcb0b613bae16988cd1dd552e6a068be8a22712ac0ac9112a80708141058dc2a51b452408d844d067a0cd48ffd48100512f4647e85bb17a136366c6928c980f301c51446db85ae1b6a603ca1f144e0a545104b5fa3fe500c540434986924f6c157497f96be25fc20888d697bf2f7c2df8c06a96f24d416d8a12a96b0b5c16f8926a80716eca0149b1a96a271c24b89b0a96b129424c8bcea96716449d44d359a6a1da470d90d2939b2d7c16d89cc96ab2d5416d89bca9231644a4852b7882e4adaa58c8890a054f6630685ac83bf0cbc0ef53cb8b7e16e458e5359855608147565215839a1b6a8ffc5bf280526564ca89eb0b86293a6c6c493093a291a5a1d1ff0932128c52a4ae19fd64d647a84acb9b1a2b2c2dd8ae0932b16f42dd89dc88cb18c4255921506ce1192292c5890a49011e29d804724a126064c0899505b62d0a605d3cb18152b561498ad48eab16f43aa52c78466501a945d28b0eb51eb696394388f5712b49ec94708f3b52840628c2e82df1eac3ce816f0f5934ee9ca884a988b34ec62254af8462098aa49c32321e94f460a0813d1c5241b46dd498185be0b5c4c04ea78b5e16c428c83b09b1b170c2de8be29a970abc85f818127e53156753804327e530fe0e388fe980b30fc6a58c55027a363247ecc050b7e2f52474c8fd11d14aa621792a927a236429f1c33915e925de4bb8f1310ad10bea1780c328810c862178320973f52240428569173e00a2926c115023a00a418a924c990f321c57a53d9a5523642464c1cf11914a8e1f794289dc30fe47704c0b980a16f456c4047808e302a5c7c1c702e923260e3894e918f231c4644aaf955e16f42e08b8e955f2abc2dc8aaa9dc716fc32a4d75a7b235d24e7c1cf0f25239ea5788e7039e273a558d4b11dc62ac25e1c61317853b8ea588ee291cf239ca57899489e34bf495586e90b961b742789348a3af0b5c38286550dd21b8c8eb51f789423c123e0c15b27c61f020ddcc6121d206ec167475585ba1d5223ece4f08fa43a265bc4a123ed092e252808b04950ede04a93de86670edc199813d196d386e19a8af49adb524c4c34d3f87d6140263ed043109524766b68c7d0282386a2afc55f1b36091c7db48a5923a2292629c4492182182c9514c499a7e314c624549f828235ba1c3ce291c6a0e1c62d4de992e637a2419c8eb106623caa32cf0924854f2e2e085b915b506be0d79142a6b3101428151ed8732140a6c8cd9103ba140a88ec11d295137a66b88e211bd203cc64045a18a361682712ce251d813dae1aa8eb2918f527c2dc88c69e0b3c1417682eb16693c1657382e715ed16862b485a1010a5222733d07b1ed649ea65dccbb085e1222605c53b013602bc36c4bdd82b612ac21683af09192eee062911c970f10a48f64b398a9615247334afb97ba2eec60545a18ad2169c2d080b71e092a7654e8b868d472bec17686a316713b8e16f895695a33b8ca324abf95a216fc2e08abe9dc74f2c773837f1dc50c861d7832086bb0c5c1ae9428977716e42df8be284c74d641314ad195a2170c5dd52dba5b60b9c1758ae8a383129c8e044019db23a2c7348ed308023b22481c6130c2a240aa58c2e105ba2652a57c1c9038e2e32a56c5b90f052f762dd85b917b952ae291889ea953220ca0c54a789be1402a52c60d22a6220a48ec91d039a239aa51c6670c9123fe47f85bb0b7e247aa49c2eb246d2f2624f8bc8a8ff524c63f4893a8fe224a46fc4b711bd238e48c88e29c4b31fc1be8ec89c3b37fc71285e71c39321e1d78c8697db2fb45f854a184764152085c62102153c1628c94891ed6176a5fec33506be0e925f7cf0509112f6e63d8e19027e36ba56ecadd158f16f42dd85b9158d2b765f78add0b862f6a5f7c5bf0b822b225f6cbfd17de15ec5f64bfd97de15ec5fe48c99192527e2de85c1123d4e3683d8468a5c70aac102938c972f4a545cb4beba5c62faaa4ed339115d526e82e91f4a933101c8928e2d1dcd515e08a9456a3cf479c63554978a0613fc07793d187c2102a64fd3d1193d52561548146a9273b4c1c38ec097c318c45f08dfaa17b047485e51e1809a47826abce37070238ca69fcd57028204fc69f533987e640fc77651f58a2635ce3368999005130be8ca9428876f0edc6178d72a2ab276ca4990cb8b8628c2780c51322a90d1e01283469c5b38b41fa83fb149d38b653d83f7149136f6223865b0a8533767168c8b027e36f265ed339068247d481e811b2146432c224455f997a157c66e45418a82144615785110a1e13d26c1c4b91471327664e8dc7027a360a776ceed1e020e141c38c9e9e0332641c48f00a67312c41a04e47a24a391a629d33918a5524e51889db148224ac252930185c24bfa73bced91cee4c02474c8f711d20fe4478524d823a493248dc8830895245626a88fd120e3bfa47ed49312360fdc47e490d921a12fc48a549387ea0fec4805055a0aa16baa48c6b90aba30c25d3d369174d523e45a88b321ee22e2a46c2850475522ea448f4520aa14647b554898b5e16c40438568a90f16f49fa53a580ba166a996cc47115d372671e8c9f027e3722776ceed1dce0e2c644529f809649da921c04b068d45e647988eb11d2))) (q (q (ReplayFast.packedGroup 6 0x3d8c4a44aa7954e4352556c1ad26192a9e7cd8d78953712b4a5849cb867643d24e1c9eb021627a24e0c58329cd26f6191906293773e346bc49af93d226a625c84e589ca43e485349a787ca135a348c5cd0d2126960f88d869313071c4de498784fe522a3fcc5190ff1261608a90bc8ff31fe4963497d8c262a6a4bcc417224125de10282aa92e328841968a1c92d74d5452d4969896204649278f8292cb184c25081de92c73d5480546278c2616e4313495f868a112a4acd15b249114962dc8524929b173489e46278c4e17344a646bd8d7a402a4a6c4b91fad251e2548946929307ec131494788422fba37ac88d093222da341c6130d050c3637a830c91f308c43fe4081810a020413245fb8b7212842fd453b812a14ea46ad3b30b66175c9824833880e14741a0883311d23b9a44cc32d06562dc2448c51d0a5214b428385b917bd215ea3e80fc9027144c57291a889c74a8c2d64435865e10d427147fd89564b3414b401b803636b22fdc5fb11311ef6630846686bb0d841ae400382b612ac85c940f00051ee63e98d048def0e642234671999e45fa1deccf10aa23482176cecd0aa239aa070c23307a24fcc1668bbb01c10b0e11993fc84d708e4a0341c58e3a4cfc8b64163a2be127c90640fd8a3a058c4b281c50b8e147407e945103fe058c30c88571fe21d943b186dd1e4209ac798860300a60ef4112947705862d2c8c6426b8ca21474a2881c5040a07fc0b180fd082246344d489a305d218641358ff10b8e50d479887630dee3c8419183bd0ce22f2417644118a3a2d7a0e2c51d02c6259428e816301fa0712135d45103fe4bfc7f388f8838b24b40d389dd270a4c020b1c0fd0b7e058c2c3857d28a209ac1058205038a2ab4a6783cd12b252dc97591450f710f3611993470bb24ff2135c9910389058e07e87bd04d61ff42e394510c6a07fc2df8fe70c323fc40d487650ec6141439c8f210a5a0ef4191866923a6078415e816311220f3416f881308222cea409c2f3167a35d416b89791c191ff62e3863528a207fc2df918d092240b2135c7bd01fa51440ff85bf1fce069c8c689531e021d2c3fe8ff10eda1cc430c826b111612e44c447fd954e5054a3d47bd81fa16fca2881ff1346463468786190b7e06a431b87650ec61ce4790852d065e0ef43de41639fe21db439887630e323c8430c9451040a058c4098f010ce225ac46a89850ffa4b2a46ac3f911162ccc25c89ba8ffb25245aa88d51a9a22720b1d15302c619c66438018877b171c84c82330ff9058e4e58969138653644be40fd877a25941de945103fe19c42e386191fe2215c07e87650ec61dbc7dd86dd1e421bc42e5894702c63f9c79889c100a64d1c1128976928f0ef42dc93cb135e2de461f91d881fb514433882050416129c1de85c70c6a215c7dd91c70b9612cc5cf80fd2531058ea2881ff0c324bfc79894770a0a058a430c32d025d215e10582e31b823c12338d45103fe2b741de9479231a18647f887650e72251c4308857129a320c4b182eb0ce121860ff88610a59251e4c3894719ae35b433842ed9fe21d8c79085050c6a257c4d3897105da35247d380530b9612fc0fb914113490ef62df83bd0b0e15f40e2945f14592ab655682df12710ef61de94510416452c10285bf03fe3c44a5482fd065647242964f11a8a2082c2df81ff0c323fc40d487650a0a1ce4296832f246a46343de82331b8223348e743bda8a247a468784ad0b7e07fc30c8ff10eca1ce4296832306560bf4a2d876928120aa43478eeb12da0ef2687c5bf28a207fc7f887650e7214b41978fc31e210ef617985bf231a18dc2528765201a1ce468783bd0a59058e11990bf139a23340128162804300940104f99875608942d94f7f8b722de279ac6f10cd5218619188609e2348d40e54aed88de3d0a4d6c2251e2125962c38a4e838b25940e28a2c92cb129449d41c5940624ec40588070389072e2df92fe838b1844a2482eb1e7607140e594df1e6a09bc1ed90649293259416d8aec91fb16e447e48f997a6127c4d64899865e48ea44bc89728aa2262419c8f91065251e4a484a10946251a6e0c20d28e507f628d81fc997712ac65d4b5d8b8a2d724d4c49313510b0610682c091c308344704d8b9efe43b22f4c6230bd1266624a8f988cfb0b6c33e45ff85ae17fa34cc6230d31008601089989723145c5c84d89a0d63f1214bd4e5052d11d623a908e96bb03146c54b5b8c4650ea33fc0fb0cfd03860708dc0939b39f46c483b0938b393c26e497f82220aba4b5cff10ec63c843b28611286a4bfc4e6897f229e25aca6c89c492ff2d7425b897e91ab2d6c5aa8aed1f122352a74c4b308c9539e2e68db8a9cb020c043848aa9c712845194ea99d52140aa70ce1114b949ce6dc9273267f172c99f523b8c221c143b2923b0c6d14ee2588013023214eaa6fc6110c3244c2a6ec33f066e3412a6dc39909f55366176932aa9af1a8c10a83551605351e3188d4692ef25dc4b154d5a7aa0e1a208c4b708214ee64ca92fe96974ee45a554d3857a0bcc3618ea0a32b4d24618823b018a4652a68c4072671499605792648f9702043e5423f810a08faa67c5c7293553362ac80f68f9733943e5423f85aa020411f514b815602dc151914aa80b021404080ab016e5012a65cae122f9532689b8997028d08fe11f87caa98f) (ReplayFast.packedGroup 6 0x18b47849417043e078444a869b20864f543ce421f857a025c154936b0c86225410f858f0c5a505c784855926fa43a407d939b085e23be607856a8ab345f46be847d0ac615641b68bdf085d225615e80970b1e4dac0b7447d894e11f42809223262d087e2c7862d282e3c248be821f03c223bc34d90430f3a0bcc7128243201a07246ba469b83c25352264c0c50e15087e2c7862d02de505c7848f1522fa0bcc10f92a9085e12cc264836d1afa3894767840b048640343518aef25b6525c058832d1b7e086c7db8e710f3a36ec34d8c88843f3c242538f5b0ad505be3169417013d025e04b816f0fde0aa489c823f112a025a0b7c097016a39e405b82f1003a04dc0088071003e087c05581dd02de0aa404b80b701560a8c11f8895a26e166a0b7cc4702dd006e0f093f712e6006c4788895119e46e446c47ed91e2225447588cf11b223b417594748f3b38a4718837d18b505360f082150fda1e744b982f309aa05346308db31ae204ec710479d842a0bcc3ce40f383c208543f682f31c3e31fc6b7814101e50b964f289e113aa276417289d68deb1bd48d848f5a1c60dcc9ca92a081e703cc642479d83c213546f4427b85d620aa04fc8af13e628d489281271b75025e04b809f197a09ea180c197155a065213dc09f012e166c15e827b27ee0c0404f809704f607fc3ce4825a61a03047a3479d947628fc4f98a1d147a0bac9aa427b8b36490413d84e321b509ee92088250b360af46a5879c84c307dc13d8260904b0abc457829d26d6276c2cd8a3f13e6287451a8c0d05264a0a207ca3f143a1df451e409f812e027c1a0840f013e025c154882525764c242cd82bd001e101c1f9440f812e209404f840f055d0d1e0098346881f4aec984859b057a4daca32844507e623d420784070cce3a8a207d2bb0b364c241f99465088a138c14e891b081e49b411082f91ced246e14e92bb0b364c241f984e30cce13fc1f0903d0816087c95e8e7691eb411480f4825925628fc45789f3143a28f43c2c2df038e0bac3be473f863e0ec213ec2cd04fa4ff2357c971145117f6309861514b1138e3cc8c0d1509040e17984d503c225cc10a81031cae3b0ca558edc86e327f40938a62813f025c04f82bd0b360abc9fb830110420dc435782bd0b3620842fe81e11732101c2718c47174e312c9b48215245a24745cb8ba88d5f4fdc4238b990e7e138c3578785188e312c09c937d0a011e1610a82f309c2166c822906106e63d1c3c246af97321cfc27193f703761abc62344e391ee225446788f511b223fc27146afa0c20b0a1b8d3f70b364fe488b813706e2212c45786af188d1e16822901f08011abe2cd904520c2176c82281c3053a407c3c28bad172a268447b8ba117361abc55e48218896113c30586590c891e7635b83019a7633c204fc0970552027c180917d0b363c241b8884b01c21ade17982151db23b0472a912718fd138e16f87828603025c04f917d0552166c15e876906021964333863f249a13549ff948510960bcc10a89731d86395c76e912719010c063b4917d0552166c15e86450c1643d40f084d5080e33c44b984e2813f45f4154859b057a0c043b4809f0c164ffc7c2884b03c225cc26a84e3a7aa040a180d17d0b363c241b8884b17322094410892b147e28cc4f98a1d147a128c3c1409f853a45f4154811d21ea1da426a809f080e33c44ed89731a5d040e7158df718ba449c72040978602025c98482bd20d6138c28685c525b2040c16092c927d2190c09b91b3185e465c6238c8282070c0415e85c525b21434271809702d6027410882090f3a196431f8e63062a183c18181032942030435b479d813a084483585c525b214349848645236627242038f5f185e4ce48cb8973188e23a477f4531a32e1dc2271c30120d6025c15e82a9013a012c32090768603025c15e850d060208349d386410c8647348638445253d0c062e2850d012e4aec15e83010422082429c82a90a62138c3ce94a1081e23ba3cec1e1261206ec6239309080e5272271c5c50a1a199c69e93c7185e138c6188b5d208a2fbc28045318b8a1434984800f21a6101c0f0879d07e606ec99643018a1a025c15e809d0c82514c1574097812e525486382bd053a14342e29063028e4b64320821127ee08246e1860f09aa343c4e484071776465c678801b12e60c0446c4097a92a051c108820912364fdc15e809719e24e5442586410a62183c6e18ce726fa4efa673c2f319cd025ea4a8147042208249fb90c7057a14342e290630c82183c6e18d4d05e60854a5080b10182418404b937b1e3a311c65388949a9b4efc0618d0fa60a50a2678ceed1afa19049ff4ce79c4a40341218b0325b61a8c1aa81091af5339631291b0990f339454648ef990e22ba0a6c8ef112a32140a688d29907320c4574cd793e2049c5114ccf9aa6316409e8d94990f28e44f98a1d14120b9451a4c85919e23c446c88d3242a2252641c8ad116a22ac45b88bf116222cc16b841b07cd30fe32c8bb1032a06b49b74ac995920fd41fb8ada959332145644bef87c6176a5efc3ef20292f262c7864696ab279c1498a809697380c71b8e450bce382259ec8bf114e0a4c45643e78942339a138c3e709b507b60f682710d89103e05880c5081e2b4403a83f296773ae41d14b21896e3e746bc45df96423e2c2ef91569293)) (q (ReplayFast.packedGroup 6 0x1e042af89e5135e27aa034c10700d2268c45e88b9117e22ec45988b50b9a3754313406984aa0784143810706ee4f540818d9b1f6e316c6cb8dfd01a6049c03489ff13ee24945018ff713e90956070829c831300c4321801b031212bc98c937509fe100c727822b9c26137a0c4c0310552190c320801b0b2a164c2bc818907e2315411588ff112e224c48188bd0477253445f422b8036101411581c123960fc49b582a90b2a164c2bc8b5f0bfa48d44c8855f13d225344f5418988fa0622115c29d20f20a8c11582cc838313f498b4103948a294c5338a65158629a2018c10326d60aa432186410036164c1bb80310eee0e5c1ce80b10dfa088417986c3005d03ce2578ae08063041c018824301e6523a0cec4c924f651aca6183a281e7090c2ca85930af24b6425785b701e6140c1f8819d021622f20cec9051202247c49088e511ae0b5c4b240f38486070c45e88bf115a22ac16b877c80630bcc2ca8593006203cc0b7c6c322f503ce8cb927b28d62cea018c5930b2a05bc0b484e125b216dc07982f30d86387c63f8db10062366a079c4af05e615e40c3819d03120fc436180f2831351ac0c4419d830e4f7a0c4c3a309f60fac93d416f853a132493d946b07464ddc88d414d91362422081d13f28364dac15481070c86190400d85950b260bcc08186c70eee01ac1cf8feb016202cc37e93df047605347958c8712da48b4605948f1d02253c5698241159d05369ba8abb0cb63a9a081d46b227e040c17986c303c209aa081cf090af2040c837837526264a82081c2f3020e0e8c081865d0b6e05345818aef25b6141c8e28f04829b0e8c8e58ea3053a0fc40794103a3960fc4179865b094e13dc2778b0b0382222404b86c315ba0a74079ce5f1385025e116826680370af404b81030036142c2c780f3055d006e081801b029a054685192a51f8248c20a6c2bd012e18b40ce8c3b02a205347de851302dd053615e80970c5a067461d815127ee006c08182550c8a053432c85090311095615e80970c5a067461d8f8502a30af432180970af20674081801b0fde05445d393f703fe18b412a8fff080e09746be8915283a465c623425d89aa25cc64e917884ab4b642578fbd0c5a09545dd92bd1e365074063828b0a2645ca12acfd3059a0b3c12c8157222e10c42b541518c5a4fdc179815104aa08540c48c4b026e3b5c966897284ab0bcc361947f161e38920c4c2f31732085497b88f111a623dc46788ed11d623cc46c849b05ae16e434c4151895e062409b813924d205420c4c4af05e64fdc12e8255161e062212ed3f705e1087e12e829c831338941218aef25b60cb464493d11aed03ce316860f02de31dc43180c52839027e0e388ae8037040c15e80970c5a067400d86450cb2027c6298821089207c40268c77084a1e5a04fc2bd012e18b400d86450cce195c0ce93f70206027c0798c3b029b3bb4587884a813f18b40c4821120ed006e0ce93f7057a025c081858f013e078410f90d300360534623813724d2004c012895e829b163c9fb862d029a09b6026831506890536869862d0896101c4748d7d283a030c1f58bbb120e4efc1218ed480374fdc0a68ba70035087e04f81e1057a025c2c7819d27ee040c079821f188e04dc09c9269068e49b42b08d7c843f163c9fb826d222e47cc10f426d8b1e4fdc316820b20b2087e0f084071066227c1c340f383c203cc3f68ba7188d027e15e80970b1e0674081809f0f623f04a2d41e993c2288c1498a68813f0af432180970b1e06749fb862d03d22e9c1e6911723e6027c5dd92bd283a087a04fd11723e64fe49fb82cf013e09b4144937d273623bca2042899afa1404607856083d30af432180970b1e06749fb81030c5a0a249fc9117026e47cc0f442f185e6085497b88ae85130af432180970b1e06749fb81030c5a082c82c81e924d215aa0f4c1e9051209b6822826d203e0952144c2f3188e090c712941d161e34fa136d04509ee50746be426ba7aa387a10fc1e9081635f20f4c341013d067608182ae82df183c43c921c8207040c08d917d05520af404b862d02de191432b86590cce048c73d94171d06183c43c921d050e087c35b416f857a025c081811b22fa4dac316858f0c86505c0b7819d0512158c2ad8d7d080e18b430781f703d106760b7811b0c5a163ca0b94990c5a45f408d9417095e067412acd7d22d613ea0b7c58f02dd07a625781e90b6a11fc86c41e9895e4dd427d817b08fe4c5c23a416f823605ba0cecb0f095e4b6408b862d26ee1e04289860f0aee175c2d185d9285e407c9fe869d1989040e1548103016e02ac04282a30f95040e8be82a9057a025c316819d0c8a195c32c8667024607a45c8924d0c1e39440138443243a07dca03821f020507a61548097057a18b432286570246199c8be8f09282e07a410fcc7d1dd907a60f0917d26d61fb46e48a3b27aa37d20cec2bd012e4dac154862d0c86087c8b7811d0cf6183c72892630ab21a6c13584070c5a45bc08e867b1ca22c2c8be860f24c6110ca10825503c207a421185471afa479c35c856306da319406280b301860f24178819d04da476ca008ccb0ec109569f882551afa158c8d1469b857a025c1548643043e18b48b7811d0cf6183c2208e51255115662ac897309aa09ac10a82f31dad156622092a8843f0af404b858f22fa) (ReplayFast.packedGroup 6 0xa96755915480cb39e415588cf03e60124756859d28ce0ce4032402d8556233c0f9804902d245f498c81bb054a167c3a482131f5231ec6888bdb047a00b2152c28703760d3c17182ab03e6083415290e91c9e11c66f18c291b5a3aec3cb8471116d0d3e431834e91a71614a5e48cfa2fa218c16688cd05a6501c465922302d206ec9fe828b2692167c3a48bdb18f634448b3802c90c70a7415e87cb05551d4617088628be3163c9d441aba0161ce43a887371e4216e42e68ee522d2429c03181ab0be11d3e2f892c50e9d228e8b792c084bb437c12e48a18b9a160491043bd877a34ca37cc17d0df1222619d8888912b52348ca433f8b2a0cfa444c59120c5189e2c78626831316ec25282df031121e609d8c4c8a7f4c1c29f416d9bca05b470c450f8a1e150a431c4a50b861d6a404c5131011212e5729346906730448f48c2083a3520c4bb911c81b7074498780db06151fbe19191be8207105c08147ed85c642645774219843209f23e5c25104f91eae14982dd047a0aac14e81ff184617823cec5bd0b024bfa2a2c2eb237514f66308c4b24d21222080d05b026a0404225445b87224aea1b1cf6f08d50cfe3178363067e004c215935701f2183c1578533247d0cfe1b193650c5e40a432b845b067e03dc1c386c10a790cfe814865708b60cfc01f8f51015e04ca19fc5450a7e0cfc36080ab1ad1116e1b193650c5e40a432b879d074a0cfc1d383e1081a02ac1c38b6f1ad2116c7b1853e8f3b0d8c1d283372052195c881846b0a7e44ac4cb4363a0521964317879d06c6165c63090f086c70d9c814865706c6418c2868c2e8f3b18bc22c809d23ba418a3cbc8a7115a1a5c45f476196d61352386c46f1e791af608f804905550eee8c0850086af0f7c7da430d87de031a01bc357006e0eec18646b9824e256a35bc62905d617348dd469b8b8e09a478b809511f1189e3168644868f0d1c45143c98792238a301c5bb1dc117862de869724c23cb2226c4b1023611322ebc1571c9239bc4bf40eb8cb2195c04980eb23c9157e1619099051625722adc14b0db5156682e8ae48a830bac4f9450988c611ac215902a89ef194479185e12521137e643917a842f137c10b44efa5f64c7226fc4df07060dfc62c44df9c5e0e2c62b447f88de13520b6c16d1a21013604e9063009a1714104949a88eb07dc9a444619f4a006c942445f894246c2201c62d179110069a1941e87cf0834a28439da57243ba172c01b0c8d078e5aa8a2882a3078c2c9815103c2411480f8667083e10843d5415183c60b942c9815083c7078c2118425084218343058f85232e078432288210cae30dc1d885b304724072172c1e30846182c20f860d1b16163c90e84250c8a208432b870d0501078e05c841f0842409c0f184ad1f72199c80f84fa83c745240f1420fa7063cf427d4207841e081c01442179aae317a100ca1d237224aa0f3cf510eee00fc15740f39d420af475080f303ce4fdc7dc85930c5a01ac0e1864527ae0aa45d841e783ce15e4079862d00d6070c32286570cb2199c9eb8bb103261ddc3638fd501f602c40748269042e31840fb919127fa1a7436c85970401085e0f3857901e618b4322806b0cae070c33393d717621b1c134877701d202cc0588659032603ec01e917d05aa4b84826836706c21ee48838f2b040348b453d837105ca49146d041e781e63b642c9839c81ff07ac100821681e703fc03581c3073a079c154803d0eee1b1c05580b1016603a411083e701e6100c305862f0c823cac76c922d080240dc46d854125a62fb476b440381fe0e7403581e7007a0f9c079811b0eee4dcc3228397070e00ba1f3c06b01fe079c0e186c702221ddc05880e9016608849b98fd5007a196433386430c7e0f9c795927b245a10021f3c19301560e1c83d8c4f0fa61b6421387b4870f11a423584271edd079e0e1838718c2063a07fc06b03864f5c33380ff007e4fdc7a880ab016202bc0748a9b0a020aa41c38c4b02661144317926b08be53149fc823d1a2d03fe9eb8667038603fc9b2839d00c20e1c01e87771faa2b8405980e9094e529a07fd3d70cce01ac0e191a12092140c28084a703ce45f41c380ff20a2329c8d3892a83cf070c33391a10a0612b4320839703ce0e1c01e927701ee00ba0f3c1c30cce468428184ad03ce0aba1e6c65b04ce09a413c87908793228448c81c917110e76039807122fa02bc0098133070f36c409d8d6e868f264c0e493b717150d166e7846685ff2b640e68aaa808f12c486992a5245e109402342f1809a0cec3474289a81a1a3a135c5b92515097e35e90a680a7180c4d6805284bb413c5ae90b684ab10541f341c58972126c20a91eb255a1e1c3c687110e6249743a1419d8676385a0c4c7050ef61d44384927283070d9c3188dfa8293116c2308f6282071d943b187211e420712069c62d294501a612f94b880c304dc09c8013015e3d42018d1970dfa3ecc2ed402f8c86006c2ca8593055200c40348777072e0e740588221007a3f54030810706ee1bf495e90e9128a056c07981830cba06742db8bb9020600bc06989f705d62882069c74302c21c5c3538149028a0bfc66b406980624dac1548641003616542c9818900d2034c0cec8bd117e22ec45988b5212622c2069d46b033a4c6408b8111050e041c4aa81031a9607f473383a307e2))))) (q (q (q (ReplayFast.packedGroup 6 0x199c86684ff271e0654875850882eb057453981d914d20bac49d91d90dd21ab4388817510fa29720bac93b05be29cc24c90911e7e041c333867d02ea0af450c814b262e38521e5c1d914d213841008a5d077212cc25b8a73095221d4346893b02960b7c8ec849f0dd21ab4909810721810ee68dc8fa51275076617581d914f612e41a2ccb1049b181494e41d982ba29cc20d84bf253905761268a6902ba097450c81d90996384a12ed2fd1f3e50920ecc15d049a29a409384a70a7a056c43a90e914ba07646c781df83be0af20aec24d14d2129c175893b05be47647d586e90dd612cc38887670dae458c78f928914ba2a2450c868d0cce0574a20424d901a4c5484184c70296093436d920114322a2415e91c101fa0aac1d789971501080617586250c2a10cc405880714f625540e78f7321f629a425984b714e60804126893b297e0b7c9b087930772293a126c4ab18ce43c42ad8a1884030bac31290fb097a12ec38787170e223c84378872d221e0c2465484ed04de3ada0f8c4270cce129c1e541df945a0bac2198451082a049c94e810d097e29ec5398667094e14f40ef8a850c5a3ee4016801b08062a04156832d282e36aa0efc127082a28b4175862503be1c3c79086d30e324a9c88741df945a049c175810d14f6458c49d92d91612171454040d381a6191a0cac33f1502184c31782eb117e065453d8f85256a3ee42bc8a5d150a293c5af882b0942077c49d82dd26ee27aa0cac8bf05d606547d391b90f1a24ec3988fa5001629720cac8bf1502184c25984b714e6109c2cb8c61091212ac5278b5f105624ea069cfb926ca006a04fc50b0b92439c29f8d7280d31334a0590cc805b027c1268a1d03e209742a080d30552006c45793f70402199c2578ea300d24ac49fc802d053a3f7c6024069a5ee318403481948403027c069801b1f4a22bc0f889f30c4a28742a08a3b147e16e41008a3912aa073c3bf90fb05ae0d12069c09f01a64a1451940d3915e07c44f98625143a150451d8a3f0b72080404f843301a628e44aa81cf0efe3dcc87d82d7146a0d1625984b71412319c51b40d3849a09740ff81f1147e28ec50e854126aa034c51e425d947e027c4f98a1d03e228ec10085b9068a276c518825d0b8e352c8eb8a08868b28742a082010d2e28c412ec25d013d07c650e824d147e27cc0f88a3d068a276c016840f85ba1ada1a2c24d013e0d14207801b0c5e1f84288817925e64f9a207c2ab068b027c1a28a1d041a276c16e824d02f228cc1008a310942170c32a86f1147e00b43d593d2868b08344ed824d013e05e400d834526ca255451f8a1d0402150434b4345849a07c451e89f3041a276c50e857908e228fa100c09f049a184c30a8a3b146605e670b90a3250a14e4282409f93e62874495809f14720734126862505d6103c5198553146a18bc20f817904024764a5f84b30dd617e41a245539256027c51c8a1d1b0646e2207ca1d1256027c51c81cd093e1854a248179943a0bac495809f1472073416f824d147e103c2dc81f11475027e457809f02f20efe00d82aa82f305e451984ad049a24ac50e81c70cce0b7c2a9944109663eac4f94179925628740e3824d05be185425181090b0a28d49008a3713e64764a2486e90d5a1c440bc9325077e28c22c2c92b0212128c50e81c705be458c38b86f10d664bf41838b8f217628222b0c1cd183a180a04fc09f0ac228ec2dc8a3e8ac3083486589da8a0b0aa400d839da1821964814409f943a24ac04f892b03fe0e741068a3b0c26287416f824d0b8e14148ef877f1472124486b4505943a0b8c173909914110e764ed892b1462022c016829d10662c1a126c24d05cb07fc94b425da146538a126ca41049a0bf2029c2e700a509365208619143a28c430883e728a214342e289db05ba0b942bc91bf13e60c8c126892b0f2a00b412e8fbd0a8a172c9858c3084bb29041f385c50a1a5144835825c85cb29041f389db0c3228741a78a3e83e3163c0f882810cae40a42c7862d03e20a0432b82e483e327cc31281f1041a287401689db05d6364a0f8c62d0a16163c3f085cb0ade07c41ce44c18b7619cc383873d27260cac282927283db035c0f640f58a0e16e42e687870f121e2c39c873b0ce6402c07a83790bdd11c631485cd08e10e762e285130b1e14fc1ce91ad1a8d11c61758958869f18dc3b2876b0d9219cc3a2879f249109361268f9913690a9619b916083df23f45e8416d85ae195437185ff225a432426081ef0d8901362bc8585009a1d22032cda718de04f46b24021a53200844318e7900ca0f44102820b046642fc86780fb0ff200a2032c065004239e40b69451057a08241a782a527c63de2152c02102da0af41a7806528a239e4765917d20c646fc2ce856105490d3e73c8bdd131d05b60b6802110c6167c3a49297055240e48b390cf23d105b6032802113b627644f5858d02da167c94b89e703fe0aa4024901b0ce240e4732866f1cfd05b64f5858d1fe21dac33994510b8a0124104899513ba36e49a985cb124604445cf4065a88e218c94b82a91d0900b651f87a71439008615e917d05560124467802d037600844a290e9059e4c5c72782e300ca167c3a48fa902da2f6c4464065855608342384021805a0aac46781f3009245f473c8ead00ca008481c93e305560834a3385792922) (q (ReplayFast.packedGroup 6 0x12e42f485de889b452422645418c5e505c2478be10b35100e201817d208914fe3098aea8a671654160452b89424382292c4ad26ce4d02288c32326691416102826889db36b40bc44e78362418417c448f8c16107c20ec01b0c910d362568179091e12941a68d891c1e249490089310a7a006c959434d883a362c1078e0f26e22ad43b48323000645a41a684e387e212cc886420f9b16199c25690a32292046c9ae92312812520c952800f041e2fa4023868f27f21834a6d815328c6414c2da448f883a193c3298667095a05e43f38a4d091e362c525850709c6383c851811b246207fca41800f064614ac4ee91ed143e1d0400181c31e69138e4fa935d125a287c0e382eb0efa000a247c41d149a00b46c48e0f240223d400d8f6b14891076333862d206619246c4801b2402383a1a6c667095a097c5a0874706460fc41a6844f06420e8a11dc323246105e645884ed047605e445d84e7117212744be94c10f0e000c4568179117616e4247823b0c261e8c4548625192e484417594ad23f2107427184b3116a22f414788b70c5e144ca01869a89cf000c45688b109da05e445d85b9091e08ec3099377167a139c8fc88a889cf139c24744ed82f222ec00185b9091e08ec30988c10b0e3fc43b287670e721c149988491094222dc459811b08424a1490482ae89cf128424b88b326ba22da272c5250059123e24793d5115a000c0bc88bb0b72049444b888d0c265124454448f915a05e445d80030b72049444b88b30476123c46084e70c5a3ee4016832d09ca184c3bd87151ece37440ff860122b20aba273c125112e000c0bc88bb0b7208ec30988bd0f0622a2272c5791f09123e0bc88bb0b7208ec2c392fe824b22340bc88bb0c26139401688ad024a162c7f88767000616e424793ea824b230427384e5115a2234454800302f222ec2dc823b0c260bac31284ed0cce22e424f81251f8e22dc278c4b31f6113b60bc88bb000616e40168613289e22e49d28f7089cf22a4272801b115a223411d81791176184c00185b905d61894a5f88b9095a199c9a286f489cb139427388c11152000c0bc88bb0b7222b4446823b0c2652b4a2488bd1f724f52273c17901fa22ea272c88d091f129445844638b0e000a12ac6530972139a11dc8ad05ae22ac16f888d05ba157c453417984aa08ec0bc88ad05be0b7416b888d114e22ac25785c921ae008212ac23b04aa23041f38463114d09562ca823b115a0b7c16e888d0582229a11dc48f047622d412a88c10c3a000c3088f970ece22c42dd8ab3116e44bc76388b2891f09544608003005a163411d88b50c3a51441f381ff114e0d3c4564255916205e4001823b116a16ec24788b30c2a0954250802d0e0a3ee43c388bd0b9a22a488788ac891f05e400185bb0c46199c6c5802d07ee123c34888bd099f18b42c78f84891f05e425684b3097e51c4a1788b707ba42a211dc1790f4608ec20f9443036a0ce424788c10c5e4d942978ee8891f05e4a21833911622174016909100061e8ca28858d0a663fc43b58e9d0ce618c44e088bc847708ec45988b109422304a2880030f460f9c1088209114e1e748fa88bc847722cc30a8003099e123c11d44cf91661284458423b867e00b4001823b07ee22c211dc17926ca163c45e8579047505e60bc800288c70b74456417989ca123c45c8179116618544aa84cf2982118c2c782c109c5139645c888d116222b40f0856088c722e4a60817908c622d44aa89a91179118e45c84cf067e00b40bc862f12aa118c285858f0c8a195c29f91a529a1138e45688a70f2e0b743b985f2891f16ec4584463805a0fec31788bd09ca12cc25b88b7084e165c2318f6118c2123a0bcc4cf1172362c458840711d2000c6168179111a180c45641799b1605e2267c8c121621d9426788b9118218441f3906b111a229ca1588b0899f230445c89551162514400194c10b7618645999105228e3e0445b88bd096612e428588b5084e18c47b183e704223abc232896c817b125c20d84bf1682429c3c387390e4202f480544cd87de1d82200c1cf0801000e51680031405100e0d686f8806f0de401b40978b8e025a130c84704c10f2e1bb84e2877312c494641df85ba077a174c2e912a90d76311899e864300f4a6542c5804e0c82148c4292719093631284f08403160c78541f185be2e3a0efc5bd2141076628c835c832b0bac7e441758a261682094c62b0251057616f8b0c800722fc0ae81cf038e29ec49d800314ba05d461e8a6882eb000c52e8175192e1e2436b82eb049a3e52001c00314d2076420a929c800705740e78a7b038e24ec25781c305d618940018667032a13fc0f884b314e6325c3c387110e420a42001c1c315120af433c84b3000603cc63887d70282318431d931514e5000e40682f3055a000c083863b14e507660ba8a5d096605740e78a7b038e24ec25781c305d620345348127097e29cc29e81df1b52000c1794175896605740e3893b02ea29a425f8a7310ea286416b82c482eb05740e3893b039e30f453d415d83b229a40ae8a7b04020f2c52e8a1907720b5c72c84b714e505760ec8a6902ba29cc0ba84b3099e325c7d587870ca60b5c16f8721143224ec61e90e914ba052c6ad417583b229a40ba8403187a2972201c17502ba29cc0ec8a6908062a24265c2bd1fda43ca201c4af0c5e) (ReplayFast.packedGroup 6 0x14a438887c7087900d6521808d0b1600d2046c0db0a3a0bf201ac5bf0206255407e816904761cbc19583f518723fc410182550eca1dac3b684510e721bcc3808731064a46d41e083c7071a4b941e980cb006a0234342835a8207255406d823b0206072c5b88aa515f22d8c2e3861f0b163e5c3b584c11701072e0e58b610b1622647bf91c28397147414a858b05f9040e06d895516ea2dfc52b93a116cd036e06d81cb10ae0f3c11d922b0ec63c8421a810315460ffc552410381fa119457b8103272e2cd2081d46d02062dca232c0fd07fe2be49cb8b3728da040c5be443590ae0f3c0e58b7507fe295a081c10321290f3e06d8a23039703f4a3e81ca85333c4c33793368397036c0e58299148a03f411d89dd0abe3c7c3b2871112aa184450582d70e0a14847bd8a428533161c4aa86110b7e0a641e783ff1e3e1d9438282d714190f3e52982990b7e25541978a0f05ae0bd214cc299065e0ddc1e743ff8c3a42d48fe43cf92aa08ec99089e0853308ec52b8be71e3e1d8c790829906ef157c07e41cb81b6186431b876512aa09543b18f210476072c1bb80fd0abe0f3c29f876f0de23c149a88fa11ff63eec25981c3051e172c0d186c517e10f3e7828a131fd22d1a1bbcac515224844560425592aa03f411d82d70c3218dc3b287630eda3c84398825506ee295c14c855f25b63fa45a8429995264844566425585ae0954562855f1425095616b82990abe09545a3429984aa2b02081c14b217d036e07e823b0c6a036c2df81030532255433484631fe24bfc3b287631e420ddc52b82d713be171c2af91b325b62ba49958b5286ef16fc8f842999f4a03f2081c0fd1f4a288430c895501b616fc1978103171642c48a38765167e1ce438881071fea10d2081c5870bf5036e07e823b0a3a036c5ba8aa315ee00745b890b10ec63c840818b351e0a4de499584b316e611945bb857d180d040ea368b73096e266206dc0fd1f4a16c41bb823b12aa040c07e89dd01b62ef4589857d192a0bac3b291c70dba12cc25b8bb7095651b48788b4502963f9206dc0fd21621d943b1876d0e423c8439880db1636207c411857d05322c5425b871d173a2ccc86a86651de2174c0d283fe853342c43b786f128da3c145738fbb0cf24bf47fd85cb0966070c14781a30d89036e85887631e4203f4175932b01b60b5c14c946d169a44045a742998abe2d2206dcf230b96068c85887631e42325c25e84b30eda1cc41e782eb26561dbc378876501fa14fc77c80db2522070c147826f0d8a215442982988d8b12ac34d80450ff9040e11d89dd0a2616c407e85c70d8a16e49e58bbf05d642c4081867929d22f32362c6c512aa118c97f46c58b6203f423185c70a263fc43b18f210d8a12dc081924a8d8b0b5c3628ae728da2c52362c2eb1f4e443c25985cb08ca4d1c5a445b1847614745628b17003a0bac4aa82ff03de2f542c393fb25fe172c16b934714250bfe58b82eb04762b1442c885b17a615f464a91c71f761dbc1ed85cd0ba61bc417f8651060a461c06b81a105310bfe2be80fd25fe3f9c16b81ff1a96284a128c11b008d08ee17f823d0a3a08ec128892c80cf0a2c033423b8b6218642e0811b055e07fc23186370eca1ce411d852c8b63147400185870b620b7460345b18b0e25542e092fe85ff05a407e425181fa4c6c4d5825112a22aac17f81e30c22169e18586e915ba1c12128c5c313564c6c8a3421585e6085475041d3a26e172410394af005106366228cce826319a47514081857a078470c86b301fa227a00ec081067a0cec20f8fa50d8a081469a8131003a02ac05a8f510266074c05580b503ba007409982bd1b5a1efc07e87b682631b141028081066a2bd41568fa5083e50640c6813104a208cc15e862f0c1e169c17981e100064f543618e1c82631b141028081066a2bd4156841f28320cf40148d35057a430432d83350b5e0e741c880f7242e04c49af8fe10b611b1615794051f4a020419e833515ea171ca5741d38c5e4ad493a418d8102107c1c7818d055645bc960862f05790636040838f07320634156839d057906361028081083e060c6fd93c31c350206a21907321861da4978865b0cb20634362808103a60af4470935906be0d8c2cc8bfc86c73f6c9b983628d8b430c8398659031a074c80892f128862384a6185990751074e1548f86831b41cc32c87692886107c0c692971f0e45bc80381330d890636839865b1a1a074c861876904d21a4c0c683a306be1af457a46c5857a18bc93a46bd804e146e2e3851b046216ba1ebc3d7005916be2d7944d0b651ae63af802c8d67239c45243698c620da2186c1b306191ab61cb83508ce319c48254691a0da312c27f467d8b2a4372338c3eb20de164c7ae462b8162400a234c52f08d2213c81e862a8a5f107c29792c08ca716ec2df8b2e8c5718ac97a452f88560094009852f2185193e2138f1c88d3107c86184691f5e119a323c539187518ae009801725de04ca297c60f0a5e257a314c427273a4d7c23543f387e64aec776460380d63f6c13445ff8646124422389548be7368c09e8c6a8bdf226c0e486b88bd3000c9ea8b4a8b0b07842c2802c8bbf03ec0bd86bc8b430b5ca1f459793ba0a4c50f45619c0a368c09d8d608ab7156c2b04585a7aa085a2b0c88f11860734462455b91922aa44a14553893e))) (q (q (ReplayFast.packedGroup 6 0x3ae466640a185ce20ea04ac95500f601f442d8a1314ae221c2dd82d721921854820408d8002036c2a7808c8123212406a8842811b02342e384ab000201dc97683af0122134411680948123023497683af095600042e3815900ee0254118802901420c0404840a1a5da0ebc03b8159022e00a2046c5c70956000403b80a11e560234306851925a616ac04a408d81423cac25585c702b2024c0008077014a4b4c1d78095046200a40538227009200f402586c5028e03bc7a485c711b6447c04640a7875e01dc00084ab0b8e3a8c8f280eb187e499c10393db1e92236c4d2808d811a0e8c2cd409584ce099404a8300814b000424280da814720fc1738834814300040aa85c700ee01fc03c807d01421834240848519f634a426b85ad045a346c2ac8bef1a4a441c0f28cb919b6114c34040a18b8e05640aa84ab000201dc0f281970142011404a8205052e2e7c1d784cc8143171c13480970545025615492e2812712ac00080771f4a024c0aa809503ca49fa04ac4211f4a025496984ab1d46171c0498159016202847c1830101d6141462840a188424b4c1d785c70956046414b81750462099c82a862d1dbd02562e3809302b2055421084ab1e56120c3b083ef03ca068c0cb8119173d024e25581930d1a06cc4a34001800208f405080a3014a029c03d807f00fa024c04a818101e2210c42d887b142616ec24b90c902da1b842fb909a81e301ec03f807900fa03c438182148303000485f4095910e42fc11d40938002025425581cb0126212403d807d28da20ec86486e10dc61cc43c7941f10ee3e940c090f08127024c03d807d28da0354101825b1bb2379c12b825305064c8c34d425b80ee01ec03e83fb07f2213441890c90dc61e3ca0f8ee510a2201426985931025080e10183f9046b0b9c418420380f601fc03e8ded1bb2096c12985a92366377c6f985e51bc2190c6f841cba1ca499481140d580f601f441e882d1b021c0c7ec82c910390256000809510b6221c2dd946d108601ec03e8a1305ae432417386e30f1e4b3c40280d5197612cc9bc882881ab171c03d807d046208d460b8dd72646195434689548003080c32b80d5000205540ac8093012a05d42d685b304622ebc3fe418190d212cc00587ba800303540be8181047a05a403d807f00f201f40e58167000203c4381823b042b0f0c41e8831042a215211dc07b00fe01f4424883b110208567c890c881e301ec03e8fd901e22104864883681e31c7c03d807f08f10006050800101460294053807b00fe210c42d888710f6284c2dd849702da185460d8c1501e2304a0e5c0d50406195c04a815702ea39f206ac0d504ae080c2a790e50cae05f40498095153e08ec0e592cd02b6055424287fd075e0eb40ba94891ec61564a16863d0c7e2014a5d82730f32467c10a41cb8476080c06a8257153e06040c28095052a153c12a8bb300f6072c422883910fe21cc173928e84ab059c7a1862f08da1cfc061855683971af412b865703962014316851311aa183a0e5c1ff0a8e072ca528448839718845d9807b00fa072c12a84b9107a3fe441842958126025403b815302ae212c4138d092131095603f80790a0e0f14197886910ca02f4433423b8406035412b8a9f0a9e195c0498095047a028405180a5014e01dc03d884310b6221c0f788850c2608ec43d86bd092e05b4509815302ae212c0148805210e02f4438423b908601ec03e92cd02b612143fe948914263d8c2e586171ce903561018657030201dc03d807d04aa0a5411d884310b607bc4428a130c260b5c86486df0dc61c1c32a895501aa434214ac093012a51b40a9815704660f4442586bd02ea261a11dc2030a9e439432b8093012a08ec14a90e50cae00940ec83af06221b6417e82530c060e8a11dc07704060954872817d1de60bec0128519075e0c5c36c816705fa16a417f803b04750bfe8458643007613b217ed00726d90bee101854f21ca195c04a8295852a4db417d87fd09920ec217dc0930a36068c0aa83ad0ab23d1214ac17d045a0bec361922c84ab025454f8147013a08c4188859518660d0a11dc59b07ad080e0c28ea2832b4ddc0ca41cb907e21cc41a885110ee219419784a10fb1067e6778d310aa2347a0cad2d900f201f40ca80db0b4a33f20cac07b00fa067c0be81950b4a376a0cfc4af26ea1e049cc93ec832b01ec03f8dee82630df40164103a9b6003a06dc07f00f2349a065c62703c50236402807900fa02340658ce919d616a42a48cf2811b2014046807900fa34042d483bc819701e42a5854d1a4616a467c408d80fe01e46958cec806b18d40658035011a03f2065c0cb0b7e08ec06d810315322ae430f858b0c6e1dac3398adb1592491c2fa4103819608ec01a80db02622a3c3978619020504c628e861f02061cbc17e4103896603f428e810313063a92081c49d0b7e12c42c5832b07ea18dc3b2876d0de61cc41e392e50112070c93f40cb8476032c4ee40d58c1a109421084230d7a273429d8028819703f401a8635011b12c4098403581b62554081803514ae4a540468b1710b62e4c78c858b273e1d943b1876f0ca21ce438886d30de210dc300860505fe06547919115252214a47be854707b6067a046c03514ae036c94a89550a3a16fc9cf82fc806b036c28e82fd006a255419680d50c02162c7f887650e72) (ReplayFast.packedGroup 6 0x35c07e92ff030a29bc499800300e208ec0ca41a1932a0f9c07e8a6e830b03f40c2419587ce278ca2881ff0c222c1c52341858006061430c861101ae27ec02a945107ce07fc0528a2513c60d3c2f0920b1685061630c802d0b1a06145938afd28a20f9c0ff834f152d0616016858d0c320154a2883e703fe28941a789e281af289416f893280ab03f4514805501ae000c17585e51e49035e06b82df2522429437540d781fa24da02ac25705d603f430f86110c6e3eec8e387630ede1d9c2e586d30de20154182912912f60b7c9a389d080ab24dc13783db05d60b7c8ec81a101ae01542ea8dcd149501563728729030a065402a82b484af0bac12ad1010005094e00d86430a8108ee2f285eb29bd08d616b907e844f17142c89161054a367ca6e84f50447055c95e8bbb162213ba10ec14b1fdd085e71c919306a508566a0917a8253071c8b1918523b1000617586d50dd21e1c7be8f9502520c1464b910f04ea035c2618000840f1914326862f0035080e0ff869a83cb38b401641df87c6407a0e5d1330cc906ae0bc81ab005906f60de8534839302d405c84dc837b2ce417641b98a1611d42b740f7837632b407b846b084e422c7278fe0836f0ce428741ab831a312410b838b06fe21e4620419fa7ee4c242a1400180023f3a0cbc0011fa104ae000812a832b00048c7418580021a52054c00101510606000868a82ef05d43074173a5360aba0b6d061188d059e1458bee82b34cf475e4155a246119a096c4af09f5046602182ae81ff35cc285821281e3311c0bc40ef855a01242ef868f05a503ae214835f212d039e333848f21e9036e06d81c9038e2e0a06dc8dd039a243a06ac57f14e1029e523832f14a9029692d89e28147392c44140a18b7a0734797807a80e32fdc4fd4033814201cc0728e1901ce3a1c059803b1a2201c49fb917d06a2005c7298d6b08a20dbc01985470d0e03fc34f8e65025a36bc22e8566814301cc074930912ea00b204dc2590d1d006689b833b0032045404d842329910066862833b28de0674a2d80191806135435981e1288e0a74703409b867604543b4811d1ad20cec87a809b1b7a265c1af925f06c60e8c93283dd1f9a136c235409b823a35a444486330c1d01f600081aa80f71ba433540798c2a415a000c00100f21d9404d40798fb601ec03e86dd00f243243ea407980f2157c000807907ce03f43ff40798d921f6c03c807d0006077c3e4409b9f2e18640004093a22602365ee899680031f6c000808d038e1e82046c00105be01ec03c808d02ee05cc24c84a3020e1fcc86987ea811b1ac437787cf23b2000600087c280ff071c0bc40778c263b8a000c811032a0234051800100ee02940ab80a7055a0abc049807f0c5e18b4320801b0136367c88b83490d1e00fc7b6409b859a4ff45dd92bd23c63f6ca1c409389621184918940905e20cd42b48067859a4ff45dd806680ff023405380a502a606ec05180a1000201fc03c8093013605f4986919726de1cfc65c8d07186a04f459e409b855e0ab40ab81bb00ee035406d81850f9a03ac16692bd013503ae11c8fa91cc617149f0906281b701fc03c807d1972336c67d813b05961ea41758d1481ab0abc0ab8077063e265ca08873f1e8653140598fdb1afa504c0164093811a029c05281570376028c000807700f232bc0be87cd0ad21ed4049831f0f72036c218409380f232bc035807f00fa34e46ac8d51188608dc09f829f0126357a053c08d014a054c05180a1022e4c6446580a701aa1fec0e787a081b72eeca1640d580ee01fc03c807d19aa336c11c82cb063e3412053c07f00f201f47af87fb0f42073c66a8cdf19b60b2c2d48cd90cbe3382052c08d0142000403d8079059e4c5c87492bd014a045c3d080a70136330a053c1cf0ff5029635087cd0135028e3e0808c8143023405087c110810286421807b00fe01e423c87250e0e20f41e18848811b000403d807d011a206440b881521921b743748d990f49023603c807d011a284c416883b03be1b343848d8110610236000808d014201ec03e82d9058e1b7c38380a31092360441e40a380f601f416c82c70dbe1b2c03c81df0005028605082eb2009028640e82e7103502563168f3281271e943d782930f7502462e68002811b01ec03c807d1086284c40c90c90dbe1b2c0ef88868003000403c807f1a4e024c048808d000201e405180c501860fa41f282f7012a02840b385570b56183c12a862d014a201411180a7033d028e0498091011a000406a809523a201e403e81b719ee01f403c91d102ce32cc67f8f4304aa33e422980a2812b00048e88091012a3ff481040958002024c04a40d581260244046800100f216a406a862f0c5a0bcc40288db044602840cf816701b50286049800100f601e466880a119a5036e05380a481ab023439f40a7814601e432f8d2308a63302052c0791a32344c65a845310e212dc4364093811a00047af8093018606e40de8ccb288a1352049c08d012200041388f5f19961b6434e80230c1e136c03c807f018a0fbc1f5851301262012050c65f19910246048800121321a84888944a812b01e403e8d0319fe197c67b40939a5a08746764091800201e403e93f304660aa467a408da8da024c255800100f601e403e8091012a02340c98cc7215e33240508235199601ec03c83f9075a)) (q (ReplayFast.packedGroup 6 0xaf48e38fbb0966172c75f40bba3ee4b6a033c46301fa215c30c87c10c6e1d9c28e8add006a184402e93310c72125452140358a3a18d407e82bd006a1f0415582ad2072445c024821303ea019a01ac463006a2a743f288d0806b00d430c86510a3a088c23181d30c6e1da43b2832301765142111c0330a4a0044109945083a7194428e80150c6e1d9439c880328a21a3c775896c836f0cdc28691370b8a08244cb84f5222616bc44a822329b906761f389e8832b0bac6724189a0ce3e520c2ce4b23fd011e08d90a3254a25bc02341638886490a0acc2ad0bbe4c5a07acc47167903566be83a3005901de0ce803280c73ee4533404d81e6387a019c04d01ea00cc031800300ee186431b876707ce514429c8e170c2226444948dcd143d01de02680f5000651440ff80770c320d3a03bc04d01ea00cc03186350b3a514429c8e170b8a0f9c4c889d500ee00844eb406381ea00cc02694510b8a44dc0169063264e0c8c4cb83e728a244dc10882090c3218dc3b586730eca1bcc3b381ff0b8a14343088003132a03dc03189d9143e1d449398929092e444c02e40638006186431b87630da63c843b286dd03fe17142868611069e035464b806313ba0a640c4805d0966275c43a892281ef27c41a789d481eb00b42c6800280674fbc02694510c6a00cc07a859c806708440169063006640fc0ac40f5809a4fbca288209042200b429c80f501ee3d3c75540f7809a5144108820901ea14e49f7802d27ee300207ac5c52936524206acff10ec63c840ff834f13aa325c03184bf13d203fc4f0404d809a18d407e8f29005a01342c58ff10eca1c4431a859f01fa03d4521832d10c201743e082f301a903d62c58ff10eca1ce431a85bf06560b9429640d586823c14762404d80aa18d4794804c80ab01544ff404d809a03d458082dd05ae0b7c06a896681eb013402a8a2905ba0b5c06ac9e70abe2852026c17913fe42c43b786f1009a28a45aa9290809b28a402a802d21621dbc37887630e323c843b287112522443c88a8c9705d60a3c2e581c30966068c362805d1f12013424a812f01aa2faa026c635057a2f944ae804d0b3e50f2069c7d305a102960798e0c80fb03d4853405d944a01f402e8a6e80e318b433380d280bb01c402e85f10c6a278c16e818480bb27ec07b8a710006018c2e6878b0ce60174052840f13c50176038805d058214cc52385791b7200b207bca6f00fb27ec07b82dd00fa02940b180710c2647e40ca8d8c81ef278c03eca4700ba01f42508a550a3a113465e80a782360ee421292a480fb01f453085bf00e2184c02e80a714220b5c34c937714d9029e2af805c80fb1fc400185bf00ba08f43128fa5014e03dc03e81b70abe28420dbc61305ae1c143ba86d51fb20a6207bc0a700e218bc00182eb0a3a15e42bd858926ca29c4016836701ee53141798ec0832b403c1a68a5482c717042dc8ad681b7160c016407194ea27ec30f8a250006036c30883e728a2278c0ff82eb069e1a5c038900f14a9036e0018a6f01b6029492d8a750b0e186431b87650ec61b7479086d3144a27ec88780630b960a640ca40db94ea29bc2c38a7514de18642dc86890c6e172c3b2876f0e721bc406d88a102c63fec0caca11268e29c20b1c5c700ba29d430c8b73170a144c9d9908f03ee3d0c2bb934f101e288206dca2513f629d430c86370ede1bc417593ab13c501de7f887650dba352403b86ba81af0fdc01640d58c221d943b1876f0e0a3c8437894312621028630994ac811317349da40778b962022038c58d241600b202ec08914de017406b8e0f0c26000c51289fb295a29c202ec25900ba3ee40b18a4704b201747dc80d700ee1bc4512893314da38e44fd405d80e229d402e802d011224cc5378a2514aa2d0c4fd8179038e0cb4084927123b10176050857900ba00b4044893313c629bc51289fb02f2170430980d5038e3c3c3168f8502c5028602e808901ae0a740bc80a501b6308c49989e3000629bc512938513f602840e38759237a138c53640db832a022402e80a5053a06840f0893301b638120d0c01b2886094c848419580ba0a7474d80a5814a29ca02ec17900ba02240ca82d5005a0f2c316864b003626141ce4195a5860174044819503c2411433384ad26ca409c21741959b92081c32c8667032a006c31f9150832b00b49b181391eae49b41f9405d8fea02240ca86570cb63ad42cd801b00b906560ca820503420aa49fb81b70cb218f492641b7805a022406b8f870c9219749b5862d092212b40f08dad122223ec7b28912834302240ca820b040a220c22582ad0c8209b20cac2ab22de006c3208643091e4b04157811d1d3e252483d919a8113065410685c90112431c8b781b7023a074a044c003032a068412b802d04b609940448a5484cb16ec523425b8af2160c9d48a708113185406b87050f0e065412c85f101122f2c58a806316e5022630a83f7065214ac8b8828f0112481a12cc07114e9095e0388257067e29d212bc071032a083412c825714a909662dd8bcf0b2a027212bc1952966068403880d70c2a1c143ad87870e26095c2ca89c7150e2fcc85382411219095e2e490c7255e041c19192b7087508ee2e2865c83431ecc5db84a51365065603880d7030b29d400189fb144a029435b86250a8a29c42e5858f0c5a06e2038ce0f0342) (ReplayFast.packedGroup 6 0x13a2069c49516410236309826a80fb04240bc4025804a0674252820304de12440bc82110a7a049c0f682bd038e0bac6d484e71b1d000617586e900020c1a012c2971e020a5c116849104de10840469091036a4c5484184c7004a2e9403e89cb21123d8411c83bb01a6059c9a4408d81fa08b403e819b052e09bc21089cb005a09c4252808d13821d4c37f81a9064608020d4c42113964c0a03ec2710066141c1378297045a12440cd85cd04be06a40168b0500f906a621081a905c643d435f833501a5097e0cd8033052e09bc2108271045a1ec487a832304be45a425983f10cfe1a3203ecbd9006609c401684f100f906a6a4989628337066c25281a8852f06742518076852b0bcc1468d750d4612d474c428d9d1237742398e8c85073b6c7608e551cd20f64764427f87422b44016427787e600b213ace09269637e42a68a66815b12dc056427390d605e2019c03315050066019801884e300cc543426f806626c2136c033130109960198ab084b700cc565425980662bea12bc033288d09560198ade84a700cc579424980662fea116c0332405089e0198b8c842300cc58f420380662f1a0f6c03316f506a60198be2834b00cc5eb419d806624f20cdc03313a5057e019895682bb00cc53e414f80662cc2097c033143503f60198a5081b300cc53540bf806627b2054c033145d024e0198a04811b00cc4df40778066297a02fcdeb1dba11cc768405ba59a017202ac42100b900960138025052d014e14493ba8073171c289822d04fe176414640358a2607dc10d85d900b500ce01a83e7017e0afc02a807721621d943b1876d0e221c8479087310066017425b812f029e2e748428b330e3a435433c86a9034a0f541d9827701b21f8c054403380aa01dc24d803528a2017c05f808d0f8a248c49685c301fa0b7401980531d9600e449892051272143404980d3066e0d7c162409385c60952046d113226e023203bc03528a202fc73c807700ba024c01a805f125e26440cd4077817e00cc02f803500aa12dc03b892f24163fc433a87670b9647ec1d58c3080ef00d402a80771486000c1fc8b3280bf26549748055093e451a01ac055006a292c24e805f126e05744f38add191905760ae803528a202fc02a820504164264171914514ca533c9c4415d806a186402f9451126e292c40080bf00aa18447f887650ec650ac79089e70416426485f82e30cc63f742e5805d02be209a02fc0bf00aa00d40ae805d033a017c33c419d896612e46338a6482bb42c43b68731006a292c02a84b71116000a05fc15d017e0f9c03b896d033700cc02a84e100ee069c90583e72771057605f8035142a057401a893700aa292c24e861916be4fd20aec0351002011a05fc035017e28540ae82d71451057602a84e112aa057205fc05509c225541f3819d141a275c0cd819d00aa28341f389d7017e194416e8039141e0154858876b0ce6514410480331416000c1fc921f1316285a0cec0bf07ce01540d4865105ae0b644ef803913c2277400190b10ed619cca288209006601541fc921f131606720d4c3e700aa13844aa8995228d066e07b80fc817f00d40b480bf12da0b6c1f38a14817f01542708955006a02fc50a83e7228e275c07bc5bd000502fe0018055006a03dc05f8a59006651442a982091316294a05fc05509c2255405f815d96be451a05fc05509c2255405f80fda5fe1fbc17a40f780aa13844aa803501ee29fc0ce8619290d03de02a861b0b02442c05fc5bb006a292c1f3899480ab0154513803514ee0f9c4f2945103fe18640bc80330c6a0af44fe82eb00060d3c880920b01f901560bc80330c6a0154a2883e7042208240ff8003057a44dca5480bf02ba186c2c080f705d644020aec00301fb1714a2883e70066184407e8e1113be296c4fb82dd0b7a45848fc81b7246903f61f390b10eca1dbc36486f101fa275416e8bff0b7a0a4c17182490d8503f6858876f0de244dca28820907ce00cc17582b71e4613dc5ff85cb02ba06744eb9349044e248a05fc0550b8a00cca288209042244dca548635057a000c30c89f1144242c43b28711017e28ac4c59161143e144451140bfa6b6440450382e3055a0b3c083894502b618ec02e40678942287a02ad0b1000600d430c8a290eca1d8c3b786dd1e421b4c3788055142a3fec9678293053227fa02ac03500aa24dc2578a29006618d403382dd13ce175ca3683b900ba132c52c40678ece1d9401a8055126e18445af8a4b26621c1402e84a126ba296202ac03502d20152029c21128a100d607e803500ce014a01ac3770069014e231805301fa00d411e80bf0c322c7442f8b790c6e0bac3b287630ede3eec8e386dd0da61bc41ed855f169e3f9499b92fd1e263fec0cd81ec817f014c50f80fd006a157c7f8876f0de21d8c3698f210eca1b742dc805301fa00d43088f052622471c2e584b3034602fc57382d725fa3fec38281c3051e1b1457140bf80a63c148808619006a08f414c8a0a80a703f401a855f04a6095c96d846314420b5c3088ff10eca1d8c3b787670dba3c8437880bf060a017414780fd006a171c30c805323aa06a4259820284af2834129c4630fc9088e363806b04d107d6243805c83a71a3402e40bba48e2b6a01ac03501f9019e8a48046806b118c31a8f29229a104401a86110e0a019c17980bb0c6a)))) (q (q (q (ReplayFast.packedGroup 6 0x68625f8a6682eb07842f4416ba1324af42af82330b8e46dc119827c82bb056c02e40b59c1a31c43eb81411f9a359a00ec0b5003a008405a94d2829f0784276408180463ddc0f988cd2701007605a814f10ba0204138803328860c8c00e825b27163e94012826517850206040841f0305053e040841f030602d400e825b083e09c400c938b1f4a009413286210066184c5e18323088e080c048815d1fad020620f92a521864314848801d016a02043189461253645ba040c59927160202089c8cd27020b4a05ac62f02d6515c05a841f029e047408a801d053a40ec08990730c1e196c0ba41138c5e0e4411f87b4816b02d4317816b28ae107c0d0830f022640020d0c0b5029e41cc32c859b205102d6317816b28ae107c0c1836906d602d483986590eae40a205ac62f02d6515c1b5841f0306045408e814f088a3a7c0418087016a44ac23390251f0a0684615416b8c5e43041ce90c30cb6080c0df852f02d64be4576908e837f430c1ce814f0c5e107c00e83912536228a0b5d0c3073a053c3178468829f053c1ce816b2185053e6c5862f083e047408a94571746183a089c0c31f9a4ca207bcd0d129200a2077c45901a9016e02d85c50021016e0df826b015206fc07b81ed029e157c12b805b01de01dc24a8615022606fa0f6c55f04ae016c077929300ed044e94b81ff0bc103be25891350022495c70b90a302360ce410483028023004402d822d01de044c0df80330b82184c2af93ed03fe07b403b841704ae09ac7968225059a0b4c171814b1e76496425b822682bb12dc0ae41ed802203bc334907c802308b400b801300220054077855f0cb607b49f681170f9a2d940298257053a00fc23f824918da358c68e8179027a36920f6c55f0cb6014c2af80ef0cb608b400b8011002a044c0df80330b82184c9f687cd16ca3e9412b81ff281a070c0a5826b0caa07b43788417061628820f6c6550ef61bc436787270e620c2c127847b044e07b41da8d4e846f2eec95e9009162245da116d2970abe03bc12b8113037e00cc2e086130d1e0b34171927d0151044e0898954834b021c14b41498422014a089c55f034a0ba408940ef82f24a5c11684af01de09bc32b855f25323e4c0bd82a9064213fc0a48dac845b12bc077826f02a608b432b823702f64a6211bc23709fd03be2af826f02ae3ca40a984af252e0a2415e80ee853f00a411c94890b660fa40024289808a1a3ca448779059909be257855f05a60a2494b422d895e157c029c15b045a51a473c805305a509ae16e80a8846f3aa4840421b9c9e4202089c15b00aa25a4258815b045a51a40898be8837f157c05f40c785260b4c167822505c61bb202dc15b1cf20844063805b04de086c14b83ef27b1031e11b82d280b708441169469018e503c682802900b606fc17c40c7842208b4a3480c704d64af4682426ba81a4fb2063c0c703620b3a116c22d04d60a5a13dd1490962056c02a829728d225a41358c628437056c108829e83f303ec9c041f7818602cc05c89a683a3080412f9182837b06d47178e37059631620dac1b505ca0bb462f41b598ae0b4471940d98af203640de862d1f0a06d41c7903323c6195c0e8860d00aa15b42b9870d03ee0f8c82f41d181b206f4316856a836b15e406c81bd0c5a3e1420340dd913e0ad41a340d981ba0cec06c8579057a06d206ec0330c2606f41f8832300060ad41c780dd01fa02fc72e83110339037606c803300060ad416a82bd03a1036613d8749043606f419e8335071e499406e80d90005037616a8579083e50cc3188cad0546080c86080f90cf600a40fc91ee81b30e3c2bc821b081a037475c926501b201542128443241e4e04027819c81b3036410d911b06460c7c0ae886f03ea0eac07e874d09721c0c74c8f210bca47aa18fc15d07e2106c0d284b5012646ac0bc421b87ba0f7c0de857907c615c4062821b03ee145c2da41f5840607d218ec33d1c363f8a188c579214631dc7d141bd837a234c19d938a860b12e4175834484f70cec20341bd800606f413d857b140109ee0de827b06760c44596427b84f6101a0dec27b080e09ec26c833b060a06f218bc05504061122182c57b24ca478c17c82d5060a179451582eb062e3a2c4cd8ed6862f12cc90b8a6728b212fc1019142860b15ec93291e305f22fbc51582eb1db506f693291e305f206f209fce3f1b9604fc65041bd94522fbc1108a7f0af20bac0de427b860a0cec18b938b000609ec514820f14fe04943c2893684f7184c2bd85b91456083c0928a4d04f624e218bc30506760c4e5008311800615ec4ff43058af2234c9b2801b1ee10c0627980ed05ff13f40e942fd81b6000a0dac06d1d7a0b540bc8c7905963acc1ef8575200242440da841f05fa36b407c8e9e85fb13cc27c8f3e85f706cc00642f787ba001217ac3e100190696249849703490bc600b801324aa012ca64402d86f200b2176c37f00590b961c0802c85a30e2c01642cb870600b2164c38500590b1e1bd802c858b0e2401642c187f600b215bc35500590ad62c4802c854711bc26d416588de059202ec48900b90a7e245805c852f123402e426f875a0172135c3af00b9097e263805c82b7056c02e422d885a0172108c4ab00b9080e254805c8403129c02e41a9884e01720cdc31d0c51058e18981628033362c00c41678926) (ReplayFast.packedGroup 6 0x197429b859b299a19b402d860f003a191c96180ef219a010202dc20b23fd01060088061003600744aa864105224b0c32380d5019214dc2cd94cd0c1e06a4336821f0b6e0aa40ff8e790116044c04081e1044a016c6238e050082224c796855a81174b0c077801d033616d411b8e4680c3022c0308011055a058c1558e790b363d2c31685150c8d0186961806081170aac961853900c313b4008815908c2039c0f0405b80360aa4a668d73041603d2027c0110b264e1a010c00726d649a4224401783c24f5400b80bb183a264408789dc802f307414992451322043c50f400d83b23f2a003c0110cb2007425684b104060034322860b0c2e18b423f81e1002e013c1f8808f23c6001c5f782a115ba008402d8061097e390470385e51c8501860f0874b097e018460f81671715018625f8c1f1f56059c595405b9446299c02d8bf9164a0bac0e5405b8b9a3914705857b15a90086248889f068e0f242ad80210c2615ec2e687551445013e0088659001a19143168609003a196c027805b074e07dca1c404f8022196400686450c1619342588017095a0074316829d00362eac07e8f5080430d1c1e485cd004101060f08613113e306201ec4b712110086248889f0792156c30985070b8212fc010803d05ba3f5a01ec4bf083611fc01e85ef255900f620d8b75131a2bfc04581270eba32fc0dd8a128043224c7eb400d8022196400686490c16008401e8445055900860088659001a007410184ad096207840108d8b20660a74020936b0556045488b8f930102059403684ed08fe3f6c14a80b300090106156800d803a013c030804f001a02bc7ea80379fb60aba006c179009e39340068425084611040c28011096200342208021095a07846c586592066080c00e829d00da1582006c0110042013c1cb839f09621a4c02084ad1b1619648198203003a10cc00b844b053a1ddc059800d00da3a4c7488e971a16368c01b8e9880db2b740f481e30c2601b43a59479017a254a04cc4b51c7501b600193d50b2e491c1fc8166809f004402084b1095a07840108d8b003a013c2208017053a01b406a926520b605e47db93d7000626440f18597248e184c087406d802201043208659004240cc00e806d0202030c93d406d8022080c576804f096200842208017275a0a7432082a9095a078432c9033003a045408e847f24f6399c0618bbb03f64e0416784df04862cf4146404f80220074020919d0cb20084819804f06ea112c306865b03ed013e020844b084a467432d804f22760612027c4b1095a078400e804101aa4994080820305ea112c77a919d05ee530c07a90e9052901060088641096200846c5843f088a005c0b94021833a004401084ad0cb212c40f0801d0cb619243058609033e0104054844a80830044010865b0cb21924304819f003a080c256847f011e189c25881e108b613b49b481bb008235d47504021802219640ce93a4802f00f422290c7002212b40f08017007a080c22284910cb20c8c00e847f02f20084819806d220e4da4167813702720abc05780c324ca07fc04c94390af2053c30988910e6e1ccc790815f245a013c806415f83de35d4509875b194e0b5c9e0414f83c21fb49168a76826f0074030406d802219640109033095a07842228c4700da3d448248f7501fb1bf40ba4021895a0784222801d26120084623403d888e196c87a844b2312005c01e91cb01fa530c097c2a904d103f60088659003a19347a781e101534dac276408f8022362c203403d8022111c101865921ea112c8c4803d0c9a007423f823d03c24dac05480d50d2607849ea808e81534dac35684ec808348b4a6b8eb2807b489c00884470cb2196c225801d007a1914316804104460ea2020d17d04ed00f600e83bf0022111c8c4844b0cb20074819803d28021a4c05980d506ea0c6c019c033002100f600884470cb240cc32d9189002e098c00e909d04f21e4426480d506ea0c6c019c2ab0c82183a00bc011003a005c35f865b0cb200cc819833d089600f40248043213a099c13c907109920dd406a40338d7e12b432d8017003a0104225803d0092010c019909d04ce0db413c870a80831afc256840700221afc02084b1095a1964009801d00b61074008801d0c82053a02dc0110c8a18b413b40338096101c06a4021909e04da008c05b003a00440108019003646ba010c05b0022006412b829d00420af41299422804b020c0d2401180660094008825100b500960198259004900ce097805b2292076a012c2650066184c01286550de203f40af81f50151076e0b5804681fb02a401980fd03b5067600e801a825f02a40b5819d025e09b412c80330c26009432a86f103d903f612a82650066095c0ce82e30c260b9c09780fd059a089412541f584ae09ca0edc003004a184c34b80a8817f01540fa403788a600da049c08100aa3d8a03fcc49031a30142f6800280fb26ec7c44077a2ea4f3480c405b800601dc02d819d0152016c012807d00fe05ac04986150d2e02fa049c2e3059e052c02d802503b618543ef817880ff076c4ce86e904a60b7c03f830680b7024c02d812e812702a4049822701fa128403b4227854e0b5c15f82f304a6076c0bc82bd184e1c143bf86d5038603cc3128d410fad0826371829883db50dc0bc41db800616ec07e41bf83b647920a7c137029d)) (q (ReplayFast.packedGroup 6 0x38e32993cb1631037606e82df01c63eac073c1c70249038e073810701c5039e259801d062e12fc5318011000e113c333810281c7004425982eb000e362c00e80e7097e03bc30980e312122f042df882a81c7004424c862505d60b7c0038d8b003a199c9c784ff236223fc0e080e30d562d62077c01112162fd43558667271e2d5c0e084fe81cf00442598d8b03a6052c07380ef1356245c44f81f123264762077c613034e29242df93d52891039e00880070cce51c418084fe81bb46e425984b703a60c5c0a58107042d02a651080a901ba295c7f989f681bb27dc06e861314420bac16f8179038e104491a877e81bb0044054845114420b7c52c8003099e033470886b714b5033600885c90cce011400d820d0cf902d68308f46815302d44aa84990152294a05ac9f702f202d452c800314a6004451081c705be0bac8ec877d0dce296c790858f221e4d942e58a572452032616089ce816b2884309817913ee071c2089448815300443178667040206a412f8dd2814b06a404fc4b3096e026e108815c811f39b405f408b802208848c8860d211501fe16080d7149101f60ad82ce80d325ac52c404994564d545144045809201140bc84eb257a0be40d882ab1fb636b2024c0491d41019600282f2807b12fc01e404582f2011498f80c10162019417982ab1fb606ec6d640658092029405a404980921b0a030c011000a39e45b7859520c5012600882ab055a012417182cd03e60b3c07d80051cf201845b785951ad248e4326406185c640e4166404580220aac02282e300c23dc42ca8065059e0b341568e7901f607cc02494a90052026c96c8f0880cb1b0c0224061808a0014361405b9d823b240988c7e808b00441558c2b1d424da417992bd055a3f6c0e084ec80830044333847d0a0500ce4f089df00fa2752016c29d28b207a41464013897e12dc5314005802200cc0209365005a001400992c30b090106016801b00820014009803303764b0c0bc81e127aa2f6c0da8c59059638ba020c01100663dc2016c011006600b400d8f71080d00b602d8010800b0044009803303764b0c0bc804126ca00b40308069000a14c466e82cb1b6900160088041000a14645c340058abe01141438e79000a0aa40fe84f4800b0044019804126ca01a483192c3002618bc0bc81bb055e06ac98b931f232e100c88c815302b60a8c002846d0666000c63b8597181a0192034c011008218bc230806880c30044019801308c24b0c0209365005a18bc0308c8b00d30c54034406180c201fa040c1cf13f901fe03f82ed2586326203fc0132586323a034c34120ee4cbc92a40618022010402dc03300c100b602d802d058e323a016cc91005a101c64d405b858a04c477d404582f24b0c0dd8461002600cc0ac8bdb008a32ac16382c518e9011600882ab008218bc2308e79062a263c61d404182f24b0c0dd8461003605646d640138022011400982af0082006c317907b00664d9400e92c3037639e4103865900b609f491984c9053a08bc5b2836f013e505c0bc8dc901ba02a202dc0110066081c32b8041003618bc0228013055e041c83d9365003a4b0c0dd800302f23edc6e485e50bda0ad409f91990aca048c0d48a7701a62962022c01100260abc019804100364d9498b802382f60782009c0110082006c317907b00664d9400e92c303760a1c73c82a90026016c4cb91e100460a742038045262e4c7c20193fd2212000c0bc91250666165c748404580820aa496181bb01e1010e32c8657008a0a7a011c0110082006c317907b1cf2004c154805b00664d9496181bb06de41d48cb829b00fe05e2009c01100820aa4019801b26ca06ec215810502ae004c05983df07da08640ba40138022010400d862f004641ec73c8013055210ac1b7856501fe1f2c02180110066006c030d365080d010e008803300364d940dd842b020a055c0ba4041802200cc9b1801105560ab40248033050e39e4020862d06e64aec9ca80b3202e1ae2020d07b27fe507490d80c326764b82019c1bb00220a1c73c80610036190414880410066166c7ac8081055e4b5c00e82f1023d00ce0088041055e018400d86410522007432182870b1e5334a0b866d0066022c08f8043011e030c7278069200e4274a1781e102f24f5c054d1251c5101a6008806100361904148864300820abca668033050e022c0478e4f08d603240cc866d003a047c0218547258602a498b806909fe03340bc4069802202a416782e3262e018400d94cd0cda0104157803303520a1c3208291011600740478e4f08d603240cc811f0086104c2c785472586196c2488069211e11f41d580cd1206224c59e88c71e6e3cec46f40cd853a3edc09f93d71b3603340018dfd0b9e04aa054c01100c2006ca66866d00820abc01981a9050e1904148808b003a023c727846b0192044c2c794172012393c723408f8c9e43a2045ce79010307f49dd40418022018400d864125860074323804100d2035404082911cf210ac4cb859b0192196c0cd908e81030a440aa40698022196c030801b0c8201a4203937d1e8243a4327846680d3004496c84068083004403082a90036190414886431cf2197429b859b299a19b4307805b0082101c0348081203e4b7a040c011035219b432e82870226168c940942e8083004473c80610036190414882a90c86) (ReplayFast.packedGroup 6 0x12444fb89ef05ae1392044ca010b8e068c0988125276600d4884908e8097171c0dd80e104660b0c4ae94c7023e05b2018c08500721bf4142942700620c345f7904502b204b2022ca292556285201ec045067a0cd401c804b00620784968803d03621ee4023403d800e112400e831703c24b446198425007204d49b7803d01120c5c8cb930d003a0bec01c8e990122068c1034089834212fc25b85cd17f100f600e8317232e0bec01e8ca3003a004a01ec03d1e0d012e02280070892182c18b801d007205640cc94db03560222022c335003a00e4022837509b241bc0cf9196808b3fac025401b80360112017c02f008900ae0158044829f05540224053829e0112025c0fd066a0064221804b00a605448c580ed1d9e0bfa0a8c04502aa001c012805f822a1ed2029c0fd066a017c17b8053074d017e07e83350032014c8c580d901da13f4767810103821b0c02f4053808a0e6415490a3003a0784044819e8073014c09280fd00a60494671815102560d040ef821900a60494671812b0682054406a8563053a3d1c89c84c9154200e20a8c0ed00a604947a6813106ae142407a412f9d2611dc74c4053808a014c098815f02b2195c0f0882502a2061c09741518262057c0ac882503c2014c0a8820b076d0546029813102be05640f0851329024ea40a88d450cb242ac7a98d7327ca03d20a8c13102be0564933405380a604c40af815903c2046c098815f02b2014c0f0865902a106760ac81e10cb207ba0bed2d500b9022e0a5897902b5014e0be813102be05640f08d4503da022c4aa8659038606740d28a2113e2189410e86c3059e014c0a58978843b04c40e190fd21f6288c25983670a110696098815f011605640f08d45033a25540e181a50437277c4fb8abf0bfa3c3a0d2c13102be022c0ac81e11a8a06740be81ed12aa19640e181a505ba49bc4ea82cf00a60bac10e41a58262057c0ac8d45033a069456e861504031dfc17589d4834b185410085a6833b011432c86570262067428582a5132e0aa46db94b882fb04c40af8159263e44640f689550386295c30a81a5043605f4110813102be05649c88f0f0b9606e4605422195b602ec90c82eb23f21774747421b85ba27920d2c13102be0564513417d96562a642de923c811704c40af815902fa1dc431583e307be022c2b8417d8262057c671829d02b205f400480030582491a0becc6b1d2e0b4474d4151834a1124928817d02a108661a08003224a3bba0efc1250aba077c06a419582b2065210bcbbb05f2402414593dc80f716f40e3899d00f50536511814d11362622107c1bb05e5081e4f48a2b04030a4c001400d801a43fa0fbc1e90972491a0fac15909fd07c64b185ff014106be003801d035d07be8188f3883db4af481741e7944227dc5068e11275d076e7698c7f05ca3b22013c027003e00543dc415d82ba01120ecc0a9136d006e09b801a839b0fac038c007003a0dd481b8c72802301c400841cb899e00420dac5f10021025604a801081d703ac00841b38ce200420d5c20f0021069e19f801082a30544008402f805e00420d2c8210021003e0078010833f4434008419d850200420cdd377002106667c28010831b4d940084185a5b200420bfcfb9002105ce912801082cf45940084165a05200420b1d0330021057e322801082bb190c00841598cce00420aac6410021053e31f8010826f18bc00841318c5a0042095c58f002104962c9801082471654008411f85520112087c011067e4d9453b406380224d94031410394c60d9c53c40cb81960042077c0a913710316054892e813f02a44b04009818a00240bc810701de073c51080d3013e138408182cf02b64f52077c09f09c203bc16780231c69002606280090207027c0774009813e0b3415781030df606ec1438ed31d2e39cc6bf8c9900123712082c011067e4ec2081c2af2026027c16681f3059e13844aa81791c6a4f5c0e7815702b628840308a1f096e494c1978a28813f4af40f3817909c24af481782f303760b8c0c681071c6a13844aa817916b64f5c0e78a2113e2288c06986250352027c999410185e64af40e040c5818a0bcc07740c5802205e40828287037639cc6e280c505c60acc16682cf13fa3ee4500810f020602cc00194270201040e27e82af1afe3f6c09e8c98818b00440dd8dc5050e05e476992bd17760314333811f024606c498b8f0d020605fc27d412380224dd4280821b0401047e022802b021f38d4020813b1afd0316008817906e20cfc027800314ee29e42bd80c4820b019400280ee82070bcc5dd822a8203173478140c58b72042a047c0c3016603141f0808e81ff00441018055088e0cd400e90330ce2236c05f40fd803a03d600d804481df1b0c76940e7808a03bca0c40dd85e60372071c00500ca0d0406ec6c31d8102f6003801d25760c62044d0450366420202cc0dd002227c400e8021008a288c6c580e301ce184c3ee8a2b143e000c5af80590a4a129405e8089062e281c077c2a9050e07f2073c0111b1628a2071c0111f7201660f0801d144604949ea805881bb00446c580dd01de038c30989fe81c7038c07380f481c700446c580e281eb004416f80f5069a4dfa07ac77f0e0a1ba400182e30cd61f4436189fd13aa4ef429240ef8022037416f8d8b003a13840e6849f03c23074071915d13f1))) (q (q (ReplayFast.packedGroup 6 0x276416c85bd137a0d2a009c01313b2000c00989f1000e16f40d38a230c46288420a8127003205843a182e10e1e1c5c79087190d4e115422b8143028a12e426184c500ae03440eb86b503020bbc2e886628033001c0338a208027069c001801300420a4c00c801f0d6e486453385cb026206e200fc1a713f100660038003004216f4009829d003e00640b089f68033001c4aa8019246d007e00382930b7a069c17586b7237a062425984bf0bf21a5c248895502b206640e586910c16007c04d8b688043001c00981a70006008470881e913aa00cc30a81290c460bac182945d017608440ac899508be165a010c013034e0a740018025152a1adc90c802114ce172c143850b012900960d3829d00422e9c04e811f250e34da010c2f3151a357408f809c803f001c17981271b423c1496d84a102c1007630a85e1018e12540ad4013853a000c0d3801305ae0b7416f8941279e252ca2e8ba7024e368a00cc159095e08ea00ace7920c61f4ca6e4013a0c606dc04e400f82b608440c9400d826e1ef402e4007801a001c00e816301e9001e00a80070332006c0038019002a0664007801302ce039a003c027000e008401293c9003d00960748408803f008400393f7007600740138373004a005400f814d079200b415b8e5b1a423a5412393df0ab5007e003801d004e0dcc010801f007a38d400f82c905da4c24713403d803e005471e402d81b60d1a013c007004202cc0394007800e0064224800d002a057c08f8447066a004c0b3828703fa2bd2012c0191f45008600e80f50042006400a8013003a001c22386bf08920cd401280272871009600c8007088e0cd422486bf0042004c01280278172030c5dd87b903f22eec1678012804b0094009926521d1009600c8007088e0cd422486bf0026020c07d80250051008600c801500260074101802103a602fc46d80fd174a0e9c0478025881a4af43e940218042007c00a801d004a0fac04783ef004e06f40a683c9056e024477e8ef705a2324a013c015003a1eb2012c013003a2712010c27b0025007e00f84b10032008200fc019003e0086223803d01f9007e25681e0803300340b98015800e03f400a84490c1a113c19a833d062e053c0098e79055e220c0498f77004e054c10b4015802a110c0038019004a053c07e833d00bd006607e8015029e046c2218335002639e457a811503f6044a00ac0070026047c1438e7903fa4d02009c01309c2005400e80f5007a48c40f040158d86007400984e1002a11fc18b936b1e560bcc0bc800700aa111c360917a802b03f4003801305e6005400c922d003e1bdc25b805480330054009801d09721a8a00ac2f31dae090c009801d002a0c5c9b58055000e009471d8dc7039e011c2f7401581fa004c179801d005a008400a922d003245ea00ac01d005a008400986a30132371c0e785ef002a011a016c2f304863b5a00fc05324590066003800d073e0e6c95f815e802b350c41740138d86007407a801d002a288c006801902c6299c00f802d0026284c5fa8b2317820b5c30985bf0c4a0244898849700aa07c45e2402d803a010c531401f800e007400a800d02c60bcc0298399072a0e7c37b844f14c60154211936b080a0bdc0bc917b09fa13cc93c81ab023e00b4830826117de0a0a00ac2f3001a007400a801f01fa001c02c936b089e11241cc817280b30074029839510de5162029c007001a057c305844701b23b6200fc2f3003a007c06c8ed9073203d200fc4ad05e6007c0fa8053001a0074a2d90f526d6182c0af8059073e45ec0bc405980de016a029c00d003a15d40d9842321e9007e01c84f3035e51641ef8070802b005400f8043807212b400684fb039a007407a81ab007a364407280d4803f00541798039003a06bc00f803d017a51640ed8f2b00e9007e0038039003a111c02a919708fe01c4a2c401580260bcc00e80f5004200540e4847f1e56011c18b877700b245ec44e4015801a007407a81630042284c179945901fe01c405c8047156e24d2009d34d001b03f432c815d001a004c22783a504fe047482340138cae004c08a80fd067a014c2218176802703f419a833d002a00f400e8021001a006432c815d02b20c5c224847f0c1a10941578213203631dc00f80130086011a009c29d00da04bc0a68012802b03f432c86572276005419e8085290242aa042c0fd066a0cf405380530cae047c08a844301ed005600680fd0cb2057432b844f074a047c111401384ea3802006c01501fa0574009807107be00742648657001a05640538174802b03f40ae8659002601c41ef8c09003a030c8a18bbb016602e40ac80530146465c7a883a901e207ec1668150802703f40ae81590cae0d940098085010e02ac05b91492272103482f8174802700e432c815900a6007400a8b910146183c02a80f12462113c08f8155050e004a0aac039234608e4009c2f308fe1b0c9ea80131c410546179816f02f103c600e802101fa0e4c22180f0814703f400c8659063a4d0200ac0fd06c2196432b80a7002a028c5b64015802a0814a574135a4de1fa2096c1cf057642b201ac035000a0a1c044c0910b9628042898094806b000c01a808881c3073c5944089853a0bcc4f886c313aa0a4c74540358122172c4ff8089000627c450085c7034603d400e801b0a2600d42b7815d0cba) (ReplayFast.packedGroup 6 0xa9c00786551f8e1e6c12086770966288c15c81a90242119a007c5b90b7a28a44ec820d1ca90036006800f000e27da006c00713ee000c006861513e2275416e869705261784361400d800e00344fb800f894227d2006c003000200344ff8123041a001403286c31ca900364f8800d05ae0b7c4f7855f1249003600389f70af202347b48a01024a1b42005ca0105d628aa000c1790002002c084800f001a0b8c17992bd1252004498b802b0296056c5118019251d00460008107001a007c1078c46801b003c000800b021224a400682cd059e003c0058001020e01f4008818d03320084511401193e2055c15781f30296289c030808b0e363ea40e18a2317620592006c007001e00040058109125227c450386c30c4a00440a58c61002e255451380131fde288c10881a91b6204ec87d84b30019004600789f1054e00040058011002a005e0c68cd71b61005600381091252041c4aa8a270026288c00a8211035205f200ac2a7096e02b409d8f8e802300040058109001e24a44f881070242005c7c78191095e084425b8a26801f003c630820f059e1b0c000800b0212000c00a800f18c2083c16781210c2a041c0088191092212bc1088697082e387c08381cf1426279452482d7218e32dc53b4011924a249c31282a7057219dc36b878f0dd63b9497e893900224f5a007c0150002041c62380150002002c084810700d64b0c00f801b0d860bac14382af059e0b344928089001e00fc0a58495019e04144fc401fa57a00da00dc04d002b0054000810704510056003801700060054149828f007200040838c9f0bca17b400480ed003e006c17589d5218e0c4a00fc2d517762ed4650813d003d006e00b92dd0001005600a801b2026000400b85f280374e8c0004017833a05948364015853a00040838825016a06348368017055d002e0038001020e00548638a21000627dc2fe8a5905d6006c0028287055e06ec0ff806902fe013c005401b800e16e451089f705d60bcc506801b04ba1684529818d12a9006e0a080f318fd005e0838185095e06fc10f8fdb0be500560038001020e0a74a708015031a004400b85f300d6006c114908c8037001c5108fc3013e03bc35b81d8802f001c0ac8691095e031200ac00729c20a745108001020e295c0e78015026e0abc00d801720da17ca00bc00714ae00040838c47002e06ec96d401ba026381200ac01b0002041c00a806b187e057a00dc0070189005600394e1053a288452b81cf12aa006c0008107004a06ec60281e103da005410d4025800e538414e92db05e63a2a00dc0071442006c00280652586066496d8c691d1e255452b82d1025900860988a2b059e01f4048814b092a033a00fcda30bca372a00bc001020e311c9b48c4b027249949164013821a04ec87e4001802605ac000400b800e288452b89f7060a294a000c0070006004c1798001003606644aa8017036a1b0c76c82b514ee28a40058a14802f000c000801b0332005c17986c31db1005e003895505fa1b0c50b8a2b14f2002e16b80c880030004009818d019a00441798003001635bc76c936b06263674013400b800e4b6c5818aef15863c12000c00700022884513895505e6000c4f886c3140e189487b82a71446069c5148d6f1db2047c2bd8e551456148c28f80770826181a000c00b142635d40098003002e001c16b8a5712aa27f43fb8a63054e04a43a187110001005e0038a570c2a0b5c4aa845102ca195c4fe810f054e02842dc810314f2475c63b80768017001c4aa8003039e002c00b81a7000e007c16b92fd0dd214fc52c401f800e283200bc007002e2ba41828b50802f001c2008a528017073c0058359002d002e0e7800302ca1964553802503520034259800b0e561cd479086f1192e429c97e8af0802f001c4aa82f300061a8c30a81cf141e0b5c11a877d0aaa299c01c8e228027000c0098021053a005c0c6817f003e3a6c1898027024e35849b58da2804f0634031857b14c9007e0038021002e05fc0c6801329c2078c0f482072126165a00bc007053a00840098955003e28840169247004e005c51181f7082a071401a85e72355005e0038aaf144225540b280171b0a351408b8111023e39840198413216609144ec4033826e1ed2013c007003e28840098021053a00b492381e30af60d742f6820703d2034c0b281a9002e1964013402d9452001c51089550fba289c4f886251d3615ec1ae8a2b144604c401283671ac24f5c6fd8e8303523ac425b8660803f001c4aa8013005a185401985b9003e0a4c16e872323f2020200fc007002600b401985b90c2a255401d80bb13aa073c182862505d62a9c10090fb03d2007c05289908077279400385b90c2a25540e78aa70e4608d416f803b127e0524545403b839e16e431282eb21f60c2409684bb097a1ba437586e707fa1ce438886a50dae3c8421e843900a2443c19883270c02181420c85d10bc6149c7be81eb032d00ce30a81e313ce001c4aa85bd05ba47e40708722805b001c4aa801314ae073c10d402783063ce480c402580722a9c6aa81a903050086003801b002600140cc86c30bfa2b1c4aa81e7003e1a5c5148a0705b2139200fc00712aa276409a89e48027001c001829d002603d40028065031a2554361801f24de008406489e480430a4c6128696803f001c4aa8a21140e)) (q (ReplayFast.packedGroup 5 0x1c0178005029e46841cb8feb0eee01041c3401182f2000400a8011002e00e409292c322f5005e00a80111db60244004829d040e3a2a008c01300120a740bc800100ca4af40808011024a1ddc7db8091040d0056000801500ca2eec14581250bb50056009801702f245ec01882cd0029005e00092c30eee049437e40158b96002414e800d03fe070c0188fbf194a27644ea89d70c4a4aaa009cff50019004695e81010eee04fa007cc61041e0b3c3618eda8013001c00681ff0002002401782ae801300340ff800f001203e4157400f80020574751801302f2005436182f3001a07fc8bd800f0021004e00681ff00d60f32008c00102ba3a8c00893df012e3d1a008c0df03160772007c179002a1b0c17985c7001a07fc05790070c064f7c8bd927925ed00262e38009001a07fca029069026603ac06090071f5a4f7c11881190051002600381790006001403292c301ea1b0c007803922f6144c3369069026602bc061840b0012140403f400f801a07fc000859b029e14340a39453218d0036003800d001e0bac0018001002205e40028125024601a40098015040e27a403d893905ba007200ac04b21320a2c1614013800e00040088005024617f4001800d001e0bac092806902f2057477293550f1e1bc40098307039e071c53b8937095e427c97381948027000c006800f05d600042bc847100220014091935513ce0b7c2af89368023001c006800f05d6000c0008179002205a405481c705be128c30a877d0efe2d7c095824d142d00460bc800d05e6003c1758625000600040088013002a005c0488ee526aa1e240228a150dae070c07982a70429005e00382eb024a01a41798a7f142e16e416b82a7024a05e41758625002e4f1415c8a67024239540a7811f25ee01ac7ed9013072e42341c340178cee01e45264015800e000496180f50b360da401c834122f6016c1b590348027001c17580c5126e4d5449c81250da2038a008c00d05e6003c1758003000204ac00894b512721adc72a820d28b90046003800d001e0bac000812b0c4a000c0088a5b142e293430a82d7094216ec03c86970cee0822008c179001a003c1758003002219442db85bb0efa06140e78a48802302440008123001a003c17580030af2042c3a781e501ae066c2cb400f801a000c0008579002224a400992eb05e6003c00a8123025628ac08580d7143d00560038049024a1abc1a08ec08027001c51086250af200140928123145628a402481710b720b8c1588683082e01f2008c0071442128c0088005024a048c5158a2900920234171909925d100460038a21094605e430a8625029e4bac50382f305b6) (ReplayFast.packedGroup 3 0x302f2002414e800518c2083c16786c3000201ac0798f2726e6329c0c78dff28ba24a2000c007000a083c63082cf0d86002414e8179000205740a7800b001a3a2ca70800f024a04ac06594170da20372007c005041e318416786c300120a747458179001600347e680c30182176c1038091001d003663f949f1c3d002e002800d03fe40c41574005800e05e400681ff00020574009801105c61b0c0028e79059e00bc09280fb0016024400a8017038206b40bd802301624e040e84017800e0b3c07d8001000a0494017814f05220b3473c8287027e0754a1381fd0352030c27a9380802b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27451 : (runProg 6 (evenMask 217) (s27451,get4 s27451 0) p27451).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4157 := (m.poolC true [19, 44] [2] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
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
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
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
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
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
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6637 := (m.poolC false [34, 43] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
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
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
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
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h44 h63 h64 h76 h84 h89 h90 h91 h94 h96 h102 h108 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s27451 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4168 u20 20) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z885 u20 20) u26 26),(R (R (R Z5097 u20 20) u84 84) u91 91),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z2055,(R Z5820 u120 120),Z2055,Z2055⟩,⟨(R u57 Z2945 57),Z7437,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4639 u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5180 u20 20) u84 84) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2334,Z6853,Z2334,Z2334⟩,⟨Z3357,(R (R Z7656 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4856 u76 76) u102 102) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1614,(R (R Z5437 u91 91) u96 96),Z1614,Z1614⟩,⟨(R Z2505 u108 108),Z6980,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3656,(R (R Z7844 u44 44) u108 108),Z3656,Z3656⟩⟩,⟨⟨Z683,Z4977,Z683,Z683⟩,⟨Z1825,(R (R Z5614 u96 96) u120 120),Z1825,Z1825⟩,⟨Z2671,Z7165,Z2671,Z2671⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4326 u91 91) u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R (R Z5117 u20 20) u84 84) u96 96),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u121 Z2115 121),Z6357,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7458,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4746 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5235 u96 96),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u62 Z2365 62),(R (R Z6880 u44 44) u108 108),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3427,(R (R (R Z7737 u28 28) u44 44) u108 108),Z3427,Z3427⟩⟩,⟨⟨Z493,(R (R Z4895 u76 76) u120 120),Z493,Z493⟩,⟨Z1706,(R Z5465 u91 91),Z1706,Z1706⟩,⟨Z2572,Z7020,Z2572,Z2572⟩,Z3735⟩,⟨⟨(R u7 Z714 7),(R Z4999 u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1865 u108 108),(R Z5677 u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u117 Z2746 117),Z7239,(R u117 Z2746 117),(R u117 Z2746 117)⟩,(R (R (R Z3979 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4439 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1079,(R (R Z5136 u20 20) u84 84),Z1079,Z1079⟩,⟨Z2169,Z6741,Z2169,Z2169⟩,⟨Z3106,Z7486,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1461,(R Z5259 u102 102),Z1461,Z1461⟩,⟨(R u63 Z2415 63),Z6916,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3501,(R (R Z7772 u44 44) u108 108),Z3501,Z3501⟩⟩,⟨⟨Z557,Z4923,Z557,Z557⟩,⟨(R Z1759 u102 102),(R Z5516 u96 96),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2610 u122 122),Z7055,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3783⟩,⟨⟨Z754,Z5029,Z754,Z754⟩,⟨Z1945,(R Z5718 u102 102),Z1945,Z1945⟩,⟨(R u62 Z2790 62),(R (R Z7274 u44 44) u108 108),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z4050 u20 20) u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z4542 u102 102) u120 120),Z141,Z141⟩,⟨(R Z1123 u94 94),(R (R Z5157 u20 20) u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2234,(R (R Z6802 u44 44) u108 108),Z2234,Z2234⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7562 u44 44) u108 108),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4832 u76 76) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u62 Z1520 62),(R Z5310 u120 120),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2454,Z6945,Z2454,Z2454⟩,⟨Z3595,Z7798,Z3595,Z3595⟩⟩,⟨⟨Z646,(R Z4956 u91 91),Z646,Z646⟩,⟨Z1794,(R (R Z5587 u96 96) u102 102),Z1794,Z1794⟩,⟨Z2647,(R (R Z7124 u44 44) u108 108),Z2647,Z2647⟩,Z3854⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R (R Z5064 u20 20) u84 84),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u71 Z2012 71),(R Z5745 u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2882,(R Z7357 u28 28),Z2882,Z2882⟩,(R (R Z4144 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4178 u20 20) u84 84) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u90 Z899 90),(R (R Z5103 u20 20) u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z2078 u102 102),Z5855,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u121 Z2955 121),Z7442,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z247,Z4686,Z247,Z247⟩,⟨(R u71 Z1174 71),(R (R (R Z5190 u20 20) u84 84) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2344 u125 125),(R (R Z6859 u44 44) u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3378,Z7699,Z3378,Z3378⟩⟩,⟨⟨Z453,(R Z4869 u76 76),Z453,Z453⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5444 u91 91),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u57 Z2515 57),Z6987,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3677,(R (R Z7851 u44 44) u108 108),Z3677,Z3677⟩⟩,⟨⟨Z691,(R Z4982 u96 96),Z691,Z691⟩,⟨Z1834,(R Z5633 u96 96),Z1834,Z1834⟩,⟨Z2678,Z7173,Z2678,Z2678⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4343 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1047 u53 53),(R (R (R Z5121 u20 20) u84 84) u96 96),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u121 Z2123 121),(R (R (R Z6553 u28 28) u44 44) u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3033 57),(R (R Z7464 u44 44) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R (R Z4753 u20 20) u76 76) u84 84) u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u90 Z1328 90),(R Z5240 u96 96),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u126 Z2380 126),Z6893,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3446,(R Z7741 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z512,(R (R (R Z4908 u20 20) u84 84) u96 96),Z512,Z512⟩,⟨Z1723,(R Z5488 u91 91),Z1723,Z1723⟩,⟨Z2584,Z7024,Z2584,Z2584⟩,Z3756⟩,⟨⟨(R u7 Z723 7),(R Z5005 u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1870 u108 108),Z5687,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u117 Z2761 117),(R Z7248 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩,(R (R Z3991 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4459 u96 96) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1098,(R (R (R Z5141 u20 20) u84 84) u102 102),Z1098,Z1098⟩,⟨(R (R Z2185 u108 108) u122 122),Z6746,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R (R Z3120 u108 108) u122 122),(R (R Z7508 u44 44) u108 108),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4781 u76 76) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1473 u61 61),(R (R Z5265 u102 102) u120 120),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2429,Z6923,Z2429,Z2429⟩,⟨Z3528,(R (R Z7778 u44 44) u108 108),Z3528,Z3528⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4927,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R Z1763 u102 102),(R Z5534 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2619,Z7070,Z2619,Z2619⟩,Z3823⟩,⟨⟨Z771,Z5036,Z771,Z771⟩,⟨Z1977,(R Z5725 u102 102),Z1977,Z1977⟩,⟨(R u126 Z2816 126),(R (R Z7288 u44 44) u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4123 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4579 u120 120),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1128 u94 94),(R (R (R Z5162 u20 20) u84 84) u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2239 u108 108),Z6830,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R Z7601 u44 44) u108 108),(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4838 u76 76) u102 102),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1559,(R Z5421 u91 91),Z1559,Z1559⟩,⟨(R Z2478 u64 64),Z6959,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3615,Z7810,Z3615,Z3615⟩⟩,⟨⟨Z652,(R Z4961 u91 91),Z652,Z652⟩,⟨Z1805,(R Z5592 u96 96),Z1805,Z1805⟩,⟨Z2656,(R (R (R Z7133 u28 28) u44 44) u108 108),Z2656,Z2656⟩,Z3861⟩,⟨⟨Z811,(R (R Z5068 u20 20) u84 84),Z811,Z811⟩,⟨(R u71 Z2019 71),Z5761,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2890,Z7367,Z2890,Z2890⟩,(R (R Z4150 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4183 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u90 Z910 90),(R (R Z5107 u20 20) u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R (R Z2082 u102 102) u120 120),Z6057,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7446 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z285,(R Z4737 u76 76),Z285,Z285⟩,⟨Z1191,(R (R Z5211 u91 91) u102 102),Z1191,Z1191⟩,⟨Z2348,Z6867,Z2348,Z2348⟩,⟨Z3386,(R (R Z7708 u44 44) u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u90 Z472 90),(R Z4877 u76 76),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u65 Z1692 65),(R Z5452 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2542 121),(R Z6999 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3708⟩,⟨⟨(R Z701 u94 94),(R Z4986 u96 96),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1847,(R Z5653 u102 102),Z1847,Z1847⟩,⟨Z2695,Z7193,Z2695,Z2695⟩,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4379 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u117 Z1056 117),(R (R (R Z5127 u20 20) u84 84) u102 102),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2131,Z6716,Z2131,Z2131⟩,⟨(R u121 Z3058 121),(R (R Z7470 u44 44) u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R (R Z4757 u20 20) u76 76) u84 84) u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1352,(R Z5245 u96 96),Z1352,Z1352⟩,⟨(R u126 Z2393 126),Z6901,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3456,(R Z7749 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z532,(R (R Z4912 u20 20) u84 84),Z532,Z532⟩,⟨Z1732,(R (R Z5506 u91 91) u120 120),Z1732,Z1732⟩,⟨Z2590,Z7035,Z2590,Z2590⟩,Z3762⟩,⟨⟨(R u71 Z739 71),(R Z5010 u102 102),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1919 u102 102),(R Z5699 u120 120),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R u117 Z2769 117) u125 125),(R (R Z7261 u44 44) u108 108),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,(R (R Z4006 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4519 u102 102),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1103,(R (R (R Z5146 u20 20) u84 84) u102 102),Z1103,Z1103⟩,⟨Z2189,(R (R Z6760 u44 44) u108 108),Z2189,Z2189⟩,⟨(R u62 Z3192 62),Z7520,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4813 u76 76) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5271,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2438,Z6929,Z2438,Z2438⟩,⟨Z3545,Z7785,Z3545,Z3545⟩⟩,⟨⟨Z626,Z4931,Z626,Z626⟩,⟨Z1770,Z5542,Z1770,Z1770⟩,⟨Z2632,Z7076,Z2632,Z2632⟩,Z3827⟩,⟨⟨Z778,Z5042,Z778,Z778⟩,⟨(R u7 Z1990 7),(R Z5732 u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 Z2834 63),Z7295,(R u63 Z2834 63),(R u63 Z2834 63)⟩,(R (R (R Z4132 u20 20) u84 84) u91 91)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4595,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1141 7),(R (R Z5167 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2299,(R Z6839 u28 28),Z2299,Z2299⟩,⟨Z3333,(R (R Z7614 u44 44) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u1 Z389 1),(R Z4842 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5426 u91 91),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2488,Z6969,Z2488,Z2488⟩,⟨Z3619,(R (R Z7819 u44 44) u108 108),Z3619,Z3619⟩⟩,⟨⟨Z663,(R Z4968 u102 102),Z663,Z663⟩,⟨Z1815,(R (R Z5598 u96 96) u102 102),Z1815,Z1815⟩,⟨Z2662,Z7142,Z2662,Z2662⟩,Z3866⟩,⟨⟨(R u65 Z840 65),(R (R (R (R Z5089 u20 20) u84 84) u91 91) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2030,(R Z5793 u120 120),Z2030,Z2030⟩,⟨(R Z2900 u64 64),Z7390,(R Z2900 u64 64),(R Z2900 u64 64)⟩,(R (R Z4157 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4227,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z941 u20 20),(R (R (R Z5112 u20 20) u84 84) u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u57 Z2093 57),Z6305,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7451 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4741 u76 76),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1205 u20 20),(R Z5215 u91 91),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u62 Z2358 62),(R (R Z6874 u44 44) u108 108),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3415,(R (R Z7727 u44 44) u108 108),Z3415,Z3415⟩⟩,⟨⟨Z484,(R Z4884 u76 76),Z484,Z484⟩,⟨(R u65 Z1700 65),(R (R Z5458 u91 91) u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7006,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3716⟩,⟨⟨Z705,Z4992,Z705,Z705⟩,⟨Z1856,Z5666,Z1856,Z1856⟩,⟨(R (R Z2714 u84 84) u120 120),Z7200,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R Z3963 u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4399,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u117 Z1067 117),(R (R Z5131 u20 20) u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2159 u44 44),(R (R Z6727 u44 44) u108 108),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7482,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1364 u28 28),Z5251,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u63 Z2407 63),Z6911,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3471,(R Z7761 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R (R Z4916 u20 20) u84 84),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨Z1746,(R Z5512 u96 96),Z1746,Z1746⟩,⟨Z2602,Z7047,Z2602,Z2602⟩,Z3776⟩,⟨⟨(R u71 Z746 71),(R Z5018 u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1936,(R Z5710 u102 102),Z1936,Z1936⟩,⟨(R u62 Z2783 62),Z7267,(R u62 Z2783 62),(R u62 Z2783 62)⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4525 u102 102),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1109,(R (R Z5151 u20 20) u84 84),Z1109,Z1109⟩,⟨Z2226,Z6788,Z2226,Z2226⟩,⟨(R u126 Z3202 126),(R (R Z7548 u44 44) u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4826 u76 76) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u62 Z1509 62),Z5292,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2450 u127 127),Z6937,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3579,(R (R Z7792 u44 44) u108 108),Z3579,Z3579⟩⟩,⟨⟨Z632,(R Z4952 u91 91),Z632,Z632⟩,⟨Z1788,(R Z5556 u120 120),Z1788,Z1788⟩,⟨Z2642,Z7112,Z2642,Z2642⟩,Z3832⟩,⟨⟨Z788,(R (R (R Z5060 u20 20) u84 84) u96 96),Z788,Z788⟩,⟨(R u7 Z1996 7),(R Z5738 u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u117 Z2864 117),Z7338,(R u117 Z2864 117),(R u117 Z2864 117)⟩,(R (R (R Z4138 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4614,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z5173 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2319 u61 61),(R (R (R Z6844 u28 28) u44 44) u108 108),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3341,Z7634,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4849 u76 76) u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R Z5433 u91 91) u96 96),(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,⟨Z2500,Z6975,Z2500,Z2500⟩,⟨Z3644,(R (R Z7827 u44 44) u108 108),Z3644,Z3644⟩⟩,⟨⟨Z678,Z4972,Z678,Z678⟩,⟨Z1819,(R (R (R Z5605 u96 96) u102 102) u120 120),Z1819,Z1819⟩,⟨Z2666,Z7153,Z2666,Z2666⟩,Z3875⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5093 u20 20) u84 84) u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2044,(R Z5799 u120 120),Z2044,Z2044⟩,⟨(R u57 Z2937 57),Z7412,(R u57 Z2937 57),(R u57 Z2937 57)⟩,(R (R Z4162 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4170 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z887 u20 20),(R (R (R (R Z5099 u20 20) u84 84) u91 91) u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2061,Z5821,Z2061,Z2061⟩,⟨(R u57 Z2946 57),Z7439,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4642,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z5181 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2336,Z6856,Z2336,Z2336⟩,⟨Z3372,(R Z7688 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z431 65),(R Z4862 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1620,(R (R Z5438 u91 91) u96 96),Z1620,Z1620⟩,⟨(R Z2506 u108 108),Z6981,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3671,(R (R Z7845 u44 44) u108 108),Z3671,Z3671⟩⟩,⟨⟨Z685,(R Z4979 u96 96),Z685,Z685⟩,⟨Z1828,(R Z5625 u96 96),Z1828,Z1828⟩,⟨Z2672,(R (R Z7167 u44 44) u108 108),Z2672,Z2672⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4327 u91 91) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z969 u91 91),(R (R (R Z5118 u20 20) u84 84) u96 96),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u121 Z2117 121),(R Z6493 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7459,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z307 7),(R (R Z4748 u76 76) u120 120),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R Z5236 u96 96) u102 102),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R u62 Z2367 62),Z6882,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3428,(R Z7738 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z496,(R (R Z4904 u20 20) u84 84),Z496,Z496⟩,⟨Z1712,(R Z5474 u91 91),Z1712,Z1712⟩,⟨Z2576,Z7021,Z2576,Z2576⟩,Z3737⟩,⟨⟨(R u7 Z716 7),(R Z5002 u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1866 u108 108),Z5680,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u117 Z2749 117),(R (R Z7244 u44 44) u108 108),(R u117 Z2749 117),(R u117 Z2749 117)⟩,(R (R (R Z3980 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4443 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1082,(R (R (R Z5138 u20 20) u84 84) u102 102),Z1082,Z1082⟩,⟨Z2171,Z6742,Z2171,Z2171⟩,⟨Z3115,Z7487,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4771 u76 76) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1469 u61 61),(R Z5260 u102 102),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u63 Z2418 63),Z6917,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3505,Z7773,Z3505,Z3505⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4924 u96 96),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1760 u102 102),(R Z5519 u96 96),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2611 u122 122),Z7056,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3784⟩,⟨⟨Z758,Z5031,Z758,Z758⟩,⟨Z1948,(R Z5719 u102 102),Z1948,Z1948⟩,⟨(R u62 Z2792 62),Z7278,(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R Z4051 u20 20) u84 84)⟩⟩,⟨⟨⟨Z156,Z4554,Z156,Z156⟩,⟨(R Z1124 u94 94),(R (R Z5158 u20 20) u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2236 u108 108),(R Z6808 u28 28),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7588 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4833 u76 76) u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1553,(R (R Z5418 u91 91) u96 96),Z1553,Z1553⟩,⟨Z2463,Z6950,Z2463,Z2463⟩,⟨Z3596,(R (R Z7799 u44 44) u108 108),Z3596,Z3596⟩⟩,⟨⟨Z647,(R Z4958 u91 91),Z647,Z647⟩,⟨Z1796,(R Z5588 u96 96),Z1796,Z1796⟩,⟨Z2649,Z7125,Z2649,Z2649⟩,Z3858⟩,⟨⟨(R Z808 u96 96),(R (R Z5065 u20 20) u84 84),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u71 Z2013 71),(R (R Z5750 u102 102) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2884,(R (R (R Z7358 u28 28) u44 44) u108 108),Z2884,Z2884⟩,(R (R (R Z4145 u20 20) u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4179 u20 20) u84 84) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u90 Z907 90),(R (R (R Z5104 u20 20) u84 84) u102 102),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R (R Z2079 u102 102) u120 120),(R Z5860 u120 120),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R u121 Z2956 121),Z7443,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z267,(R Z4722 u120 120),Z267,Z267⟩,⟨(R u71 Z1175 71),(R Z5208 u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2345 u125 125),Z6861,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3382,(R (R Z7701 u44 44) u108 108),Z3382,Z3382⟩⟩,⟨⟨(R Z461 u26 26),(R Z4870 u76 76),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5448 u91 91),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u121 Z2535 121),(R (R Z6988 u44 44) u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3689⟩,⟨⟨Z693,(R Z4983 u96 96),Z693,Z693⟩,⟨Z1837,(R (R Z5635 u96 96) u120 120),Z1837,Z1837⟩,⟨Z2680,Z7179,Z2680,Z2680⟩,Z3884⟩⟩,⟨⟨⟨Z35,(R Z4362 u91 91),Z35,Z35⟩,⟨Z1051,(R (R (R Z5122 u20 20) u84 84) u96 96),Z1051,Z1051⟩,⟨(R u121 Z2125 121),(R (R Z6637 u44 44) u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3034 57),Z7465,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4754 u20 20) u76 76) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R Z5241 u96 96),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨(R u126 Z2384 126),Z6895,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3451,(R Z7743 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z514,(R (R Z4909 u20 20) u84 84),Z514,Z514⟩,⟨Z1724,(R (R Z5491 u91 91) u120 120),Z1724,Z1724⟩,⟨Z2585,Z7025,Z2585,Z2585⟩,Z3758⟩,⟨⟨(R u7 Z725 7),(R Z5006 u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1871,Z5693,Z1871,Z1871⟩,⟨(R u117 Z2764 117),(R Z7249 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩,(R (R Z3992 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4462 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1100,(R (R (R Z5142 u20 20) u84 84) u102 102),Z1100,Z1100⟩,⟨(R (R Z2186 u108 108) u122 122),Z6753,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R (R Z3121 u108 108) u122 122),Z7510,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4799 u76 76) u91 91),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1487,(R Z5266 u102 102),Z1487,Z1487⟩,⟨Z2431,Z6926,Z2431,Z2431⟩,⟨Z3531,Z7779,Z3531,Z3531⟩⟩,⟨⟨Z599,Z4928,Z599,Z599⟩,⟨(R Z1764 u102 102),(R Z5535 u102 102),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2620,Z7071,Z2620,Z2620⟩,Z3824⟩,⟨⟨Z772,Z5037,Z772,Z772⟩,⟨(R u7 Z1984 7),(R Z5727 u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2825,(R (R Z7289 u44 44) u108 108),Z2825,Z2825⟩,(R (R Z4124 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4582,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1129,(R (R Z5163 u20 20) u84 84),Z1129,Z1129⟩,⟨(R Z2240 u108 108),(R (R Z6835 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3318,Z7603,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z368 71),(R Z4839 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u63 Z1560 63),(R Z5422 u91 91),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6964,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3616,(R (R Z7812 u44 44) u108 108),Z3616,Z3616⟩⟩,⟨⟨Z653,(R (R Z4963 u91 91) u120 120),Z653,Z653⟩,⟨Z1808,(R Z5593 u96 96),Z1808,Z1808⟩,⟨Z2659,(R Z7135 u28 28),Z2659,Z2659⟩,Z3862⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5070 u20 20) u84 84) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2021 71),(R Z5776 u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2891,Z7368,Z2891,Z2891⟩,(R (R Z4151 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4184 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z913 u84 84),(R (R Z5108 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2083,Z6145,Z2083,Z2083⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7448 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z287,(R (R Z4738 u76 76) u96 96),Z287,Z287⟩,⟨Z1197,(R Z5212 u91 91),Z1197,Z1197⟩,⟨(R u62 Z2351 62),Z6868,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3388,(R (R Z7714 u44 44) u108 108),Z3388,Z3388⟩⟩,⟨⟨Z473,(R Z4878 u76 76),Z473,Z473⟩,⟨(R u65 Z1694 65),(R (R Z5454 u91 91) u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7002,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3710⟩,⟨⟨(R Z702 u94 94),(R (R Z4988 u96 96) u120 120),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1848,(R Z5656 u102 102),Z1848,Z1848⟩,⟨Z2700,Z7195,Z2700,Z2700⟩,(R Z3923 u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4386,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u117 Z1058 117),(R (R Z5128 u20 20) u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2136,Z6723,Z2136,Z2136⟩,⟨(R (R Z3069 u91 91) u127 127),Z7472,(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4758 u20 20) u76 76) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1358,(R Z5247 u102 102),Z1358,Z1358⟩,⟨Z2401,Z6905,Z2401,Z2401⟩,⟨Z3458,(R (R (R Z7750 u28 28) u44 44) u108 108),Z3458,Z3458⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z4913 u20 20) u84 84),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1734,(R Z5509 u96 96),Z1734,Z1734⟩,⟨Z2596,Z7036,Z2596,Z2596⟩,Z3763⟩,⟨⟨(R u71 Z740 71),Z5013,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1925,Z5700,Z1925,Z1925⟩,⟨(R (R u117 Z2770 117) u125 125),Z7262,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,(R Z4010 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4521 u102 102),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1105,(R (R Z5148 u20 20) u84 84),Z1105,Z1105⟩,⟨Z2207,Z6762,Z2207,Z2207⟩,⟨(R u62 Z3193 62),(R Z7529 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4814 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z5278,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨Z2440,Z6931,Z2440,Z2440⟩,⟨Z3572,(R (R Z7787 u44 44) u108 108),Z3572,Z3572⟩⟩,⟨⟨Z628,Z4932,Z628,Z628⟩,⟨Z1771,Z5543,Z1771,Z1771⟩,⟨Z2633,Z7077,Z2633,Z2633⟩,Z3828⟩,⟨⟨Z779,(R Z5054 u120 120),Z779,Z779⟩,⟨(R u7 Z1992 7),(R Z5733 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 Z2843 63),Z7298,(R u63 Z2843 63),(R u63 Z2843 63)⟩,(R (R Z4134 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4599,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1146 7),(R (R (R Z5169 u20 20) u84 84) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2310,(R Z6840 u28 28),Z2310,Z2310⟩,⟨Z3335,(R (R Z7623 u44 44) u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u1 Z392 1),(R Z4843 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),(R Z5429 u91 91),(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,⟨Z2489,Z6970,Z2489,Z2489⟩,⟨Z3620,(R (R Z7823 u44 44) u108 108),Z3620,Z3620⟩⟩,⟨⟨Z673,Z4969,Z673,Z673⟩,⟨Z1816,(R (R Z5600 u96 96) u102 102),Z1816,Z1816⟩,⟨Z2663,Z7146,Z2663,Z2663⟩,Z3868⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5090 u20 20) u84 84) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2036,Z5794,Z2036,Z2036⟩,⟨(R Z2902 u64 64),Z7391,(R Z2902 u64 64),(R Z2902 u64 64)⟩,(R (R Z4159 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4315 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z5113 u20 20) u84 84),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u57 Z2095 57),Z6325,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3020 57),Z7453,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4742 u76 76),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5222 u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u62 Z2360 62),Z6876,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3422,(R (R Z7728 u44 44) u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4886 u76 76) u120 120),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u65 Z1701 65),(R (R Z5459 u91 91) u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7016,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3719⟩,⟨⟨(R u7 Z707 7),Z4995,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1857,(R Z5669 u120 120),Z1857,Z1857⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z7211 u44 44) u108 108),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3967⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4411 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1070,(R (R Z5132 u20 20) u84 84),Z1070,Z1070⟩,⟨Z2161,Z6735,Z2161,Z2161⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z7483 u44 44) u108 108),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1366 u28 28),Z5252,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u63 Z2409 63),Z6912,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3489,(R (R (R Z7763 u28 28) u44 44) u108 108),Z3489,Z3489⟩⟩,⟨⟨Z547,(R (R (R Z4918 u20 20) u84 84) u120 120),Z547,Z547⟩,⟨Z1752,(R Z5513 u96 96),Z1752,Z1752⟩,⟨Z2605,Z7048,Z2605,Z2605⟩,Z3778⟩,⟨⟨(R u71 Z748 71),Z5021,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1937,(R Z5711 u102 102),Z1937,Z1937⟩,⟨(R u62 Z2786 62),(R (R Z7268 u44 44) u108 108),(R u62 Z2786 62),(R u62 Z2786 62)⟩,(R (R Z4039 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4527 u102 102),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1112,(R (R Z5152 u20 20) u84 84),Z1112,Z1112⟩,⟨Z2228,(R (R Z6789 u44 44) u108 108),Z2228,Z2228⟩,⟨(R u126 Z3207 126),Z7550,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4829 u76 76) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u62 Z1510 62),(R Z5295 u120 120),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2451 u127 127),Z6940,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3589,(R (R Z7793 u44 44) u108 108),Z3589,Z3589⟩⟩,⟨⟨Z635,(R (R Z4953 u91 91) u96 96),Z635,Z635⟩,⟨Z1791,Z5559,Z1791,Z1791⟩,⟨Z2643,(R (R Z7114 u44 44) u108 108),Z2643,Z2643⟩,Z3833⟩,⟨⟨Z799,(R (R Z5061 u20 20) u84 84),Z799,Z799⟩,⟨(R u7 Z1997 7),(R (R Z5740 u102 102) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z7339 u44 44) u108 108),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R (R (R Z4139 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4623,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5175 u20 20) u84 84) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2320 u61 61),(R Z6846 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3351,(R (R Z7639 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4851 u76 76) u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5434 u91 91) u96 96),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R Z2501 u108 108),Z6976,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3645,(R (R Z7828 u44 44) u108 108),Z3645,Z3645⟩⟩,⟨⟨Z679,Z4973,Z679,Z679⟩,⟨Z1821,(R (R Z5606 u96 96) u102 102),Z1821,Z1821⟩,⟨Z2667,(R (R Z7154 u44 44) u108 108),Z2667,Z2667⟩,Z3876⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5094 u20 20) u84 84) u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2047,Z5800,Z2047,Z2047⟩,⟨(R u57 Z2939 57),(R Z7413 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4163 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4171 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u90 Z895 90),(R (R (R Z5100 u20 20) u84 84) u91 91),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z2074,(R Z5840 u120 120),Z2074,Z2074⟩,⟨(R u57 Z2947 57),(R (R Z7440 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4651,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5184 u20 20) u84 84) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2339,Z6857,Z2339,Z2339⟩,⟨Z3373,(R (R (R Z7693 u28 28) u44 44) u108 108),Z3373,Z3373⟩⟩,⟨⟨(R Z436 u89 89),(R (R Z4865 u76 76) u120 120),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5441 u91 91) u96 96),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2507,Z6983,Z2507,Z2507⟩,⟨Z3672,(R (R Z7849 u44 44) u108 108),Z3672,Z3672⟩⟩,⟨⟨Z687,(R (R Z4980 u96 96) u102 102),Z687,Z687⟩,⟨Z1830,(R Z5627 u96 96),Z1830,Z1830⟩,⟨Z2674,(R (R Z7168 u44 44) u108 108),Z2674,Z2674⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4330 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R (R (R Z5119 u20 20) u84 84) u96 96),Z1023,Z1023⟩,⟨(R u121 Z2119 121),Z6497,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7460,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4749 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R Z5237 u96 96),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R u62 Z2368 62),Z6889,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3434,(R Z7739 u28 28),Z3434,Z3434⟩⟩,⟨⟨Z499,(R (R (R Z4906 u20 20) u84 84) u91 91),Z499,Z499⟩,⟨Z1715,(R (R Z5478 u91 91) u120 120),Z1715,Z1715⟩,⟨Z2581,Z7022,Z2581,Z2581⟩,Z3738⟩,⟨⟨(R u7 Z719 7),(R Z5003 u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1868 u108 108),Z5682,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u117 Z2755 117),Z7245,(R u117 Z2755 117),(R u117 Z2755 117)⟩,(R Z3983 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4447 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1087,(R (R (R Z5139 u20 20) u84 84) u102 102),Z1087,Z1087⟩,⟨Z2180,Z6743,Z2180,Z2180⟩,⟨(R (R Z3118 u108 108) u122 122),Z7488,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4777 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1470 u61 61),(R Z5261 u102 102),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u63 Z2420 63),Z6919,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3519,Z7774,Z3519,Z3519⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4925,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R Z1761 u102 102),(R Z5532 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2612 u122 122),Z7059,(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3787⟩,⟨⟨Z761,(R Z5033 u120 120),Z761,Z761⟩,⟨Z1949,(R (R Z5722 u102 102) u120 120),Z1949,Z1949⟩,⟨(R u126 (R u117 Z2803 117) 126),(R (R Z7283 u44 44) u108 108),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,(R (R Z4052 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4555,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1126 u94 94),(R (R Z5159 u20 20) u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2237 u108 108),(R (R Z6814 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R (R Z7593 u28 28) u44 44) u108 108),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4835 u76 76) u96 96) u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1554,(R Z5419 u91 91),Z1554,Z1554⟩,⟨(R (R Z2475 u44 44) u64 64),(R (R Z6955 u44 44) u108 108),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3613,Z7801,Z3613,Z3613⟩⟩,⟨⟨Z650,(R Z4959 u91 91),Z650,Z650⟩,⟨Z1797,(R Z5590 u96 96),Z1797,Z1797⟩,⟨Z2651,Z7126,Z2651,Z2651⟩,Z3859⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R (R Z5066 u20 20) u84 84),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u71 Z2016 71),Z5755,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2885,(R Z7360 u28 28),Z2885,Z2885⟩,(R (R (R Z4146 u20 20) u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4180 u20 20) u84 84) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 Z908 90),(R (R Z5105 u20 20) u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z5866 u120 120),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u121 Z2961 121),(R Z7444 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z268,(R (R (R Z4733 u20 20) u76 76) u84 84),Z268,Z268⟩,⟨Z1177,(R (R Z5209 u91 91) u96 96),Z1177,Z1177⟩,⟨(R Z2346 u125 125),Z6864,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3384,Z7702,Z3384,Z3384⟩⟩,⟨⟨Z462,(R Z4874 u76 76),Z462,Z462⟩,⟨(R u1 Z1663 1),(R Z5449 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6990,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3691⟩,⟨⟨Z696,(R Z4984 u96 96),Z696,Z696⟩,⟨(R Z1839 u44 44),(R Z5636 u96 96),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2683,Z7191,Z2683,Z2683⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4371 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u117 Z1053 117),(R (R (R (R Z5124 u20 20) u84 84) u96 96) u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u121 Z2126 121),(R (R Z6673 u44 44) u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3046 121),Z7466,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R (R Z4755 u20 20) u76 76) u84 84) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R Z5242 u96 96),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨(R u126 Z2386 126),Z6896,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3452,(R (R (R Z7744 u28 28) u44 44) u108 108),Z3452,Z3452⟩⟩,⟨⟨Z515,(R (R (R Z4910 u20 20) u84 84) u102 102),Z515,Z515⟩,⟨Z1726,(R Z5494 u91 91),Z1726,Z1726⟩,⟨Z2586,Z7026,Z2586,Z2586⟩,Z3759⟩,⟨⟨(R u71 Z733 71),(R Z5007 u102 102),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u117 Z1911 117),(R Z5695 u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R u117 Z2766 117) u125 125),(R (R (R Z7253 u28 28) u44 44) u108 108),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,(R Z3996 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4471 u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1101,(R (R (R Z5143 u20 20) u84 84) u102 102),Z1101,Z1101⟩,⟨(R Z2187 u122 122),Z6757,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R Z3123 u108 108) u122 122),Z7513,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4800 u76 76) u91 91) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z5268,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨Z2432,Z6927,Z2432,Z2432⟩,⟨Z3533,Z7780,Z3533,Z3533⟩⟩,⟨⟨Z609,Z4929,Z609,Z609⟩,⟨Z1765,(R Z5537 u102 102),Z1765,Z1765⟩,⟨Z2623,Z7073,Z2623,Z2623⟩,Z3825⟩,⟨⟨Z774,(R Z5039 u120 120),Z774,Z774⟩,⟨(R u7 Z1986 7),(R (R Z5729 u102 102) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 Z2830 63),Z7291,(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R (R (R Z4130 u20 20) u84 84) u91 91)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4591,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1135 7),(R (R Z5165 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2241,Z6836,Z2241,Z2241⟩,⟨Z3319,Z7604,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z369 71),(R Z4840 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u63 Z1566 63),(R Z5424 u91 91),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2480 u44 44) u64 64),Z6965,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3617,(R (R Z7813 u44 44) u108 108),Z3617,Z3617⟩⟩,⟨⟨Z654,(R Z4966 u96 96),Z654,Z654⟩,⟨Z1813,(R (R Z5595 u96 96) u120 120),Z1813,Z1813⟩,⟨Z2660,Z7137,Z2660,Z2660⟩,Z3863⟩,⟨⟨(R u1 Z823 1),(R (R Z5071 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2022 71),Z5790,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2897,Z7383,Z2897,Z2897⟩,(R (R Z4154 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4199,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z938 u20 20),(R (R Z5109 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u57 Z2086 57),Z6209,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R (R Z7449 u28 28) u44 44) u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z290,(R Z4739 u76 76),Z290,Z290⟩,⟨Z1202,(R Z5213 u91 91),Z1202,Z1202⟩,⟨(R u62 Z2354 62),Z6869,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3390,Z7716,Z3390,Z3390⟩⟩,⟨⟨(R u90 Z476 90),(R Z4881 u76 76),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u65 Z1695 65),(R (R Z5456 u91 91) u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2547 121),Z7003,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3713⟩,⟨⟨(R Z703 u94 94),(R Z4989 u96 96),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1850,(R (R Z5660 u102 102) u120 120),Z1850,Z1850⟩,⟨Z2706,Z7197,Z2706,Z2706⟩,Z3939⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4387,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u117 Z1062 117),(R (R Z5129 u20 20) u84 84),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2145,Z6725,Z2145,Z2145⟩,⟨Z3071,(R (R Z7479 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4759 u20 20) u76 76) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1362 u28 28),Z5248,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2402,Z6908,Z2402,Z2402⟩,⟨Z3469,(R Z7752 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4914 u20 20) u84 84),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1740,(R (R Z5510 u96 96) u102 102),Z1740,Z1740⟩,⟨Z2598,Z7037,Z2598,Z2598⟩,Z3764⟩,⟨⟨(R u71 Z742 71),Z5014,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1928,(R Z5705 u120 120),Z1928,Z1928⟩,⟨(R (R u117 Z2771 117) u125 125),Z7265,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,(R Z4014 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4523 u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1106,(R (R Z5149 u20 20) u84 84),Z1106,Z1106⟩,⟨(R Z2212 u44 44),Z6782,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z7535 u44 44) u108 108),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4819 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1499 u89 89) u125 125),Z5279,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R Z2448 u127 127),Z6934,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3574,Z7788,Z3574,Z3574⟩⟩,⟨⟨Z629,(R Z4934 u120 120),Z629,Z629⟩,⟨Z1773,Z5552,Z1773,Z1773⟩,⟨Z2634,(R (R Z7078 u44 44) u108 108),Z2634,Z2634⟩,Z3829⟩,⟨⟨Z780,(R (R (R Z5058 u20 20) u84 84) u91 91),Z780,Z780⟩,⟨(R u7 Z1993 7),(R (R Z5735 u102 102) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2848 u53 53),(R (R Z7303 u44 44) u108 108),(R Z2848 u53 53),(R Z2848 u53 53)⟩,(R (R Z4135 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4610 u120 120),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1148 7),(R (R Z5170 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2316 u61 61),(R Z6841 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3337,(R (R Z7627 u44 44) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z401 1),(R Z4844 u76 76),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R Z5431 u91 91) u96 96),(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127)⟩,⟨Z2490,(R Z6972 u28 28),Z2490,Z2490⟩,⟨Z3632,Z7825,Z3632,Z3632⟩⟩,⟨⟨Z675,Z4970,Z675,Z675⟩,⟨Z1817,(R (R Z5601 u96 96) u102 102),Z1817,Z1817⟩,⟨Z2664,Z7147,Z2664,Z2664⟩,Z3873⟩,⟨⟨(R u65 Z847 65),(R (R (R (R Z5091 u20 20) u84 84) u91 91) u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2041,Z5796,Z2041,Z2041⟩,⟨(R Z2904 u64 64),(R (R Z7407 u44 44) u108 108),(R Z2904 u64 64),(R Z2904 u64 64)⟩,(R (R Z4160 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4319 u91 91) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5115 u20 20) u84 84) u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u57 Z2099 57),(R (R Z6333 u44 44) u108 108),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3021 57),Z7456,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4744 u76 76),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R Z5224 u102 102),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R u62 Z2362 62),(R (R Z6878 u44 44) u108 108),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3424,(R (R Z7729 u44 44) u108 108),Z3424,Z3424⟩⟩,⟨⟨(R u90 Z486 90),(R Z4887 u76 76),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u65 Z1703 65),(R (R (R Z5461 u91 91) u102 102) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,(R (R Z7018 u44 44) u108 108),Z2560,Z2560⟩,Z3722⟩,⟨⟨(R u7 Z710 7),Z4996,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1860,Z5672,Z1860,Z1860⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7217 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4427 u96 96) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1076,(R (R Z5133 u20 20) u84 84),Z1076,Z1076⟩,⟨(R Z2162 u44 44),Z6736,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3102,(R (R Z7484 u44 44) u108 108),Z3102,Z3102⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96),(R Z5255 u120 120),(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96),(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96)⟩,⟨(R u63 Z2411 63),(R (R Z6913 u44 44) u108 108),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3498,(R (R (R Z7764 u28 28) u44 44) u108 108),Z3498,Z3498⟩⟩,⟨⟨Z548,(R (R Z4919 u20 20) u84 84),Z548,Z548⟩,⟨Z1753,(R Z5514 u96 96),Z1753,Z1753⟩,⟨(R Z2607 u122 122),(R (R Z7049 u44 44) u108 108),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3780⟩,⟨⟨(R u71 Z749 71),Z5022,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1942,(R Z5712 u102 102),Z1942,Z1942⟩,⟨(R u62 Z2787 62),Z7270,(R u62 Z2787 62),(R u62 Z2787 62)⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4528 u102 102),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1115,(R (R (R Z5154 u20 20) u84 84) u120 120),Z1115,Z1115⟩,⟨Z2230,Z6790,Z2230,Z2230⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R (R Z7557 u44 44) u108 108),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4830 u76 76) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u62 Z1515 62),(R Z5300 u120 120),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2452 u127 127),(R (R Z6942 u44 44) u108 108),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3591,Z7794,Z3591,Z3591⟩⟩,⟨⟨Z641,(R Z4954 u91 91),Z641,Z641⟩,⟨Z1792,(R Z5563 u120 120),Z1792,Z1792⟩,⟨Z2645,Z7119,Z2645,Z2645⟩,Z3837⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R (R Z5062 u20 20) u84 84) u102 102),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u71 Z2007 71),(R Z5741 u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2879,Z7344,Z2879,Z2879⟩,(R (R (R Z4140 u20 20) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4624,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z5176 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2325,Z6848,Z2325,Z2325⟩,⟨Z3352,Z7641,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4852 u76 76) u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1608,(R (R Z5435 u91 91) u96 96),Z1608,Z1608⟩,⟨(R Z2502 u108 108),(R (R Z6978 u44 44) u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3649,Z7832,Z3649,Z3649⟩⟩,⟨⟨Z680,Z4974,Z680,Z680⟩,⟨Z1822,(R Z5609 u96 96),Z1822,Z1822⟩,⟨Z2668,Z7158,Z2668,Z2668⟩,Z3877⟩,⟨⟨(R Z859 u89 89),(R (R (R Z5095 u20 20) u84 84) u91 91),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z2050,Z5817,Z2050,Z2050⟩,⟨(R u57 Z2940 57),(R (R Z7419 u44 44) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4166 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4177 u20 20) u84 84) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z897,(R (R (R Z5102 u20 20) u84 84) u96 96),Z897,Z897⟩,⟨(R (R Z2077 u102 102) u120 120),(R Z5854 u120 120),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7441,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4663 u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5185 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2342 u125 125),Z6858,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3375,(R Z7695 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z440,(R Z4868 u76 76),Z440,Z440⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z5443 u91 91) u102 102),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u57 Z2509 57),Z6986,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3675,(R (R Z7850 u44 44) u108 108),Z3675,Z3675⟩⟩,⟨⟨Z689,(R Z4981 u96 96),Z689,Z689⟩,⟨Z1831,(R Z5632 u96 96),Z1831,Z1831⟩,⟨Z2677,Z7171,Z2677,Z2677⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4334 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1046 u53 53),(R (R (R Z5120 u20 20) u84 84) u96 96),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u121 Z2121 121),(R Z6533 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3032 57),Z7461,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 Z1248 57),(R Z5238 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2377 126),Z6892,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3439,(R Z7740 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z503,(R (R Z4907 u20 20) u84 84),Z503,Z503⟩,⟨Z1720,(R Z5482 u91 91),Z1720,Z1720⟩,⟨Z2582,(R (R Z7023 u44 44) u108 108),Z2582,Z2582⟩,Z3739⟩,⟨⟨(R u7 Z722 7),(R Z5004 u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1869 u108 108),(R Z5684 u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u117 Z2758 117),Z7246,(R u117 Z2758 117),(R u117 Z2758 117)⟩,(R (R Z3990 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4458 u96 96) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1088,(R (R (R Z5140 u20 20) u84 84) u102 102),Z1088,Z1088⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R Z6744 u44 44) u108 108),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R Z3119 u122 122),Z7503,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4778 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1471 u61 61),(R Z5262 u102 102),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2428,Z6920,Z2428,Z2428⟩,⟨Z3524,Z7777,Z3524,Z3524⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4926 u102 102),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1762,(R Z5533 u102 102),Z1762,Z1762⟩,⟨Z2613,(R (R Z7064 u44 44) u108 108),Z2613,Z2613⟩,Z3789⟩,⟨⟨Z770,Z5034,Z770,Z770⟩,⟨Z1950,(R Z5723 u102 102),Z1950,Z1950⟩,⟨(R u126 (R u117 Z2807 117) 126),(R (R Z7287 u44 44) u108 108),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,(R (R Z4122 u20 20) u84 84)⟩⟩,⟨⟨⟨Z163,Z4559,Z163,Z163⟩,⟨(R Z1127 u94 94),(R (R Z5160 u20 20) u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2238 u108 108),(R (R Z6825 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u126 Z3302 126),Z7598,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4836 u76 76) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u63 Z1557 63),(R (R Z5420 u91 91) u102 102),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R Z2477 u44 44) u64 64),Z6957,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3614,(R (R Z7808 u44 44) u108 108),Z3614,Z3614⟩⟩,⟨⟨Z651,(R Z4960 u91 91),Z651,Z651⟩,⟨Z1799,(R Z5591 u96 96),Z1799,Z1799⟩,⟨Z2655,(R Z7128 u28 28),Z2655,Z2655⟩,Z3860⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z5067 u20 20) u84 84),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u71 Z2018 71),(R Z5758 u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2888,Z7365,Z2888,Z2888⟩,(R (R (R Z4148 u20 20) u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4182 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z909,(R (R Z5106 u20 20) u84 84),Z909,Z909⟩,⟨(R Z2081 u120 120),(R (R Z6013 u44 44) u108 108),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R Z7445 u28 28),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨Z270,(R Z4734 u76 76),Z270,Z270⟩,⟨Z1182,(R Z5210 u91 91),Z1182,Z1182⟩,⟨(R Z2347 u125 125),(R (R Z6865 u44 44) u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3385,Z7703,Z3385,Z3385⟩⟩,⟨⟨(R Z464 u26 26),(R Z4876 u76 76),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u65 Z1689 65),(R (R Z5451 u91 91) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2541 121),(R Z6992 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3707⟩,⟨⟨(R Z699 u94 94),(R Z4985 u96 96),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1845,(R (R Z5640 u96 96) u120 120),Z1845,Z1845⟩,⟨Z2694,(R Z7192 u28 28),Z2694,Z2694⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4372 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1054,(R (R (R Z5125 u20 20) u84 84) u96 96),Z1054,Z1054⟩,⟨(R u121 Z2128 121),Z6713,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3047 121),Z7469,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R Z5244 u96 96) u120 120),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨(R u126 Z2390 126),(R (R Z6897 u44 44) u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3454,(R Z7746 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z519,(R (R Z4911 u20 20) u84 84),Z519,Z519⟩,⟨Z1729,(R (R Z5496 u91 91) u120 120),Z1729,Z1729⟩,⟨Z2589,(R (R Z7031 u44 44) u108 108),Z2589,Z2589⟩,Z3760⟩,⟨⟨(R u71 Z736 71),(R (R Z5009 u102 102) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u117 Z1914 117),Z5696,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7255 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,(R (R Z3999 u76 76) u96 96)⟩⟩,⟨⟨⟨Z88,(R Z4518 u102 102),Z88,Z88⟩,⟨Z1102,(R (R (R (R Z5145 u20 20) u84 84) u102 102) u120 120),Z1102,Z1102⟩,⟨(R (R Z2188 u108 108) u122 122),Z6759,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u62 Z3191 62),(R (R Z7518 u44 44) u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4801 u76 76) u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z5270,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨Z2434,(R (R Z6928 u44 44) u108 108),Z2434,Z2434⟩,⟨Z3534,Z7781,Z3534,Z3534⟩⟩,⟨⟨Z620,Z4930,Z620,Z620⟩,⟨Z1768,(R (R Z5539 u102 102) u120 120),Z1768,Z1768⟩,⟨Z2629,Z7075,Z2629,Z2629⟩,Z3826⟩,⟨⟨Z777,Z5040,Z777,Z777⟩,⟨(R u7 Z1987 7),(R Z5730 u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 Z2833 63),Z7294,(R u63 Z2833 63),(R u63 Z2833 63)⟩,(R (R (R Z4131 u20 20) u84 84) u91 91)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4594,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1139 7),(R (R Z5166 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2295,Z6837,Z2295,Z2295⟩,⟨Z3326,(R (R Z7608 u44 44) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z370 71),(R Z4841 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u63 Z1571 63),(R Z5425 u91 91),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2482,Z6968,Z2482,Z2482⟩,⟨Z3618,(R (R Z7814 u44 44) u108 108),Z3618,Z3618⟩⟩,⟨⟨Z657,Z4967,Z657,Z657⟩,⟨Z1814,(R Z5596 u96 96),Z1814,Z1814⟩,⟨Z2661,(R (R Z7141 u44 44) u108 108),Z2661,Z2661⟩,Z3864⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5088 u20 20) u84 84) u91 91),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u71 Z2023 71),Z5791,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2899 u64 64),(R (R Z7384 u44 44) u108 108),(R Z2899 u64 64),(R Z2899 u64 64)⟩,(R (R Z4156 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4203 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z940 u20 20),(R (R Z5110 u20 20) u84 84),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u57 Z2089 57),Z6245,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3018,(R Z7450 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z294,(R (R Z4740 u76 76) u102 102),Z294,Z294⟩,⟨(R Z1203 u20 20),(R Z5214 u91 91),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u62 Z2356 62),(R (R Z6870 u44 44) u108 108),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3413,(R (R Z7723 u44 44) u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u90 Z483 90),(R Z4883 u76 76),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u65 Z1698 65),(R (R Z5457 u91 91) u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2548 121),(R (R Z7005 u44 44) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3715⟩,⟨⟨(R Z704 u94 94),(R Z4991 u102 102),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1854,Z5665,Z1854,Z1854⟩,⟨(R Z2713 u120 120),(R (R Z7198 u44 44) u108 108),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3947⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4391,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u117 Z1064 117),(R (R Z5130 u20 20) u84 84),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2157 u44 44),Z6726,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R Z3092 u44 44) u64 64),Z7481,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4760 u20 20) u76 76) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1363 u28 28),Z5250,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u63 Z2404 63),Z6909,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3470,(R (R (R Z7759 u28 28) u44 44) u108 108),Z3470,Z3470⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R (R Z4915 u20 20) u84 84),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨Z1741,(R Z5511 u96 96),Z1741,Z1741⟩,⟨Z2599,Z7042,Z2599,Z2599⟩,Z3775⟩,⟨⟨(R u71 Z745 71),Z5016,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1931,(R Z5709 u102 102),Z1931,Z1931⟩,⟨Z2772,Z7266,Z2772,Z2772⟩,(R Z4028 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4524 u102 102),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1108,(R (R Z5150 u20 20) u84 84),Z1108,Z1108⟩,⟨(R Z2213 u44 44),Z6786,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u126 Z3201 126),Z7536,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4823 u76 76) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u62 Z1504 62),(R Z5289 u120 120),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2449,(R Z6936 u28 28),Z2449,Z2449⟩,⟨Z3575,(R (R Z7791 u44 44) u108 108),Z3575,Z3575⟩⟩,⟨⟨Z631,Z4935,Z631,Z631⟩,⟨Z1787,Z5553,Z1787,Z1787⟩,⟨Z2635,Z7080,Z2635,Z2635⟩,Z3830⟩,⟨⟨Z782,(R (R Z5059 u20 20) u84 84),Z782,Z782⟩,⟨(R u7 Z1995 7),(R Z5736 u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u117 Z2863 117),Z7334,(R u117 Z2863 117),(R u117 Z2863 117)⟩,(R (R Z4136 u20 20) u84 84)⟩⟩,⟨⟨⟨Z194,(R Z4611 u120 120),Z194,Z194⟩,⟨(R u7 Z1149 7),(R (R Z5172 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2318 u61 61),(R Z6843 u28 28),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3339,(R (R Z7628 u44 44) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4846 u76 76) u120 120),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R (R Z5432 u91 91) u96 96) u102 102),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2495,Z6973,Z2495,Z2495⟩,⟨Z3642,Z7826,Z3642,Z3642⟩⟩,⟨⟨Z676,Z4971,Z676,Z676⟩,⟨Z1818,(R (R Z5603 u96 96) u102 102),Z1818,Z1818⟩,⟨Z2665,(R (R Z7148 u44 44) u108 108),Z2665,Z2665⟩,Z3874⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5092 u20 20) u84 84) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2042,Z5797,Z2042,Z2042⟩,⟨(R u57 Z2936 57),Z7408,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R Z4161 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4325 u91 91) u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R (R (R Z5116 u20 20) u84 84) u96 96) u102 102),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u121 Z2112 121),Z6337,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3022 57),(R (R Z7457 u44 44) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4745 u76 76),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5225,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u62 Z2364 62),(R (R Z6879 u44 44) u108 108),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3425,(R Z7734 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4891 u76 76) u120 120),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u65 Z1704 65),(R (R Z5462 u91 91) u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2564,Z7019,Z2564,Z2564⟩,Z3733⟩,⟨⟨(R u7 Z713 7),Z4997,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1863,Z5673,Z1863,Z1863⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z7234 u44 44) u108 108),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R (R (R Z3978 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4435 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1077,(R (R (R Z5135 u20 20) u84 84) u120 120),Z1077,Z1077⟩,⟨Z2167,Z6737,Z2167,Z2167⟩,⟨Z3104,(R (R Z7485 u44 44) u108 108),Z3104,Z3104⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1447,(R Z5258 u102 102),Z1447,Z1447⟩,⟨(R u63 Z2413 63),Z6914,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3500,(R (R (R Z7765 u28 28) u44 44) u108 108),Z3500,Z3500⟩⟩,⟨⟨Z551,(R Z4922 u91 91),Z551,Z551⟩,⟨Z1754,(R Z5515 u96 96),Z1754,Z1754⟩,⟨(R Z2608 u122 122),Z7051,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3782⟩,⟨⟨(R u71 Z751 71),Z5027,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1943,(R (R Z5714 u102 102) u120 120),Z1943,Z1943⟩,⟨(R u62 Z2789 62),Z7273,(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z4044 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4541 u102 102) u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1121,(R (R Z5155 u20 20) u84 84),Z1121,Z1121⟩,⟨Z2233,Z6791,Z2233,Z2233⟩,⟨(R u63 Z3231 63),(R (R Z7561 u44 44) u108 108),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4831 u76 76) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u62 Z1516 62),Z5301,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2453 u127 127),Z6943,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3594,Z7796,Z3594,Z3594⟩⟩,⟨⟨Z644,(R (R Z4955 u91 91) u102 102),Z644,Z644⟩,⟨Z1793,(R Z5569 u120 120),Z1793,Z1793⟩,⟨Z2646,Z7122,Z2646,Z2646⟩,Z3840⟩,⟨⟨(R Z806 u76 76),(R (R Z5063 u20 20) u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u71 Z2010 71),(R (R Z5744 u102 102) u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2881,Z7348,Z2881,Z2881⟩,(R (R Z4142 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4627,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z5178 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2332,(R (R Z6852 u44 44) u108 108),Z2332,Z2332⟩,⟨Z3353,(R Z7650 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4853 u76 76) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1609,(R (R Z5436 u91 91) u96 96),Z1609,Z1609⟩,⟨(R Z2503 u108 108),Z6979,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3654,(R (R Z7843 u44 44) u108 108),Z3654,Z3654⟩⟩,⟨⟨Z682,(R Z4976 u120 120),Z682,Z682⟩,⟨Z1824,(R Z5610 u96 96),Z1824,Z1824⟩,⟨Z2669,(R (R Z7163 u44 44) u108 108),Z2669,Z2669⟩,Z3878⟩,⟨⟨Z864,(R (R (R Z5096 u20 20) u84 84) u91 91),Z864,Z864⟩,⟨Z2053,Z5818,Z2053,Z2053⟩,⟨(R u57 Z2941 57),Z7435,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4167 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27451 ok27451)
